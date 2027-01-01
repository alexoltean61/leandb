"""HTTP routes for the local LeanDB demo."""
from http.server import BaseHTTPRequestHandler
import json
import logging
import mimetypes
from urllib.parse import parse_qs, urlsplit

from . import engine, sessions
from .bench import DEMO, TPCH_SCALE, catalog
from .workflows import RUST_UPLOAD_LIMIT, submit

STATIC = DEMO / "static"
STATIC_ASSETS = {
  "/": "home.html",
  "/qevaas": "index.html",
  "/qevaas/": "index.html",
  "/app.js": "app.js",
  "/home.js": "home.js",
  "/menu.js": "menu.js",
  "/css/style.css": "css/style.css",
  "/css/branding.css": "css/branding.css",
  "/css/home.css": "css/home.css",
  "/figures/leandb-1.png": "figures/leandb-1.png",
  "/icons/leandb.svg": "icons/leandb.svg",
  "/icons/unibuc-logo.jpg": "icons/unibuc-logo.jpg",
  "/icons/utn-logo.png": "icons/utn-logo.png",
  "/icons/duckdb-icon.png": "icons/duckdb-icon.png",
  "/fonts/dm-sans-regular.woff": "fonts/dm-sans-regular.woff",
  "/fonts/dm-sans-bold.woff": "fonts/dm-sans-bold.woff",
  "/fonts/DM-Sans-OFL.txt": "fonts/DM-Sans-OFL.txt",
}


class Handler(BaseHTTPRequestHandler):
  def log_request(self, code="-", size="-"):
    if (self.command == "GET" and self.path.startswith("/api/sessions/")
        and self.path.count("/") == 3 and code == 200):
      return
    super().log_request(code, size)

  def respond(self, body, status=200, kind="application/json; charset=utf-8"):
    if not isinstance(body, bytes):
      body = json.dumps(body).encode()
    self.send_response(status)
    self.send_header("Content-Type", kind)
    self.send_header("Content-Length", str(len(body)))
    self.send_header("Cache-Control", "no-store")
    self.send_header("X-Content-Type-Options", "nosniff")
    self.send_header("Content-Security-Policy",
                     "default-src 'self'; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'")
    self.end_headers()
    self.wfile.write(body)

  def request_matches_origin(self):
    host = self.headers.get("Host", "")
    if host.split(":", 1)[0] not in ("localhost", "127.0.0.1"):
      return False
    origin = self.headers.get("Origin")
    return not origin or origin == f"http://{host}"

  def dispatch(self, method):
    if not self.request_matches_origin():
      self.respond({"error": "Use the demo through localhost."}, 403)
      return
    url = urlsplit(self.path)
    parts = url.path.strip("/").split("/")
    try:
      if method == "GET" and url.path == "/api/catalog":
        queries = [dict(benchmark=q.benchmark, number=q.number, sql=q.sql)
                   for q in catalog().values()]
        self.respond({"queries": queries, "tpchScale": TPCH_SCALE, "budget": sessions.BUDGET.snapshot(),
                      "models": sessions.BUDGET.models, "efforts": sessions.MODEL_EFFORTS[engine.MODEL],
                      "model": engine.MODEL, "effort": engine.EFFORT})
        return
      if method == "GET" and url.path in STATIC_ASSETS:
        file = STATIC / STATIC_ASSETS[url.path]
        kind = mimetypes.guess_type(file)[0]
        if kind.startswith("text/") or file.suffix == ".js":
          kind += "; charset=utf-8"
        self.respond(file.read_bytes(), kind=kind)
        return
      payload = {}
      rust_upload = method == "POST" and len(parts) == 4 and parts[:2] == ["api", "sessions"] and parts[3] == "rust"
      if method == "POST":
        size = int(self.headers.get("Content-Length", "0"))
        if rust_upload:
          if self.headers.get_content_type() != "text/plain" or not 1 <= size <= RUST_UPLOAD_LIMIT:
            raise ValueError("Choose a UTF-8 Rust file of at most 256 KiB.")
          rust_source = self.rfile.read(size).decode("utf-8")
        else:
          if self.headers.get_content_type() != "application/json" or not 1 <= size <= 32000:
            raise ValueError("Send a JSON request of at most 32 KB.")
          payload = json.loads(self.rfile.read(size))
          if not isinstance(payload, dict):
            raise ValueError("Send a JSON object.")
      if method == "POST" and parts == ["api", "sessions"]:
        session = sessions.create_session(str(payload["benchmark"]), int(payload["query"]),
                                          str(payload.get("name", "")))
        submit(session, "baseline")
        self.respond(sessions.snapshot(session), 201)
        return
      if parts[:2] == ["api", "sessions"] and len(parts) in (3, 4):
        session = sessions.find_session(parts[2])
        if not session:
          self.respond({"error": "Session expired. Select the query to start a new session."}, 404)
          return
        if method == "GET" and len(parts) == 3:
          self.respond(sessions.snapshot(session))
          return
        if method == "GET" and parts[3:] == ["file"]:
          name = parse_qs(url.query).get("name", [""])[0]
          with session.lock:
            file = sessions.preview_files(session).get(name)
            if file is None:
              raise ValueError("That file is unavailable.")
            with file.open("rb") as source:
              contents = source.read(300001)
          self.respond({"name": name, "text": contents[:300000].decode(errors="replace"),
                        "truncated": len(contents) > 300000})
          return
        if rust_upload:
          submit(session, "import-rust", rust_source)
          self.respond(sessions.snapshot(session), 202)
          return
        if method == "POST" and parts[3:] == ["actions"]:
          action = payload.get("action")
          if action not in ("baseline", "optimize", "extract", "repair", "apply", "check-result", "prepare-proof",
                            "prove", "stop", "set-model", "set-effort"):
            raise ValueError("Unknown action.")
          submit(session, action, str(payload.get("prompt", "")))
          self.respond(sessions.snapshot(session), 202)
          return
      self.respond({"error": "Page not found."}, 404)
    except (ValueError, KeyError, FileNotFoundError, TypeError) as error:
      self.respond({"error": str(error)}, 400)
    except Exception:
      logging.exception("Request failed")
      self.respond({"error": "Server request failed. Check the demo logs."}, 500)

  def do_GET(self):
    self.dispatch("GET")

  def do_POST(self):
    self.dispatch("POST")
