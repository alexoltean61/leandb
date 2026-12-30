#!/usr/bin/env python3
"""Serve the LeanDB demo over a loopback HTTP port."""
import argparse
from http.server import ThreadingHTTPServer
from pathlib import Path
import sys

if not __package__:
  sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from demo.src.bench import catalog
from demo.src.http_api import Handler
from demo.src.sessions import open_database


def main():
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--port", type=int, default=8765)
  args = parser.parse_args()
  catalog()
  with open_database():
    pass
  with ThreadingHTTPServer(("127.0.0.1", args.port), Handler) as server:
    print(f"Demo listening on http://127.0.0.1:{server.server_port}", flush=True)
    server.serve_forever()


if __name__ == "__main__":
  main()
