"""Persist the demo's reported usage and estimated spend."""
from contextlib import closing
from decimal import Decimal, ROUND_HALF_UP
import json
import sqlite3
import tomllib


USAGE_FIELDS = ("input_tokens", "cached_input_tokens", "cache_write_input_tokens", "output_tokens",
                "reasoning_output_tokens")
NANODOLLARS = 1_000_000_000


def load_settings(config):
  with config.open("rb") as stream:
    return tomllib.load(stream, parse_float=Decimal)


def token_count(value):
  return value if type(value) is int and value >= 0 else 0


def responses_usage(usage):
  if not isinstance(usage, dict):
    return None
  inputs = usage.get("input_tokens_details")
  outputs = usage.get("output_tokens_details")
  inputs = inputs if isinstance(inputs, dict) else {}
  outputs = outputs if isinstance(outputs, dict) else {}
  return {
    **usage,
    "cached_input_tokens": inputs.get("cached_tokens", usage.get("cached_input_tokens")),
    "cache_write_input_tokens": inputs.get("cache_write_tokens", usage.get("cache_write_input_tokens")),
    "reasoning_output_tokens": outputs.get("reasoning_tokens", usage.get("reasoning_output_tokens")),
  }


class Budget:
  def __init__(self, state, settings):
    self.state = state
    self.model = settings["model"]["name"]
    if not isinstance(self.model, str) or not self.model.strip():
      raise ValueError("Set a model name in demo/budget.toml.")
    tiers = ("input", "cached_input", "cache_write_input", "output")
    self.rates = {tier: Decimal(settings["pricing_usd_per_million"][tier]) for tier in tiers}
    limit = Decimal(settings["budget"]["limit_usd"])
    if not limit.is_finite() or limit <= 0 or any(not rate.is_finite() or rate < 0 for rate in self.rates.values()):
      raise ValueError("The demo budget must be positive and all price estimates must be nonnegative.")
    self.limit = self.nanodollars(limit)

  @staticmethod
  def nanodollars(usd):
    return int((usd * NANODOLLARS).to_integral_value(rounding=ROUND_HALF_UP))

  def connect(self):
    self.state.mkdir(mode=0o700, parents=True, exist_ok=True)
    db = sqlite3.connect(self.state / "budget.sqlite3")
    db.execute("""
      CREATE TABLE IF NOT EXISTS model_usage (
        id TEXT PRIMARY KEY, session TEXT NOT NULL, action TEXT NOT NULL, model TEXT NOT NULL,
        recorded_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP, tokens TEXT NOT NULL,
        cost_nanodollars INTEGER NOT NULL
      )
    """)
    return db

  def record(self, ident, session, action, usage):
    if not isinstance(usage, dict) or any(type(usage.get(key)) is not int for key in ("input_tokens", "output_tokens")):
      return
    tokens = {key: token_count(usage.get(key)) for key in USAGE_FIELDS}
    cached = min(tokens["cached_input_tokens"], tokens["input_tokens"])
    written = min(tokens["cache_write_input_tokens"], tokens["input_tokens"] - cached)
    uncached = tokens["input_tokens"] - cached - written
    cost = (uncached * self.rates["input"] + cached * self.rates["cached_input"]
            + written * self.rates["cache_write_input"] + tokens["output_tokens"] * self.rates["output"])
    with closing(self.connect()) as db, db:
      db.execute("INSERT OR IGNORE INTO model_usage (id, session, action, model, tokens, cost_nanodollars) "
                 "VALUES (?, ?, ?, ?, ?, ?)",
                 (ident, session, action, self.model, json.dumps(tokens), self.nanodollars(cost / 1_000_000)))

  def snapshot(self):
    with closing(self.connect()) as db:
      spent, = db.execute("SELECT COALESCE(SUM(cost_nanodollars), 0) FROM model_usage").fetchone()
    return {"limit": self.limit / NANODOLLARS, "spent": spent / NANODOLLARS,
            "remaining": max(self.limit - spent, 0) / NANODOLLARS, "exhausted": spent >= self.limit,
            "model": self.model}

  def check(self):
    if self.snapshot()["exhausted"]:
      raise ValueError("The demo's estimated model budget is exhausted.")
