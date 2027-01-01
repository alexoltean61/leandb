# LeanDB demo

The demo runs on the benchmark server. Browsers connect through an SSH tunnel
and share a leaderboard for each query and dataset.

`app.py` starts the server. `src/` contains the HTTP routes, session state,
benchmark and proof workflows, and the Rust harness templates in `src/rust/`.

## Set up the server

Use a Linux server with Python 3.11 or newer. Follow the repository setup for
Rust, Lean, Charon, Aeneas, and Bubblewrap. The setup uses the pinned Charon
revision and its Rust nightly. Download the IMDb data to run
JOBlight. Install the Codex CLI on the server if you intend to use **Start
proof**. [Repository setup](../README.md#setup) · [IMDb data](../README.md#data) · [Codex CLI](../README.md#verification)

From the repository root, create a Python environment and install the demo
dependencies. The last command installs the DuckDB extension used by TPC-H.

```bash
python3 -m venv demo/.venv
source demo/.venv/bin/activate
python3 -m pip install -r demo/requirements.txt
python3 -c "import duckdb; duckdb.connect().execute('INSTALL tpch')"
```

## Start the demo and agent

The demo agent uses the Azure AI Foundry API key for the configured endpoint
and `gpt-6.2-sol` deployment. The key is the only credential required for
demo chat. In a terminal on the server, run this from the repository root.

```bash
cd demo
./start.sh
```

Paste the key at the hidden prompt and press Enter. Keep the terminal open
while the server runs. Use `./start.sh --port 8766` to use a different port.
The script uses `demo/.venv`, the repository's `.venv`, or `python3` on your
`PATH`, in that order.
If you already have a key file at
`${CODEX_HOME:-$HOME/.codex}/foundry-api-key`, you can start the server with
`.venv/bin/python app.py` from the demo directory. The environment variable
takes precedence when set.

## Open the demo

In VS Code Remote SSH, forward port `8765` from the **Ports** panel. For a
terminal-based tunnel, run this on your laptop with the same user and host you
use for SSH.

```bash
ssh -N -L 8765:127.0.0.1:8765 USER@SERVER
```

Open <http://127.0.0.1:8765> to explore the paper figure on **Home**. Select
**QEVaaS** to open the workbench and set a leaderboard name for your session.

## Run a query

1. Pick JOBlight or TPC-H, then choose a query. The SQL editor shows the
   benchmark's fixed statement. JOBlight uses the tuple-returning workload
   used by the repository's DuckDB comparison. The demo loads only the columns
   used by the selected JOBlight query and generates compact Rust row structs
   from that schema. The candidate starts with `query(&Db) -> Vec<OutputRow>`.
2. Ask the Foundry agent to write the first Rust implementation, then use chat
   to optimize it. To reuse an existing query implementation, drop its `.rs`
   file into the **Verification** header or select **Import Rust** there. The demo
   builds and times it for the selected query. Start a new session to import
   another file. JOB-light imports use the same typed signature as synthesized
   candidates. Each successful build runs on preloaded data.
   The chart shows DuckDB, the current and previous Rust revisions, and the best
   verified time on the leaderboard. The leaderboard persists in SQLite.
3. Select **Check extraction** to run Charon, Aeneas, and the Lean build and
   axiom check. If extraction fails, select **Check whether repairable**. Once the
   candidate passes, use **Check proposed repair** to review the Rust diff,
   then **Apply repair** to make it active.
   During repair, the agent receives excerpts from the extractor source when its
   diagnostic includes a compiler location. If the proposed repair hits a Charon
   or Aeneas error, emits a Lean placeholder, or depends on an axiom outside the
   allowlist, the agent gets one further attempt with that diagnostic.
4. After extraction passes, you can select **Check DuckDB result** to compare
   sorted projected ID rows from Rust and DuckDB using the same input data.
   A **✅ Match** includes duplicate counts.
5. For JOBlight, select **Prepare proof inputs** after extraction passes.
   The demo generates the specification and contract from the SQL and loader
   schema for all 70 queries. Lean checks the inputs against the stored extraction.
   The contract bounds input rows and every equijoin of two or more input
   relations, including the final answer. The generated specification counts
   matches by movie ID after applying each relation's filters, with duplicates.
   Review `Spec.lean` and `Contract.lean` in the panel,
   then select **Start proof**. The launcher builds and checks the stored
   `Generated.lean` before starting Codex with the same Azure AI Foundry endpoint
   and key as demo chat.
   The panel shows the candidate's proof and helper files and updates their
   line counts during the run.
   If Lean verifies a refutation, the proof tab shows **Counterexample** and
   lets you open `Counterexample.lean`.
   A failed proof attempt leaves the timing intact.

Both engines warm up once and report the median of five single-threaded,
in-memory executions. Rust compilation and data loading are outside the timer.
Rust timing and extraction use the release profile with integer overflow checks
enabled. JOB-light leaderboard timings use the compact layout.
Each Rust query call has a 30-second limit, including the warm-up.
The DuckDB comparison runs outside the timer. A measured Rust revision enters
the leaderboard once its Lean correctness proof passes.

The demo reads its chat and repair prompts from [prompts/](prompts/).

## Model and budget

Set the default model and effort, available models, per-session spending limit,
and estimated USD rates per million tokens in [budget.toml](budget.toml).
Restart the demo after editing it. Select a model and reasoning effort from the
**Synthesis Arena** header. Your choices apply to chat, repairs, and proof attempts in
that session. Deployments use the default estimated rates unless they have a
`model_pricing_usd_per_million` override.
**New session** starts with the full limit. Usage and estimated spend remain
recorded in `DEMO_STATE/budget.sqlite3`. Rust builds,
extraction, and Lean type-checking use no model budget.

The balance above chat updates when Foundry reports a response or Codex reports
a completed proof turn. Token counts include cached input and reasoning when
reported. The estimate uses the configured rates and reported usage. When the
balance reaches zero, the demo rejects new model calls. Calls already in flight
can exceed the limit, and an interrupted call may return no usage to record.

## Server settings

| Variable | Default |
| --- | --- |
| `DEMO_JOB_DATA` | `data/imdb/sf1` |
| `DEMO_TPCH_SCALE` | `0.01` |
| `DEMO_STATE` | `demo/.state` |
| `DEMO_FOUNDRY_URL` | `https://data-systems-codex.services.ai.azure.com/openai/v1` |
| `CHARON`, `AENEAS` | The executables in `lean/.lake/packages/aeneas` |
| `DEMO_CHARON_SOURCE`, `DEMO_AENEAS_SOURCE` | The tools' `src` directories, inferred from their executable paths. Set these to matching checkouts when the executables are installed separately. |

Keep the service on loopback and grant access through SSH. Generated native
code builds and runs in Bubblewrap with no network and with access limited to
its own revision, benchmark data, and toolchains. Use the repository's
`scripts/setup/bwrap.sh` if unprivileged Bubblewrap is unavailable. The proof
uses a fresh isolated copy of the repository launcher and disables publication.

The state directory contains cached table exports, candidate sources, logs,
proof attempts, and the leaderboard database. Full IMDb queries can use
several gigabytes of RAM and local disk. Set `DEMO_STATE` to a suitable local
volume if needed. Restarting the server preserves the leaderboard and
artifacts. Browser chat sessions start fresh after a restart.
