# ❐ LeanDB: Verifying Synthesized Query Engines With Lean

This is the official repository of our paper on verifying synthesized Rust implementations of SQL queries. 

We use the [JOBlight](https://github.com/andreaskipf/learnedcardinalities) benchmark on the [IMDb dataset](https://github.com/viktorleis/job).

## News

- [31-12-2026] We updated our `bwrap` [setup](https://github.com/alexoltean61/leandb/blob/9869e751775f66c7ff3c6f242b0181685f137b28/scripts/proof/manage-proof-workspace.py#L66-L128) so that each proof is developed in isolation, without access to other queries' proofs. Check the updated proof times & costs in the [notebook](https://github.com/alexoltean61/leandb/blob/9869e751775f66c7ff3c6f242b0181685f137b28/e2e/plot.ipynb).
- [30-12-2026] Check out our [blog post](https://utndatasystems.github.io/blog/2026/leandb/)!

## Setup

Let's setup the required tools (Lean, Aeneas, Charon):

```sh
./scripts/setup/setup.sh
```

Please ensure that `$PATH` is up-to-date:

```
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
```

## Data

Download and extract the IMDb dataset from the repository root.

```sh
./scripts/data/download-imdb.sh
```

The script writes the CSVs to `data/imdb/sf1/`.

## Synthesized Rust Implementations

At this point, you can provide your custom Rust implementations for the queries. Alternatively, we already provide implementations of several methods, including [nested-loop joins](src/joblight/impl/nested-loop/), [hash joins](src/joblight/impl/hash-join/), and an [optimized variant](src/joblight/impl/optimized/), using semi-join reduction that is faster than (in-memory) DuckDB.

### Benchmark

After downloading the IMDb data, run the end-to-end CLI from the repository root. For instance, to run Q46's optimized implementation:

```sh
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation optimized --queries 46
```

It first loads the tables into memory and then runs the corresponding synthesized implementation.

## Verification

### Setup

We will be using Codex CLI to complete the Lean proof (you'll be requested to provide an API key once the implementation has been extracted):

```
curl -fsSL https://chatgpt.com/codex/install.sh | sh
```

Please also run `export PATH="$HOME/.local/bin:$PATH"`, if needed.

On Linux, Codex uses [`bubblewrap`](https://github.com/containers/bubblewrap) to
protect the specification and contract files:

```sh
./scripts/setup/bwrap.sh
```

On Ubuntu 24.04, this also installs and loads the Bubblewrap [`AppArmor` profile](https://apparmor.net/profiles/)
when user namespaces are restricted. In particular, it checks that a sandbox can start and
keeps the system-wide `AppArmor` restriction enabled.

### Example

The following proves Q61's optimized implementation correct:

```sh
python3 scripts/proof/prove-joblight.py --implementation optimized --query 61
```

Add `--check-only` to build and audit the checked-in proof without starting Codex.

## Citation

```bibtex
@article{leabdb,
  title = {{LeanDB: Verifying Synthesized Query Engines With Lean}}, 
  author = {Alexandru Oltean and Mihail Stoian and Cristian Rusu and Andreas Kipf},
  year = {2026},
  eprint = {2612.44661},
  archivePrefix = {arXiv},
  primaryClass = {cs.DB},
  url = {https://arxiv.org/abs/2612.44661}, 
}
```
