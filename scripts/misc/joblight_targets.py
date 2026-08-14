"""Discover JOB-light targets from Rust entry points and Cargo adapters."""

from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[2]
IMPL = ROOT / "src/joblight/impl"
METHODS = {
    "nested-loop": "NestedLoop",
    "sort-merge": "SortMerge",
    "hash-join": "HashJoin",
    "optimized": "Optimized",
}
FOLDERS = {name: IMPL / name for name in METHODS}


@dataclass(frozen=True)
class CompactEntry:
    root: Path
    crate: str
    module: str
    function: str


def query_sources(implementation, layout):
    folder = FOLDERS[implementation]
    sources = [*folder.glob("q*.rs"), *(folder / layout).glob("q*.rs")]
    for source in sorted(sources):
        yield source, "::".join(source.relative_to(folder).with_suffix("").parts)


@cache
def full_entries(implementation):
    entries = {}
    for source, module in query_sources(implementation, "full"):
        for number in re.findall(r"(?m)^pub fn q(\d+)\s*\(", source.read_text()):
            query = int(number)
            if query in entries:
                raise ValueError(f"multiple full-row entry points for {implementation} Q{query}")
            entries[query] = module
    return entries


@cache
def compact_entries(implementation):
    entries = {}
    root_manifest = tomllib.loads((ROOT / "Cargo.toml").read_text())
    crate = root_manifest.get("lib", {}).get("name", root_manifest["package"]["name"])

    def register(query, entry):
        if query in entries:
            raise ValueError(f"multiple compact entry points for {implementation} Q{query}")
        entries[query] = entry

    for source, module in query_sources(implementation, "compact"):
        for number in re.findall(r"(?m)^pub fn q(\d+)_compact\s*\(", source.read_text()):
            register(int(number), CompactEntry(
                ROOT, crate.replace("-", "_"), module, f"q{number}_compact",
            ))

    manifests = set(IMPL.parent.glob("*/Cargo.toml")) | set(IMPL.rglob("Cargo.toml"))
    for manifest in sorted(manifests):
        cargo = tomllib.loads(manifest.read_text())
        package = cargo.get("package", {})
        adapters = package.get("metadata", {}).get("joblight", {}).get("compact_entry", [])
        if not adapters:
            continue
        adapter_crate = cargo.get("lib", {}).get("name", package["name"])
        for adapter in adapters:
            if implementation in adapter["implementations"]:
                register(adapter["query"], CompactEntry(
                    manifest.parent, adapter_crate.replace("-", "_"),
                    adapter["module"], adapter["function"],
                ))
    return entries
