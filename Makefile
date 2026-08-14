.PHONY: all clean lean rocq verus joblight nested-loop sort-merge hash-join optimized verify verify-joblight-q1 verify-joblight-hash-join-q1
.DELETE_ON_ERROR:

VERUS ?= verus
LEAN_NUM_THREADS ?= 4
# Prefer the pinned local installation described in DEV.md; otherwise use PATH.
CHARON ?= $(if $(wildcard aeneas/charon/bin/charon),$(CURDIR)/aeneas/charon/bin/charon,charon)
AENEAS ?= $(if $(wildcard aeneas/bin/aeneas),$(CURDIR)/aeneas/bin/aeneas,aeneas)

all: lean rocq

# Check the handwritten correctness proof for the original src/main.rs Q1.
# Building generated query definitions alone does not check this proof.
verify:
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) nice -n 19 lake exe cache get
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) nice -n 19 lake build VerifiedBespoke.Basic

# Regenerate JOB-light if needed, then check its Q1 correctness proof.
verify-joblight-q1: nested-loop
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) nice -n 19 lake exe cache get
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) nice -n 19 lake build VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Correctness

# Re-extract hash-join Q1 and check correctness against the existing FOL query.
verify-joblight-hash-join-q1: QUERIES=1
verify-joblight-hash-join-q1: hash-join
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) nice -n 19 lake exe cache get
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) nice -n 19 lake build VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Correctness

# Verify Q1's implementations and their shared, order-sensitive specification.
# Override VERUS with the path to the verifier if it is not on PATH.
verus:
	$(VERUS) src/main.rs

lean: lean/VerifiedBespoke/VerifiedBespoke.lean

rocq: rocq/VerifiedBespoke.v

verified_bespoke.llbc: src/main.rs
	cargo build
	"$(CHARON)" cargo --preset=aeneas --dest-file $@ -- --bin verified-bespoke

lean/VerifiedBespoke/VerifiedBespoke.lean: verified_bespoke.llbc
	"$(AENEAS)" -backend lean verified_bespoke.llbc -dest lean/VerifiedBespoke

rocq/VerifiedBespoke.v: verified_bespoke.llbc
	"$(AENEAS)" -backend rocq verified_bespoke.llbc -dest rocq

# `make joblight [nested-loop|sort-merge|hash-join|optimized]`; default to nested-loop.
# The second goal selects the implementation and is also a standalone alias.
JOBLIGHT_SELECTED := $(filter nested-loop sort-merge hash-join optimized,$(MAKECMDGOALS))
JOBLIGHT_IMPL := $(if $(JOBLIGHT_SELECTED),$(firstword $(JOBLIGHT_SELECTED)),nested-loop)
ifneq ($(filter joblight,$(MAKECMDGOALS)),)
ifneq ($(word 2,$(JOBLIGHT_SELECTED)),)
$(error choose one implementation: nested-loop, sort-merge, hash-join, or optimized)
endif
endif

# Extract concrete entry points one at a time; successful queries are cached.
# QUERIES=1,2 selects a subset. The method-level Lean file imports completed leaves.
QUERIES ?= all

joblight: $(JOBLIGHT_IMPL)
nested-loop sort-merge hash-join optimized:
	CHARON="$(CHARON)" AENEAS="$(AENEAS)" QUERIES="$(QUERIES)" \
	  bash scripts/extraction/extract-joblight.sh "$@"

clean:
	rm -rf src/joblight/llbc/nested-loop src/joblight/llbc/sort-merge src/joblight/llbc/hash-join
	rm -f $(foreach impl,NestedLoop SortMerge HashJoin,lean/VerifiedBespoke/Joblight/$(impl)/Q[0-9]*/Generated.lean)
	rm -f lean/VerifiedBespoke/Joblight/NestedLoop.lean lean/VerifiedBespoke/Joblight/SortMerge.lean lean/VerifiedBespoke/Joblight/HashJoin.lean
	rm -rf verified_bespoke.llbc
	rm -rf rocq/VerifiedBespoke.v
	rm -rf lean/VerifiedBespoke.lean
