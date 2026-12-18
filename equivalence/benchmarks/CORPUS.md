# UPLC example corpus benchmarks

Run the collected UPLC examples through the checker library in isolated native
workers. The runner deduplicates identical binaries, preserves their file aliases,
and compares each distinct binary with a different implementation in its scenario.
It records preprocessing time, CPU time, peak RSS, phase events and checker reports,
with results grouped by scenario.

Use the Lean and Z3 prerequisites described in the repository README. On Linux
or macOS, run from the repository root:

```sh
python3 -m unittest discover -s equivalence/benchmarks -p test_corpus.py
python3 equivalence/benchmarks/corpus.py \
  --output equivalence/benchmarks/local-runs/corpus-baseline
```

The runner builds and uses `equivalence_benchmark_worker` from its checkout.
The output directory must be new. Store routine raw outputs in the ignored
`local-runs/` directory.

## Paired Aiken implementations

Use the pinned manifest to compare Aiken programs directly within each scenario.
The default inventory usually pairs them with a different compiler.

```sh
python3 equivalence/benchmarks/corpus.py \
  --manifest equivalence/benchmarks/aiken-pairs.json \
  --output equivalence/benchmarks/local-runs/aiken-comparison
```

| Scenario | OLD | NEW |
|---|---|---|
| ECD | Two arguments | Packed operand pair |
| Factorial | Balanced product tree | Tail recursion |
| Naive factorial | Direct recursion | Higher-order recurrence |
| Fibonacci | Prepacked lookup | Tail recursion |
| Naive Fibonacci | Aiken 1.1.17 | Aiken 1.1.24 |
| HTLC | Find and filter inputs | Recursive uniqueness check |
| Linear vesting | Ceiling divisions | Floor divisions on negative differences |
| Two-party escrow | Sum matching payments | Stop when the price is covered |

Linear vesting isolates the schedule arithmetic inside a shared validator. The
open Fibonacci pair is a negative control. At input 19 the lookup returns 4191
and the tail-recursive program returns 4181. Naive Fibonacci compares compiler
versions of the same approach.

The six other pairs come from local UPLC-CAPE submissions under
`submissions/<scenario>/Aiken_1.1.19_SjoerdVisscher_<variant>/` on top of
`b6820b3649d5106306f139a76eb0fd1c43dccfe4`. Each submission includes the source
and reproduction commands in `source/`. They use Aiken v1.1.19+e525483 and
stdlib v2.2.0 for validators. The integer exports adapt the Data interface to
CAPE's builtin integers. The example collector used Plutus uplc 1.71.0.0.
The manifest pins both single-CBOR binaries by SHA-256.

### Finding a vesting regression from the compiled scripts

Run from the repository root with Z3 5.4.0 and the built CLI.

```bash
.lake/build/bin/uplc_equiv \
  equivalence/examples/linear_vesting/Aiken_1.1.19_SjoerdVisscher_ceiling.cbor_hex \
  equivalence/examples/linear_vesting/Aiken_1.1.19_SjoerdVisscher_floor.cbor_hex \
  --bounded --steps 5000 --split-dispatch --seed 1
```

Dispatch discovers the partial withdrawal redeemer and a seven-field
constructor datum. The continuing-output search tries a signer address and
ADA while leaving all five integer fields symbolic. It also varies the lower
time bound and continuing amount. One run discovered a total of 8, start 5,
end 0, first unlock 0 and three installments. With lower bound 1 and 8
lovelace remaining, the ceiling script accepted and the floor script rejected.
Exit code 1 indicates a confirmed regression. The solver may find a different
transaction on another run.

The [validator tests](../../Tests/Equivalence/ValidContextProofs.lean) cover reversed
dates and negative installment counts. Both can occur in ledger-valid data.
The Lean theorem `orderedSchedule` proves that the integer formulas agree
when the end follows the start and the installment count is positive. Its
scope excludes script decoding, control flow and execution step counts.

## CAPE fixture update at c2ac8b46

The seven submissions added between UPLC-CAPE `b6820b36` and
`c2ac8b46ffdf42b7eb5a43af3b04cc27601737cb` were collected with Plutus uplc
1.71.0.0. They add six distinct binaries. The Pebble 0.5.0 and 0.6.0 submissions
for naive Fibonacci compile to identical binaries.

The seventh submission, Scalus 1.5.0 two-party escrow, uses `lookupCoin` and
`unValueData`. The pinned PlutusCore Flat decoder lacks both builtins. The
original binary is included for coverage. A loading error for this fixture
provides no evidence about validator behavior.

### Contexts used for measurement and comparison

[CAPE's context builder](https://github.com/IntersectMBO/UPLC-CAPE/blob/c2ac8b46ffdf42b7eb5a43af3b04cc27601737cb/doc/adr/20261207-ledger-shaped-script-contexts.md)
constructs concrete test transactions. The checker independently quantifies
over structured contexts and applies the ledger predicate. The V3 checker
requires strictly ordered input references, signers and redeemer keys, keeps
output order, and checks the positive fee, the current redeemer and the
running script's credential. A spending reference must resolve to a script
input with a matching datum.

Two differences matter when interpreting a witness from the V3 spending
domain with CardanoLedgerApi `4a80c024`:

- CAPE uses 28-byte credential placeholders. A symbolic signer can be shorter.
- CAPE checks every rewarding redeemer for a script credential. The ledger
  predicate checks the running purpose and the ordering of the whole map.
  A later rewarding entry with a key credential can pass in a spending context.

## Workload and limits

The default screen uses 5,000 uncosted execution steps, a one-second solver limit
and a five-second external wall deadline per comparison. Cases run sequentially.
Each worker owns a process session; the watchdog terminates its solver children
as well as the worker when the deadline expires.

Validators check directional bounded acceptance preservation over symbolic V3
spending contexts with maxima 1 transaction input, 1 output and 1 signer. Datum
and redeemer remain symbolic. OLD rejection is skipped; the checker still needs
acceptance evidence before reporting preservation.

Functions check directional bounded result preservation for an arbitrary integer.
ECD uses an explicit slice, `gcd(x, 462)`, through an in-memory adapter; the second
integer is fixed rather than independently symbolic. Check expected GCD values
on every ECD fixture and its adapter with:

```sh
lake env lean equivalence/benchmarks/verify_corpus_ecd.lean
```

Change measurement limits or select cases with:

```sh
python3 equivalence/benchmarks/corpus.py \
  --output equivalence/benchmarks/local-runs/selected \
  --wall-timeout 20 --steps 5000 --solver-timeout 5 \
  --case htlc--Plinth_1.65.0.0_Unisay
```

`--case` is repeatable.
Use `--wall-timeout inf` to disable the per-case wall deadline. The solver
timeout still applies, and provenance records the wall deadline as `"inf"`.
The files in `equivalence/examples` are the input corpus; no external UPLC-CAPE
checkout or historical benchmark scripts are required.

## Reproducible comparisons

Each run writes `corpus.json` with aliases, pairing and binary hashes. Save the
baseline results before switching revisions. To rerun both revisions, keep them
in separate worktrees and run each worktree’s copy of `corpus.py`. Reuse the
baseline manifest to freeze the workload and reject changed fixture bytes:

```sh
python3 equivalence/benchmarks/corpus.py \
  --manifest equivalence/benchmarks/local-runs/corpus-baseline/corpus.json \
  --output equivalence/benchmarks/local-runs/corpus-candidate
python3 equivalence/benchmarks/compare_corpus.py \
  equivalence/benchmarks/local-runs/corpus-baseline/results.json \
  equivalence/benchmarks/local-runs/corpus-candidate/results.json \
  --output equivalence/benchmarks/local-runs/comparison.json
```

The comparison reads each run's `corpus.json` and `provenance.json` alongside
`results.json`. It requires matching fixture hashes, step and solver settings,
and wall deadlines. Receipts record native worker and helper hashes, dependency
revisions/diffs and selected cases.
The output also contains per-case raw reports and phase logs, `results.json` and
scenario aggregates in `groups.json`.

Preprocessing time includes checker environment setup and all preprocessing
phases. Peak RSS comes from per-worker `wait4` accounting, including descendants
accounted by the OS through waited child usage; it is not peak aggregate RSS of
the complete process tree. A previous worker's peak is never reused for a later
case.

Speed and memory ratios include only cases completed on both builds with matching
verdict/query labels. Timeouts, errors and changed outcomes are reported separately.
A smaller RSS at the same timeout can mean less completed work, so it is not
automatically a memory improvement. Equal inconclusive labels do not establish
semantic equivalence. Report scenarios separately and repeat promising cases in
interleaved order rather than treating compiler versions as independent programs.

## Initial baseline

The [initial corpus screen and cache experiment](results/2026-11-19-corpus-cache-screen/SUMMARY.md)
cover 122 files as 88 distinct binaries across nine scenario groups. The retained
results include known upstream decoder/SMT limitations and seven-case ABBA
repeats. The experimental cache change was reverted; it is retained only as an
artifact for reproducing the measurement.
