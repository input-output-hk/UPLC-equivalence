# UPLC equivalence checker

The UPLC equivalence checker from Input Output Group (IOG) compares two Untyped
Plutus Core (UPLC) programs produced by different compilers, optimizer versions,
or implementations. Use `uplc_equiv` to check whether a new validator preserves
acceptance or whether two functions produce the same outcomes. The checker uses
symbolic inputs and replays concrete counterexamples on both programs.

## Build the checker

On Linux or macOS, install [elan](https://github.com/leanprover/elan), Git, a C
compiler available as `cc`, and
[Z3 5.4.0](https://github.com/Z3Prover/z3/releases/tag/z3-5.4.0). Put Z3's `bin`
directory on `PATH`. Elan selects Lean 4.24.0 from `lean-toolchain`. Lake
fetches the Git revisions pinned in `lakefile.lean` for PlutusCoreBlaster,
Lean-blaster, and CardanoLedgerApiBlaster.

```sh
git clone https://github.com/input-output-hk/UPLC-equivalence.git
cd UPLC-equivalence
lake build uplc_equiv
```

On Linux, if Lean's bundled Clang crashes while compiling Blaster, run
`ulimit -s 65536` in the same shell and retry the build.

## Run a first comparison

Compare an integer function with its historical optimizer output using the
checked-in fixtures.

```sh
lake exe uplc_equiv \
  equivalence/examples/uplc-optimize/choose-list-empty.uplc \
  equivalence/examples/uplc-optimize/choose-list-empty-opt.uplc \
  --mode function --json
```

Expect `inequivalent` and exit code `1`. The checker replays input `0`. The
original program fails with division by zero, and the optimized program returns
`7`. The JSON report records both outcomes.

## Cross-compiler escrow counterexample

This command finds a context accepted by the historical Scalus escrow
implementation and rejected by the Plinth implementation.

```sh
lake exe uplc_equiv \
  equivalence/examples/two_party_escrow_old/Scalus_0.18.2_Unisay.cbor_hex \
  equivalence/examples/two_party_escrow_old/Plinth_1.67.0.0_Unisay.cbor_hex \
  --bounded --max-inputs 1 --max-outputs 1
```

Expect **`bounded_regression`** and exit code **1**. A reference run finds
an output of **75,000,000 lovelace (75 ADA)** from a symbolic context. The
reported context passes ledger-model validation, and native replay confirms both
outcomes.

- Explore the transaction and its replay. [Escrow walkthrough](equivalence/examples/two_party_escrow_old/README.md)
- Compare the original, historical, and corrected optimizer outputs. [Optimizer regression tutorial](equivalence/examples/uplc-optimize/tutorial/README.md)

## Compare your own programs

The first script is OLD and the second is NEW. In **validator mode**, the default,
NEW must accept every input accepted by OLD. Add `--equivalence` to require the
same acceptance in both directions, as normally needed when checking an optimization.

```sh
lake exe uplc_equiv old.cbor_hex new.cbor_hex \
  --bounded --equivalence --max-inputs 1 --max-outputs 1
```

`--bounded` compares acceptance within an execution-step limit. You can change
the default of 100,000 with `--steps N`. Step exhaustion counts as nonacceptance
in this mode. Unbounded validator checks require `--budget CPU MEMORY`. In that
mode, reaching the step limit yields an inconclusive result.

```sh
lake exe uplc_equiv old.cbor_hex new.cbor_hex \
  --equivalence --budget 10000000 100000
```

The same execution-unit limits are applied independently to each script. Budget
exhaustion counts as rejection, so changes in execution costs can affect
acceptance under a budget. Bounded, uncosted checks omit that budget comparison.

**Function mode** compares returned constants and success/error outcomes, using
one integer input and uncosted execution by default. For a function with
multiple arguments, list their types in application order.

```sh
lake exe uplc_equiv old.uplc new.uplc --mode function
lake exe uplc_equiv old.uplc new.uplc --mode function --inputs natural,bool,data
```

The CLI recognizes textual `.uplc` files and CIP-57 JSON blueprints such as
`plutus.json`. Other paths default to single-CBOR hex. If a blueprint contains
several compiled validators, use `--validator-old` or `--validator-new` to select
one by ID or title.
Strict function mode checks equality of outcomes. Identical execution states
with equal remaining resources also establish agreement even when termination
is unknown. Bounded function mode preserves observed OLD constants unless
`--equivalence` is requested.

## Choose the input domain and limits

Validator checking supports structured, ledger-model-valid spending transactions
with a present datum. Use `--language PlutusV2` for two V2 validators or
`--language-old PlutusV2 --language-new PlutusV3` for a V2-to-V3 port. See the
[V2 and mixed-language domain](equivalence/README.md#plutus-v2-and-v3-spending-comparisons)
and the [standard V3 profile](equivalence/README.md#structured-context-profile).
Use `--purpose mint` to compare [V2 and V3 minting policies](equivalence/README.md#minting-policy-comparisons).
Use `--purpose withdraw` to compare [V2 and V3 reward-withdrawal validators](equivalence/README.md#withdrawal-validator-comparisons).

| Setting | Default | Purpose |
| --- | --- | --- |
| `--max-inputs N` | 2 | Include up to N transaction inputs. |
| `--max-outputs N` | 2 | Include up to N transaction outputs. |
| `--max-signers N` | 2 | Include up to N signer keys. |
| `--max-earlier-spending-redeemers N` | 0 | Include up to N spending redeemers before the current map entry. |
| `--datum DATA`, `--redeemer DATA` | Symbolic | Fix a value to focus the comparison. |
| `--timeout SECONDS` | 20 | Bound each Z3 query. |
| `--wall-timeout SECONDS` | 180 | Bound the complete check, including preprocessing. |

Start with small count limits and expand them as needed. These settings change
the domain of the claim. Fixing datum or
redeemer similarly restricts the claim to those values. Data accepts explicit
syntax such as `--datum 'Constr 0 [Constr 0 [], I 1000000]'` or `--datum 'B #68656c6c6f'`
for bytes. Bare integers are shorthand, so `--redeemer 1` means `--redeemer 'I 1'`.

For slow solver searches, `-j4` races four Z3 workers with different seeds.
`--seed 42 -j4` uses 42 through 45. The extra workers use more CPU and memory
during solver searches. `--split-dispatch` discovers cases for spending validators
of the same language or functions taking one Data argument. It checks
the cases and their catch-all separately, with full-domain fallback when needed.

The CLI reference covers supported encodings, Data syntax, dispatch settings, and
comparison semantics. [CLI reference](equivalence/README.md)

## Read the result

| Result | Exit code | Meaning |
| --- | ---: | --- |
| `preserved` / `equivalent`, including `bounded_` variants | 0 | The requested relationship holds in the stated scope. |
| `regression` / `inequivalent`, including `bounded_` variants | 1 | A natively replayed counterexample distinguishes the scripts. |
| `inconclusive` | 2 | The checker could not establish a result within its limits. |
| `error` | 3 | Invalid arguments, unsupported input or a tool failure. |
| `vacuously_…` | 4 | OLD rejects every input in the validator domain. |

A positive validator verdict requires a concrete OLD-accepting witness as well
as successful preservation queries.

Progress goes to stderr, and the final report goes to stdout. For a validator
counterexample, the report includes both outcomes and a readable context with
the datum, redeemer, transaction inputs and outputs, and ADA amounts. Use
`--json` for machine-readable results or `--emit-lean FILE` to export the
queries. Positive results rely on Blaster's SMT solver results and apply within
the stated domain and execution limits. A ledger-model-valid counterexample may
require additional evidence to establish on-chain reachability.

## Library API

Build the reusable library with `lake build UplcEquivalence`. Applications can call
`Equivalence.Checker.check options old new` with decoded UPLC programs and a
`Checker.Config`. It returns the report and sends updates to any supplied
`Solver.Observer` callbacks. Library calls are silent by default.

## Running the equivalence tests

With the build prerequisites above and Python 3.9 or later installed, run the
Lean and Python integration tests with `make`.

```sh
make check_equivalence
```

This checks the solver prerequisites, rebuilds the CLI and library, and runs the
Lean tests, Python CLI tests, and corpus harness tests. For performance
measurements, see the guide to running the collected examples. [Corpus benchmarking guide](equivalence/benchmarks/CORPUS.md)

## Contributing and license

The contribution guide covers local checks, reproducible reports, and dependency
changes. [Contributing guide](CONTRIBUTING.md)

The project is licensed under the Apache License, Version 2.0. [License](LICENSE)
