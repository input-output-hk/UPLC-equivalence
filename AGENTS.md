# Agent instructions

## Repository map

- `equivalence/Equivalence/` contains the Lean library and CLI. `equivalence/Equivalence.lean` is the public library entry point.
- `Tests/Equivalence/` contains Lean tests, and `test-support/` contains their native worker.
- `equivalence/test_cli.py` tests the CLI process. `equivalence/examples/` contains checked-in fixtures.
- `equivalence/benchmarks/` contains the corpus harness and recorded runs.

## Dependencies and behavior

- Declare dependencies in `lakefile.lean` as pinned Git revisions and use Lake to regenerate `lake-manifest.json` when a pin changes. Keep dependency sources in their upstream repositories.
- Submit dependency patches in their upstream repositories. Preserve original commit authorship when extracting patches, and link their pull requests when updating a pin here.
- Preserve the distinction between directional preservation, equivalence, vacuous validator results, and inconclusive results. Keep verdicts, exit codes, and replay checks aligned with the documented comparison scope.
- Update the CLI reference when changing public options or report behavior. Preserve fixture provenance when regenerating examples.

## Validation

- Use the Lean version in `lean-toolchain` and Z3 5.4.0 with `recfun-finder`. Linux CI runs on Ubuntu 24.04 with `ulimit -s 65536` before the build.
- Use `lake build` for the library and CLI, `lake test` for Lean tests, and `make check_equivalence` for the full check.
- Follow the contributor guide for focused test commands. [Contributing guide](CONTRIBUTING.md)
