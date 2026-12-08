# Contributing

## Set up the project

Follow the setup instructions to install the toolchain and build the checker.
The test suite also needs Python 3.9 or later and `make`. [README](README.md)

## Run the checks

Run the same suite as Linux CI from the repository root.

```sh
make check_equivalence
```

For a focused check, use the command that matches your change.

| Area | Command |
| --- | --- |
| Lean checker and library | `lake test` |
| One Lean test module, for example report formatting | `lake build Tests.Equivalence.Pretty` |
| Command-line behavior | `make check_equivalence_cli` |
| Benchmark harness | `python3 -m unittest discover -s equivalence/benchmarks` |

- Put Lean checker and library regressions under `Tests/Equivalence/`. Import
  a new test module into the suite or one of its existing modules.
  [Lean tests](Tests/Equivalence/) [Suite entry point](Tests/Equivalence.lean)
- Use the Python CLI suite for arguments, exit codes, exported files, and
  process behavior. [CLI tests](equivalence/test_cli.py)
- Put benchmark harness tests in the benchmark directory.
  [Benchmark tests](equivalence/benchmarks/)

## Open an issue or pull request

For a comparison bug, include the exact command, both scripts or a minimal
reproduction, the expected and observed verdicts, and the exit code. Include
the tool revision and the Lean and Z3 versions. A `--json` report preserves
the comparison scope and any returned witness.

In the pull request, summarize the behavior change and list the checks you ran.
Update the reference when flags, defaults, or reported results change.
[CLI reference](equivalence/README.md)

## Update a dependency

Submit dependency patches in separate upstream pull requests. Preserve the
original commit authors and link the upstream pull requests when updating a pin.
Set the Git revision in `lakefile.lean`, run `lake update`, and include the
regenerated manifest. [Lake configuration](lakefile.lean) [Manifest](lake-manifest.json)
