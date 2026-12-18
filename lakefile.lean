import Lake
open Lake DSL

package UplcEquivalence where
  moreGlobalServerArgs := #["--threads=4"]
  moreLeanArgs := #["--threads=4"]

require PlutusCore from git
  "https://github.com/input-output-hk/PlutusCoreBlaster" @ "eee39e4f5eb927dd00b6c17096a0bf13bfd60017"
-- Ceiling division normalization: https://github.com/input-output-hk/Lean-blaster/pull/532
require Blaster from git
  "https://github.com/input-output-hk/Lean-blaster" @ "33bddef57169f6e2181fa70d47398d464e150264"
-- This revision includes the withdrawal rules from CardanoLedgerApiBlaster PR #30.
require CardanoLedgerApi from git
  "https://github.com/input-output-hk/CardanoLedgerApiBlaster" @ "4a80c024bf4b5bbf36cea4b5491b663874e960b9"

target uplcInterrupt.o pkg : System.FilePath := do
  let source ← inputTextFile (pkg.dir / "equivalence" / "interrupt.c")
  let includes := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "ir" / "uplcInterrupt.o") source includes #["-fPIC"] "cc" getLeanTrace

@[default_target]
lean_lib UplcEquivalence where
  srcDir := "equivalence"
  roots := #[`Equivalence]
  globs := #[.one `Equivalence, .submodules `Equivalence]
  moreLinkObjs := #[uplcInterrupt.o]

@[default_target]
lean_exe uplc_equiv where
  srcDir := "equivalence"
  root := `UplcEquivMain
  -- Blaster evaluates Lean expressions in the native worker process.
  supportInterpreter := true

@[test_driver]
lean_lib Tests where
  roots := #[`Tests.Equivalence]
  moreLeanArgs := #["--memory=8192"]
  -- Semantic tests use an isolated worker that calls the checker library.
  needs := #[`@/equivalence_test_worker]

lean_lib EquivalenceTestSupport where
  srcDir := "test-support"
  roots := #[`EquivalenceTest.Protocol]

lean_exe equivalence_test_worker where
  srcDir := "test-support"
  root := `EquivalenceTest.Worker
  supportInterpreter := true

-- Isolated corpus measurements use the checker library and a process watchdog.
lean_exe equivalence_benchmark_worker where
  srcDir := "equivalence/benchmarks"
  root := `CorpusWorker
  supportInterpreter := true
