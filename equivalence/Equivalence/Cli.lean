import Equivalence.Checker
import Equivalence.Pretty
import Equivalence.AssuranceExport

/-!
Exposes the equivalence checker as a command-line tool for script files.
Parses options, loads programs, exports Lean queries and formats result reports.
Supervises an isolated worker to enforce a wall-clock limit and report live progress.
-/

open Lean System
open PlutusCore.UPLC.ScriptEncoding.Internal

namespace Equivalence.Cli

open Checker

structure Config extends Checker.Config where
  inputsSpecified : Bool := false
  maximaSpecified : Bool := false
  formatSpecified : Bool := false
  scripts : Array String := #[]
  format : String := "single_cbor_hex"
  oldFormat : Option String := none
  newFormat : Option String := none
  oldValidator : Option String := none
  newValidator : Option String := none
  wallTimeout : Nat := 180
  emitLean : Option String := none
  emitAssurance : Option String := none
  json : Bool := false
  help : Bool := false
  worker : Bool := false


instance : Coe Config Checker.Config := ⟨Config.toConfig⟩

/-- Progress is separate from the final report, including in JSON mode. -/
def progress (message : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush

def usage : String := "Usage: lake exe uplc_equiv OLD NEW [options]

  --mode validator|function          Choose the comparison (default validator)
  -h, --help                         Show this help

Validator mode
  Check that NEW accepts every transaction OLD accepts. Supply --budget
  or use --bounded. PlutusV3 requires a unit result. PlutusV2 accepts any
  successful result. Exhausting the budget or bounded steps means rejection.

  --purpose spend|mint|withdraw      Script purpose (default spend)
  --inputs valid-context             Ledger-checked contexts (default)
  --map-context-new MODULE DEFINITION
                                     Convert NEW's context using Lean
  --max-inputs N                     Up to N transaction inputs (default 2)
  --max-outputs N                    Up to N outputs (default 2)
  --max-signers N                    Up to N signers (default 2)
  --max-earlier-spending-redeemers N
                                     Up to N prior redeemers (spend, default 0)
  --datum DATA                       Fix the spending datum (spend only)
  --redeemer DATA                    Fix the redeemer for the selected purpose
  --skip-old-rejected                Skip the deferred OLD rejection query

  DATA uses textual Plutus Data. Use n for I n and B #HEX for bytes.
  A nonvacuous success still requires a transaction accepted by OLD.

Function mode
  Compare returned constants and success/error outcomes without a budget by
  default. Strict checks can also prove agreement from identical execution
  states with equal remaining resources. In strict mode, exhausting the
  budget is inconclusive.
  With --bounded, NEW must preserve each constant OLD returns within the limits.

  --mapping MODULE DEFINITION        Map arguments and results using Lean
  --inputs TYPE[,TYPE...]            Argument types in order (default integer)

  Choose from integer, natural, bool, bytestring, string and data.
  For example, use --inputs natural,bool,data for three arguments.

Shared comparison options
  --steps N                          Analysis step limit (default 100000)
  --bounded                          Make the step limit part of the comparison
  --budget CPU MEMORY                Set CPU and memory limits per script
  --equivalence                      Check both directions for validators and
                                     bounded functions (automatic in strict
                                     function mode)
  --language VERSION                 Set both languages (default PlutusV3)
  --language-old VERSION             Override OLD's language
  --language-new VERSION             Override NEW's language

  Validators support PlutusV2 and PlutusV3. Functions also support PlutusV1
  and require matching languages. Budgeted checks use the bundled post-Conway
  cost model (V3 variant E, V1/V2 variant D).

Script files
  --format FORMAT                    Set both file formats
  --format-old FORMAT                Override OLD's format
  --format-new FORMAT                Override NEW's format
  --validator-old ID_OR_TITLE        Select OLD's blueprint entry
  --validator-new ID_OR_TITLE        Select NEW's blueprint entry

  Files ending in .uplc use textual, .json uses blueprint, and other files
  use single_cbor_hex. You can also specify flat, flat_hex or double_cbor_hex.

Dispatch and solver
  --split-dispatch                   Split cases and include a catch-all for
                                     same-language spending validators or
                                     functions with one data argument
  --dispatch-cases N                 Split up to N cases (default 16)
                                     plus the catch-all
  --dispatch-timeout SECONDS         Enable splitting with a per-query deadline
                                     including preprocessing (default 10)
  -jN, -j N                          Race N Z3 workers per query (default 1)
  --seed S                           Use seeds S through S+N-1 (default 0)
  --timeout SECONDS                  Z3 deadline per query (default 20)
  --wall-timeout SECONDS             Total time limit (default 180)

Reports and exports
  --json                             Print JSON instead of text on stdout
  --emit-lean FILE                   Save Lean queries for inspection
  --emit-assurance DIR               Write assurance.json and comparison.json
                                     to a new directory. Requires a blueprint
                                     for NEW. Cannot use --map-context-new.

  Progress goes to stderr. Counterexamples include the replayed input and both
  outcomes. SMT results use Blaster without reconstructed Lean proof terms.

Exit codes
  0  Preserved or equivalent          1  Regression or inequivalence
  2  Inconclusive                     3  Tool or usage error
  4  Vacuous validator result (OLD rejects every transaction in scope)\n"

def formats : List String := ["textual", "flat", "flat_hex", "single_cbor_hex", "double_cbor_hex", "blueprint"]

/-- Structured phase events are an internal worker-to-supervisor protocol. -/
def phasePrefix : String := "[uplc_equiv:phase] "

def reportPhase (phase : String) (query : Option String := none) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn (phasePrefix ++ (toJson ({ phase := phase, query := query } : Solver.Phase)).compress)
  stderr.flush

def phaseEvent? (line : String) : Option Solver.Phase := do
  guard (line.startsWith phasePrefix)
  let json ← (Json.parse (line.drop phasePrefix.length)).toOption
  (fromJson? json).toOption

def observer : Solver.Observer where
  message := progress
  phase := fun state => reportPhase state.phase state.query

def natOption (key value : String) (positive := false) : Except String Nat := do
  let some n := value.toNat? | throw s!"{key} expects a nonnegative integer"
  if positive && n == 0 then throw s!"{key} must be positive"
  return n

private def exportPath (option value : String) : Except String String := do
  if value.isEmpty then throw s!"{option} expects a path"
  if value.startsWith "-" then
    throw s!"{option} expects a path before {value}. Use ./{value} for a path with this name."
  return value

/-- Accept bare integers as shorthand for `I n`. Parse all other values as explicit Data. -/
def parseData (option source : String) : Except String PlutusCore.Data.Data := do
  let source := source.trim
  if let some value := source.toInt? then return .I value
  if source.startsWith "--" then throw s!"{option} expects a value before {source}"
  PlutusCore.Parser.run PlutusCore.UPLC.TextEncoding.Internal.parseData source
    |>.mapError (fun error => s!"{option} expects textual Plutus Data at byte {error.pos.byteIdx}: {error.message}")

private def inferFormat (path : String) : Option String :=
  if path.endsWith ".uplc" then some "textual"
  else if path.endsWith ".json" then some "blueprint"
  else none

private def declarationName (option value : String) : Except String Name := do
  let error := s!"{option} expects a Lean module and declaration name, got '{value}'"
  let parts := Syntax.splitNameLit value.toSubstring
  if parts.isEmpty then throw error
  parts.foldlM (init := .anonymous) fun name part =>
    match part.toName with
    | .str .anonymous component => pure (.str name component)
    | _ => throw error

def parse (c : Config) : List String → Except String Config
  | [] => do
    unless c.scripts.size == 2 do throw "expected old and new script paths"
    let c := if c.mode == "function" && !c.inputsSpecified && c.inputs == "valid-context" then
      { c with inputs := "integer" } else c
    let c := if c.formatSpecified then c else
      { c with
        oldFormat := c.oldFormat.orElse fun _ => inferFormat c.scripts[0]!
        newFormat := c.newFormat.orElse fun _ => inferFormat c.scripts[1]! }
    if c.mode == "function" && c.maximaSpecified then
      throw "transaction count limits are validator options"
    c.toConfig.validate
    if c.emitAssurance.isSome && c.toConfig.leanDeclaration.isSome then
      let option := if c.mapping.isSome then "--mapping" else "--map-context-new"
      throw s!"--emit-assurance cannot be combined with {option}"
    for f in [c.format, c.oldFormat.getD c.format, c.newFormat.getD c.format] do
      unless formats.contains f do throw s!"unsupported format: {f}"
    if c.oldValidator.isSome && c.oldFormat.getD c.format != "blueprint" then
      throw "--validator-old requires a blueprint OLD input"
    if c.newValidator.isSome && c.newFormat.getD c.format != "blueprint" then
      throw "--validator-new requires a blueprint NEW input"
    if c.emitAssurance.isSome && c.newFormat.getD c.format != "blueprint" then
      throw "--emit-assurance requires a blueprint NEW input"
    return c
  | "-h" :: _ | "--help" :: _ => .ok { c with help := true }
  | "--bounded" :: rest => parse { c with bounded := true } rest
  | "--mode" :: v :: rest => parse { c with mode := v } rest
  | "--purpose" :: v :: rest => parse { c with purpose := v } rest
  | option@"--mapping" :: module :: declaration :: rest
  | option@"--map-context-new" :: module :: declaration :: rest => do
    let spec : Checker.LeanDeclaration :=
      { module := ← declarationName option module, declaration := ← declarationName option declaration }
    if option == "--mapping" then parse { c with mapping := some spec } rest
    else parse { c with newContext := some spec } rest
  | "--steps" :: v :: rest => do parse { c with steps := ← natOption "--steps" v true } rest
  | "--equivalence" :: rest => parse { c with equivalence := true } rest
  | "--budget" :: cpu :: memory :: rest => do
    parse { c with budget := some (← natOption "--budget CPU" cpu, ← natOption "--budget MEMORY" memory) } rest
  | "--json" :: rest => parse { c with json := true } rest
  | "--worker" :: rest => parse { c with worker := true, json := true } rest
  | "--dispatch-timeout" :: v :: rest => do
    parse { c with splitDispatch := true, dispatchTimeout := ← natOption "--dispatch-timeout" v true } rest
  | "--dispatch-cases" :: v :: rest => do
    parse { c with splitDispatch := true, dispatchCaseLimit := ← natOption "--dispatch-cases" v true } rest
  | "--split-dispatch" :: rest => parse { c with splitDispatch := true } rest
  | "--skip-old-rejected" :: rest => parse { c with skipOldRejected := true } rest
  | "--format" :: v :: rest => parse { c with format := v, formatSpecified := true } rest
  | "--format-old" :: v :: rest | "--format-left" :: v :: rest => parse { c with oldFormat := some v } rest
  | "--format-new" :: v :: rest | "--format-right" :: v :: rest => parse { c with newFormat := some v } rest
  | "--validator-old" :: v :: rest | "--validator-left" :: v :: rest => parse { c with oldValidator := some v } rest
  | "--validator-new" :: v :: rest | "--validator-right" :: v :: rest => parse { c with newValidator := some v } rest
  | "--language" :: v :: rest => parse { c with language := v } rest
  | "--language-old" :: v :: rest => parse { c with languageOld := some v } rest
  | "--language-new" :: v :: rest => parse { c with languageNew := some v } rest
  | "--redeemer" :: v :: rest => do
    parse { c with redeemer := some (← parseData "--redeemer" v) } rest
  | "--datum" :: v :: rest => do
    parse { c with datum := some (← parseData "--datum" v) } rest
  | "--inputs" :: v :: rest => parse { c with inputs := v, inputsSpecified := true } rest
  | "--input" :: v :: rest => parse { c with inputs := v, inputsSpecified := true } rest
  | "--max-inputs" :: v :: rest => do
    parse { c with maxInputs := ← natOption "--max-inputs" v, maximaSpecified := true } rest
  | "--max-outputs" :: v :: rest => do
    parse { c with maxOutputs := ← natOption "--max-outputs" v, maximaSpecified := true } rest
  | "--max-signers" :: v :: rest => do
    parse { c with maxSigners := ← natOption "--max-signers" v, maximaSpecified := true } rest
  | "--max-earlier-spending-redeemers" :: v :: rest => do
    let count ← natOption "--max-earlier-spending-redeemers" v
    parse { c with maxEarlierSpendingRedeemers := count, maximaSpecified := true } rest
  | "--emit-assurance" :: v :: rest => do
    parse { c with emitAssurance := some (← exportPath "--emit-assurance" v) } rest
  | "--emit-lean" :: v :: rest => do
    parse { c with emitLean := some (← exportPath "--emit-lean" v) } rest
  | "--seed" :: v :: rest => do parse { c with solverSeed := some (← natOption "--seed" v) } rest
  | "-j" :: v :: rest => do parse { c with solverJobs := ← natOption "-j" v true } rest
  | "--timeout" :: v :: rest => do parse { c with timeout := ← natOption "--timeout" v true } rest
  | "--wall-timeout" :: v :: rest => do parse { c with wallTimeout := ← natOption "--wall-timeout" v true } rest
  | v :: rest =>
    if v.startsWith "-j" && v != "-j" then do
      parse { c with solverJobs := ← natOption "-j" (v.drop 2) true } rest
    else if v.startsWith "-" then .error s!"unknown or incomplete option: {v}"
    else parse { c with scripts := c.scripts.push v } rest

private def blueprintRedeemerMatches (slot : Json) (purpose : String) : Bool :=
  let slots := (slot.getObjValAs? (Array Json) "oneOf").toOption.getD #[slot]
  slots.any fun slot =>
    match slot.getObjVal? "purpose" with
    | .error _ => true
    | .ok (.str value) => value == purpose
    | .ok value => ((value.getObjValAs? (Array String) "oneOf").toOption.getD #[]).contains purpose

private def blueprintScript (source : String) (selector language purpose : Option String)
    (requireReference : Bool) :
    Except String AssuranceExport.BlueprintScript := do
  let blueprint ← PlutusCore.UPLC.BlueprintEncoding.Internal.parseBlueprint source
  let version := blueprint.preamble.plutusVersion
  if let some language := language then
    unless version == language.replace "PlutusV" "v" do
      throw s!"blueprint declares '{version}', but this input uses {language}; select the matching language"
  let (validator, index) ← match selector with
    | some name => do
      let validator ← PlutusCore.UPLC.BlueprintEncoding.Internal.resolveValidator blueprint.validators name
      let some index := blueprint.validators.findIdx? (fun v => v.id == validator.id && v.title == validator.title)
        | throw "cannot locate the selected validator in the blueprint"
      pure (validator, index)
    | none =>
      match (blueprint.validators.zipIdx.filter (fun (v, _) => v.compiledCode.isSome)).toList with
      | [entry] => pure entry
      | [] => throw "no validator with compiledCode in the blueprint"
      | validators =>
        let choices := String.intercalate ", " (validators.map fun (v, _) => v.id.getD v.title)
        throw s!"multiple validators with compiledCode; use --validator-old or --validator-new ({choices})"
  let some code := validator.compiledCode | throw s!"validator '{validator.title}' has no compiledCode"
  if let some purpose := purpose then
    let supportsPurpose ← if validator.invocations.isEmpty then do
        let json ← Json.parse source
        let entries ← json.getObjValAs? (Array Json) "validators"
        let some entry := entries[index]?
          | throw "cannot locate the selected validator in the blueprint"
        pure ((entry.getObjVal? "redeemer").toOption.all (blueprintRedeemerMatches · purpose))
      else pure (validator.invocations.any (fun entry => entry.1 == purpose))
    unless supportsPurpose do throw s!"validator '{validator.title}' does not declare purpose '{purpose}'"
  let code := code.trim
  let hash ← PlutusCore.UPLC.BlueprintEncoding.Internal.actualScriptHash version code
  if let some expected := validator.hash then
    unless expected.toLower == hash do
      throw s!"validator '{validator.title}': compiledCode hash mismatch (declared {expected}, computed {hash})"
  let reference := selector.getD (validator.id.getD validator.title)
  if requireReference && selector.isNone then
    unless (PlutusCore.UPLC.BlueprintEncoding.Internal.resolveValidator blueprint.validators reference).toOption.any
        (fun v => v.id == validator.id && v.title == validator.title && v.compiledCode == validator.compiledCode) do
      throw "assurance export needs an unambiguous validator reference; use --validator-old or --validator-new"
  return { code, hash, reference }

private def readInput (path : FilePath) (format : String) (selector language : Option String)
    (requireReference := false) (purpose : Option String := none) :
    IO (PlutusCore.UPLC.Term.Program × AssuranceExport.Input) := do
  let bytes ← IO.FS.readBinFile path
  let input : AssuranceExport.Input := { path, format, bytes }
  let parsed : Except String (PlutusCore.UPLC.Term.Program × AssuranceExport.Input) := do
    if format == "flat" then
      let program ← flatEncodedScriptFromBytestring?
        (String.mk (bytes.data.toList.map (fun b => Char.ofNat b.toNat)))
      return (program, input)
    let some source := String.fromUTF8? bytes | throw "expected UTF-8 input"
    if format == "blueprint" then
      let script ← blueprintScript source selector language purpose requireReference
      let program ← singleCborEncodedScriptFromHex? script.code
      return (program, { input with blueprint := some script })
    let program ← match format with
      | "textual" => PlutusCore.UPLC.TextEncoding.programFromString source
      | "flat_hex" => flatEncodedScriptFromHex? source.trim
      | "single_cbor_hex" => singleCborEncodedScriptFromHex? source.trim
      | "double_cbor_hex" => doubleCborEncodedScriptFromHex? source.trim
      | _ => throw s!"unsupported format: {format}"
    return (program, input)
  IO.ofExcept (parsed.mapError fun error => s!"Cannot import {path}: {error}")

def readProgram (path format : String) : IO PlutusCore.UPLC.Term.Program := do
  return (← readInput path format none none).1

private def checkLeanExportPath (output : FilePath) (inputs : IO (Array FilePath)) (kind : String) : IO Unit := do
  if let .ok outputPath ← (IO.FS.realPath output).toBaseIO then
    for input in ← inputs do
      if outputPath == (← IO.FS.realPath input) then
        throw (IO.userError s!"--emit-lean would overwrite {kind}: {input}")

private def loadedModuleFiles (env : Environment) : IO (Array FilePath) := do
  let sourceRoots := (← getSrcSearchPath) ++ [← IO.currentDir, FilePath.mk toolchainRoot / "src" / "lean"]
  let mut files := #[]
  for imported in env.header.modules do
    let olean ← findOLean imported.module
    files := files.push olean
    for path in #[OLeanLevel.server.adjustFileName olean, OLeanLevel.private.adjustFileName olean,
        olean.withExtension "ir", olean.withExtension "lean"] do
      if ← path.pathExists then files := files.push path
    for root in sourceRoots do
      let source := modToFilePath root imported.module "lean"
      if ← source.pathExists then files := files.push source
  return files

private def exportNamespace : Name := `UplcEquivExport

private def freshExportNamespace (env : Environment) : Name := Id.run do
  let mut name := exportNamespace
  let mut suffix := 0
  while env.isNamespace name || env.contains name do
    suffix := suffix + 1
    name := .mkSimple s!"{exportNamespace}{suffix}"
  return name

private def exportSolver (c : Config) : String × String :=
  if (c.inputs.splitOn ",").contains "bytestring" then ("Equivalence.Solver", "#blaster_bytes")
  else ("Blaster", "#blaster")

private def sourceHeader (c : Config) (oldInput newInput : AssuranceExport.Input) :
    IO (Name → String) := do
  let scriptDecl (language : String) (input : AssuranceExport.Input) : IO (Name → String) := do
    let embedded := if let some script := input.blueprint then
        some ("singleCborEncodedScriptFromHexM", script.code)
      else if input.format == "flat" then
        some ("flatEncodedScriptFromHexM", Cryptograph.String.uint8ListToHex input.bytes.toList)
      else none
    if let some (decoder, hex) := embedded then
      return fun name => s!"abbrev {name} : PlutusCore.UPLC.PlutusScript.PlutusScript := " ++
        s!"⟨.{language}, {decoder} {toJson hex |>.compress}⟩\n"
    let path ← IO.FS.realPath input.path
    return fun name => s!"#import_uplc {name} {language} {input.format} {toJson path.toString |>.compress}\n"
  let old ← scriptDecl (c.toConfig.languageFor 0) oldInput
  let new ← scriptDecl (c.toConfig.languageFor 1) newInput
  let (solver, _) := exportSolver c
  let userImport := (c.toConfig.leanDeclaration.map fun spec =>
    let moduleName := Name.toStringWithSep "." true spec.module (fun _ => true)
    s!"import {moduleName}\n").getD ""
  return fun namespaceName =>
    "import Equivalence.Queries\nimport Equivalence.ValidContext\nimport " ++ solver ++ "\n" ++
    userImport ++ "open Equivalence.Queries\n" ++ old (namespaceName ++ `old) ++ new (namespaceName ++ `new)

/-- Replace the directory entry so a hard link cannot redirect the write into an input script. -/
private def writeLeanExport (path : FilePath) (source : String) : IO Unit := do
  let suffix := Cryptograph.String.uint8ListToHex (← IO.getRandomBytes 16).toList
  let temporary := path.parent.getD "." / s!".uplc-equiv-{suffix}.tmp"
  let written ← do
    let handle ← IO.FS.Handle.mk temporary .writeNew
    (do
      handle.putStr source
      handle.flush).toBaseIO
  try
    IO.ofExcept written
    IO.FS.rename temporary path
  catch error =>
    try IO.FS.removeFile temporary catch _ => pure ()
    throw error

/-- An identity check needs neither recursive evaluation nor an SMT solver.
    Export a kernel-checkable proof for every argument list. -/
private def emitIdenticalSource (c : Config) (header : Name → String) : IO Unit := do
  let some file := c.emitLean | return
  let some query := (queries c)[0]?
    | throw <| IO.userError "No function query to export"
  let (cpu, memory) := c.budget.getD (0, 0)
  writeLeanExport file (header exportNamespace ++
    s!"\n-- Identical decoded programs establish equivalence without evaluating them.\nexample : ∀ args, {query.declaration} args {exportNamespace}.old.script {exportNamespace}.new.script {cpu} {memory} {c.toConfig.isV3 0} {c.budget.isSome} {c.steps} := by\n  intro args\n  exact Or.inl rfl\n")

private def emitSource (env : Environment) (c : Config) (header : Name → String)
    (checkedResults : Array (Option Blaster.Smt.Result) := #[])
    (diagnostics : Json := .null) : IO Unit := do
  let some file := c.emitLean | return
  if c.toConfig.leanDeclaration.isSome then
    checkLeanExportPath file (loadedModuleFiles env) "a Lean module input"
  -- A subset countermodel falsifies the original property, but the original
  -- unspecialized solver need not reproduce that result within the same timeout.
  let exploratory := c.splitDispatch || checkedResults.isEmpty
  let namespaceName := freshExportNamespace env
  let header := header namespaceName ++ if c.splitDispatch then
    "\n-- Dispatch uses an exhaustive partition, including its catch-all. The original\n-- full-domain queries below are exploratory. See the JSON dispatch field for\n-- per-case results and partition proofs.\n" else ""
  let chunks ← (queries c).toList.zipIdx.filterMapM fun (query, i) => do
    -- Skip queries derived logically or short-circuited by a native witness.
    let selected := if exploratory then some none else (checkedResults[i]?.getD none).map some
    let some result := selected | return none
    let expected := match result with
      | some .Valid => " (solve-result: 0)"
      | some (.Falsified _) => " (solve-result: 1)"
      | _ => ""
    let action : MetaM (String × Option String × Option String) := do
      let scriptType := mkConst ``PlutusCore.UPLC.PlutusScript.PlutusScript
      let rendered ← Meta.withLocalDeclD (namespaceName ++ `old) scriptType fun old =>
        Meta.withLocalDeclD (namespaceName ++ `new) scriptType fun new => do
          let field := mkConst ``PlutusCore.UPLC.PlutusScript.PlutusScript.script
          let programs := #[mkApp field old, mkApp field new]
          let expression ← if c.mode == "validator" then queryPredicate c query programs
            else queryProposition c query programs
          PrettyPrinter.ppExpr expression
      let renderData := fun value => Format.pretty <$> PrettyPrinter.ppExpr (toExpr value)
      return (rendered.pretty, ← c.datum.mapM renderData, ← c.redeemer.mapM renderData)
    let ((rendered, datumText, redeemerText), _) ← action.run' |>.toIO
      { fileName := "<uplc_equiv>", fileMap := default, maxRecDepth := 0, maxHeartbeats := 0 } { env }
    let counts := s!"{c.maxInputs} {c.maxOutputs} {c.maxSigners}"
    let counts := if c.maxEarlierSpendingRedeemers == 0 then counts
      else counts ++ s!" earlier_redeemers {c.maxEarlierSpendingRedeemers}"
    let fixedRedeemer := (redeemerText.map fun value => s!" fixed_redeemer ({value})").getD ""
    let proposition := if !c.toConfig.spending then
        let syntaxName := if c.toConfig.minting then "minting_context%" else "withdrawal_context%"
        s!"{syntaxName} {counts}{fixedRedeemer} ({rendered})"
      else if c.mode == "validator" && c.toConfig.usesV2 then
        let datum := (datumText.map fun value => s!" fixed_datum ({value})").getD ""
        s!"shared_context% {counts}{datum}{fixedRedeemer} ({rendered})"
      else match datumText, redeemerText with
      | some datum, some redeemer =>
        s!"valid_context_fixed% {counts} ({datum}) ({redeemer}) ({rendered})"
      | some datum, none => s!"valid_context_datum% {counts} ({datum}) ({rendered})"
      | none, some redeemer => s!"valid_context_redeemer% {counts} ({redeemer}) ({rendered})"
      | none, none => if c.mode == "validator" then
          s!"valid_context% {counts} ({rendered})" else rendered
    let seed := if c.solverJobs > 1 && !exploratory then
      ((diagnostics.getObjVal? query.name).toOption.map fun entry =>
        (entry.getObjValAs? Nat "winner_seed").toOption).getD c.solverSeed
      else c.solverSeed
    let seed := seed.map (fun seed => s!" (random-seed: {seed})") |>.getD ""
    let (_, solverCommand) := exportSolver c
    let command := s!"{solverCommand} (timeout: {c.timeout}){seed}{expected} (reconstruct-proofs: 0) (gen-cex: {if query.wantsCounterexample then 1 else 0}) [{proposition}]"
    if expected.isEmpty then
      let note := if exploratory then "Exploratory query. Uncomment to run."
        else "Inconclusive result. Uncomment to retry."
      let commented := String.intercalate "\n" ((command.splitOn "\n").map ("-- " ++ ·))
      return some s!"\n-- {query.name}\n-- {note}\n{commented}\n"
    return some s!"\n-- {query.name}\n{command}\n"
  let scope := if checksLedger c then
    let predicate := if c.toConfig.minting then "Context.validMintingArguments"
      else if c.toConfig.withdrawal then "Context.validWithdrawalArguments"
      else toString c.toConfig.spendingValidityDeclaration
    s!"\n-- These queries require {predicate} for each structured context.\n-- The checker separately checks a native ledger-model-valid domain witness\n-- and validates counterexample replays; those checks are not reproduced here.\n"
    else ""
  writeLeanExport file (header ++
    (if c.mode == "function" then "\n-- Function countermodels are separately replayed by the checker.\n" else
      "\n-- The checker separately replays an OLD-accepting input before reporting\n-- nonvacuous preservation. These queries alone do not reproduce that replay.\n") ++
    scope ++ String.join chunks)

private def assuranceSettings (c : Config) : Json :=
  Json.mkObj (c.toConfig.stepLimitFields ++ c.toConfig.languageFields ++ [
    ("mode", toJson c.mode), ("inputs", toJson c.inputs),
    ("equivalence", toJson c.equivalence),
    ("budget", c.toConfig.budgetJson),
    ("max_inputs", toJson c.maxInputs), ("max_outputs", toJson c.maxOutputs),
    ("max_signers", toJson c.maxSigners),
    ("max_earlier_spending_redeemers", toJson c.maxEarlierSpendingRedeemers), ("timeout", toJson c.timeout),
    ("wall_timeout", toJson c.wallTimeout), ("skip_old_rejected", toJson c.skipOldRejected),
    ("split_dispatch", toJson c.splitDispatch), ("dispatch_cases", toJson c.dispatchCaseLimit),
    ("dispatch_timeout", toJson c.dispatchTimeout)] ++
    (if c.mode == "validator" then [("purpose", toJson c.purpose)] else []))

private def assuranceClaim (c : Config) : String :=
  let relation := if c.mode == "validator" then
    if c.equivalence then "NEW and OLD accept the same inputs"
    else "NEW accepts every input accepted by OLD"
  else if !c.bounded then "NEW and OLD have equal function outcomes"
  else if c.equivalence then "NEW and OLD observe the same function results"
  else "NEW preserves every function result observed from OLD"
  relation ++ " in the input domain and limits recorded in the comparison artifact."

def run (c : Config) : IO Json := do
  let c ← IO.ofExcept (parse c [])
  if let some dir := c.emitAssurance then
    if ← (FilePath.mk dir).pathExists then
      throw (IO.userError s!"Assurance output directory already exists: {dir}")
  let inputPath (path : String) : IO FilePath :=
    if c.emitAssurance.isSome then IO.FS.realPath path else pure path
  let purpose := if c.mode == "validator" then some c.purpose else none
  progress "Starting: loading OLD script"
  reportPhase "loading"
  let (oldProgram, oldInput) ← readInput (← inputPath c.scripts[0]!) (c.oldFormat.getD c.format)
    c.oldValidator (some (c.toConfig.languageFor 0)) c.emitAssurance.isSome purpose
  progress "Starting: loading NEW script"
  let (newProgram, newInput) ← readInput (← inputPath c.scripts[1]!) (c.newFormat.getD c.format)
    c.newValidator (some (c.toConfig.languageFor 1)) c.emitAssurance.isSome purpose
  let header ← if let some output := c.emitLean then do
    checkLeanExportPath output (pure (c.scripts.map FilePath.mk)) "an input script"
    sourceHeader c oldInput newInput
    else pure (fun _ => "")
  let checkedExport ← IO.mkRef (none : Option (Environment × Array (Option Blaster.Smt.Result)))
  let inspectQueries := fun env results => do
    if c.emitLean.isSome then
      if results.isEmpty then
        progress "Starting: exporting initial Lean queries"
        reportPhase "exporting"
        emitSource env c header
      else
        checkedExport.set (some (env, results))
  let result ← Checker.check c.toConfig oldProgram newProgram observer inspectQueries
  if let some (env, results) ← checkedExport.get then
    progress "Starting: exporting checked Lean queries"
    reportPhase "exporting"
    emitSource env c header results ((result.getObjVal? "query_diagnostics").toOption.getD .null)
  if c.emitLean.isSome && c.mode == "function" && c.mapping.isNone && decide (oldProgram = newProgram) then
    progress "Starting: exporting program-identity proof"
    reportPhase "exporting"
    emitIdenticalSource c header
  if let some dir := c.emitAssurance then
    if (result.getObjValAs? String "verdict").toOption != some "error" then
      progress "Starting: exporting assurance evidence"
      reportPhase "exporting"
      AssuranceExport.write dir oldInput newInput (assuranceClaim c) (assuranceSettings c) result
  return result

@[extern "uplc_equiv_install_interrupt_handler"]
private opaque installInterruptHandler : IO Unit

@[extern "uplc_equiv_received_signal"]
private opaque receivedSignal : BaseIO UInt32

private inductive WorkerEnd where
  | finished
  | timedOut
  | interrupted (signal : UInt32)

private partial def waitUntil (child : IO.Process.Child cfg) (deadline : Nat) : IO WorkerEnd := do
  if (← child.tryWait).isSome then return .finished
  let signal ← receivedSignal
  if signal != 0 || (← IO.monoMsNow) ≥ deadline then
    child.kill
    discard child.wait
    return if signal != 0 then .interrupted signal else .timedOut
  IO.sleep 50
  waitUntil child deadline

/-- Forward worker diagnostics immediately, retaining them for malformed reports. -/
def forwardDiagnostics (source : IO.FS.Handle) (phase : IO.Ref Solver.Phase)
    (started : Nat) : IO String := do
  let target ← IO.getStderr
  let mut captured := ""
  repeat
    let line ← source.getLine
    if line.isEmpty then break
    let line ← match phaseEvent? line with
      | some current => do
        let previous ← phase.get
        phase.set current
        pure (if previous.phase == current.phase && previous.query == current.query then ""
          else s!"Phase: {Solver.describe current}\n")
      | none => pure line
    if line.isEmpty then continue
    let elapsed := (← IO.monoMsNow) - started
    let fraction := toString (elapsed % 1000)
    let padding := String.mk (List.replicate (3 - fraction.length) '0')
    let line := s!"[{elapsed / 1000}.{padding}{fraction}s] {line}"
    target.putStr line
    target.flush
    captured := captured ++ line
  return captured

/-- A second instance of this native executable isolates the checker so the parent
    can stop preprocessing and its Z3 children at the wall-clock deadline. -/
def supervise (args : List String) (c : Config) : IO (Except UInt32 Json) := do
  installInterruptHandler
  let started ← IO.monoMsNow
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := ("--worker" :: args).toArray
    setsid := true
    stdin := .null
    stdout := .piped
    stderr := .piped }
  let phase ← IO.mkRef ({} : Solver.Phase)
  let output ← IO.asTask child.stdout.readToEnd (prio := .dedicated)
  let errors ← IO.asTask (forwardDiagnostics child.stderr phase started) (prio := .dedicated)
  let ended ← waitUntil child (started + c.wallTimeout * 1000)
  if let .interrupted signal := ended then return .error (128 + signal)
  let stdout ← IO.ofExcept output.get
  let stderr ← IO.ofExcept errors.get
  if ended matches .timedOut then
    let phase ← phase.get
    return .ok (report "inconclusive" s!"Wall-clock limit of {c.wallTimeout}s reached during {Solver.describe phase}."
      [("timeout", Json.mkObj [("kind", toJson "wall_clock"), ("limit_seconds", toJson c.wallTimeout),
        ("phase", toJson phase.phase), ("query", toJson phase.query)])])
  match Json.parse stdout with
  | .ok value => return .ok value
  | .error error => return .ok (report "error" s!"Checker worker failed: {error}\n{stdout}\n{stderr}")

def exitCode (r : Json) : UInt32 :=
  match (r.getObjValAs? String "verdict").toOption with
  | some "preserved" | some "equivalent" | some "bounded_equivalent" | some "bounded_preserved" => 0
  | some "regression" | some "inequivalent" | some "bounded_inequivalent" | some "bounded_regression" => 1
  | some "inconclusive" => 2
  | some "vacuously_preserved" | some "vacuously_equivalent"
  | some "vacuously_bounded_preserved" | some "vacuously_bounded_equivalent" => 4
  | _ => 3

def printReport (json : Bool) (r : Json) : IO Unit := do
  if json then IO.println r.pretty
  else
    IO.println s!"{(r.getObjValAs? String "verdict").toOption.getD "error"}: {(r.getObjValAs? String "explanation").toOption.getD ""}"
    if let .ok domain := r.getObjValAs? String "input_domain" then
      IO.println s!"Input domain: {domain}"
    if let .ok steps := r.getObjValAs? Nat "steps" then
      if (r.getObjValAs? String "step_limit_kind").toOption == some "execution_bound" then
        IO.println s!"Execution step bound: {steps}"
      else
        IO.println s!"Analysis step guard: {steps} (exhaustion alone is inconclusive)"
    if let .ok budget := r.getObjVal? "budget" then
      if budget != Json.null then IO.println s!"Budget: {budget.compress}"
    if let .ok execution := r.getObjValAs? String "execution" then
      IO.println s!"Execution: {execution}"
    if let .ok model := r.getObjValAs? String "cost_model" then
      IO.println s!"Cost model: {model}"
    if let .ok queries := r.getObjVal? "queries" then
      for name in #["program_identity", "function_equivalent", "bounded_function_preserved", "bounded_function_equivalent", "no_acceptance_regression", "acceptance_preserved", "reverse_no_acceptance_regression", "reverse_acceptance_preserved"] do
        if let .ok value := queries.getObjValAs? String name then IO.println s!"  {name}: {value}"
      if let .ok verification := r.getObjValAs? String "verification" then IO.println verification
    if let .ok diagnostics := r.getObjVal? "query_diagnostics" then
      if let .ok entries := diagnostics.getObj? then
        for (name, diagnostic) in entries.toList do
          let reason := (diagnostic.getObjValAs? String "reason").toOption.getD "unknown"
          match (diagnostic.getObjValAs? String "status").toOption with
          | some "case_timeout" =>
            let limit := (diagnostic.getObjValAs? Nat "limit_seconds").toOption.getD 0
            let phase := (diagnostic.getObjValAs? String "phase").toOption.getD "unknown"
            IO.println s!"  {name}: dispatch case stopped after {limit}s during {phase}"
          | some "timeout" =>
            let limit := (diagnostic.getObjValAs? Nat "limit_seconds").toOption.getD 0
            IO.println s!"  {name}: Z3 timed out after {limit}s"
          | some "valid" | some "falsified" =>
            let seed := (diagnostic.getObjValAs? Nat "winner_seed").toOption.map toString |>.getD "default"
            IO.println s!"  {name}: Z3 portfolio finished with seed {seed}"
          | _ => IO.println s!"  {name}: Z3 returned unknown ({reason})"
    if let .ok dispatch := r.getObjVal? "dispatch" then
      if let .ok cases := dispatch.getObjValAs? (Array Json) "cases" then
        if (dispatch.getObjValAs? Bool "exhaustive").toOption == some true then
          IO.println s!"Dispatch partition: {cases.size} cases checked (including the catch-all when reached)"
        else IO.println s!"Dispatch search: {cases.size} cases tried"
      if let .ok winner := dispatch.getObjVal? "winning_case" then
        if winner != Json.null then
          let fields := ["input", "datum", "redeemer"].filterMap fun name =>
            (winner.getObjValAs? String name).toOption.map fun value => s!"{name}={value}"
          IO.println s!"  Winning case: {String.intercalate "; " fields}"
          if let .ok exclusions := winner.getObjValAs? (List String) "exclusions" then
            for condition in exclusions do IO.println s!"    {condition}"
    if let .ok witness := r.getObjVal? "counterexample" then
      IO.println <| Pretty.counterexample ((r.getObjValAs? String "mode").toOption == some "validator") witness
    if (r.getObjVal? "mapping").isOk then
      if let .ok diagnostic := r.getObjVal? "diagnostic_counterexample" then
        if let .ok reason := diagnostic.getObjValAs? String "reason" then
          IO.println s!"Mapped replay: {reason}"
    if (r.getObjVal? "old_acceptance_witness").isOk then
      IO.println "OLD acceptance: confirmed by native replay (input available with --json)"

end Equivalence.Cli
