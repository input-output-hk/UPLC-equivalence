import Equivalence.Portfolio
import Equivalence.FunctionInput

/-!
Runs Blaster preprocessing, SMT translation and Z3 solving as separate phases.
Exposes optional progress observers and records timeout or unknown-result diagnostics.
Manages solver cleanup and returns SMT results without reconstructing Lean proofs.
-/

open Lean

namespace Equivalence.Solver

/-- The active stage of a check and, when applicable, its query. -/
structure Phase where
  phase : String := "startup"
  query : Option String := none
  deriving ToJson, FromJson

/-- Optional diagnostics for embedding applications. -/
structure Observer where
  message : String → IO Unit := fun _ => pure ()
  phase : Phase → IO Unit := fun _ => pure ()
  /-- Preserve detailed messages by default for library observers. -/
  verbose : Bool := true

def Observer.log (o : Observer) (detail : String) (brief := "") : IO Unit := do
  let text := if o.verbose then detail else brief
  unless text.isEmpty do o.message text

def Observer.reportPhase (observer : Observer) (phase : String)
    (query : Option String := none) : IO Unit :=
  observer.phase { phase := phase, query := query }

def describe (state : Phase) : String :=
  let label := match state.phase with
    | "loading" => "loading scripts"
    | "preprocessing" => "preprocessing"
    | "translation" => "translating/submitting the SMT query"
    | "z3" => "Z3 solving"
    | "validation" => "validating results and replaying witnesses"
    | "exporting" => "exporting Lean queries"
    | _ => "initializing the checker"
  label ++ (state.query.map (fun name => s!" [{name}]")).getD ""

private def unknownReason (reply : String) : String :=
  let reply := reply.trim
  let marker := "(:reason-unknown \""
  if reply.startsWith marker && reply.endsWith "\")" then
    (reply.drop marker.length).take (reply.length - marker.length - 2)
  else reply

open Blaster.Smt in
/-- Give the explicit Lean input guard its SMT interpretation. The Kleene
    star includes the empty string. Ordinary String arguments are unrestricted. -/
private def registerByteStringGuard : Blaster.Optimize.TranslateEnvT Unit := do
  -- Blaster keys function translations by the shared expression's identity.
  let some f := (← get).optEnv.hashConsCache.get? (mkConst ``FunctionInput.isByteString) | return
  let symbol := funNameToSmtSymbol ``FunctionInput.isByteString
  let x := mkReservedSymbol "@s"
  let .ok lo := strLitSmt "\x00" | throwError "Invalid byte range"
  let .ok hi := strLitSmt "\xff" | throwError "Invalid byte range"
  let range := mkSimpleSmtAppN (mkReservedSymbol "re.range") #[lo, hi]
  let bytes := mkSimpleSmtAppN (mkReservedSymbol "re.*") #[range]
  defineFun symbol #[(x, stringSort)] boolSort
    (mkSimpleSmtAppN (mkReservedSymbol "str.in_re") #[smtSimpleVarId x, bytes])
  discard <| updateFunInstCache f.expr symbol

/-- Retain only the optimized expression. Context-dependent rewrites and
    solver state must stay local to each subsequent query. -/
def optimizeShared (goal : Expr) : MetaM Expr := do
  let env := { (default : Blaster.Optimize.TranslateEnv) with
    optEnv.options.solverOptions.onlyOptimize := true
    optEnv.options.solverOptions.reconstructProofs := false }
  let ((_, optimized), _) ← (Blaster.Smt.Translate.main goal (logUndetermined := false)).run env
  return optimized

open Blaster.Smt Blaster.Optimize in
/-- Share the translation between the CLI and exported Lean queries. The CLI
    collects commands for the portfolio. Exports use Blaster's own process. -/
private def prepareQuery (proposition : Expr) (query : String) (observer : Observer) :
    TranslateEnvT Result := do
  let opts := (← get).optEnv.options.solverOptions
  observer.reportPhase "preprocessing" (some query)
  modify fun env => { env with optEnv.options.solverOptions.onlyOptimize := true }
  let (result, optimized) ← Translate.main proposition (logUndetermined := false)
  unless result matches .Undetermined do return result
  modify fun env => { env with optEnv.options.solverOptions := opts }
  observer.reportPhase "translation" (some query)
  setBlasterProcess
  registerByteStringGuard
  assertTerm (notSmt (← translateExpr optimized))
  return .Undetermined

open Blaster.Syntax in
syntax (name := solveBytes) "#blaster_bytes" (solveOption)* solveTerm : command

open Blaster.Syntax Blaster.Optimize Blaster.Smt Lean.Elab Command Term in
@[command_elab solveBytes]
def solveBytesCommand : CommandElab := commandInvoker fun opts stx => do
  if opts.onlyOptimize then return ← Blaster.Smt.command opts stx
  let goal ← elabTermAndSynthesize stx none
  let env := { (default : TranslateEnv) with optEnv.options.solverOptions := opts }
  let action : TranslateEnvT Unit := do
    try
      unless (← prepareQuery goal "" {}) matches .Undetermined do return
      Blaster.logSmtQuery
      logResult (← checkSat)
    finally
      discard exitSmt
  discard <| action.run env

/-- Run Blaster's optimizer and SMT translation separately so phase reporting
    does not depend on parsing Blaster's verbose diagnostic text. -/
def runQuery (proposition : Expr) (query : String) (timeout : Nat) (generateCex : Bool)
    (diagnostics : Option (IO.Ref (Array (String × Json))) := none)
    (observer : Observer := {}) (jobs : Nat := 1) (seed : Option Nat := none) :
    MetaM Blaster.Smt.Result := do
  let env := { (default : Blaster.Optimize.TranslateEnv) with
    optEnv.options.solverOptions.timeout := some timeout
    optEnv.options.solverOptions.randomSeed := if jobs == 1 then seed else none
    optEnv.options.solverOptions.onlySmtLib := true
    optEnv.options.solverOptions.dumpSmtLib := true
    optEnv.options.solverOptions.reconstructProofs := false
    optEnv.options.solverOptions.generateCex := generateCex }
  let action : Blaster.Optimize.TranslateEnvT Blaster.Smt.Result := do
    let optimizedResult ← prepareQuery proposition query observer
    if !(optimizedResult matches .Undetermined) then
      observer.reportPhase "validation" (some query)
      return optimizedResult
    observer.reportPhase "z3" (some query)
    let outcome ← Portfolio.solve (← get) jobs timeout seed
    let result := outcome.result
    let reason := unknownReason outcome.reason
    let timedOut := reason == "timeout"
    if jobs > 1 || (result matches .Undetermined) then
      let status := match result with
        | .Valid => "valid"
        | .Falsified _ => "falsified"
        | .Undetermined => if timedOut then "timeout" else "unknown"
      let fields := [
        ("phase", toJson "z3"), ("status", toJson status),
        ("reason", toJson reason), ("limit_seconds", toJson timeout)] ++
        if jobs > 1 then [("workers", toJson jobs), ("winner_seed", toJson outcome.seed)] else []
      if let some ref := diagnostics then ref.modify (·.push (query, Json.mkObj fields))
      observer.log (if jobs > 1 then
        match result with
        | .Undetermined => s!"Z3 portfolio returned unknown [{query}]: {reason}"
        | _ => s!"Z3 portfolio finished [{query}] with seed {outcome.seed.map toString |>.getD "default"}"
      else if timedOut then s!"Z3 timed out after {timeout}s [{query}]"
      else s!"Z3 returned unknown [{query}]: {reason}")
        (if timedOut then s!"  Z3 timed out after {timeout}s"
         else if result matches .Undetermined then s!"  Z3 returned unknown ({reason})" else "")
    observer.reportPhase "validation" (some query)
    return result
  let (result, _) ← action.run env
  return result

/-- A fresh Meta/Core state confines cancellation to one speculative case.
The ordinary checker retains its outer process watchdog as a hard deadline. -/
def runQueryTimed (environment : Environment) (goal : MetaM Expr) (query : String)
    (timeout wall : Nat) (diagnostics : Option (IO.Ref (Array (String × Json))))
    (observer : Observer) (jobs : Nat) (seed : Option Nat) : IO (Option Blaster.Smt.Result) := do
  let token ← IO.CancelToken.new
  let done ← IO.mkRef false
  let phase ← IO.mkRef ({} : Phase)
  let deadline := (← IO.monoMsNow) + wall * 1000
  let timer ← IO.asTask (prio := .dedicated) do
    repeat
      if ← done.get then break
      if (← IO.monoMsNow) ≥ deadline then
        token.set
        break
      IO.sleep 25
  let observer := { observer with phase := fun state => do
    phase.set state
    observer.phase state }
  try
    let action : MetaM Blaster.Smt.Result := do
      observer.reportPhase "preprocessing" (some query)
      Core.checkInterrupted
      let proposition ← goal
      Core.checkInterrupted
      runQuery proposition query (min timeout wall) true diagnostics observer jobs seed
    let (result, _) ← action.run' |>.toIO
      { fileName := "<uplc_equiv dispatch>", fileMap := default,
        maxRecDepth := 0, maxHeartbeats := 0, cancelTk? := some token } { env := environment }
    return some result
  catch error =>
    unless ← token.isSet do throw error
    let state ← phase.get
    observer.log s!"Dispatch case stopped after {wall}s during {describe state}"
      s!"  Case stopped after {wall}s during {describe { state with query := none }}"
    if let some ref := diagnostics then ref.modify (·.push (query, Json.mkObj [
      ("phase", toJson state.phase), ("status", toJson "case_timeout"),
      ("reason", toJson "dispatch case deadline"), ("limit_seconds", toJson wall)]))
    return none
  finally
    done.set true
    discard (IO.ofExcept timer.get)

end Equivalence.Solver
