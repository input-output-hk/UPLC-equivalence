import Equivalence.Queries
import Equivalence.MappingReplay
import Equivalence.ValidContextModel
import Equivalence.Solver
import Equivalence.Dispatch.Discover
import Equivalence.Dispatch.Partition

/-!
Provides the library entry point for checking two decoded UPLC programs.
Plans symbolic queries, gathers solver evidence and replays concrete witnesses.
Classifies function and validator results, including vacuous and inconclusive checks.
-/

open Lean System

namespace Equivalence.Checker

/-- Use the toolchain the checker was built with, including outside the repo.
    This is evaluated at compile time, so checking invokes neither Lean nor Lake. -/
elab "toolchain_root%" : term => do
  return toExpr (← findSysroot).toString

def toolchainRoot : String := toolchain_root%

/-- Include path dependencies as well as Lake's git-package cache. -/
elab "module_search_path%" : term => do
  return toExpr ((← searchPathRef.get).map FilePath.toString)

def moduleSearchPath : List String := module_search_path%

abbrev ContextConversion := LeanDeclaration

/-- Semantic options for checking decoded programs, independent of any CLI. -/
structure Config extends ValidContext.Limits where
  mode : String := "validator"
  purpose : String := "spend"
  newContext : Option ContextConversion := none
  mapping : Option LeanDeclaration := none
  bounded : Bool := false
  steps : Nat := 100000
  language : String := "PlutusV3"
  languageOld : Option String := none
  languageNew : Option String := none
  inputs : String := "valid-context"
  equivalence : Bool := false
  budget : Option (Nat × Nat) := none
  timeout : Nat := 20
  solverJobs : Nat := 1
  solverSeed : Option Nat := none
  skipOldRejected : Bool := false
  /-- Equality-guided exhaustive proof partition before unrestricted fallback queries. -/
  splitDispatch : Bool := false
  dispatchCaseLimit : Nat := 16
  dispatchTimeout : Nat := 10

/-- Valid configurations select at most one user-supplied Lean definition. -/
def Config.leanDeclaration (c : Config) : Option LeanDeclaration :=
  c.newContext.orElse fun _ => c.mapping

def Config.languageFor (c : Config) (side : Nat) : String :=
  (if side == 0 then c.languageOld else c.languageNew).getD c.language

def Config.isV3 (c : Config) (side : Nat) : Bool := c.languageFor side == "PlutusV3"

def Config.mixedLanguages (c : Config) : Bool := c.languageFor 0 != c.languageFor 1

def Config.usesV2 (c : Config) : Bool :=
  c.languageFor 0 == "PlutusV2" || c.languageFor 1 == "PlutusV2"

def Config.minting (c : Config) : Bool := c.purpose == "mint"

def Config.withdrawal (c : Config) : Bool := c.purpose == "withdraw"

def Config.spending (c : Config) : Bool := c.purpose == "spend"

def Config.versionedArguments (c : Config) : Bool := c.mode == "validator" && (c.usesV2 || !c.spending)

def Config.rejectionDeclaration (c : Config) : Name :=
  if c.minting then ``Queries.mintingRejected
  else if c.withdrawal then ``Queries.withdrawalRejected
  else if c.usesV2 then ``Queries.spendingRejected
  else ``Queries.rejected

def Config.languageFields (c : Config) : List (String × Json) :=
  if c.mixedLanguages then
    [("language_old", toJson (c.languageFor 0)), ("language_new", toJson (c.languageFor 1))]
  else [("language", toJson (c.languageFor 0))]

def Config.budgetJson (c : Config) : Json :=
  match c.budget with
  | some (cpu, memory) => Json.mkObj [("cpu", toJson cpu), ("memory", toJson memory)]
  | none => .null

/-- Steps restrict execution in bounded mode; otherwise they only guard analysis. -/
def Config.stepLimitFields (c : Config) : List (String × Json) := [
  ("solver_seed", toJson (c.solverSeed.getD 0)), ("solver_workers", toJson c.solverJobs),
  ("steps", toJson c.steps), ("bounded", toJson c.bounded),
  ("step_limit_kind", toJson (if c.bounded then "execution_bound" else "analysis_guard"))] ++
  (c.datum.map (fun datum => [("fixed_datum", PlutusCore.Data.toDetailedJson datum)])).getD [] ++
  (c.redeemer.map (fun redeemer => [("fixed_redeemer", PlutusCore.Data.toDetailedJson redeemer)])).getD [] ++
  (c.mapping.toList.map fun spec => ("mapping", toJson spec)) ++
  (c.newContext.toList.map fun conversion => ("new_context_conversion", toJson conversion))

/-- Check semantic option combinations for library callers as well as the CLI. -/
def Config.validate (c : Config) : Except String Unit := do
  unless ["validator", "function"].contains c.mode do throw s!"unsupported mode: {c.mode}"
  unless ["spend", "mint", "withdraw"].contains c.purpose do throw s!"unsupported purpose: {c.purpose}"
  if c.dispatchTimeout == 0 then throw "dispatch case timeout must be positive"
  if c.dispatchCaseLimit == 0 then throw "dispatch case limit must be positive"
  if c.steps == 0 then throw "step limit must be positive"
  if c.timeout == 0 then throw "solver timeout must be positive"
  if c.solverJobs == 0 then throw "solver worker count must be positive"
  if c.solverSeed.getD 0 + c.solverJobs - 1 > 4294967295 then
    throw "solver seeds must fit in an unsigned 32-bit integer"
  for language in [c.language, c.languageFor 0, c.languageFor 1] do
    unless ["PlutusV1", "PlutusV2", "PlutusV3"].contains language do
      throw s!"unsupported language: {language}"
  if c.mapping.isSome then
    if c.mode != "function" then throw "--mapping requires function mode"
    if c.splitDispatch then throw "--mapping cannot be combined with --split-dispatch"
  if c.mode == "validator" && !c.bounded && c.budget.isNone then
    throw "validator checking requires --budget CPU MEMORY or --bounded --steps N"
  if c.mode == "function" then
    if c.newContext.isSome then throw "--map-context-new is a validator option"
    unless c.spending do throw s!"--purpose {c.purpose} requires validator mode"
    if c.mixedLanguages then throw "function comparison requires matching languages"
    if c.maxEarlierSpendingRedeemers != 0 then throw "earlier spending redeemer limit is a validator option"
    if c.splitDispatch && c.inputs != "data" then
      throw "--split-dispatch requires --inputs data in function mode"
    if c.datum.isSome then throw "--datum is a validator option"
    if c.redeemer.isSome then throw "--redeemer is a validator option"
    let _ ← FunctionInput.parse c.inputs
    if c.equivalence && !c.bounded then
      throw "function --equivalence requires --bounded; strict function mode already compares both outcomes"
    if c.skipOldRejected then
      throw "--skip-old-rejected is a validator option"
  if c.mode == "validator" then
    if c.inputs != "valid-context" then
      throw s!"unsupported validator input mode: {c.inputs}; use valid-context"
    unless [c.languageFor 0, c.languageFor 1].all (fun lang => ["PlutusV2", "PlutusV3"].contains lang) do
      throw s!"--purpose {c.purpose} requires PlutusV2 or PlutusV3"
    if !c.spending then
      if c.datum.isSome then throw "--datum requires --purpose spend"
      if c.maxEarlierSpendingRedeemers != 0 then
        throw "--max-earlier-spending-redeemers requires --purpose spend"
      if c.splitDispatch then throw "--split-dispatch requires --purpose spend"
    else if c.mixedLanguages && c.splitDispatch then
      throw "--split-dispatch requires matching validator languages"

def Config.spendingValidityDeclaration (c : Config) : Name :=
  if c.mixedLanguages then ``Context.validSharedArguments
  else if c.usesV2 then ``Context.validV2SpendingArguments
  else ``Ledger.validArguments

def checksLedger (c : Config) : Bool := c.mode == "validator"

def validLedgerContext (c : Config) (raw : PlutusCore.Data.Data) : Bool :=
  if c.minting then
    ValidContext.containsMinting c.toLimits raw &&
      Context.validMintingArguments (!c.isV3 0 || !c.isV3 1) (c.isV3 0 || c.isV3 1) (Queries.contextArgs raw)
  else if c.withdrawal then
    ValidContext.containsWithdrawal c.toLimits raw &&
      Context.validWithdrawalArguments (!c.isV3 0 || !c.isV3 1) (c.isV3 0 || c.isV3 1) (Queries.contextArgs raw)
  else
    let args := Queries.contextArgs raw
    (if c.mixedLanguages then Context.validSharedArguments args
      else if c.usesV2 then Context.validV2SpendingArguments args
      else Ledger.validContext raw) && ValidContext.contains c.toLimits raw

def auditLedgerContext (c : Config) (raw : PlutusCore.Data.Data) : Json :=
  if c.spending && !c.usesV2 then Ledger.audit raw
  else
    let predicate :=
      if c.minting then s!"validMintingContext ({c.languageFor 0}, {c.languageFor 1})"
      else if c.withdrawal then s!"validRewardingContext ({c.languageFor 0}, {c.languageFor 1})"
      else if c.mixedLanguages then "V2 and V3 validSpendingContext"
      else "V2 validSpendingContext"
    Json.mkObj [("predicate", toJson predicate),
      ("valid", toJson (validLedgerContext c raw))]

/-- One query description drives solving, reports and emitted Lean source.
    Side indices select the OLD (0) or NEW (1) program. -/
structure Query where
  name : String
  declaration : Name
  sides : Array Nat

private inductive QueryId where
  | functionEquivalent | boundedFunctionEquivalent | boundedFunctionPreserved
  | preserved | reversePreserved | noRegression | reverseNoRegression
  | oldRejected | newRejected
  deriving BEq

private def QueryId.name : QueryId → String
  | .functionEquivalent => "function_equivalent"
  | .boundedFunctionEquivalent => "bounded_function_equivalent"
  | .boundedFunctionPreserved => "bounded_function_preserved"
  | .preserved => "acceptance_preserved"
  | .reversePreserved => "reverse_acceptance_preserved"
  | .noRegression => "no_acceptance_regression"
  | .reverseNoRegression => "reverse_no_acceptance_regression"
  | .oldRejected => "old_rejected"
  | .newRejected => "new_rejected"

private def QueryId.description : QueryId → String
  | .functionEquivalent => "comparing function outcomes and returned values"
  | .boundedFunctionPreserved => "preserving OLD constant results within the supplied limits"
  | .boundedFunctionEquivalent => "comparing bounded function observations (constant or none)"
  | .oldRejected => "checking whether OLD rejects every input"
  | .newRejected => "checking whether NEW rejects every input"
  | .noRegression => "checking for an OLD-to-NEW acceptance regression"
  | .preserved => "proving OLD-to-NEW acceptance preservation"
  | .reverseNoRegression => "checking for a NEW-to-OLD acceptance regression"
  | .reversePreserved => "proving NEW-to-OLD acceptance preservation"

private def QueryId.query (id : QueryId) (declaration : Name) : Query :=
  let sides := match id with
    | .oldRejected => #[0]
    | .newRejected => #[1]
    | .reversePreserved | .reverseNoRegression => #[1, 0]
    | _ => #[0, 1]
  ⟨id.name, declaration, sides⟩

-- Recover the identifier for callers supplying the public Query record.
private def Query.id? (query : Query) : Option QueryId :=
  ([.functionEquivalent, .boundedFunctionEquivalent, .boundedFunctionPreserved,
    .preserved, .reversePreserved, .noRegression, .reverseNoRegression,
    .oldRejected, .newRejected] : List QueryId).find? (·.name == query.name)

private def Query.isNoRegression (query : Query) : Bool :=
  match query.id? with
  | some .noRegression | some .reverseNoRegression => true
  | some _ => false
  | none => query.name.endsWith "no_acceptance_regression"

private def functionQueryId (c : Config) : QueryId :=
  if c.bounded then
    if c.equivalence then .boundedFunctionEquivalent else .boundedFunctionPreserved
  else .functionEquivalent

def functionQueryName (c : Config) : String := (functionQueryId c).name

def Query.wantsCounterexample (query : Query) : Bool :=
  match query.id? with
  | some id => id != .newRejected
  | none => query.isNoRegression || query.name.endsWith "acceptance_preserved"

def Query.description (query : Query) : String :=
  (query.id?.map QueryId.description).getD query.name

/-- The selected domain determines the declaration for each query. -/
private def queryPlan (c : Config) : Array (QueryId × Name) :=
  if c.mode == "function" then
    let declaration := if c.bounded && !c.equivalence then ``Queries.boundedFunctionPreserved
      else if c.bounded then ``Queries.boundedFunctionEquivalent
      else ``Queries.functionEquivalent
    #[(functionQueryId c, declaration)]
  else
    let (noRegression, preserved) := if c.minting then
        (``Queries.mintingNoAcceptanceRegression, ``Queries.mintingAcceptancePreserved)
      else if c.withdrawal then
        (``Queries.withdrawalNoAcceptanceRegression, ``Queries.withdrawalAcceptancePreserved)
      else if c.usesV2 then
        (``Queries.spendingNoAcceptanceRegression, ``Queries.spendingAcceptancePreserved)
      else (``Queries.noAcceptanceRegression, ``Queries.acceptancePreserved)
    let comparison (forward reverse : QueryId) (declaration : Name) : Array (QueryId × Name) :=
      if c.equivalence then #[(forward, declaration), (reverse, declaration)]
      else #[(forward, declaration)]
    comparison .preserved .reversePreserved preserved ++
      comparison .noRegression .reverseNoRegression noRegression ++
      (if c.skipOldRejected then #[] else #[(.oldRejected, c.rejectionDeclaration)]) ++
      (if c.equivalence then #[(.newRejected, c.rejectionDeclaration)] else #[])

def queries (c : Config) : Array Query :=
  (queryPlan c).map fun (id, declaration) => id.query declaration

def queryNames (c : Config) : Array String := (queries c).map Query.name

private def queryIndex? (plan : Array (QueryId × Name)) (id : QueryId) : Option Nat :=
  plan.findIdx? (·.1 == id)

private def queryResult (plan : Array (QueryId × Name)) (results : Array Blaster.Smt.Result)
    (id : QueryId) : Blaster.Smt.Result :=
  ((queryIndex? plan id).bind fun index => results[index]?).getD .Undetermined

/-- Bounded observations are total, so a separate no-regression proof
    settles an undetermined preservation query in the same direction.
    Keep the raw results intact for diagnostics, provenance and Lean exports. -/
private def boundedPreservationEvidence (c : Config) (result : QueryId → Blaster.Smt.Result)
    (id : QueryId) : Option String := do
  guard (c.bounded && (result id matches .Undetermined))
  let proof ← match id with
    | .preserved => some QueryId.noRegression
    | .reversePreserved => some QueryId.reverseNoRegression
    | _ => none
  guard (result proof matches .Valid)
  return proof.name

private def comparisonsProved (c : Config) (plan : Array (QueryId × Name))
    (results : Array Blaster.Smt.Result) : Bool :=
  let result := queryResult plan results
  let proved := fun id => (result id matches .Valid) || (boundedPreservationEvidence c result id).isSome
  proved .preserved && (!c.equivalence || proved .reversePreserved)

/-- Rejection settles only the direction starting at that script. -/
def rejectionEvidence (c : Config) (query : Query) (results : Array Blaster.Smt.Result) : Option String := do
  let id := if query.sides[0]? == some 0 then QueryId.oldRejected else .newRejected
  guard (query.id? != some id)
  guard (queryResult (queryPlan c) results id matches .Valid)
  return id.name

/-- Rejection settles its own direction; preservation also implies no regression.
    These implications are checked by the Acceptance lemmas. -/
def queryEvidence (c : Config) (query : Query) (results : Array Blaster.Smt.Result) : Option String :=
  (rejectionEvidence c query results).orElse fun _ => do
    guard query.isNoRegression
    let id := if query.sides[0]? == some 0 then QueryId.preserved else .reversePreserved
    guard (queryResult (queryPlan c) results id matches .Valid)
    return id.name

private def baseInputDomain (c : Config) : String :=
  if c.minting then
    s!"Structured minting transactions for OLD {c.languageFor 0} and NEW {c.languageFor 1}, with up to {c.maxInputs} inputs, {c.maxOutputs} outputs and {c.maxSigners} signers. The policy currency symbol, one token name and its nonzero mint or burn quantity are symbolic. The redeemer map contains the current minting entry. Inputs and outputs follow the spending profile's value and address shapes. Reference inputs, certificates, withdrawals and governance fields are empty or absent. Transactions satisfy the selected ledger models." ++
    (c.redeemer.map (fun redeemer => s!" Restricted to redeemer {redeemer}.")).getD ""
  else if c.withdrawal then
    s!"Structured reward-withdrawal transactions for OLD {c.languageFor 0} and NEW {c.languageFor 1}, with up to {c.maxInputs} inputs, {c.maxOutputs} outputs and {c.maxSigners} signers. One symbolic script credential withdraws a nonnegative amount of lovelace, including zero. The redeemer map contains the current withdrawal entry. Inputs and outputs follow the spending profile's value and address shapes. Reference inputs, certificates, and governance fields are empty or absent. Transactions satisfy the selected ledger models." ++
    (c.redeemer.map (fun redeemer => s!" Restricted to redeemer {redeemer}.")).getD ""
  else if c.mode == "validator" then
    (if c.mixedLanguages then
      s!"Shared spending transactions for OLD {c.languageFor 0} and NEW {c.languageFor 1}, with "
    else if c.usesV2 then "Structured V2 spending contexts with "
    else "Structured V3 spending contexts with ") ++
    s!"0..{c.maxInputs} independently symbolic inputs, 0..{c.maxOutputs} outputs and 0..{c.maxSigners} signer byte strings; present script datum; typed independent input and spending references; input pubkey/script credentials without staking and absent/hash/inline datums; outputs have arbitrary addresses and inline datums; no reference scripts; each value has an ADA entry and one independent policy/token entry; arbitrary Data validity range, datum and redeemer; 0..{c.maxEarlierSpendingRedeemers} spending redeemers before the current map entry" ++
    (if c.usesV2 then
      "; no later redeemers, reference inputs, certificates, withdrawals or governance fields; symbolic fee, mint, datum map and transaction ID" ++
        (if c.mixedLanguages then "; both ledger models must validate the spend"
          else "; the V2 ledger model must validate the spend")
    else " and a symbolic tail; other auxiliary fields are arbitrary Data; symbolic queries require CardanoLedgerApi.V3.validSpendingContext") ++
    "; unbounded integers and byte strings; concrete witnesses and counterexamples are independently ledger-validated and natively replayed; model validity does not establish on-chain reachability" ++
    (c.datum.map (fun datum => s!"; restricted to spending datum {datum}")).getD "" ++
    (c.redeemer.map (fun redeemer => s!"; restricted to spending redeemer {redeemer}")).getD ""
  else if let some spec := c.mapping then
    s!"shared inputs ({c.inputs}) satisfying {spec.declaration}.valid, with arguments and results mapped by {spec.declaration}" ++
      (if (c.inputs.splitOn ",").contains "string" then "; SMT string alphabet U+0000 through U+2FFFF" else "")
  else if c.inputs == "integer" then "all integers, encoded as raw UPLC integer constants"
  else if c.inputs == "data" then "all Plutus Data values as a single function argument"
  else s!"independent UPLC arguments in order ({c.inputs})" ++
    (if (c.inputs.splitOn ",").contains "string" then
      "; SMT string alphabet U+0000 through U+2FFFF" else "")

def inputDomain (c : Config) : String :=
  baseInputDomain c ++ (c.newContext.map fun conversion =>
    s!" NEW receives the context converted by {conversion.declaration}. Contexts invalid for NEW count as rejection.").getD ""

def status : Blaster.Smt.Result → String
  | .Valid => "valid"
  | .Falsified _ => "falsified"
  | .Undetermined => "undetermined"

/-- A concrete valid member witnesses nonemptiness, not acceptance by OLD. -/
def nativeDomainWitness (c : Config) : Option PlutusCore.Data.Data :=
  if checksLedger c then do
    let raw ← if c.minting then ValidContext.validMintingContext c.toLimits
      else if c.withdrawal then ValidContext.validWithdrawalContext c.toLimits
      else ValidContext.validContext c.toLimits
    if validLedgerContext c raw then some raw else none
  else none

private def projectedArguments (c : Config) (side : Nat) (args : Expr) : Expr :=
  let projection := if c.minting then ``Context.mintingArguments
    else if c.withdrawal then ``Context.withdrawalArguments else ``Context.spendingArguments
  mkApp2 (mkConst projection) (toExpr (c.isV3 side)) args

private def validityExpr (c : Config) (args : Expr) : Expr :=
  if !c.spending then
    let predicate := if c.minting then ``Context.validMintingArguments else ``Context.validWithdrawalArguments
    mkApp3 (mkConst predicate) (toExpr c.usesV2) (toExpr (c.isV3 0 || c.isV3 1)) args
  else mkApp (mkConst c.spendingValidityDeclaration) args

private def convertedQuery (c : Config) (conversion : ContextConversion) (query : Query)
    (programs : Array Expr) (args : Expr) (cpu memory : Nat) : MetaM Expr := do
  let arguments := fun (side : Nat) =>
    if side == 0 then Meta.mkAppM ``Option.some #[projectedArguments c side args]
      else pure (mkApp4 (mkConst ``Context.convertedArguments) (toExpr c.purpose)
        (toExpr (c.isV3 side)) (mkConst conversion.declaration) args)
  if query.sides.size == 2 && !query.isNoRegression && !c.bounded && c.budget.isSome && !c.mixedLanguages then
    let a := query.sides[0]!
    let b := query.sides[1]!
    return mkAppN (mkConst ``Queries.convertedPreserved) #[← arguments a, ← arguments b,
      programs[a]!, programs[b]!, mkRawNatLit cpu, mkRawNatLit memory, toExpr (c.isV3 a), mkRawNatLit c.steps]
  let observation := fun side => do
    return mkAppN (mkConst ``Queries.checkedAcceptance) #[← arguments side,
      programs[side]!, mkRawNatLit cpu, mkRawNatLit memory, toExpr (c.isV3 side),
      toExpr c.bounded, toExpr c.budget.isSome, mkRawNatLit c.steps]
  let first ← observation query.sides[0]!
  if query.sides.size == 1 then return ← Meta.mkEq first (toExpr (some false : Option Bool))
  let second ← observation query.sides[1]!
  if query.isNoRegression then
    return mkApp (mkConst ``Not)
      (mkApp2 (mkConst ``Acceptance.Observation.Regression) first second)
  return mkApp2 (mkConst ``Acceptance.Observation.Preserved) first second

private def validatorBody (c : Config) (query : Query) (programs : Array Expr) (args : Expr) :
    MetaM Expr := do
  let (cpu, memory) := c.budget.getD (0, 0)
  if let some conversion := c.newContext then
    return ← convertedQuery c conversion query programs args cpu memory
  let sides := if c.versionedArguments then query.sides else #[0]
  let limits := #[mkRawNatLit cpu, mkRawNatLit memory] ++ sides.map (toExpr ∘ c.isV3)
  return mkAppN (mkConst query.declaration) (#[args] ++ query.sides.map (programs[·]!) ++
    limits ++ #[toExpr c.bounded, toExpr c.budget.isSome, mkRawNatLit c.steps])

private def validatorPredicate (c : Config) (property : Expr → MetaM Expr) : MetaM Expr := do
  Meta.withLocalDeclD `args (mkApp (mkConst ``List [.zero])
      (mkConst ``PlutusCore.UPLC.Term.Term)) fun args => do
    let body ← property args
    let valid := validityExpr c args
    let premise ← Meta.mkEq valid (toExpr true)
    -- Establish ledger validity before specializing either script. In particular,
    -- invalid zero-input frames must not expand the symbolic CEK execution.
    let guarded ← mkArrow premise body
    Meta.mkLambdaFVars #[args] guarded

/-- Construct the per-argument property independently of context enumeration. -/
def queryPredicate (c : Config) (query : Query) (programs : Array Expr) : MetaM Expr := do
  let (cpu, memory) := c.budget.getD (0, 0)
  if c.mode == "function" then
    let limits := #[mkRawNatLit cpu, mkRawNatLit memory, toExpr (c.isV3 0)]
    let .ok kinds := FunctionInput.parse c.inputs | throwError "Invalid function signature"
    if let some spec := c.mapping then
      return ← FunctionInput.withInputs kinds fun xs => do
        let input ← FunctionInput.tuple xs.toList
        Meta.mkAppM ``Mapping.compare (#[mkConst spec.declaration, input] ++
          query.sides.map (programs[·]!) ++ limits ++
          #[toExpr c.budget.isSome, mkRawNatLit c.steps, toExpr c.bounded, toExpr c.equivalence])
    return ← FunctionInput.quantify kinds fun args =>
      mkAppN (mkConst query.declaration) (#[args] ++ query.sides.map (programs[·]!) ++
        limits ++ #[toExpr c.budget.isSome, mkRawNatLit c.steps])
  validatorPredicate c (validatorBody c query programs)

private def applyPredicate (c : Config) (predicate : Expr)
    (datum redeemer : Option Expr := none) : MetaM Expr := do
  if c.mode == "function" then
    let some input := datum | return predicate
    let .forallE _ _ body _ ← Meta.whnf predicate | throwError "Expected a Data function query"
    return body.instantiate1 input
  ValidContext.proposition c.toLimits predicate datum redeemer (shared := c.spending && c.usesV2)
    (minting := c.minting) (withdrawal := c.withdrawal)

def queryProposition (c : Config) (query : Query) (programs : Array Expr) : MetaM Expr := do
  applyPredicate c (← queryPredicate c query programs)

/-- Optimize each valid transaction once with independent Boolean switches.
    Selecting just one switch recovers that query, even when another property
    is false. Keep the switches free during optimization so a universal
    quantifier cannot be simplified away before specialization. -/
private def sharedQueries (c : Config) (programs : Array Expr)
    (plan : Array (QueryId × Name)) : MetaM (QueryId → Option Expr) := do
  let selected := plan.filter fun (id, _) =>
    id == .preserved || id == .reversePreserved || id == .oldRejected
  if selected.size < 2 then return fun _ => none
  let switches := selected.map fun (id, _) => (Name.mkSimple id.name, mkConst ``Bool)
  Meta.withLocalDeclsDND switches fun flags => do
    let predicate ← validatorPredicate c fun args => do
      let mut clauses := #[]
      for (id, decl) in selected, flag in flags do
        let body ← validatorBody c (id.query decl) programs args
        let disabled ← Meta.mkEq flag (toExpr false)
        clauses := clauses.push (mkApp2 (mkConst ``Or) body disabled)
      return mkAndN clauses.toList
    let optimized ← Solver.optimizeShared (← applyPredicate c predicate)
    let template := optimized.abstract flags
    if template.hasFVar || template.hasMVar then return fun _ => none
    return fun id =>
      if selected.any (·.1 == id) then
        some (template.instantiateRev (selected.map fun (key, _) => toExpr (key == id)))
      else none

def report (verdict explanation : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("verdict", toJson verdict), ("explanation", toJson explanation)] ++ fields)

/-- Blaster returns model values as strings, e.g. `n: (- 42)\n`.
    Callers with multiple integer parameters also match their binder names. -/
def modelInteger (binding : String) : Option Int :=
  (Blaster.Smt.Model.integerBinding binding).map Prod.snd

def valueJson : PlutusCore.UPLC.CekValue.CekValue → Json
  | .VCon (.Integer n) => Json.mkObj [("kind", toJson "integer"), ("value", toJson n)]
  | .VCon .Unit => Json.mkObj [("kind", toJson "unit")]
  | value => Json.mkObj [("kind", toJson "other"), ("value", toJson (reprStr value))]

private def outcomeFields (result : Acceptance.Result) (budgeted : Bool)
    (successFields : List (String × Json)) : List (String × Json) :=
  match result with
  | .success value spent => successFields ++ [("result", valueJson value)] ++
      (if budgeted then [("spent_cpu", toJson spent.exBudgetCPU.unExCPU),
        ("spent_memory", toJson spent.exBudgetMemory.unExMemory)] else [])
  | .error => [("kind", toJson "error")]
  | .budgetExhausted => [("kind", toJson "budget_exhausted")]
  | .unfinished => [("kind", toJson "unfinished")]

def budgetOutcomeJson (v3 : Bool) (result : Acceptance.Result) (bounded := false) (budgeted := true) : Json :=
  let accepts := Acceptance.accepts v3 (Function.observeValidator bounded result)
  Json.mkObj (("accepts", toJson accepts) :: outcomeFields result budgeted [])

def functionOutcomeJson (budgeted : Bool) (result : Acceptance.Result) : Json :=
  Json.mkObj (outcomeFields result budgeted [("kind", toJson "success")])

private def scriptArguments (c : Config) (side : Nat) (args : List PlutusCore.UPLC.Term.Term) :
    List PlutusCore.UPLC.Term.Term :=
  if c.minting then Context.mintingArguments (c.isV3 side) args
  else if c.withdrawal then Context.withdrawalArguments (c.isV3 side) args
  else if c.mode == "validator" && c.usesV2 then Context.spendingArguments (c.isV3 side) args
  else args

private def executeSide (c : Config) (side : Nat) (program : PlutusCore.UPLC.Term.Program)
    (args : List PlutusCore.UPLC.Term.Term) : Acceptance.Result :=
  let (cpu, memory) := c.budget.getD (0, 0)
  Function.execute program args cpu memory (c.isV3 side) c.budget.isSome c.steps

/-- Only validator context conversion can reject NEW before execution. -/
private def replayFields (c : Config) (input : Json) (direction : String)
    (oldArgs : List PlutusCore.UPLC.Term.Term) (newArgs : Option (List PlutusCore.UPLC.Term.Term))
    (old : Acceptance.Result) (new : Option Acceptance.Result) : List (String × Json) := Id.run do
  let outcome := fun side => if c.mode == "function" then functionOutcomeJson c.budget.isSome
    else fun result => budgetOutcomeJson (c.isV3 side) result c.bounded c.budget.isSome
  let newOutcome := (new.map (outcome 1)).getD
    (Json.mkObj [("kind", toJson "invalid_context"), ("accepts", toJson false)])
  let mut fields := [("input", input), ("old", outcome 0 old), ("new", newOutcome),
    ("direction", toJson direction)]
  if c.newContext.isSome then
    fields := fields ++ [("new_context_valid", toJson newArgs.isSome)]
  if c.versionedArguments || c.leanDeclaration.isSome then
    let encode := if c.mapping.isSome then FunctionInput.constantJson else FunctionInput.valueJson
    let encoded := fun (args : List PlutusCore.UPLC.Term.Term) => toJson (args.filterMap fun
      | .Const value => some (encode value)
      | _ => none)
    fields := fields ++ [("arguments", Json.mkObj [("old", encoded oldArgs), ("new", encoded (newArgs.getD []))])]
  return fields

abbrev ReplayConverter :=
  List PlutusCore.UPLC.Term.Term → Except String (Option (List PlutusCore.UPLC.Term.Term))

abbrev ReplayScope := PlutusCore.Data.Data → PlutusCore.Data.Data → Bool

private def replayWitnessChecked (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (model : List String) (reverse acceptanceOnly : Bool)
    (convert : Option ReplayConverter) (scope : Option ReplayScope := none)
    (continuingOnly := false) : Except String (Json × List String) := do
  if c.mapping.isSome then throw "Mapped replay requires the loaded mapping."
  let newArguments ← if c.newContext.isSome then do
      let some convert := convert | throw "The context converter is unavailable."
      pure convert
    else pure (fun args => pure (some (scriptArguments c 1 args)))
  let replay := fun args input => do
    let newArgs ← newArguments args
    let oldArgs := scriptArguments c 0 args
    let old := executeSide c 0 oldProgram oldArgs
    let new := newArgs.map (executeSide c 1 newProgram)
    let reproduces := if c.mode == "function" then
        new.any fun result =>
          if c.bounded then
            if c.equivalence then !Function.boundedSame old result else !Function.boundedPreserved old result
          else Function.same old result == some false
      else
        let accepts := fun side result => Acceptance.accepts (c.isV3 side) (Function.observeValidator c.bounded result)
        let oldAccepts := accepts 0 old
        let newAccepts := (new.map (accepts 1)).getD (some false)
        if acceptanceOnly then oldAccepts == some true
        else if reverse then decide (Acceptance.Observation.Regression newAccepts oldAccepts)
        else decide (Acceptance.Observation.Regression oldAccepts newAccepts)
    if reproduces then
      let direction := if c.mode == "function" then "function_outcomes"
        else if acceptanceOnly then "old_acceptance" else if reverse then "new_to_old" else "old_to_new"
      let validity := if c.mode == "function" then [] else match args with
        | [.Const (.Data context)] => [("ledger_validity", auditLedgerContext c context)]
        | _ => []
      return some (Json.mkObj ([("replayed", toJson true)] ++ validity ++
        replayFields c input direction oldArgs newArgs old new))
    else return none
  let replayContext := fun context => do
    if checksLedger c && !validLedgerContext c context then return none
    else replay (Queries.contextArgs context) (PlutusCore.Data.toDetailedJson context)
  -- Optimization can reduce a universally false query to False without asking
  -- Z3 for a model. Default arguments can still witness a difference.
  -- Dispatch must reproduce it within the reported case.
  if checksLedger c then
    -- Generate default transactions only if the model failed to replay.
    let models := if continuingOnly || model.isEmpty then [model] else [model, []]
    for bindings in models do
      for context in ValidContext.modelContexts c.toLimits bindings c.minting c.withdrawal continuingOnly do
        if let some allowed := scope then
          let some frame := Context.unpackSpendingContext context | continue
          unless allowed frame.datum frame.redeemer do continue
        if let some witness ← replayContext context then return (witness, bindings)
  else
    let kinds ← FunctionInput.parse c.inputs
    let candidates := match scope with
      | none => FunctionInput.candidates kinds model
      | some allowed =>
        -- Dispatch only supports a single Data argument. Never add defaults.
        let decode := fun binding => (PlutusCore.Smt.Model.dataBinding binding).map Prod.snd
        ((model.findSome? decode).filter (fun x => allowed x (.I 0))).toList.map
          (fun x => [PlutusCore.UPLC.Term.Const.Data x])
    for values in candidates do
      let (args, input) := FunctionInput.arguments values
      if let some witness ← replay args input then return (witness, model)
  let kind := if checksLedger c then "a Data" else s!"a function ({c.inputs})"
  return (Json.mkObj [("replayed", toJson false), ("model", toJson (model.map String.trim)),
    ("reason", toJson s!"Could not extract and replay {kind} witness from Blaster's model.")], model)

def replayWitness (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (model : List String) (reverse := false) (acceptanceOnly := false)
    (convert : Option ReplayConverter := none) : Json :=
  match replayWitnessChecked c oldProgram newProgram model reverse acceptanceOnly convert with
  | .ok (witness, _) => witness
  | .error reason => Json.mkObj [("replayed", toJson false), ("reason", toJson reason)]

def replayCounterexample (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (model : List String) (reverse := false) (convert : Option ReplayConverter := none) : Json :=
  replayWitness c oldProgram newProgram model reverse false convert

def replayOldAcceptance (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (model : List String) (convert : Option ReplayConverter := none) : Json :=
  replayWitness c oldProgram newProgram model false true convert

private def replayConfirmed (witness : Json) : Bool :=
  (witness.getObjValAs? Bool "replayed").toOption == some true

/-- Return the bindings that reproduced the regression so final replay starts
    with the same transaction, even when only the default was in scope. -/
def replayDispatch? (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (model : List String) (reverse : Bool) (convert : Option ReplayConverter)
    (scope : ReplayScope) (continuingOnly := false) : Option (List String) := do
  let (witness, bindings) ←
    (replayWitnessChecked c oldProgram newProgram model reverse false convert (some scope) continuingOnly).toOption
  guard (replayConfirmed witness)
  return bindings

/-- Keep goal construction, speculative search and proof queries on the same
    deadline and error policy. -/
private def runDispatchQuery (c : Config) (goal : MetaM Expr) (name : String)
    (diagnostics : Option (IO.Ref (Array (String × Json)))) (observer : Solver.Observer) :
    MetaM (Blaster.Smt.Result × String) := do
  try
    match ← Solver.runQueryTimed (← getEnv) goal name c.timeout c.dispatchTimeout
        diagnostics observer c.solverJobs c.solverSeed with
    | some result =>
      observer.log s!"Finished: {name}: {status result}" s!"  {(status result).capitalize}"
      pure (result, status result)
    | none => pure (.Undetermined, "case_timeout")
  catch error =>
    let reason ← error.toMessageData.toString
    observer.log s!"Dispatch case could not be checked [{name}]: {reason}" s!"  Case could not be checked: {reason}"
    pure (.Undetermined, "error")

private def Config.dispatchDomain (c : Config) : Dispatch.Domain :=
  if c.mode == "validator" then .spending else .data

private def dispatchFields (candidate : Dispatch.Case) : List (String × Json) :=
  candidate.fields.map fun (name, pattern) => (name, toJson pattern.describe)

/-- Restrict the ordinary guarded validator query to one continuing transaction. -/
private def continuingGoal (candidate : Dispatch.Case) (predicate : Expr) : MetaM Expr :=
  candidate.propositionWith fun datum redeemer =>
    Meta.withLocalDeclD `dispatchTime (mkConst ``Int) fun time =>
    Meta.withLocalDeclD `dispatchAmount (mkConst ``Int) fun amount => do
      let raw := mkApp4 (mkConst ``ValidContext.continuing) datum redeemer time amount
      let args := mkApp (mkConst ``Queries.contextArgs) raw
      Meta.mkForallFVars #[time, amount] (mkApp predicate args)

/-- Discovered cases are search subsets, not an exhaustive proof partition.
A result is promoted to the original domain only after independent native replay.
An unsuccessful search is followed by an exhaustive proof partition. -/
private def searchDispatch (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (convert : Option ReplayConverter) (programs : Array Expr) (discovery : Dispatch.Discovery)
    (info : Option (IO.Ref Json))
    (diagnostics : Option (IO.Ref (Array (String × Json)))) (observer : Solver.Observer) : MetaM (Option (Array Blaster.Smt.Result)) := do
  let plan := queryPlan c
  let mut tried : Array Json := #[]
  let summary := fun (tried : Array Json) winner => Json.mkObj [
    ("strategy", toJson "equality-guided subset search"),
    ("discovered_cases", toJson discovery.cases.size), ("discovery_limited", toJson discovery.limited),
    ("discovery_limits", toJson discovery.limitReasons),
    ("facts", toJson discovery.factCount), ("cases", toJson tried),
    ("winning_case", winner), ("proof_fallback", toJson "original full domain")]
  observer.message s!"Dispatch discovery: {discovery.cases.size} cases, {discovery.factCount} facts{if discovery.limited then " (discovery limit reached: " ++ String.intercalate ", " discovery.limitReasons.toList ++ ")" else ""}"
  let mut tryContinuing := checksLedger c && c.bounded && c.budget.isNone &&
    c.newContext.isNone && Dispatch.allowsContinuing c.toLimits
  for (candidate, index) in discovery.cases.zipIdx do
    -- Give the first eligible case one extra probe per direction. A miss
    -- always falls through to the ordinary case.
    let mut probes := [(candidate, false)]
    if tryContinuing then
      if let some probe := candidate.continuing? then
        probes := (probe, true) :: probes
        tryContinuing := false
    let mut outcomes := []
    let label := s!"dispatch_search_{index}"
    let caseReport := fun outcomes extra => Json.mkObj (dispatchFields candidate ++ [
      ("id", toJson index), ("exclusions", toJson candidate.exclusions),
      ("queries", Json.mkObj outcomes)] ++ extra)
    let replayModel := fun (candidate : Dispatch.Case) bindings reverse continuingOnly => do
      let (datum, redeemer, model) ← candidate.decodeModel bindings
      let probe := if checksLedger c then { c with datum := some datum, redeemer := some redeemer } else c
      let replayed ← replayDispatch? probe oldProgram newProgram model reverse convert candidate.holds continuingOnly
      -- decodeModel prefixes the two inputs pinned by probe. Keep them even
      -- when replay used defaults for the remaining transaction fields.
      return if checksLedger c && replayed.isEmpty then model.take 2 else replayed
    observer.log s!"Starting: {label}: {candidate.describe}" s!"Dispatch search case {index+1} ({candidate.describe})"
    for ((id, declaration), queryIndex) in plan.zipIdx do
      unless c.mode == "function" || id == .noRegression || id == .reverseNoRegression do continue
      let query := id.query declaration
      let name := label ++ "_" ++ id.name
      let reverse := query.sides[0]? == some 1
      let confirmed := fun (model : List String) outcomes extra (label : String) => do
        let record := caseReport outcomes (("replayed", toJson true) :: extra)
        if let some ref := info then ref.set (summary (tried.push record) record)
        observer.log s!"Finished: {label}: regression confirmed by native replay in the original domain" "  Difference confirmed by replay"
        let results := Array.replicate plan.size (.Undetermined : Blaster.Smt.Result)
        return some (results.set! queryIndex (.Falsified model))
      -- Literal/shape dispatch can already distinguish the scripts on a valid
      -- default context. Z3 is needed only when other fields must be discovered.
      if let some model := replayModel candidate [] reverse false then
        return ← confirmed model (outcomes ++ [(query.name, toJson "native_falsified")])
          [("native_probe", toJson true)] name
      for (probe, continuingOnly) in probes do
        let suffix := if continuingOnly then "_continuing" else ""
        let label := name ++ suffix
        if continuingOnly then observer.log s!"Starting: {label}: {probe.describe}" "  Checking continuing output"
        let goal := do
          let predicate ← queryPredicate c query programs
          if continuingOnly then continuingGoal probe predicate
          else probe.propositionWith fun datum redeemer =>
            applyPredicate c predicate (some datum) (some redeemer)
        let (result, outcome) ← runDispatchQuery c goal label diagnostics observer
        outcomes := outcomes ++ [(query.name ++ suffix, toJson outcome)]
        if let .Falsified bindings := result then
          if let some model := replayModel probe bindings reverse continuingOnly then
            let extra := if continuingOnly then [("continuing_output", toJson true)] else []
            return ← confirmed model outcomes extra label
          observer.log s!"Finished: {label}: countermodel did not pass strict decoding and native replay" "  Candidate failed replay"
    tried := tried.push (caseReport outcomes [])
    if let some ref := info then ref.set (summary tried Json.null)
  if let some ref := info then ref.set (summary tried Json.null)
  observer.log "Dispatch search did not establish a difference; checking an exhaustive proof partition"
  return none

/-- Every discovered guard is checked on the original context schema, excluding
previous guards. The final part is their complement. Discovery limits therefore
cannot omit inputs from a proof. Counterexamples still require native replay. -/
private def proveDispatch (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (convert : Option ReplayConverter) (programs : Array Expr) (discovery : Dispatch.Discovery) (info : Option (IO.Ref Json))
    (diagnostics : Option (IO.Ref (Array (String × Json)))) (observer : Solver.Observer) :
    MetaM (Array (Option Blaster.Smt.Result) × Option (List String)) := do
  let plan := queryPlan c
  let comparisons := plan.zipIdx.filter fun ((id, _), _) =>
    c.mode == "function" || id == .preserved || id == .reversePreserved
  let mut cached : Array (Option Blaster.Smt.Result) := Array.replicate plan.size none
  let mut oldAcceptanceModel : Option (List String) := none
  let mut allValid := Array.replicate plan.size true
  let mut tried : Array Json := #[]
  let previous ← match info with | some ref => ref.get | none => pure Json.null
  let searchCases := (previous.getObjVal? "cases").toOption.getD (toJson (#[] : Array Json))
  let summary := fun (tried : Array Json) (winner : Json) (proved : Array String) (fallback : Bool) => Json.mkObj [
    ("strategy", toJson "exhaustive equality-guided partition"),
    ("discovered_cases", toJson discovery.cases.size), ("discovery_limited", toJson discovery.limited),
    ("discovery_limits", toJson discovery.limitReasons),
    ("facts", toJson discovery.factCount), ("cases", toJson tried), ("search_cases", searchCases),
    ("partition_cases", toJson (discovery.cases.size + 1)), ("exhaustive", toJson true),
    ("proved_queries", toJson (proved : Array String)), ("winning_case", winner),
    ("proof_fallback", toJson (if fallback then "original full domain" else "not needed"))]
  observer.log s!"Dispatch proof partition (including catch-all): {discovery.cases.size + 1}"
  for index in [:discovery.cases.size + 1] do
    let candidate := discovery.cases[index]?
    let label := if candidate.isSome then s!"dispatch_proof_{index}" else "dispatch_proof_catch_all"
    let mut outcomes := []
    let fields := dispatchFields (candidate.getD { domain := c.dispatchDomain })
    let caseReport := fun outcomes extra => Json.mkObj (fields ++ [
      ("id", toJson index), ("catch_all", toJson candidate.isNone),
      ("exclusions", toJson ((candidate.map Dispatch.Case.exclusions).getD [])),
      ("excludes_previous_cases", toJson index),
      ("queries", Json.mkObj outcomes)] ++ extra)
    -- An accepting discovered input also settles nonvacuity, independently of
    -- whether that case is useful for proving preservation.
    if checksLedger c && oldAcceptanceModel.isNone then
      if let some model := candidate.bind (·.model []) then
        if replayConfirmed (replayOldAcceptance c oldProgram newProgram model convert) then
          oldAcceptanceModel := some model
    let description := (candidate.map Dispatch.Case.describe).getD "remaining inputs"
    observer.log s!"Starting: {label}: {description}"
      s!"Partition case {index + 1}/{discovery.cases.size + 1} ({description})"
    for ((id, declaration), queryIndex) in comparisons do
      let query := id.query declaration
      let name := label ++ "_" ++ id.name
      let goal := do
        let predicate ← queryPredicate c query programs
        if c.mode == "function" then
          return ← Meta.forallTelescope (← Meta.whnf predicate) fun xs body => do
            let #[input] := xs | throwError "Expected a Data function query"
            let guard ← Dispatch.partitionGuard discovery.cases index input (toExpr (PlutusCore.Data.Data.I 0))
            Meta.mkForallFVars xs (← mkArrow (← Meta.mkEq guard (toExpr true)) body)
        Dispatch.partitionProposition discovery.cases index c.toLimits predicate (shared := c.usesV2)
      let (result, resultStatus) ← runDispatchQuery c goal name diagnostics observer
      outcomes := outcomes ++ [(query.name, toJson resultStatus)]
      unless result matches .Valid do allValid := allValid.set! queryIndex false
      if let .Falsified model := result then
        if let some replayed := replayDispatch? c oldProgram newProgram model (query.sides[0]? == some 1)
            convert (Dispatch.partitionHolds discovery.cases index) then
          let record := caseReport outcomes [("replayed", toJson true)]
          tried := tried.push record
          if let some ref := info then ref.set (summary tried record #[] false)
          observer.log s!"Finished: {name}: regression confirmed by native replay in the original domain" "  Difference confirmed by replay"
          return ((Array.replicate plan.size none).set! queryIndex (some (.Falsified replayed)),
            oldAcceptanceModel)
        observer.log s!"Finished: {name}: countermodel did not pass strict decoding and native replay" "  Candidate failed replay"
    tried := tried.push (caseReport outcomes [])
    if let some ref := info then ref.set (summary tried Json.null #[] true)
  let mut proved := #[]
  for ((id, _), index) in comparisons do
    if allValid[index]! then
      cached := cached.set! index (some .Valid)
      proved := proved.push id.name
  let complete := proved.size == comparisons.size
  if let some ref := info then ref.set (summary tried Json.null proved (!complete))
  if complete then observer.message "Dispatch partition proved every comparison over the original full domain"
  else observer.message "Dispatch partition proof incomplete; checking remaining queries over the original full domain"
  if let some oldIndex := queryIndex? plan .oldRejected then
    cached := cached.set! oldIndex (oldAcceptanceModel.map Blaster.Smt.Result.Falsified)
  return (cached, oldAcceptanceModel)

private def synthesizeOldAcceptance (c : Config)
    (oldProgram newProgram : PlutusCore.UPLC.Term.Program) (convert : Option ReplayConverter) (programs : Array Expr)
    (diagnostics : Option (IO.Ref (Array (String × Json)))) (observer : Solver.Observer) :
    MetaM (Option (List String)) := do
  let query : Query := QueryId.oldRejected.query c.rejectionDeclaration
  observer.log "Starting: synthesizing an OLD-accepting witness" "Searching for an input OLD accepts"
  if !c.spending then
    observer.reportPhase "preprocessing" (some "old_acceptance_witness_search")
    let goal ← queryProposition c query programs
    let result ← Solver.runQuery goal "old_acceptance_witness_search" c.timeout true diagnostics
      observer c.solverJobs c.solverSeed
    if let .Falsified bindings := result then
      if replayConfirmed (replayOldAcceptance c oldProgram newProgram bindings convert) then return some bindings
    return none
  let predicate ← queryPredicate c query programs
  let fast := !c.usesV2 && c.datum.isNone && c.redeemer.isNone &&
    c.maxInputs > 0 && c.maxOutputs > 0 && c.maxSigners > 0
  let (cpu, memory) := c.budget.getD (0, 0)
  let fastGoal := mkAppN (mkConst ``ValidContext.fastWitnessRejected)
    (query.sides.map (programs[·]!) ++ #[mkRawNatLit cpu, mkRawNatLit memory,
      toExpr true, toExpr c.bounded, toExpr c.budget.isSome, mkRawNatLit c.steps])
  for useFast in (if fast then [true, false] else [false]) do
    observer.reportPhase "preprocessing" (some "old_acceptance_witness_search")
    let goal ← if useFast then pure fastGoal else
      ValidContext.witnessProposition c.toLimits predicate
    let candidate ← Solver.runQuery goal
      "old_acceptance_witness_search" c.timeout true diagnostics observer c.solverJobs c.solverSeed
    if let .Falsified bindings := candidate then
      -- The search subset shares its output datum with the input.
      -- All other omitted fields use the same structured defaults.
      let sharedDatum := bindings.filterMap fun binding =>
        if binding.startsWith "datum: " then
          some (": ".intercalate (binding.splitOn ": ").tail)
        else none
      let names := "input0Datum" :: (List.range c.maxOutputs).map (fun i => s!"output{i}Datum")
      let aliases := if useFast then
        bindings.filterMap (fun b => if b.startsWith "first: " then
          some ("signer0: " ++ (": ".intercalate (b.splitOn ": ").tail)) else none) ++
          ["input0Quantity: 1"] else []
      let bindings := bindings ++ aliases ++ sharedDatum.flatMap (fun value =>
        names.map fun name => name ++ ": " ++ value)
      if replayConfirmed (replayOldAcceptance c oldProgram newProgram bindings convert) then
        observer.log "Finished: ledger-valid OLD acceptance confirmed by native replay" "  OLD acceptance confirmed by replay"
        return some bindings
      else observer.log "Finished: structured witness model failed validated replay" "  Candidate failed replay"
    else
      -- Rejection on this search subset is not rejection on the domain.
      observer.log s!"Finished: structured witness search: {status candidate}" s!"  Witness search returned {status candidate}"
  return none

/-- Call Blaster in-process on propositions constructed from decoded programs.
    Results are consumed as an inductive type, without parsing diagnostic text. -/
def solve (env : Environment) (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (checkedResults : Option (IO.Ref (Array (Option Blaster.Smt.Result))) := none)
    (diagnostics : Option (IO.Ref (Array (String × Json))) := none)
    (observer : Solver.Observer := {})
    (dispatchInfo : Option (IO.Ref Json) := none) (convert : Option ReplayConverter := none) : IO (Array Blaster.Smt.Result × Option (List String)) := do
  if c.newContext.isSome && convert.isNone then
    throw (IO.userError "The context converter is unavailable.")
  let programs := #[toExpr oldProgram, toExpr newProgram]
  let plan := queryPlan c
  let skipRemaining := fun (checked : Nat) (reason : String) => do
    for (id, _) in plan.toList.drop checked do
      observer.log s!"Skipping: {id.name} ({reason})"
  let action : MetaM (Array Blaster.Smt.Result × Option (List String)) := do
    let (dispatchResults, oldAcceptanceModel) ← if c.splitDispatch then
        do
          let discovery := Dispatch.discover c.toLimits oldProgram newProgram c.dispatchCaseLimit c.dispatchDomain (c.isV3 0)
          if let some found ← searchDispatch c oldProgram newProgram convert programs discovery dispatchInfo diagnostics observer then
            pure (found.map some, none)
          else proveDispatch c oldProgram newProgram convert programs discovery dispatchInfo diagnostics observer
      else pure (#[], none)
    if plan.zipIdx.any (fun ((id, _), index) => id != .oldRejected && id != .newRejected &&
        ((dispatchResults[index]?).getD none matches some (.Falsified _))) then
      if let some ref := checkedResults then ref.set dispatchResults
      return (dispatchResults.map (·.getD .Undetermined), oldAcceptanceModel)
    let mut results := #[]
    let mut shared : QueryId → Option Expr := fun _ => none
    let proved := comparisonsProved c plan
    for (id, declaration) in plan do
      let query := id.query declaration
      if id == .oldRejected && results.any (fun result => result matches .Falsified _) then
        -- A rejection proof cannot repair a disproved implication. Classification
        -- will report a replayed regression or an inconclusive comparison.
        skipRemaining results.size "comparison disproved"
        break
      if id == .oldRejected && proved results then
        observer.log "Starting: looking for an OLD-accepting replay" "Checking OLD acceptance"
        let witness := replayOldAcceptance c oldProgram newProgram [] convert
        if replayConfirmed witness then
          observer.log "Skipping: old_rejected (OLD acceptance confirmed by native replay)" "  Confirmed by replay"
          if c.equivalence then observer.log "Skipping: new_rejected (both comparisons proved)"
          break
      if id == .newRejected && proved results then
        observer.log "Skipping: new_rejected (both comparisons proved)"
        break
      if let some evidence := queryEvidence c query results then
        observer.log s!"Skipping: {query.name} (derived from {evidence})"
        results := results.push .Valid
        if let some ref := checkedResults then ref.modify (·.push none)
        continue
      let cached := (dispatchResults[results.size]?).join
      let primary ← match cached with
        | some result =>
            observer.log s!"Using dispatch evidence [{query.name}]"
            pure result
        | none => do
            observer.log s!"Starting: {id.description} [{id.name}]"
            observer.reportPhase "preprocessing" (some query.name)
            -- Strict comparisons can retain paused executions. Keep their original
            -- queries and solver naming, and let dispatch reuse its own evidence.
            if id == .preserved && c.bounded && !c.splitDispatch then
              shared ← sharedQueries c programs plan
            let proposition ← match shared id with
              | some goal => pure goal
              | none => queryProposition c query programs
            Solver.runQuery proposition id.name c.timeout (id != .newRejected)
              diagnostics observer c.solverJobs c.solverSeed
      if let some ref := checkedResults then ref.modify (·.push (some primary))
      results := results.push primary
      let summary := if cached.isSome then "" else s!"  {(status primary).capitalize}"
      observer.log s!"Finished: {query.name}: {status primary}" summary
      if c.mode == "validator" && query.sides.size == 2 then
        if let .Falsified model := primary then
          let witness := replayCounterexample c oldProgram newProgram model (query.sides[0]? == some 1) convert
          if replayConfirmed witness then
            skipRemaining results.size "regression confirmed by native replay"
            break
      if (id == .oldRejected || id == .newRejected) && (primary matches .Valid) then
        for ((previousId, previousDecl), i) in (plan.toList.take results.size).zipIdx do
          let previous := previousId.query previousDecl
          if let some evidence := queryEvidence c previous results then
            results := results.set! i .Valid
            if let some ref := checkedResults then ref.modify (fun rows => rows.set! i none)
            observer.log s!"Derived: {previous.name} (from {evidence})"
    -- Minting and withdrawal synthesis use the full rejection query. Spending can
    -- still try its distinct witness subsets after an unsuccessful query.
    if checksLedger c && proved results && oldAcceptanceModel.isNone &&
        (c.spending || c.skipOldRejected) then
      let rejection := queryResult plan results .oldRejected
      unless rejection matches .Valid do
        let bindings := match rejection with
          | .Falsified model => model
          | _ => []
        unless replayConfirmed (replayOldAcceptance c oldProgram newProgram bindings convert) do
          if let some model ← synthesizeOldAcceptance c oldProgram newProgram convert programs diagnostics observer then
            -- A replayed witness refutes universal rejection when that query was enabled.
            if let some oldIndex := queryIndex? plan .oldRejected then
              if oldIndex < results.size then
                results := results.set! oldIndex (.Falsified model)
            return (results, some model)
    return (results, oldAcceptanceModel)
  let (result, _) ← action.run' |>.toIO
    { fileName := "<uplc_equiv>", fileMap := default, maxRecDepth := 0, maxHeartbeats := 0 }
    { env }
  return result

private def functionCheckDescription (c : Config) : String :=
  if c.mapping.isSome then
    if !c.bounded then "function outcome and decoded result equality"
    else if c.equivalence then "equal decoded results or no constant on either side within supplied limits"
    else "NEW preserves OLD's decoded results within supplied limits"
  else if !c.bounded then "function outcome and returned-value equality"
  else if c.equivalence then "bounded constant-or-none observation equality"
  else "OLD constant observations preserved by NEW within supplied limits"

private def classifyFunctionResult (c : Config) (results : Array Blaster.Smt.Result)
    (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (mappedWitness : Option Json) : Json := Id.run do
  let result := results[0]?.getD .Undetermined
  let queryName := functionQueryName c
  let equivalent := if c.bounded then
    if c.equivalence then "bounded_equivalent" else "bounded_preserved"
    else "equivalent"
  let inequivalent := if c.bounded then
    if c.equivalence then "bounded_inequivalent" else "bounded_regression"
    else "inequivalent"
  let details := [("mode", toJson "function"), ("function_check", toJson (if c.bounded then if c.equivalence then "bounded_equivalence" else "bounded_preservation" else "strict")),
    ("check", toJson (functionCheckDescription c)),
    ("input_domain", toJson (inputDomain c)),
    ("budget", c.budgetJson)] ++ c.languageFields ++ c.stepLimitFields
  if c.mapping.isNone && decide (oldProgram = newProgram) then
    return report equivalent "The decoded UPLC programs are identical; their behavior is identical for every input."
      (details ++ [("queries", Json.mkObj [("program_identity", toJson "valid"),
        (queryName, toJson "valid")]),
        ("derived_queries", Json.mkObj [(queryName, toJson "program_identity")]),
        ("verification", toJson "Decoded UPLC program equality; no SMT query required")])
  let details := details ++ [
    ("queries", Json.mkObj [(queryName, toJson (status result))]),
    ("verification", toJson "Blaster SMT result; no reconstructed Lean proof term")]
  match result with
  | .Valid =>
    let explanation := if c.mapping.isSome then
        if c.bounded && !c.equivalence then "NEW preserves OLD’s mapped results within the limits on all inputs admitted by the mapping."
        else "The mapped functions agree on all inputs admitted by the mapping under the selected execution limits."
      else if c.bounded && !c.equivalence then
      "NEW preserves every constant result produced by OLD within the supplied limits; additional NEW results are allowed."
      else if c.bounded then
      "Both functions have equal constant-or-none observations within the supplied limits for every input; this does not establish unrestricted equivalence."
      else "Both functions agree for every input in the declared domain. Matching execution states and remaining resources establish agreement without implying termination."
    return report equivalent explanation details
  | .Falsified model =>
    let witness := mappedWitness.getD (replayCounterexample c oldProgram newProgram model)
    if replayConfirmed witness then
      return report inequivalent (if c.mapping.isSome then "The replayed input violates the mapped function comparison." else if c.bounded then if c.equivalence then "The functions have different bounded observations on a replayed input." else "NEW fails to preserve an OLD constant result within the supplied limits on a replayed input." else "The functions produce different outcomes or returned values on a replayed input.")
        (details ++ [("counterexample", witness)])
    return report "inconclusive" "Function equivalence is unestablished: a limit, unsupported return value, or unreplayed countermodel prevented comparison."
      (details ++ [("diagnostic_counterexample", witness)])
  | .Undetermined => return report "inconclusive" "Function equivalence is unestablished: symbolic reasoning did not finish." details

def classifyFunction (c : Config) (results : Array Blaster.Smt.Result)
    (oldProgram newProgram : PlutusCore.UPLC.Term.Program) : Json :=
  classifyFunctionResult c results oldProgram newProgram none

def classify (c : Config) (results : Array Blaster.Smt.Result)
    (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (domainWitness : Option PlutusCore.Data.Data := none)
    (oldAcceptanceModel : Option (List String) := none)
    (convert : Option ReplayConverter := none) : Json := Id.run do
  if c.newContext.isSome && convert.isNone then
    return report "error" "The context converter is unavailable."
  if c.mode == "function" then return classifyFunction c results oldProgram newProgram
  let plan := queryPlan c
  let names := plan.map (·.1.name)
  let result := queryResult plan results
  let mut ledgerFields := []
  if checksLedger c then
    let domainIssue := fun state message => report "inconclusive" message
      [("domain_status", toJson state), ("input_domain", toJson (inputDomain c))]
    match domainWitness with
      | some raw =>
        if !validLedgerContext c raw then return domainIssue "invalid_witness" "The supplied domain witness fails the ledger model."
        ledgerFields := [("domain_status", toJson "nonempty"),
          ("proof_domain", toJson (if c.minting then "ledger-valid structured minting transactions"
            else if c.withdrawal then "ledger-valid structured reward-withdrawal transactions"
            else if c.mixedLanguages then "ledger-valid shared V2/V3 spending transactions"
            else if c.usesV2 then "ledger-valid structured V2 spending transactions"
            else "ledger-valid structured spending contexts")),
          ("domain_witness", PlutusCore.Data.toDetailedJson raw), ("ledger_validity", auditLedgerContext c raw)]
      | _ => return domainIssue "unestablished" "Could not construct a ledger-valid context witnessing the selected domain; no preservation claim is made."
  let preserved := result .preserved
  let reversePreserved := result .reversePreserved
  let candidates := [(false, result .noRegression), (false, preserved)] ++
    (if c.equivalence then [(true, result .reverseNoRegression), (true, reversePreserved)]
     else [])
  let mut regression : Option Json := none
  let mut diagnostic : Option Json := none
  for (reverse, candidate) in candidates do
    if let .Falsified model := candidate then
      let witness := replayCounterexample c oldProgram newProgram model reverse convert
      if replayConfirmed witness then
        regression := some witness
        break
      if diagnostic.isNone then diagnostic := some witness
  let complete := comparisonsProved c plan results
  let boundedPrefix := if c.bounded then "bounded_" else ""
  let successVerdict := boundedPrefix ++ if c.equivalence then "equivalent" else "preserved"
  let failureVerdict := boundedPrefix ++ if c.equivalence then "inequivalent" else "regression"
  let scope := if c.bounded then "within the supplied step and optional execution-budget limits" else "under the supplied budget"
  let (initialVerdict, initialExplanation) :=
    if regression.isSome then
      if c.equivalence then (failureVerdict, s!"One script accepts an input not accepted by the other {scope}.")
      else (failureVerdict, s!"An input accepted by OLD is not accepted by NEW {scope}.")
    else if diagnostic.isSome then
      ("inconclusive", "The symbolic countermodel could not be replayed as a ledger-valid acceptance regression.")
    else if complete then
      if c.equivalence then (successVerdict, s!"Both scripts accept the same inputs in the declared domain {scope}.")
      else (successVerdict, s!"NEW accepts every input accepted by OLD in the declared domain {scope}.")
    else ("inconclusive", "Acceptance preservation is unestablished: analysis or symbolic reasoning did not finish.")
  let mut verdict := initialVerdict
  let mut explanation := initialExplanation
  let mut acceptanceFields := []
  let (cpu, memory) := c.budget.getD (0, 0)
  if complete && regression.isNone && diagnostic.isNone then
    match result .oldRejected with
    | .Valid =>
      verdict := "vacuously_" ++ successVerdict
      explanation := s!"OLD accepts no input in the declared domain {scope}; preservation is vacuous."
      let costs := PlutusCore.UPLC.CekMachine.semVarToCosts (Acceptance.semanticsVariant (c.isV3 0))
      let startup := costs.startupCost
      let budget : PlutusCore.UPLC.ExBudget.ExBudget := ⟨⟨cpu⟩, ⟨memory⟩⟩
      let belowStartup := c.budget.isSome && !budget.canAfford startup
      -- Every supported domain supplies at least one argument, hence its initial
      -- term is an application, independent of the script and input values.
      let belowFirstStep := c.budget.isSome && !budget.canAfford (startup + costs.stepCostApply)
      if belowStartup then
        explanation := "The supplied budget cannot cover OLD startup. Preservation is vacuous."
      else if belowFirstStep then
        explanation := "The supplied budget covers OLD startup but cannot cover its first application step. Preservation is vacuous."
      acceptanceFields := [("old_acceptance_status", toJson "rejected_everywhere"),
        ("vacuity_reason", toJson (if belowStartup then "startup_budget_exhausted"
          else if belowFirstStep then "initial_step_budget_exhausted"
          else if c.bounded then "old_rejects_bounded_domain" else "old_rejects_domain"))]
    | rejectionResult =>
      let model := match rejectionResult with
        | .Falsified model => model
        | _ => oldAcceptanceModel.getD []
      let witness := replayOldAcceptance c oldProgram newProgram model convert
      if replayConfirmed witness then
        if c.newContext.isSome then
          let newAccepts := (witness.getObjVal? "new").toOption.bind fun outcome =>
            (outcome.getObjValAs? Bool "accepts").toOption
          if newAccepts == some false then
            verdict := "error"
            explanation := "Native replay with the context converter contradicts symbolic acceptance preservation."
        acceptanceFields := [("old_acceptance_status", toJson "accepted"),
          ("old_acceptance_witness", witness)]
      else
        verdict := "inconclusive"
        explanation := s!"Preservation was proved, but no input accepted by OLD could be established in the declared domain {scope}."
        acceptanceFields := [("old_acceptance_status", toJson "unestablished"),
          ("inconclusive_reason", toJson "old_acceptance_unestablished"),
          ("diagnostic_old_acceptance", witness)]
  let details := [
    ("mode", toJson "validator"),
    ("purpose", toJson c.purpose),
    ("check", toJson (if c.equivalence then "acceptance preservation in both directions" else "old acceptance implies new acceptance")),
    ("budget", c.budgetJson)] ++
    c.languageFields ++ c.stepLimitFields ++
    [("context_limits", Json.mkObj [
      ("inputs_min", toJson (0 : Nat)), ("inputs_max", toJson c.maxInputs),
      ("outputs_min", toJson (0 : Nat)), ("outputs_max", toJson c.maxOutputs),
      ("signers_max", toJson c.maxSigners),
      ("earlier_spending_redeemers_max", toJson c.maxEarlierSpendingRedeemers), ("integer_bits", Json.null),
      ("inspected_byte_string_bytes", Json.null),
      ("value_policy_entries", toJson (2 : Nat)), ("tokens_per_policy", toJson (1 : Nat)),
      ("script_purpose", toJson (if c.minting then "minting" else if c.withdrawal then "withdrawal" else "spending")),
      ("validity_range", toJson "arbitrary Data")])] ++
    (if c.budget.isSome then
      let costModel := fun side => if c.isV3 side then "bundled post-Conway E" else "bundled post-Conway D"
      [("cost_model", toJson (if c.mixedLanguages then s!"OLD {costModel 0}, NEW {costModel 1}" else costModel 0))]
     else [("execution", toJson "uncosted")])
  let counterexample := match regression with
    | some witness => [("counterexample", witness)]
    | none => diagnostic.toList.map fun witness => ("diagnostic_counterexample", witness)
  let derivations := plan.toList.filterMap fun (id, declaration) =>
    let evidence := (queryEvidence c (id.query declaration) results).orElse fun _ =>
      boundedPreservationEvidence c result id
    evidence.map fun source => (id.name, toJson source)
  let provenance := if derivations.isEmpty then [] else [("derived_queries", Json.mkObj derivations)]
  return report verdict explanation ([("input_domain", toJson (inputDomain c))] ++ details ++ ledgerFields ++ acceptanceFields ++ [
    ("queries", Json.mkObj (names.toList.zip (results.toList.map (toJson ∘ status)))),
    ("verification", toJson "Blaster SMT result; no reconstructed Lean proof term")] ++ provenance ++ counterexample)

private partial def closedTerm (depth : Nat) : PlutusCore.UPLC.Term.Term → Bool
  | .Var index => index < depth
  | .Lam body => closedTerm (depth + 1) body
  | .Delay body | .Force body => closedTerm depth body
  | .Apply fn arg => closedTerm depth fn && closedTerm depth arg
  | .Constr _ fields => fields.all (closedTerm depth)
  | .Case scrutinee branches => closedTerm depth scrutinee && branches.all (closedTerm depth)
  | .Const _ | .Builtin _ | .Error => true

/-- The bundled D/E cost models target Van Rossem (protocol version 11).
    Both V2 and V3 support closed UPLC 1.0.0 and 1.1.0 programs in that era. -/
private def validateValidatorProgram (side language : String) :
    PlutusCore.UPLC.Term.Program → Except String Unit
  | .Program (.Version 1 0 0) body | .Program (.Version 1 1 0) body => do
    unless closedTerm 0 body do throw s!"{side} contains a free variable in its UPLC term."
  | .Program (.Version major minor patch) _ =>
    .error s!"{side} uses UPLC {major}.{minor}.{patch}, which is unsupported for {language} at protocol version 11. Expected UPLC 1.0.0 or 1.1.0."

private def replayConvertedArguments (env : Environment) (c : Config) (spec : LeanDeclaration)
    (args : List PlutusCore.UPLC.Term.Term) : Except String (Option (List PlutusCore.UPLC.Term.Term)) := do
  let [.Const (.Data raw)] := args | return none
  let some converted ← MappingReplay.context env spec raw | return none
  return Context.convertedArguments c.purpose (c.isV3 1) id (Queries.contextArgs converted)

private def replayMapped (c : Config) (spec : LeanDeclaration) (old new : PlutusCore.UPLC.Term.Program)
    (model : List String) : MetaM Json := do
  let kinds ← ofExcept (FunctionInput.parse c.inputs)
  let diagnostic := fun (reason : String) witness => Json.mkObj
    ([("replayed", toJson false), ("model", toJson (model.map String.trim)), ("reason", toJson reason)] ++ witness)
  let mut reason := "No admitted input reproduced the mapped difference."
  let mut firstWitness := []
  let mut decodeFailure := none
  for values in FunctionInput.candidates kinds model do
    try
      let input ← FunctionInput.concreteInput kinds values
      let some (left, right) ← MappingReplay.arguments spec input | continue
      let oldArgs := left.map PlutusCore.UPLC.Term.Term.Const
      let newArgs := right.map PlutusCore.UPLC.Term.Term.Const
      let a := executeSide c 0 old oldArgs
      let b := executeSide c 1 new newArgs
      let witness := replayFields c (FunctionInput.arguments values).2 "function_outcomes"
        oldArgs (some newArgs) a (some b)
      if firstWitness.isEmpty then firstWitness := witness
      let mut fields := []
      match Function.observation a, Function.observation b with
      | some l, some r =>
        try
          let some difference ← MappingReplay.difference spec input l r | continue
          fields := [("mapped_results", difference)]
        catch e =>
          -- Keep the error with its own input, even if replay tries defaults next.
          if decodeFailure.isNone then
            decodeFailure := some (diagnostic (← e.toMessageData.toString) witness)
          continue
      | _, _ =>
        unless Mapping.otherOutcomes c.bounded c.equivalence a b == some false do continue
      return Json.mkObj ([("replayed", toJson true)] ++ fields ++ witness)
    catch e => if firstWitness.isEmpty then reason ← e.toMessageData.toString
  return decodeFailure.getD (diagnostic reason firstWitness)

/-- Check two decoded programs. Observers are optional; library checks are silent
    by default. inspectQueries can export or inspect the initial and checked plan. -/
def check (c : Config) (oldProgram newProgram : PlutusCore.UPLC.Term.Program)
    (observer : Solver.Observer := {})
    (inspectQueries : Environment → Array (Option Blaster.Smt.Result) → IO Unit := fun _ _ => pure ()) : IO Json := do
  IO.ofExcept c.validate
  if checksLedger c then
    IO.ofExcept (validateValidatorProgram "OLD" (c.languageFor 0) oldProgram)
    IO.ofExcept (validateValidatorProgram "NEW" (c.languageFor 1) newProgram)
  observer.reportPhase "preprocessing"
  if c.mode == "function" && c.mapping.isNone && decide (oldProgram = newProgram) then
    observer.log "Finished: program_identity: identical decoded UPLC programs" "Decoded programs are identical"
    return classifyFunction c #[] oldProgram newProgram
  observer.reportPhase "validation"
  if checksLedger c then observer.log "Starting: constructing a ledger-model-valid domain witness" "Checking for a ledger-valid input"
  let domainWitness := if checksLedger c then nativeDomainWitness c else none
  if checksLedger c && domainWitness.isNone then
    return report "inconclusive" "Could not construct a ledger-valid context witnessing the selected domain; no preservation claim is made."
      ([("domain_status", toJson "unestablished"), ("input_domain", toJson (inputDomain c))] ++
        c.languageFields)
  if checksLedger c then observer.log "Finished: ledger-model-valid domain witness constructed"
  -- Resolve dependencies when the checker is used outside Lake or the repository.
  observer.log "Starting: preparing symbolic checker" "Preparing symbolic checker"
  observer.reportPhase "preprocessing"
  initSearchPath toolchainRoot (moduleSearchPath.map FilePath.mk)
  let imports : Array Import := #[`Equivalence.FunctionInput, `Equivalence.Queries, `Equivalence.ValidContext,
    `Equivalence.Dispatch.Partition, `Blaster]
  let imports := if let some conversion := c.leanDeclaration then
    imports.push { module := conversion.module, importAll := true, isMeta := true }
    else imports
  let env ← importModules imports {} (loadExts := true)
  if let some spec := c.leanDeclaration then
    MappingReplay.run env (MappingReplay.validate spec (c.mapping.map fun _ => c.inputs))
  let convert := c.newContext.map (replayConvertedArguments env c)
  inspectQueries env #[]
  let checkedResults ← IO.mkRef #[]
  let diagnostics ← IO.mkRef #[]
  if c.skipOldRejected then observer.log "Skipping: old_rejected (--skip-old-rejected)"
  let dispatchInfo ← IO.mkRef Json.null
  let (results, oldAcceptanceModel) ←
    solve env c oldProgram newProgram (some checkedResults) (some diagnostics) observer (some dispatchInfo) convert
  inspectQueries env (← checkedResults.get)
  observer.log "Starting: validating replay witnesses and classifying results"
    (if results.any (· matches .Falsified _) then "Replaying witnesses and checking results" else "Checking results")
  observer.reportPhase "validation"
  let result ← match c.mapping, (results[0]? : Option Blaster.Smt.Result) with
    | some spec, some (.Falsified model) => do
      let witness ← MappingReplay.run env (replayMapped c spec oldProgram newProgram model)
      pure (classifyFunctionResult c results oldProgram newProgram (some witness))
    | _, _ => pure (classify c results oldProgram newProgram domainWitness oldAcceptanceModel convert)
  let dispatch ← dispatchInfo.get
  let result := if c.splitDispatch then result.setObjVal! "dispatch" dispatch else result
  let nativeProbe := ((dispatch.getObjVal? "winning_case").toOption.bind fun winner =>
    (winner.getObjValAs? Bool "native_probe").toOption).getD false
  let result := if nativeProbe then result.setObjVal! "verification"
    (toJson "Native replay of an automatically discovered dispatch case; no reconstructed Lean proof term") else result
  let diagnostics ← diagnostics.get
  return if diagnostics.isEmpty then result else
    result.setObjVal! "query_diagnostics" (Json.mkObj diagnostics.toList)

end Equivalence.Checker
