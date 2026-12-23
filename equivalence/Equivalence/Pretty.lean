import Lean

/-! Human-readable views of checker reports. JSON remains the machine interface.
Named context fields follow the V3 ScriptContext/TxInfo encoding; opaque payloads
retain their exact textual Plutus Data representation. -/

namespace Equivalence.Pretty
open Lean

private def field (value : Json) (name : String) : Option Json :=
  (value.getObjVal? name).toOption

private def array (value : Json) (name : String) : Option (Array Json) :=
  (value.getObjValAs? (Array Json) name).toOption

private def integer (value : Json) : Option Int :=
  (value.getObjValAs? Int "int").toOption

private def bytes (value : Json) : Option String :=
  (value.getObjValAs? String "bytes").toOption

private def constructor (value : Json) : Option (Int × Array Json) := do
  return (← (value.getObjValAs? Int "constructor").toOption, ← array value "fields")

/-- Exact raw payload syntax, also accepted by the CLI's explicit Data parser. -/
partial def dataText (value : Json) : Option String := do
  if let some n := integer value then return s!"I {n}"
  if let some hex := bytes value then return s!"B #{hex}"
  if let some (tag, fields) := constructor value then
    return s!"Constr {tag} [{String.intercalate ", " (← fields.toList.mapM dataText)}]"
  if let some items := array value "list" then
    return s!"List [{String.intercalate ", " (← items.toList.mapM dataText)}]"
  if let some entries := array value "map" then
    let pairs ← entries.toList.mapM fun entry => do
      return s!"({← dataText (← field entry "k")}, {← dataText (← field entry "v")})"
    return s!"Map [{String.intercalate ", " pairs}]"
  none

private def raw (value : Json) : String := (dataText value).getD value.compress

private def groupedNat (n : Nat) : String := Id.run do
  let mut parts := []
  let mut rest := n
  while rest ≥ 1000 do
    let digits := toString (rest % 1000)
    parts := (String.mk (List.replicate (3 - digits.length) '0') ++ digits) :: parts
    rest := rest / 1000
  return String.intercalate "," (toString rest :: parts)

private def grouped (n : Int) : String :=
  (if n < 0 then "-" else "") ++ groupedNat n.natAbs

private def lovelace (n : Int) : String :=
  let fraction := toString (n.natAbs % 1000000)
  let ada := (if n < 0 then "-" else "") ++ toString (n.natAbs / 1000000) ++ "." ++
    String.mk (List.replicate (6 - fraction.length) '0') ++ fraction
  s!"{grouped n} lovelace ({ada} ADA)"

private def reference (value : Json) : Option String := do
  let (0, fields) ← constructor value | none
  unless fields.size == 2 do none
  let hash ← bytes fields[0]!
  let index ← integer fields[1]!
  return s!"{if hash.isEmpty then "(empty tx id)" else hash}#{index}"

private def credential (value : Json) : Option String := do
  let (tag, fields) ← constructor value
  unless fields.size == 1 do none
  let hash ← bytes fields[0]!
  let kind ← if tag == 0 then some "pubkey" else if tag == 1 then some "script" else none
  return s!"{kind} #{hash}"

private def address (value : Json) : String := ((do
  let (0, fields) ← constructor value | none
  unless fields.size == 2 do none
  let payment ← credential fields[0]!
  let (tag, stake) ← constructor fields[1]!
  if tag == 1 && stake.isEmpty then return payment ++ "; stake: none"
  if tag == 0 && stake.size == 1 then return payment ++ "; stake: " ++ raw stake[0]!
  none) : Option String).getD (raw value)

private def valueText (value : Json) : String := ((do
  let policies ← array value "map"
  let groups ← policies.toList.mapM fun policy => do
    let id ← bytes (← field policy "k")
    let tokens ← array (← field policy "v") "map"
    tokens.toList.mapM fun token => do
      let name ← bytes (← field token "k")
      let quantity ← integer (← field token "v")
      return if id.isEmpty && name.isEmpty then lovelace quantity
        else s!"{grouped quantity} token #{id}.#{name}"
  let entries := groups.flatten
  return if entries.isEmpty then "empty" else String.intercalate "; " entries) : Option String).getD (raw value)

private def datumText (value : Json) : String :=
  match constructor value with
  | some (0, #[]) => "none"
  | some (1, #[hash]) => "hash " ++ raw hash
  | some (2, #[datum]) => "inline " ++ raw datum
  | _ => raw value

private def optionalData (value : Json) : String :=
  match constructor value with
  | some (1, #[]) => "none"
  | some (0, #[payload]) => raw payload
  | _ => raw value

private def bound (value : Json) : Option (String × Bool) := do
  let (0, fields) ← constructor value | none
  unless fields.size == 2 do none
  let (extended, payload) ← constructor fields[0]!
  let text ← match extended, payload with
    | 0, #[] => some "-∞"
    | 1, #[n] => (integer n).map grouped
    | 2, #[] => some "+∞"
    | _, _ => none
  let (closure, #[]) ← constructor fields[1]! | none
  unless closure == 0 || closure == 1 do none
  return (text, closure == 1)

private def interval (value : Json) : String := ((do
  let (0, fields) ← constructor value | none
  unless fields.size == 2 do none
  let (lower, closedLower) ← bound fields[0]!
  let (upper, closedUpper) ← bound fields[1]!
  return (if closedLower then "[" else "(") ++ lower ++ ", " ++ upper ++
    (if closedUpper then "]" else ")")) : Option String).getD (raw value)

private def outputLines (value : Json) (indent : String) : List String :=
  match constructor value with
  | some (0, #[addr, amount, datum, script]) => [
      indent ++ "Address: " ++ address addr,
      indent ++ "Value: " ++ valueText amount,
      indent ++ "Datum: " ++ datumText datum,
      indent ++ "Reference script: " ++ optionalData script]
  | _ => [indent ++ raw value]

private def inputLines (value : Json) (indent : String) (own : Option String) : List String :=
  match constructor value with
  | some (0, #[ref, output]) =>
    let label := (reference ref).getD (raw ref)
    (indent ++ "Reference: " ++ label ++ (if own == some label then " (spending input)" else "")) ::
      outputLines output indent
  | _ => [indent ++ raw value]

private def collection (label : String) (value : Json) (render : Json → List String) : List String :=
  match array value "list" with
  | some #[] => ["  " ++ label ++ ": none"]
  | some items => ("  " ++ label ++ ":") :: items.toList.zipIdx.flatMap fun (item, i) =>
      (s!"    [{i}]") :: render item
  | none => ["  " ++ label ++ ": " ++ raw value]

/-- Render every TxInfo field with ledger names, keeping hashes and payloads intact. -/
def context (value : Json) : Option (List String) := do
  let (0, #[tx, redeemer, info]) ← constructor value | none
  let (0, fields) ← constructor tx | none
  unless fields.size == 16 do none
  let (own, purpose) ← match constructor info with
    | some (1, #[ref, datum]) =>
      let own := reference ref
      some (own, ["  Spending input: " ++ own.getD (raw ref), "  Datum: " ++ optionalData datum])
    | some (0, #[symbol]) => some (none, ["  Minting policy: " ++ raw symbol])
    | some (2, #[cred]) =>
      some (none, ["  Withdrawal credential: " ++ (credential cred).getD (raw cred)])
    | _ => none
  let hash := (bytes fields[11]!).map ("#" ++ ·) |>.getD (raw fields[11]!)
  let fee := (integer fields[3]!).map lovelace |>.getD (raw fields[3]!)
  let mut lines := ["  Context:"] ++ purpose ++ [
    "  Redeemer: " ++ raw redeemer,
    "  Transaction id: " ++ hash, "  Fee: " ++ fee, "  Validity range (POSIX ms): " ++ interval fields[7]!]
  lines := lines ++ collection "Inputs" fields[0]! (fun input => inputLines input "      " own)
  lines := lines ++ collection "Reference inputs" fields[1]! (fun input => inputLines input "      " none)
  lines := lines ++ collection "Outputs" fields[2]! (fun output => outputLines output "      ")
  let signers := (array fields[8]! "list").map fun items =>
    if items.isEmpty then "none" else String.intercalate ", " (items.toList.map raw)
  lines := lines ++ ["  Signers: " ++ signers.getD (raw fields[8]!), "  Mint: " ++ valueText fields[4]!]
  lines := lines ++ ["  Other transaction fields:"]
  for (label, index) in [("Certificates", 5), ("Withdrawals", 6), ("Redeemers", 9),
      ("Datums", 10), ("Votes", 12), ("Proposals", 13), ("Treasury", 14), ("Donation", 15)] do
    lines := lines ++ ["    " ++ label ++ ": " ++ raw fields[index]!]
  return lines.head! :: lines.tail.map ("  " ++ ·)

private def outcomeText (value : Json) : String :=
  match (value.getObjValAs? String "kind").toOption with
    | some "error" => "error"
    | some "invalid_context" => "converted context failed validation, validator skipped"
    | some "budget_exhausted" => "budget exhausted"
    | some "unfinished" => "step limit reached"
    | some other => other
    | none => ""

private def withCost (value : Json) (description : String) : String := Id.run do
  let mut text := description
  for (key, label) in [("spent_cpu", "CPU"), ("spent_memory", "memory")] do
    if let .ok n := value.getObjValAs? Nat key then text := text ++ s!"; {label}: {groupedNat n}"
  return text

private def resultText (value : Json) : String :=
  let accepts := (value.getObjValAs? Bool "accepts").toOption
  let result := field value "result"
  let payload := result.map (fun r =>
    let kind := (r.getObjValAs? String "kind").toOption.getD "value"
    (field r "value").map (fun n => kind ++ " " ++ n.compress) |>.getD kind)
  let description := payload.getD (outcomeText value)
  let status := match accepts with
    | some true => "accepts"
    | some false => "rejects"
    | none => "outcome"
  withCost value (status ++ (if description.isEmpty then "" else " (" ++ description ++ ")"))

private def mappedText (value : Json) : String := Id.run do
  let .ok kind := value.getObjValAs? String "kind" | return raw value
  if kind == "unit" then return "()"
  let some payload := field value "value" | return raw value
  -- Keep text quoted so "#ff" remains distinct from the byte #ff.
  if kind == "bytestring" || kind == "other" || kind == "pair" || kind == "list" then
    if let .ok text := payload.getStr? then return text
  return raw payload

private def mappedLines (witness input arguments : Json) : List String := Id.run do
  let shared := match input.getArr? with
    | .ok xs => "(" ++ String.intercalate ", " (xs.toList.map raw) ++ ")"
    | .error _ => raw input
  let mut lines := ["  Input: " ++ shared]
  for name in ["old", "new"] do
    lines := lines ++ ["", "  " ++ name.toUpper ++ ":"]
    if let some args := array arguments name then
      lines := lines ++ ["    Arguments: [" ++ String.intercalate ", " (args.toList.map mappedText) ++ "]"]
    if let some outcome := field witness name then
      let result := ((field outcome "result").map mappedText).getD (outcomeText outcome)
      lines := lines ++ ["    Result: " ++ withCost outcome result]
    if let some mapped := (field witness "mapped_results").bind (field · name) then
      lines := lines ++ ["    Mapped result: " ++ mappedText mapped]
  return lines

/-- Only validator inputs are interpreted as contexts. -/
def counterexample (validator : Bool) (witness : Json) : String := Id.run do
  if !validator then
    if let some input := field witness "input" then
      if let some arguments := field witness "arguments" then
        return String.intercalate "\n" ("Counterexample:" :: mappedLines witness input arguments)
  let mut lines := ["Counterexample:"]
  if validator then
    if let .ok direction := witness.getObjValAs? String "direction" then
      lines := lines ++ ["  Direction: " ++ (if direction == "old_to_new" then "OLD → NEW"
        else if direction == "new_to_old" then "NEW → OLD" else direction)]
  for name in ["old", "new"] do
    if let some result := field witness name then
      lines := lines ++ ["  " ++ name.toUpper ++ ": " ++ resultText result]
  if let .ok replayed := witness.getObjValAs? Bool "replayed" then
    lines := lines ++ ["  Replay: " ++ if replayed then "confirmed" else "unconfirmed"]
  if let some validity := field witness "ledger_validity" then
    if let .ok valid := validity.getObjValAs? Bool "valid" then
      let label := if (field witness "new_context_valid").isSome then "Shared context ledger validation"
        else "Ledger validation"
      lines := lines ++ ["  " ++ label ++ ": " ++ if valid then "valid (ledger model)" else "invalid"]
  if let some input := field witness "input" then
    if validator then
      if let some rendered := context input then
        return String.intercalate "\n" (lines ++ rendered)
    if let some datum := field input "datum" then
      lines := lines ++ ["  Datum: " ++ raw datum]
      if let some redeemer := field input "redeemer" then lines := lines ++ ["  Redeemer: " ++ raw redeemer]
      if let some ctx := field input "context" then lines := lines ++ ["  Context (Data): " ++ raw ctx]
    else lines := lines ++ ["  Input: " ++ raw input]
  else lines := lines ++ ["  Details: " ++ witness.pretty]
  return String.intercalate "\n" lines

def duration (ms : Nat) : String :=
  let fraction := toString (ms % 1000)
  let padding := String.mk (List.replicate (3 - fraction.length) '0')
  s!"{ms / 1000}.{padding}{fraction}s"

private def queryLabels := [
  ("program_identity", "Program identity"),
  ("bounded_function_preserved", "Bounded function preservation"),
  ("bounded_function_equivalent", "Bounded function equivalence"),
  ("function_equivalent", "Function equivalence"),
  ("reverse_acceptance_preserved", "NEW → OLD preservation"),
  ("acceptance_preserved", "OLD → NEW preservation"),
  ("reverse_no_acceptance_regression", "No NEW → OLD regression"),
  ("no_acceptance_regression", "No OLD → NEW regression"),
  ("old_rejected", "OLD rejects every input"),
  ("new_rejected", "NEW rejects every input"),
  ("old_acceptance_witness_search", "OLD acceptance search")]

private def queryLabel (name : String) : String :=
  let base := if name.endsWith "_continuing" then name.dropRight "_continuing".length else name
  (queryLabels.find? fun (key, _) => base == key || base.endsWith ("_" ++ key)).map Prod.snd
    |>.getD (name.replace "_" " ")

/-- The supervisor tracks all phases for timeouts, including those already
    described by a progress message from the checker. -/
def phaseLines (phase : String) (query : Option String) : List String :=
  match phase, query with
  | "preprocessing", some "old_acceptance_witness_search" => ["  Preprocessing"]
  | "preprocessing", some name =>
    let label := queryLabel name
    let heading := if name.endsWith "_rejected" then "Checking whether " ++ label
      else if label.startsWith "No " then "Checking for " ++ label.drop 3
      else if label.startsWith "Bounded function" || label.startsWith "Function" then "Checking " ++ label.toLower
      else "Checking " ++ label
    [heading, "  Preprocessing"]
  | "translation", _ => ["  Translating to SMT"]
  | "z3", _ => ["  Z3 solving"]
  | _, _ => []

private def str (obj : Json) (key : String) (fallback := "") : String :=
  (obj.getObjValAs? String key).toOption.getD fallback

private def count (obj : Json) (key : String) : Nat :=
  (obj.getObjValAs? Nat key).toOption.getD 0

private def comparisonLines (r : Json) : List String := Id.run do
  let some _ := field r "mode" | return []
  let lang := fun key => (str r key).replace "PlutusV" "Plutus V"
  let languages := if (field r "language").isSome then lang "language"
    else s!"OLD {lang "language_old"}, NEW {lang "language_new"}"
  let mode := if str r "mode" == "validator" then
      if str r "purpose" == "spend" then "Spending validator"
      else if str r "purpose" == "mint" then "Minting policy" else "Withdrawal validator"
    else "Function"
  let check := match str r "check" with
    | "old acceptance implies new acceptance" => "OLD → NEW preservation"
    | "acceptance preservation in both directions" => "Equivalence in both directions"
    | other => other.capitalize
  let mut lines := ["", "Comparison:", s!"  {mode} · {languages}", "  Check: " ++ check]
  let steps := groupedNat (count r "steps")
  let bounded := str r "step_limit_kind" == "execution_bound"
  lines := lines ++ [if bounded then s!"  Execution step bound: {steps}"
    else s!"  Analysis step limit: {steps} (exhaustion alone is inconclusive)"]
  if let some budget := field r "budget" then
    if budget != Json.null then
      lines := lines ++ [s!"  Budget: {groupedNat (count budget "cpu")} CPU, {groupedNat (count budget "memory")} memory"]
    else lines := lines ++ ["  Execution: uncosted"]
  if let .ok model := r.getObjValAs? String "cost_model" then
    lines := lines ++ ["  Cost model: " ++ model]
  return lines

private def domainLines (r : Json) (verbose : Bool) : List String := Id.run do
  let .ok domain := r.getObjValAs? String "input_domain" | return []
  let some limits := field r "context_limits" | return ["", "Input domain:", "  " ++ domain]
  let range := fun key => if count limits key == 0 then "0" else s!"0–{count limits key}"
  let fixed := fun key fallback => (field r key).map raw |>.getD fallback
  let mut lines := ["", "Input domain:", "  Model: " ++ str r "proof_domain",
    s!"  Inputs: {range "inputs_max"}   Outputs: {range "outputs_max"}   Signers: {range "signers_max"}"]
  if str r "purpose" == "spend" then
    lines := lines ++ ["  Datum: " ++ fixed "fixed_datum" "present, arbitrary Data",
      "  Earlier spending redeemers: " ++ range "earlier_spending_redeemers_max"]
  else if str r "purpose" == "mint" then
    lines := lines ++ ["  One token name with a nonzero mint or burn quantity"]
  else lines := lines ++ ["  One script withdrawal of zero or more lovelace"]
  lines := lines ++ ["  Redeemer: " ++ fixed "fixed_redeemer" "arbitrary Data"]
  if let some conversion := field r "new_context_conversion" then
    lines := lines ++ [s!"  NEW context: {str conversion "declaration"} (invalid contexts reject)"]
  if verbose then
    lines := lines ++ ["  Full restrictions:"] ++ (domain.splitOn "; ").map ("    " ++ ·)
  else lines := lines ++ ["  Additional transaction restrictions apply. See --verbose for the full domain."]
  return lines

private def dispatchLines (dispatch : Json) : List String := Id.run do
  let some cases := array dispatch "cases" | return []
  let winner := (field dispatch "winning_case").filter (· != Json.null)
  let mut lines := ["", "Dispatch:"]
  if let some search := array dispatch "search_cases" then
    lines := lines ++ [s!"  Search cases tried: {search.size}",
      s!"  Partition cases tried: {cases.size} of {count dispatch "partition_cases"}"]
    if str dispatch "proof_fallback" == "original full domain" then
      lines := lines ++ ["  Partition proof incomplete. Remaining checks used the full domain."]
    else if winner.isNone then lines := lines ++ ["  Partition covered the full domain."]
  else lines := lines ++ [s!"  Search cases tried: {cases.size}"]
  if let some w := winner then
    let fields := ["input", "datum", "redeemer"].filterMap fun name =>
      (w.getObjValAs? String name).toOption.map fun value => s!"{name}={value}"
    let description := if fields.isEmpty then s!"case {count w "id" + 1}" else String.intercalate ", " fields
    lines := lines ++ ["  Winning case: " ++ description]
    for condition in (w.getObjValAs? (List String) "exclusions").toOption.getD [] do
      lines := lines ++ ["    " ++ condition]
  return lines

private def verificationLines (r : Json) (verbose : Bool) : List String := Id.run do
  let some queries := field r "queries" | return []
  let derived := (field r "derived_queries").getD Json.null
  let mut lines := ["", "Verification:"]
  for (key, label) in queryLabels do
    let .ok status := queries.getObjValAs? String key | continue
    let name := if verbose then key else label
    -- Replay can settle rejection even when the direct query timed out.
    -- The acceptance line below already states the evidence in positive terms.
    if key == "old_rejected" && status == "falsified" && str r "old_acceptance_status" == "accepted" then
      if verbose then lines := lines ++ ["  old_rejected: refuted by native replay"]
      continue
    if let .ok source := derived.getObjValAs? String key then
      if !verbose && (source == "program_identity" || key.endsWith "no_acceptance_regression") then continue
      let sourceLabel := if verbose then source else "“" ++ queryLabel source ++ "”"
      let original := if verbose && status != "valid" then s!" (direct query: {status})" else ""
      lines := lines ++ [s!"  {name}: derived from {sourceLabel}{original}"]
    else
      let result := if status == "valid" then "proved" else status
      lines := lines ++ [s!"  {name}: {result}"]
  match str r "old_acceptance_status" with
  | "accepted" => lines := lines ++ ["  OLD acceptance: confirmed by native replay (input available with --json)"]
  | "unestablished" => lines := lines ++ ["  OLD acceptance: unconfirmed"]
  | _ => pure ()
  if let .ok method := r.getObjValAs? String "verification" then
    lines := lines ++ ["  Method: " ++ method.replace "; no reconstructed Lean proof term" " (no proof reconstruction)"]
  if verbose && (field queries "program_identity").isNone then
    lines := lines ++ [s!"  Solver workers: {count r "solver_workers"}   Initial seed: {count r "solver_seed"}"]
  return lines

private def diagnosticLines (r : Json) (verbose : Bool) : List String := Id.run do
  let some diagnostics := field r "query_diagnostics" | return []
  let .ok entries := diagnostics.getObj? | return []
  let mut lines := []
  for (name, d) in entries.toList do
    let limit := count d "limit_seconds"
    let label :=
      if name == "old_rejected" && str r "old_acceptance_status" == "accepted" then
        if verbose then "old_rejected (direct query)" else "Initial OLD rejection query"
      else if verbose then name
      else (if name.startsWith "dispatch_" then "Dispatch · " else "") ++ queryLabel name
    let message := match str d "status" with
      | "case_timeout" => s!"case stopped after {limit}s during {str d "phase"}"
      | "timeout" => s!"Z3 timed out after {limit}s"
      | "valid" | "falsified" =>
        let seed := (d.getObjValAs? Nat "winner_seed").toOption.map toString |>.getD "default"
        if verbose then s!"Z3 portfolio finished with seed {seed}" else ""
      | _ => s!"Z3 returned unknown ({str d "reason" "unknown"})"
    unless message.isEmpty do lines := lines ++ [s!"  {label}: {message}"]
  return if lines.isEmpty then [] else ["", "Query diagnostics:"] ++ lines

def reportText (r : Json) (verbose : Bool) (elapsed : Nat) : String := Id.run do
  let verdict := str r "verdict" "error"
  let title := match verdict with
    | "vacuously_bounded_preserved" => "Vacuously preserved (bounded)"
    | "vacuously_bounded_equivalent" => "Vacuously equivalent (bounded)"
    | "bounded_preserved" => "Preserved (bounded)"
    | "bounded_equivalent" => "Equivalent (bounded)"
    | "bounded_inequivalent" => "Inequivalent (bounded)"
    | "bounded_regression" => "Regression (bounded)"
    | other => (other.replace "_" " ").capitalize
  let mut explanation := str r "explanation"
  if !verbose then
    if let some timeout := field r "timeout" then
      let query := str timeout "query"
      unless query.isEmpty do explanation := explanation.replace ("[" ++ query ++ "]") ("(" ++ queryLabel query ++ ")")
  let mut lines := ["Result: " ++ title, "  " ++ explanation]
  if let some witness := field r "counterexample" then
    lines := lines ++ ["", counterexample (str r "mode" == "validator") witness]
  for (key, heading) in [("diagnostic_counterexample", "Unconfirmed replay:"),
      ("diagnostic_old_acceptance", "Unconfirmed OLD acceptance:")] do
    let some diagnostic := field r key | continue
    lines := lines ++ ["", heading, "  " ++ str diagnostic "reason" "Replay did not confirm the model."]
    if let some input := field diagnostic "input" then
      if let some args := field diagnostic "arguments" then
        lines := lines ++ mappedLines diagnostic input args
    if verbose then
      for binding in (diagnostic.getObjValAs? (List String) "model").toOption.getD [] do
        lines := lines ++ ["  " ++ binding]
  lines := lines ++ comparisonLines r ++ domainLines r verbose ++ verificationLines r verbose
  if let some dispatch := field r "dispatch" then lines := lines ++ dispatchLines dispatch
  lines := lines ++ diagnosticLines r verbose ++ ["", "Elapsed: " ++ duration elapsed]
  return String.intercalate "\n" lines

end Equivalence.Pretty
