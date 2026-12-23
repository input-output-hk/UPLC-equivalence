import Equivalence.Context
import Equivalence.FunctionInput
import Equivalence.Mapping

/-! Load user definitions for both kinds of mapping. Reduce concrete applications
    with the kernel so replay uses the same definitions as the symbolic query. -/

namespace Equivalence.Checker

open Lean
open PlutusCore.UPLC.Term (Const)

structure LeanDeclaration where
  module : Name
  declaration : Name
  deriving ToJson, FromJson

namespace MappingReplay

def run (env : Environment) (action : MetaM α) : IO α := do
  let (result, _) ← action.run' |>.toIO { fileName := "<mapping>", fileMap := default } { env }
  pure result

private def computationalConstants (value : Expr) : MetaM (Array Name) := do
  let collect : StateT (Array Name) MetaM Unit := Meta.forEachExpr' value fun expression => do
    if (← Meta.isProof expression) || (← Meta.isType expression) then return false
    if let .const name _ := expression then modify (·.push name)
    return true
  return (← collect.run #[]).2

/-- Reject computational dependencies that the kernel cannot unfold during replay. -/
private def validateDependencies (declaration : Name) (label : String) : MetaM Unit := do
  let env ← getEnv
  let mut pending := #[declaration]
  let mut visited : NameHashSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let reject := fun reason =>
      s!"{label} '{declaration}' depends on '{name}', which {reason}"
    let some info := env.find? name | throwError (reject "is unavailable to the symbolic checker")
    if info.isUnsafe || info.isPartial then
      throwError (reject "is unsafe or partial")
    match info with
    | .axiomInfo _ | .opaqueInfo _ => throwError (reject "has no transparent Lean definition")
    | .defnInfo definition => pending := pending ++ (← computationalConstants definition.value)
    | _ => pure ()

private def checkSignature (input output : Expr) (signature : String) : MetaM Unit := do
  let kinds ← ofExcept (FunctionInput.parse signature)
  discard <| FunctionInput.withInputs kinds fun xs => do
    let expected ← Meta.inferType (← FunctionInput.tuple xs.toList)
    unless ← Meta.isDefEq expected input do
      throwError "mapping input type must match --inputs (expected {expected})"
    pure (mkConst ``True)
  discard <| Meta.synthInstance (mkApp (mkConst ``DecidableEq [.succ .zero]) output)

/-- A context converter has a fixed signature. Function mappings take the
    shared input type specified by the caller. -/
def validate (spec : LeanDeclaration) (signature : Option String) : MetaM Unit := do
  let name := spec.declaration
  let label := if signature.isSome then "mapping" else "context converter"
  let some info := (← getEnv).find? name | throwError "unknown {label} '{name}'"
  unless info.levelParams.isEmpty do
    throwError "{label} '{name}' must have a concrete type without universe parameters"
  if let some inputs := signature then
    let_expr Mapping input output := (← Meta.whnf info.type)
      | throwError "'{name}' must have type Equivalence.Mapping Input Output"
    checkSignature input output inputs
  else
    unless ← Meta.isDefEq info.type (mkConst ``Context.Converter) do
      throwError "context converter '{name}' must have type Equivalence.Context.Converter (ScriptContext → ScriptContext)"
  validateDependencies name label

private def reduceValue (env : Environment) (expression : Expr) : Except String Expr :=
  (Kernel.whnf env {} expression).mapError fun _ => "Lean could not reduce the mapping or context converter during replay."

-- Kernel reduction exposes one constructor at a time. Literal recognizers
-- alone miss computed fields, including the tail of a list.
private partial def readList (env : Environment) (readItem : Expr → Except String α)
    (expression : Expr) : Except String (List α) := do
  match_expr (meta := false) (← reduceValue env expression) with
  | List.nil _ => return []
  | List.cons _ head tail =>
    return (← readItem head) :: (← readList env readItem tail)
  | _ => throw "The result did not reduce to a concrete list."

private partial def readNat (env : Environment) (expression : Expr) : Except String Nat := do
  let value ← reduceValue env expression
  if let some n := value.rawNatLit? then return n
  match_expr (meta := false) value with
  | Nat.zero => return 0
  | Nat.succ n => return (← readNat env n) + 1
  | _ => throw "The result did not reduce to a concrete natural number."

private def readInt (env : Environment) (expression : Expr) : Except String Int := do
  match_expr (meta := false) (← reduceValue env expression) with
  | Int.ofNat n => return .ofNat (← readNat env n)
  | Int.negSucc n => return .negSucc (← readNat env n)
  | _ => throw "The result did not reduce to a concrete integer."

open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)

private def readString (env : Environment) (bytes : Expr) : Except String String := do
  if let some s := Meta.getStringValue? (← reduceValue env bytes) then return s
  let chars ← readList env (fun char => do
    return Char.ofNat (← readNat env (mkApp (mkConst ``Char.toNat) char)))
    (mkApp (mkConst ``String.toList) bytes)
  return String.mk chars

private def readBytes (env : Environment) (expression : Expr) : Except String ByteString := do
  let_expr ByteString.mk bytes := (← reduceValue env expression)
    | throw "The result did not reduce to a concrete byte string."
  return ⟨← readString env bytes⟩

private def readMappedBytes (env : Environment) (expression : Expr) : Except String ByteString := do
  let bytes ← readBytes env expression
  unless FunctionInput.isByteString bytes.data do
    throw "Mapped byte string contains a character outside the byte range 0–255."
  return bytes

private partial def readData (env : Environment) (readB : Expr → Except String ByteString)
    (expression : Expr) : Except String Data := do
  match_expr (meta := false) (← reduceValue env expression) with
  | Data.Constr tag fields =>
    return .Constr (← readInt env tag) (← readList env (readData env readB) fields)
  | Data.List fields =>
    return .List (← readList env (readData env readB) fields)
  | Data.Map entries =>
    return .Map (← readList env (fun entry => do
      let_expr Prod.mk _ _ key value := (← reduceValue env entry)
        | throw "The result did not reduce to a concrete map entry."
      return (← readData env readB key, ← readData env readB value)) entries)
  | Data.I n => return .I (← readInt env n)
  | Data.B bytes => return .B (← readB bytes)
  | _ => throw "The result did not reduce to concrete Plutus Data."

private def readBool (env : Environment) (e : Expr) : Except String Bool := do
  match_expr (meta := false) (← reduceValue env e) with
  | Bool.true => return true
  | Bool.false => return false
  | _ => throw "Expected a concrete boolean during mapped replay."

private def readArgument (env : Environment) (e : Expr) : Except String Const := do
  match_expr (meta := false) (← reduceValue env e) with
  | Const.Integer n => return .Integer (← readInt env n)
  | Const.Data d => return .Data (← readData env (readMappedBytes env) d)
  | Const.ByteString b => return .ByteString (← readMappedBytes env b)
  | Const.String s => return .String (← readString env s)
  | Const.Bool b => return .Bool (← readBool env b)
  | Const.Unit => return .Unit
  | _ => throw "Mapped replay supports integer, Data, bytestring, string, bool and unit arguments."

private def expressionJson (value : Expr) : MetaM Json := do
  return toJson (← PrettyPrinter.ppExpr (← Meta.reduce value)).pretty

-- Output mappings can produce constants outside the native argument decoder's domain.
private def mappedConstantJson (env : Environment) (value : Expr) : MetaM Json := do
  let head ← ofExcept (reduceValue env value)
  let kind := match_expr head with
    | Const.Pair _ => some "pair"
    | Const.PairData _ => some "pair"
    | Const.ConstList _ _ => some "list"
    | Const.ConstDataList _ => some "list"
    | Const.ConstPairDataList _ => some "list"
    | Const.Bls12_381_G1_element _ => some "bls12_381_G1_element"
    | Const.Bls12_381_G2_element _ => some "bls12_381_G2_element"
    | Const.Bls12_381_MlResult _ => some "bls12_381_MlResult"
    | _ => none
  if let some kind := kind then
    return Json.mkObj [("kind", toJson kind), ("value", ← expressionJson head)]
  return FunctionInput.constantJson (← ofExcept (readArgument env head))

private def mappedValueJson (value : Expr) : MetaM Json := do
  let env ← getEnv
  let ty ← Meta.whnf (← Meta.inferType value)
  if ty.isConstOf ``Int then return toJson (← ofExcept (readInt env value))
  if ty.isConstOf ``Nat then return toJson (← ofExcept (readNat env value))
  if ty.isConstOf ``Bool then return toJson (← ofExcept (readBool env value))
  if ty.isConstOf ``String then return toJson (← ofExcept (readString env value))
  if ty.isConstOf ``Const then return ← mappedConstantJson env value
  if ty.isConstOf ``Data then return PlutusCore.Data.toDetailedJson (← ofExcept (readData env (readMappedBytes env) value))
  expressionJson value

def context (env : Environment) (spec : LeanDeclaration) (raw : Data) : Except String (Option Data) := do
  let expression := mkApp2 (mkConst ``Context.convertedContextData) (mkConst spec.declaration) (toExpr raw)
  match_expr (meta := false) (← reduceValue env expression) with
  | Option.none _ => return none
  -- Preserve the converter output for the same ledger validity check as the symbolic query.
  | Option.some _ context => return some (← readData env (readBytes env) context)
  | _ => throw "Lean could not reduce the converted context during replay."

private def project (spec : LeanDeclaration) (input : Expr) (field : Name) : MetaM Expr :=
  Meta.mkAppM field #[mkConst spec.declaration, input]

def arguments (spec : LeanDeclaration) (input : Expr) : MetaM (Option (List Const × List Const)) := do
  let env ← getEnv
  unless ← ofExcept (readBool env (← project spec input ``Mapping.valid)) do return none
  let read := fun field => do
    ofExcept (readList env (readArgument env) (← project spec input field))
  return some (← read ``Mapping.inputOld, ← read ``Mapping.inputNew)

/-- Return the decoded values only when they disagree. Failure to decode
    either side cannot establish a counterexample. -/
def difference (spec : LeanDeclaration) (input : Expr) (l r : Const) : MetaM (Option Json) := do
  let env ← getEnv
  let decode := fun field (value : Const) => do
    let result ← ofExcept (reduceValue env (mkApp (← project spec input field) (toExpr value)))
    let_expr Option.some _ decoded := result
      | throwError "Could not decode the returned constant with {field}."
    pure decoded
  let x ← decode ``Mapping.outputOld l
  let y ← decode ``Mapping.outputNew r
  let equal ← Meta.mkDecide (← Meta.mkEq x y)
  if ← ofExcept (readBool env equal) then return none
  return some (Json.mkObj [("old", ← mappedValueJson x), ("new", ← mappedValueJson y)])

end MappingReplay
end Equivalence.Checker
