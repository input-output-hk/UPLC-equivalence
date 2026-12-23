import PlutusCore.Smt.Model
import PlutusCore.UPLC.Term.ToExpr

/-! Ordered function signatures shared by symbolic queries and native replay. -/

namespace Equivalence.FunctionInput

open Lean hiding Term
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Term Const)

inductive Kind where
  | integer | natural | bool | bytestring | string | data
  deriving BEq

def parse (signature : String) : Except String (List Kind) :=
  (signature.splitOn ",").mapM fun
    | "integer" => pure .integer
    | "natural" => pure .natural
    | "bool" => pure .bool
    | "bytestring" => pure .bytestring
    | "string" => pure .string
    | "data" => pure .data
    | other => throw s!"Invalid function input '{other}'. Use a comma-separated list of integer, natural, bool, bytestring, string or data."

private def Kind.typeName : Kind → Name
  | .integer => ``Int
  | .natural => ``Nat
  | .bool => ``Bool
  | .bytestring => ``ByteString
  | .string => ``String
  | .data => ``Data

private def Kind.argument (kind : Kind) (x : Expr) : Expr :=
  mkApp (mkConst ``Term.Const) <| match kind with
    | .integer => mkApp (mkConst ``Const.Integer) x
    | .natural => mkApp (mkConst ``Const.Integer) (mkApp (mkConst ``Int.ofNat) x)
    | .bool => mkApp (mkConst ``Const.Bool) x
    | .bytestring => mkApp (mkConst ``Const.ByteString) x
    | .string => mkApp (mkConst ``Const.String) x
    | .data => mkApp (mkConst ``Const.Data) x

/-- ByteString stores one character per byte. Keep this predicate opaque so
    the solver can translate it without unfolding Char's bit-vector operations. -/
opaque isByteString (s : String) : Bool := s.data.all (fun c => c.toNat < 256)

private def binder (i : Nat) : String := s!"input{i}"

/-- Each position has an independent binder, even for repeated types. -/
def withInputs (kinds : List Kind) (body : Array Expr → MetaM Expr) : MetaM Expr :=
  go kinds #[] #[]
where
  go : List Kind → Array Expr → Array Expr → MetaM Expr
    | [], args, guards => do
      let goal ← body args
      guards.foldrM (fun guard rest => mkArrow guard rest) goal
    | k :: ks, args, guards =>
      Meta.withLocalDeclD (.mkSimple (binder args.size)) (mkConst k.typeName) fun x => do
        let guards ← if k == .bytestring then do
          let valid := mkApp (mkConst ``isByteString) (mkApp (mkConst ``ByteString.data) x)
          pure (guards.push (← Meta.mkEq valid (toExpr true)))
        else pure guards
        Meta.mkForallFVars #[x] (← go ks (args.push x) guards)

def quantify (kinds : List Kind) (body : Expr → Expr) : MetaM Expr :=
  withInputs kinds fun xs => do
    let args := (kinds.zip xs.toList).map fun (k, x) => k.argument x
    return body (← Meta.mkListLit (mkConst ``Term) args)

def tuple : List Expr → MetaM Expr
  | [] => throwError "Expected at least one function input"
  | [x] => pure x
  | x :: xs => do Meta.mkAppM ``Prod.mk #[x, ← tuple xs]

def concreteInput (kinds : List Kind) (values : List Const) : MetaM Expr := do
  tuple (← (kinds.zip values).mapM fun
    | (.natural, .Integer n) => pure (toExpr n.toNat)
    | (_, .Integer n) => pure (toExpr n)
    | (_, .Bool b) => pure (toExpr b)
    | (_, .String s) => pure (toExpr s)
    | (_, .ByteString b) => pure (toExpr b)
    | (_, .Data d) => pure (toExpr d)
    | _ => throwError "Unsupported function input")

private def Kind.defaultValue : Kind → Const
  | .integer | .natural => .Integer 0
  | .bool => .Bool false
  | .bytestring => .ByteString ""
  | .string => .String ""
  | .data => .Data (.I 0)

private def Kind.decode (k : Kind) (binding : String) : Option Const := do
  match k with
  | .integer | .natural =>
    let (_, n) ← Blaster.Smt.Model.integerBinding binding
    guard (k == .integer || n ≥ 0)
    return .Integer n
  | .bool => return .Bool (← Blaster.Smt.Model.boolBinding binding).2
  | .bytestring => return .ByteString (← PlutusCore.Smt.Model.byteStringBinding binding).2
  | .string =>
    let (_, .text s) ← Blaster.Smt.Model.bindingValue binding | none
    return .String s
  | .data => return .Data (← PlutusCore.Smt.Model.dataBinding binding).2

def valueJson : Const → Json
  | .Integer n => toJson n
  | .Bool b => toJson b
  | .ByteString b => toJson (reprStr b)
  | .String s => toJson s
  | .Data d => PlutusCore.Data.toDetailedJson d
  | other => toJson (reprStr other)

/-- Mappings can change argument and result types independently of --inputs. -/
def constantJson (c : Const) : Json :=
  let kind := match c with
    | .Integer _ => "integer"
    | .Bool _ => "bool"
    | .ByteString _ => "bytestring"
    | .String _ => "string"
    | .Data _ => "data"
    | .Unit => "unit"
    | _ => "other"
  Json.mkObj [("kind", toJson kind), ("value", match c with
    | .Unit => Json.null
    | _ => valueJson c)]

def arguments (values : List Const) : List Term × Json :=
  (values.map Term.Const, match values with
    | [v] => valueJson v
    | _ => toJson (values.map valueJson))

/-- Z3 can omit unused variables or return bindings out of order. Only
    single-argument queries can ignore the binder name. -/
def candidates (kinds : List Kind) (model : List String) : List (List Const) :=
  let defaults := kinds.map Kind.defaultValue
  if model.isEmpty then [defaults] else
  match kinds with
  | [k] => (model.filterMap k.decode).map (fun v => [v]) ++ [defaults]
  | _ =>
    let decoded := kinds.zipIdx.mapM fun (k, i) =>
      match model.find? (fun (b : String) => b.startsWith (binder i ++ ": ")) with
      | some binding => k.decode binding
      | none => some k.defaultValue
    decoded.toList ++ [defaults]

end Equivalence.FunctionInput
