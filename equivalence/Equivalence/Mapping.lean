import Equivalence.Function

namespace Equivalence

open PlutusCore.UPLC.Term (Const Term Program)

/-- A shared input domain, two argument encodings and a common observation type.
    Returning none means the output could not be decoded. -/
structure Mapping (Input Output : Type) where
  valid : Input → Bool := fun _ => true
  inputOld : Input → List Const
  inputNew : Input → List Const
  outputOld : Input → Const → Option Output
  outputNew : Input → Const → Option Output

namespace Mapping

def inputs (old new : I → List Const) : Mapping I Const where
  inputOld := old
  inputNew := new
  outputOld := fun _ c => some c
  outputNew := fun _ c => some c

/-- Only paired constants need decoding. All other outcomes retain the ordinary
    function semantics, including asymmetric bounded preservation. -/
def otherOutcomes (bounded equivalence : Bool) (a b : Acceptance.Result) : Option Bool :=
  if bounded then
    some (if equivalence then Function.boundedSame a b else Function.boundedPreserved a b)
  else Function.same a b

def compare (m : Mapping I O) (input : I) (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) (bounded equivalence : Bool) : Prop :=
  m.valid input = true →
    let a := Function.execute old ((m.inputOld input).map Term.Const) cpu memory v3 budgeted steps
    let b := Function.execute new ((m.inputNew input).map Term.Const) cpu memory v3 budgeted steps
    match Function.observation a, Function.observation b with
    | some l, some r =>
      match m.outputOld input l, m.outputNew input r with
      | some x, some y => x = y
      | _, _ => False
    | _, _ => otherOutcomes bounded equivalence a b = some true

end Mapping
end Equivalence
