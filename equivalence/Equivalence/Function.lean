import Equivalence.Acceptance

/-!
Executes UPLC programs with optional budgeting while retaining analysis exhaustion.
Defines strict and bounded observations for function results and validator acceptance.
Normalizes equivalent constant representations when comparing returned values.
-/

namespace Equivalence.Function

open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.Term (Program Term Const)
open Acceptance (Result)

/-- Unlike the upstream uncosted runner, retain exhaustion of the analysis limit. -/
def run (variant : PlutusCore.Default.BuiltinSemanticsVariant) (state : State)
    (steps : Nat) : Result :=
  match steps, state with
  | _, .Halt value => .success value ⟨⟨0⟩, ⟨0⟩⟩
  | _, .Error => .error
  | 0, _ => .unfinished
  | n + 1, _ => run variant (step variant state) n

def execute (program : Program) (args : List Term) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Result :=
  if budgeted then Acceptance.execute program args cpu memory v3 steps
  else
    match program with
    | .Program _ body => run (Acceptance.semanticsVariant v3) (initialState (applyParams body args)) steps

/-- Bounded acceptance observes unfinished execution as nonacceptance within
    the declared limit. Strict acceptance retains the unknown result. -/
def observeValidator (bounded : Bool) : Result → Result
  | .unfinished => if bounded then .budgetExhausted else .unfinished
  | result => result

/-- Bounded step exhaustion counts as rejection, leaving no unknown
    observation. This makes absence of regression sufficient for preservation. -/
theorem boundedPreservedOfNoRegression (oldV3 newV3 : Bool) (old new : Result) :
    let a := Acceptance.accepts oldV3 (observeValidator true old)
    let b := Acceptance.accepts newV3 (observeValidator true new)
    ¬ Acceptance.Observation.Regression a b → Acceptance.Observation.Preserved a b := by
  have total (v3 : Bool) (r : Result) :
      ∃ b, Acceptance.accepts v3 (observeValidator true r) = some b := by
    cases r <;> simp [observeValidator, Acceptance.accepts]
    split <;> simp_all
  obtain ⟨a, ha⟩ := total oldV3 old
  obtain ⟨b, hb⟩ := total newV3 new
  dsimp only
  rw [ha, hb]
  cases a <;> cases b <;> decide

def executeValidator (program : Program) (args : List Term) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Result :=
  observeValidator bounded (execute program args cpu memory v3 budgeted steps)

mutual
  /-- The CEK model specializes Data lists/pairs internally. Compare their UPLC
      values including the declared element type of empty lists. -/
  def normalize : Const → Const
    | .ConstDataList xs => .ConstList (.AtomicType .TypeData) (xs.map Const.Data)
    | .ConstPairDataList xs =>
        .ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))
          (xs.map fun (a, b) => .Pair (.Data a, .Data b))
    | .PairData (a, b) => .Pair (.Data a, .Data b)
    | .ConstList elemTy xs => .ConstList elemTy (normalizeList xs)
    | .Pair (a, b) => .Pair (normalize a, normalize b)
    | other => other

  def normalizeList : List Const → List Const
    | [] => []
    | x :: xs => normalize x :: normalizeList xs
end

/-- Ground constant results and evaluation errors are observable. Closures and
    constructor values require a future extensional comparison; they stay unknown.
    Budget/analysis exhaustion never establishes function equivalence. -/
def same : Result → Result → Option Bool
  | .success (.VCon left) _, .success (.VCon right) _ => some (normalize left == normalize right)
  | .error, .error => some true
  | .success _ _, .error | .error, .success _ _ => some false
  | _, _ => none

/-- Equal balances justify resuming identical machines. Exhausting the
execution budget supplies no such witness. Completed constants still use
normalized equality regardless of what they cost. -/
def budgetedSame (old new : Acceptance.Execution) : Prop :=
  match old, new with
  | .paused a left, .paused b right => a = b ∧ left = right
  | .finished (.success a left), .finished (.success b right) =>
    same old.result new.result = some true ∨ (a = b ∧ left = right)
  | _, _ => same old.result new.result = some true

/-- Equal residual states have the same future under deterministic, uncosted
execution. This can establish agreement without establishing termination. -/
def strict (variant : PlutusCore.Default.BuiltinSemanticsVariant) (a b : State) (steps : Nat) : Prop :=
  let left := runStepsPreservingState variant a steps
  let right := runStepsPreservingState variant b steps
  left = right ∨ same (run variant left 0) (run variant right 0) = some true

private theorem resume_run (variant : PlutusCore.Default.BuiltinSemanticsVariant) (state : State)
    (n m : Nat) : run variant (runStepsPreservingState variant state n) m = run variant state (n + m) := by
  induction n generalizing state with
  | zero => cases state <;> simp [runStepsPreservingState]
  | succ n ih =>
    rw [Nat.succ_add]
    cases state <;> simp [runStepsPreservingState, run, ih]

theorem sameFuture (variant : PlutusCore.Default.BuiltinSemanticsVariant) (a b : State)
    (n : Nat) (h : runStepsPreservingState variant a n = runStepsPreservingState variant b n)
    (m : Nat) : run variant a (n + m) = run variant b (n + m) := by
  rw [← resume_run, ← resume_run, h]

/-- A bounded observation deliberately merges every execution that fails to
    produce a constant: errors, other return values and exhausted limits. -/
def observation : Result → Option Const
  | .success (.VCon value) _ => some (normalize value)
  | _ => none

def boundedSame (left right : Result) : Bool :=
  observation left == observation right

/-- Preserve every observed OLD value; an absent OLD observation imposes no
    requirement on NEW. This permits additional completed executions. -/
def boundedPreserved (old new : Result) : Bool :=
  match observation old with
  | none => true
  | some value => observation new == some value

end Equivalence.Function
