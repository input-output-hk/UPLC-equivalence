import Equivalence.Acceptance
import Equivalence.Context
import Equivalence.Function

/-!
Defines the propositions submitted to the symbolic equivalence checker.
Expresses validator rejection and acceptance preservation over supplied arguments.
Adds strict and bounded function comparisons for integer and Data inputs.
-/

namespace Equivalence.Queries

open PlutusCore.Integer (Integer)
open PlutusCore.UPLC.Term (Term Program)
open PlutusCore.Data (Data)

def dataArgs (datum redeemer context : Data) : List Term :=
  [.Const (.Data datum), .Const (.Data redeemer), .Const (.Data context)]

def contextArgs (context : Data) : List Term := [.Const (.Data context)]

/-- A conversion that produces an invalid target context cannot make NEW accept. -/
def checkedAcceptance (args : Option (List Term)) (program : Program)
    (cpu memory : Nat) (v3 bounded budgeted : Bool) (steps : Nat) : Option Bool :=
  match args with
  | some input => Acceptance.accepts v3 (Function.executeValidator program input cpu memory v3 bounded budgeted steps)
  | none => some false

def rejected (args : List Term) (old : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  Acceptance.accepts v3 (Function.executeValidator old args cpu memory v3 bounded budgeted steps) = some false

def contextRejected (old : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ context : Data, rejected (contextArgs context) old cpu memory v3 bounded budgeted steps

def validatorRejected (old : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ datum redeemer context : Data, rejected (dataArgs datum redeemer context) old cpu memory v3 bounded budgeted steps

/-- Compare the actual projected arguments under the selected ledger semantics.
Only strict runs with the same language can share a budgeted continuation. -/
def projectedPreserved (left right : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  if budgeted && !bounded && oldV3 == newV3 then
    Acceptance.Execution.preserved oldV3
      (Acceptance.Execution.execute old left cpu memory oldV3 steps)
      (Acceptance.Execution.execute new right cpu memory newV3 steps)
  else
    Acceptance.Observation.Preserved
      (Acceptance.accepts oldV3 (Function.executeValidator old left cpu memory oldV3 bounded budgeted steps))
      (Acceptance.accepts newV3 (Function.executeValidator new right cpu memory newV3 bounded budgeted steps))

/-- Invalid conversions reject before execution. They cannot contribute
a paused state to either direction of a comparison. -/
def convertedPreserved (left right : Option (List Term)) (old new : Program)
    (cpu memory : Nat) (v3 : Bool) (steps : Nat) : Prop :=
  match left, right with
  | none, _ => True
  | some args, none => rejected args old cpu memory v3 false true steps
  | some a, some b => projectedPreserved a b old new cpu memory v3 v3 false true steps

def acceptancePreserved (args : List Term) (old new : Program)
    (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  projectedPreserved args args old new cpu memory v3 v3 bounded budgeted steps

def noAcceptanceRegression (args : List Term) (old new : Program)
    (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ¬ Acceptance.Regression v3 (Function.executeValidator old args cpu memory v3 bounded budgeted steps)
    (Function.executeValidator new args cpu memory v3 bounded budgeted steps)

def contextAcceptancePreserved (old new : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ context : Data, acceptancePreserved (contextArgs context) old new cpu memory v3 bounded budgeted steps

def contextNoAcceptanceRegression (old new : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ context : Data, noAcceptanceRegression (contextArgs context) old new cpu memory v3 bounded budgeted steps

def validatorAcceptancePreserved (old new : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ datum redeemer context : Data,
    acceptancePreserved (dataArgs datum redeemer context) old new cpu memory v3 bounded budgeted steps

def validatorNoAcceptanceRegression (old new : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ datum redeemer context : Data,
    noAcceptanceRegression (dataArgs datum redeemer context) old new cpu memory v3 bounded budgeted steps

def spendingAcceptance (args : List Term) (program : Program) (cpu memory : Nat) (v3 bounded budgeted : Bool)
    (steps : Nat) : Option Bool :=
  Acceptance.accepts v3 (Function.executeValidator program (Context.spendingArguments v3 args)
    cpu memory v3 bounded budgeted steps)

def spendingRejected (args : List Term) (program : Program) (cpu memory : Nat) (v3 bounded budgeted : Bool)
    (steps : Nat) : Prop :=
  spendingAcceptance args program cpu memory v3 bounded budgeted steps = some false

def spendingAcceptancePreserved (args : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  projectedPreserved (Context.spendingArguments oldV3 args) (Context.spendingArguments newV3 args)
    old new cpu memory oldV3 newV3 bounded budgeted steps

def spendingNoAcceptanceRegression (args : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  ¬ Acceptance.Observation.Regression
    (spendingAcceptance args old cpu memory oldV3 bounded budgeted steps)
    (spendingAcceptance args new cpu memory newV3 bounded budgeted steps)

def mintingAcceptance (args : List Term) (program : Program) (cpu memory : Nat) (v3 bounded budgeted : Bool)
    (steps : Nat) : Option Bool :=
  Acceptance.accepts v3 (Function.executeValidator program (Context.mintingArguments v3 args)
    cpu memory v3 bounded budgeted steps)

def mintingRejected (args : List Term) (program : Program) (cpu memory : Nat) (v3 bounded budgeted : Bool)
    (steps : Nat) : Prop :=
  mintingAcceptance args program cpu memory v3 bounded budgeted steps = some false

def mintingAcceptancePreserved (args : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  projectedPreserved (Context.mintingArguments oldV3 args) (Context.mintingArguments newV3 args)
    old new cpu memory oldV3 newV3 bounded budgeted steps

def mintingNoAcceptanceRegression (args : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  ¬ Acceptance.Observation.Regression
    (mintingAcceptance args old cpu memory oldV3 bounded budgeted steps)
    (mintingAcceptance args new cpu memory newV3 bounded budgeted steps)

def withdrawalAcceptance (args : List Term) (program : Program) (cpu memory : Nat) (v3 bounded budgeted : Bool)
    (steps : Nat) : Option Bool :=
  Acceptance.accepts v3 (Function.executeValidator program (Context.withdrawalArguments v3 args)
    cpu memory v3 bounded budgeted steps)

def withdrawalRejected (args : List Term) (program : Program) (cpu memory : Nat) (v3 bounded budgeted : Bool)
    (steps : Nat) : Prop :=
  withdrawalAcceptance args program cpu memory v3 bounded budgeted steps = some false

def withdrawalAcceptancePreserved (args : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  projectedPreserved (Context.withdrawalArguments oldV3 args) (Context.withdrawalArguments newV3 args)
    old new cpu memory oldV3 newV3 bounded budgeted steps

def withdrawalNoAcceptanceRegression (args : List Term) (old new : Program) (cpu memory : Nat)
    (oldV3 newV3 bounded budgeted : Bool) (steps : Nat) : Prop :=
  ¬ Acceptance.Observation.Regression
    (withdrawalAcceptance args old cpu memory oldV3 bounded budgeted steps)
    (withdrawalAcceptance args new cpu memory newV3 bounded budgeted steps)

def args (n : Integer) : List Term := [.Const (.Integer n)]

def integerRejected (old : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ n : Integer, rejected (args n) old cpu memory v3 bounded budgeted steps

def integerAcceptancePreserved (old new : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ n : Integer, acceptancePreserved (args n) old new cpu memory v3 bounded budgeted steps

def integerNoAcceptanceRegression (old new : Program) (cpu memory : Nat) (v3 : Bool)
    (bounded := false) (budgeted := true) (steps := 100000) : Prop :=
  ∀ n : Integer, noAcceptanceRegression (args n) old new cpu memory v3 bounded budgeted steps

open PlutusCore.UPLC.CekMachine (initialState applyParams) in
def functionEquivalent (args : List Term) (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  old = new ∨
    if budgeted then
      Function.budgetedSame (Acceptance.Execution.execute old args cpu memory v3 steps)
        (Acceptance.Execution.execute new args cpu memory v3 steps)
    else
      let start := fun (program : Program) => match program with
        | .Program _ body => initialState (applyParams body args)
      Function.strict (Acceptance.semanticsVariant v3) (start old) (start new) steps

def integerFunctionEquivalent (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  ∀ n : Integer, functionEquivalent (args n) old new cpu memory v3 budgeted steps

def dataFunctionEquivalent (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  ∀ input : Data, functionEquivalent (contextArgs input) old new cpu memory v3 budgeted steps

def boundedFunctionEquivalent (args : List Term) (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  old = new ∨ Function.boundedSame (Function.execute old args cpu memory v3 budgeted steps)
    (Function.execute new args cpu memory v3 budgeted steps) = true

def integerBoundedFunctionEquivalent (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  ∀ n : Integer, boundedFunctionEquivalent (args n) old new cpu memory v3 budgeted steps

def dataBoundedFunctionEquivalent (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  ∀ input : Data, boundedFunctionEquivalent (contextArgs input) old new cpu memory v3 budgeted steps

def boundedFunctionPreserved (args : List Term) (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  old = new ∨ Function.boundedPreserved (Function.execute old args cpu memory v3 budgeted steps)
    (Function.execute new args cpu memory v3 budgeted steps) = true

def integerBoundedFunctionPreserved (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  ∀ n : Integer, boundedFunctionPreserved (args n) old new cpu memory v3 budgeted steps

def dataBoundedFunctionPreserved (old new : Program) (cpu memory : Nat)
    (v3 budgeted : Bool) (steps : Nat) : Prop :=
  ∀ input : Data, boundedFunctionPreserved (contextArgs input) old new cpu memory v3 budgeted steps

end Equivalence.Queries
