import Equivalence.ValidContext
import Blaster

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Tests.Equivalence.ValidContextProofs
open _root_.Equivalence
open PlutusCore.UPLC.Term (Term)
open PlutusCore.UPLC.PlutusScript (PlutusScript)

#import_uplc htlcOld PlutusV3 single_cbor_hex "equivalence/examples/htlc/Plinth_1.65.0.0_Unisay.cbor_hex"
#import_uplc htlcNew PlutusV3 single_cbor_hex "equivalence/examples/htlc/Plinth_1.67.0.0_Unisay.cbor_hex"
#import_uplc vestingOld PlutusV3 single_cbor_hex "equivalence/examples/linear_vesting/Plinth_1.65.0.0_Unisay.cbor_hex"
#import_uplc vestingNew PlutusV3 single_cbor_hex "equivalence/examples/linear_vesting/Plinth_1.67.0.0_Unisay.cbor_hex"
#import_uplc escrowOld PlutusV3 single_cbor_hex "equivalence/examples/two_party_escrow_old/Plinth_1.65.0.0_Unisay.cbor_hex"
#import_uplc escrowNew PlutusV3 single_cbor_hex "equivalence/examples/two_party_escrow_old/Plinth_1.67.0.0_Unisay.cbor_hex"

def accepts (script : PlutusScript) (args : List Term) (budgeted : Bool) : Option Bool :=
  Acceptance.accepts true (Function.execute script.script args
    10000000000 14000000 true budgeted 5000)

/-- Both executions must finish within the analysis guard. -/
def completed (old new : PlutusScript) (budgeted : Bool) (args : List Term) : Prop :=
  accepts old args budgeted = accepts new args budgeted ∧ accepts old args budgeted ≠ none

-- Default maxima: 0..2 inputs, outputs and signers. These stronger checks also
-- establish completion within 5,000 steps, without execution-unit accounting.
#blaster (timeout: 30) (reconstruct-proofs: 0)
  [valid_context% 2 2 2 (completed htlcOld htlcNew false)]
#blaster (timeout: 30) (reconstruct-proofs: 0)
  [valid_context% 2 2 2 (completed vestingOld vestingNew false)]
#blaster (timeout: 30) (reconstruct-proofs: 0)
  [valid_context% 2 2 2 (completed escrowOld escrowNew false)]

namespace Vesting
open PlutusCore.Data (Data)

#import_uplc ceilingScript PlutusV3 single_cbor_hex "equivalence/examples/linear_vesting/Aiken_1.1.19_SjoerdVisscher_ceiling.cbor_hex"
#import_uplc floorScript PlutusV3 single_cbor_hex "equivalence/examples/linear_vesting/Aiken_1.1.19_SjoerdVisscher_floor.cbor_hex"

/-- Arithmetic used by the Aiken ceiling and dual floor implementations.
This proof concerns integer values only. CEK step counts may differ. -/
private def ceil (x y : Int) := 1 + (x - 1).fdiv y

private theorem ceil_eq (x : Int) {y : Int} (hy : 0 < y) : ceil x y = -((-x).fdiv y) := by
  unfold ceil
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have lo : -((x - 1) / y) - 1 ≤ (-x) / y := by
    rw [Int.le_ediv_iff_mul_le hy, Int.sub_mul, Int.neg_mul, Int.one_mul]
    have := Int.lt_ediv_mul (x - 1) hy
    omega
  have hi : (-x) / y < -((x - 1) / y) := by
    rw [Int.ediv_lt_iff_lt_mul hy, Int.neg_mul]
    have := Int.ediv_mul_le (x - 1) (show y ≠ 0 by omega)
    omega
  omega

theorem orderedSchedule (total start finish count time : Int)
    (dates : start < finish) (positive : 0 < count) :
    (let width := ceil (finish - start) count
     let future := ceil (finish - time) width
     ceil (future * total) count) =
    (let width := -((start - finish).fdiv count)
     let negativeFuture := (time - finish).fdiv width;
     -((negativeFuture * total).fdiv count)) := by
  have width : 0 < ceil (finish - start) count := by
    unfold ceil
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    have := Int.ediv_nonneg (show 0 ≤ finish - start - 1 by omega) (show 0 ≤ count by omega)
    omega
  dsimp only
  rw [ceil_eq _ positive, ceil_eq _ width, ceil_eq _ positive,
    Int.neg_sub, Int.neg_sub, Int.neg_mul, Int.neg_neg]

-- Ledger validity does not constrain the schedule carried in a datum.
private def withdrawal (total start finish count time amount : Int) : Data :=
  let key := ({} : ValidContext.Input).addressHash
  let datum := Data.Constr 0 [Context.pubKeyAddress key, .Constr 0 [.B "", .B ""],
    .I total, .I start, .I finish, .I 10, .I count]
  ValidContext.continuing datum (.Constr 0 []) time amount

private def regression (old new : PlutusScript) (d : Data) : Bool :=
  Ledger.validContext d && accepts old (Queries.contextArgs d) false == some true &&
    accepts new (Queries.contextArgs d) false == some false

-- Reversing the dates yields counterexamples in both directions.
#guard regression ceilingScript floorScript (withdrawal 10000000 100 0 10 79 9000000)
#guard regression floorScript ceilingScript (withdrawal 10000000 100 0 10 79 8000000)
-- Increasing dates with a negative installment count.
#guard regression ceilingScript floorScript (withdrawal 0 (-1) 0 (-1) 11 2)

end Vesting

end Tests.Equivalence.ValidContextProofs
