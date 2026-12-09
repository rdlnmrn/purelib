module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Rat.Linear

/-! # Total local mismatch on the retained source-contact word -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

open Purelib.Algebra.FiniteSum.Rational.Squares
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Data.List.Rat.Linear (sum_le)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

variable {vertices count : Nat} {faces : Fin count → OrientedTriangle vertices}

/-- Pay a finite contact uniformly, a mixed contact at its own allowance, and a suffix contact at zero.

The two source positions come from the contact's original oriented
faces. The allowance retains either order of a mixed contact.
-/
public def SourceContact.prefixAllowance (contact : SourceContact faces) (sourceCount : Nat)
    (finite : Rational) (mixed : SourceContact faces → Rational) : Rational :=
  if contact.left.source.val < sourceCount ∧ contact.right.source.val < sourceCount then finite
  else if sourceCount ≤ contact.left.source.val ∧ sourceCount ≤ contact.right.source.val then 0
  else mixed contact

/-- The selected source allowance is nonnegative when both source budgets are nonnegative. -/
public theorem SourceContact.prefixAllowance_nonnegative (contact : SourceContact faces) (sourceCount : Nat)
    (finite : Rational) (mixed : SourceContact faces → Rational)
    (finiteNonnegative : 0 ≤ finite) (mixedNonnegative : 0 ≤ mixed contact) :
    0 ≤ contact.prefixAllowance sourceCount finite mixed := by
  unfold SourceContact.prefixAllowance
  split
  · exact finiteNonnegative
  · split
    · exact Data.Rat.Fraction.Order.Basic.le_refl 0
    · exact mixedNonnegative

/-- A zero-preserving scalar map commutes with the original source allowance selection. -/
public theorem SourceContact.prefixAllowance_map (contact : SourceContact faces) (sourceCount : Nat)
    (finite : Rational) (mixed : SourceContact faces → Rational) (map : Rational → Rational) (zero : map 0 = 0) :
    contact.prefixAllowance sourceCount (map finite) (fun c => map (mixed c)) =
      map (contact.prefixAllowance sourceCount finite mixed) := by
  unfold SourceContact.prefixAllowance
  split
  · rfl
  · split
    · exact zero.symm
    · rfl

/-- The selected source cases keep their allowance below the same nonnegative bound. -/
public theorem SourceContact.prefixAllowance_le (contact : SourceContact faces) (sourceCount : Nat)
    (finite : Rational) (mixed : SourceContact faces → Rational) {bound : Rational}
    (nonnegative : 0 ≤ bound) (finitePaid : finite ≤ bound) (mixedPaid : mixed contact ≤ bound) :
    contact.prefixAllowance sourceCount finite mixed ≤ bound := by
  unfold SourceContact.prefixAllowance
  split
  · exact finitePaid
  · split
    · exact nonnegative
    · exact mixedPaid

/-- Pay one original source mismatch using the two face positions of that same contact. -/
public theorem SourceContact.mismatch_le_prefixAllowance (contact : SourceContact faces)
    (values : Fin count → PrimitiveValues 3)
    (sourceCount : Nat) (finite : Rational) (mixed : SourceContact faces → Rational)
    (finitePaid : contact.left.source.val < sourceCount → contact.right.source.val < sourceCount →
      contact.mismatch values ≤ finite)
    (suffixZero : sourceCount ≤ contact.left.source.val → sourceCount ≤ contact.right.source.val →
      contact.mismatch values = 0)
    (mixedPaid : (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
        (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val) →
      contact.mismatch values ≤ mixed contact) :
    contact.mismatch values ≤ contact.prefixAllowance sourceCount finite mixed := by
  by_cases inside : contact.left.source.val < sourceCount ∧ contact.right.source.val < sourceCount
  · unfold SourceContact.prefixAllowance
    rw [ite_eq_left inside]
    exact finitePaid inside.1 inside.2
  · by_cases outside : sourceCount ≤ contact.left.source.val ∧ sourceCount ≤ contact.right.source.val
    · unfold SourceContact.prefixAllowance
      rw [ite_eq_right inside, ite_eq_left outside]
      exact (suffixZero outside.1 outside.2).le
    · have crossed : (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
          (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val) := by
        by_cases left : contact.left.source.val < sourceCount
        · exact .inl ⟨left, Nat.le_of_not_gt fun right => inside ⟨left, right⟩⟩
        · have left := Nat.le_of_not_gt left
          exact .inr ⟨Nat.lt_of_not_ge fun right => outside ⟨left, right⟩, left⟩
      unfold SourceContact.prefixAllowance
      rw [ite_eq_right inside, ite_eq_right outside]
      exact mixedPaid crossed

namespace ContactBank

variable {indices : List (Fin count)} {boundary : List (OrientedEdge vertices)}
  {patch : CutPatch faces indices boundary} {assembly : CutPatch.Assembly faces patch}

/-- Sum the squared primitive mismatch at each occurrence of the cached contact word.

The sum reads the two original source faces at each retained contact.
It preserves the assembly's order and multiplicity.
-/
public def totalMismatch (bank : ContactBank assembly) (values : Fin count → PrimitiveValues 3) : Rational :=
  coordinateSum (bank.entries.map fun contact => contact.mismatch values)

/-- The squared mismatch of an original contact is nonnegative in any supplied face bank. -/
private theorem mismatch_nonnegative (contact : SourceContact faces) (values : Fin count → PrimitiveValues 3) :
    0 ≤ contact.mismatch values :=
  normSq_nonneg (contact.left.increment values + contact.right.increment values)

/-- Every retained contact contributes a nonnegative summand to the total mismatch. -/
public theorem totalMismatch_nonnegative (bank : ContactBank assembly) (values : Fin count → PrimitiveValues 3) :
    0 ≤ bank.totalMismatch values := by
  unfold totalMismatch
  exact coordinateSum_map_nonnegative (fun contact : SourceContact faces => contact.mismatch values) bank.entries
    (fun contact _ => mismatch_nonnegative contact values)

/-- The mismatch at an original contact is bounded by the total over the same cached word. -/
public theorem mismatch_le_totalMismatch (bank : ContactBank assembly) (values : Fin count → PrimitiveValues 3)
    (contact : SourceContact faces) (member : contact ∈ bank.entries) :
    contact.mismatch values ≤ bank.totalMismatch values := by
  unfold totalMismatch
  exact coordinate_le_coordinateSum_map
    (fun contact : SourceContact faces => contact.mismatch values) bank.entries
    (fun contact _ => mismatch_nonnegative contact values) contact member

/-- Allocate one uniform mismatch allowance from the actual number of stored contacts.

The incremented count leaves a strict reserve even for a contact word
with repeated occurrences or no contacts.
-/
public def perContactAllowance (bank : ContactBank assembly) (target : Rational) : Rational :=
  Weighted.allowance target (Aggregate.countCoordinate bank.entries.length)

/-- A positive total mismatch target gives a positive original per-contact allowance. -/
public theorem perContactAllowance_positive (bank : ContactBank assembly) {target : Rational}
    (positive : 0 < target) : 0 < bank.perContactAllowance target := by
  unfold perContactAllowance
  rewrite [Aggregate.countCoordinate_eq]
  exact Weighted.allowance_positive positive (natCast_le_direct (Nat.zero_le _))

/-- The uniform allowance is at most its nonnegative total mismatch target. -/
public theorem perContactAllowance_le (bank : ContactBank assembly) {target : Rational}
    (nonnegative : 0 ≤ target) : bank.perContactAllowance target ≤ target := by
  let count : Rational := Aggregate.countCoordinate bank.entries.length
  have nonnegativeCount : 0 ≤ count := by
    change 0 ≤ Aggregate.countCoordinate bank.entries.length
    rw [Aggregate.countCoordinate_eq]
    exact natCast_le_direct (Nat.zero_le _)
  have denominatorPositive : 0 < count + 1 :=
    Data.Rat.Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegativeCount (by decide)
  have one_le : (1 : Rational) ≤ count + 1 := by
    have shifted := Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct nonnegativeCount
      (Data.Rat.Fraction.Order.Basic.le_refl (1 : Rational))
    exact ((by decide : (1 : Rational) = 0 + 1)).trans_le shifted
  have scaled := Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct one_le nonnegative
  exact (Data.Rat.Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr
    ((Data.Rat.Fraction.Field.mul_one_direct target).symm.trans_le scaled)

/-- The original ordered allowance sum is below the total target when every occurrence is paid. -/
public theorem allowanceSum_lt (bank : ContactBank assembly) {target : Rational} (positive : 0 < target)
    (allowance : SourceContact faces → Rational)
    (paid : ∀ contact ∈ bank.entries, allowance contact ≤ bank.perContactAllowance target) :
    (bank.entries.map allowance).sum < target := by
  have upper := sum_le allowance (fun _ => bank.perContactAllowance target) bank.entries paid
  have constant := (coordinateSum_eq_sum (bank.entries.map (fun _ => bank.perContactAllowance target))).symm.trans
    (coordinateSum_map_const bank.entries (bank.perContactAllowance target))
  rw [constant] at upper
  have budget : (bank.entries.length : Rational) * bank.perContactAllowance target < target := by
    unfold perContactAllowance
    rewrite [Aggregate.countCoordinate_eq]
    exact Weighted.mul_allowance_lt positive (natCast_le_direct (Nat.zero_le _))
  exact upper.trans_lt budget

/-- Sum individual allowances over the same ordered occurrences to bound their total mismatch. -/
public theorem totalMismatch_le (bank : ContactBank assembly) (values : Fin count → PrimitiveValues 3)
    (allowance : SourceContact faces → Rational)
    (paid : ∀ contact ∈ bank.entries, contact.mismatch values ≤ allowance contact) :
    bank.totalMismatch values ≤ (bank.entries.map allowance).sum := by
  unfold totalMismatch
  let mismatch (contact : SourceContact faces) := contact.mismatch values
  have exactTotal := coordinateSum_eq_sum (bank.entries.map mismatch)
  exact exactTotal.trans_le (sum_le mismatch allowance bank.entries paid)

/-- The original contact word is paid by its finite, suffix and mixed source cases.

Each proof reads the original contact and its two primary source face
positions. The sum uses the unchanged word, including its multiplicities.
-/
public theorem totalMismatch_le_by_prefix (bank : ContactBank assembly) (values : Fin count → PrimitiveValues 3)
    (sourceCount : Nat) (finite : Rational) (mixed : SourceContact faces → Rational)
    (finitePaid : ∀ contact ∈ bank.entries, contact.left.source.val < sourceCount →
      contact.right.source.val < sourceCount → contact.mismatch values ≤ finite)
    (suffixZero : ∀ contact ∈ bank.entries, sourceCount ≤ contact.left.source.val →
      sourceCount ≤ contact.right.source.val → contact.mismatch values = 0)
    (mixedPaid : ∀ contact ∈ bank.entries,
      (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
        (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val) →
      contact.mismatch values ≤ mixed contact) :
    bank.totalMismatch values ≤
      (bank.entries.map fun contact => contact.prefixAllowance sourceCount finite mixed).sum := by
  apply bank.totalMismatch_le values
  intro contact member
  exact contact.mismatch_le_prefixAllowance values sourceCount finite mixed
    (finitePaid contact member) (suffixZero contact member) (mixedPaid contact member)

end ContactBank

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
