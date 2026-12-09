module

public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! # Quadratic perturbation of finite Gaussian rectangular actions -/

namespace Purelib.LinearAlgebra.Gaussian.Norm

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Matrix (Rectangular)

variable {rows columns : Nat}

/-- A rational constant sums to its finite multiplicity times that constant. -/
private theorem sum_constant (size : Nat) (value : Rational) :
    (sumFin fun _ : Fin size => value) = (size : Rational) * value := by
  induction size with
  | zero =>
      change 0 = (0 : Rational) * value
      rw [zero_mul]
  | succ size ih =>
      rw [sumFin_succ, ih]
      change value + (size : Rational) * value = ((size + 1 : Nat) : Rational) * value
      rw [Fraction.Cast.natCast_add_direct]
      ring1

/-- A common coordinate quadrance bound controls the complete original vector quadrance. -/
public theorem vector_le_of_coordinate_le {size : Nat} (values : Vec Canonical size) {bound : Rational}
    (bounded : ∀ index, normSq (values index) ≤ bound) : vector values ≤ (size : Rational) * bound :=
  (sumFin_le bounded).trans_eq (sum_constant size bound)

/-- The coefficient multiplying the common entry error in the rectangular action bound. -/
private def entryWeight (rows columns : Nat) : Rational :=
  ((rows : Rational) + 1) * ((columns : Rational) + 1)

/-- The rectangular weight is positive, including a rectangle with one empty dimension. -/
private theorem entryWeight_pos (rows columns : Nat) : 0 < entryWeight rows columns := by
  have padded (size : Nat) : 0 < (size : Rational) + 1 :=
    add_pos_of_nonneg_of_pos_direct
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le size)) (by decide)
  exact mul_pos_direct (padded rows) (padded columns)

/-- A uniform bound on the squared error of every entry that retains a quarter of the original action lower. -/
public def perturbationAllowance (rows columns : Nat) (lower : Rational) : Rational :=
  lower / (4 * entryWeight rows columns)

/-- A strictly positive action lower gives a strictly positive squared entry allowance. -/
public theorem perturbationAllowance_pos (rows columns : Nat) {lower : Rational} (positive : 0 < lower) :
    0 < perturbationAllowance rows columns lower :=
  Fraction.Order.Field.div_pos_direct positive
    (mul_pos_direct (by decide) (entryWeight_pos rows columns))

/-- Fixed squared entry errors preserve a quarter of a positive squared-norm action lower.

The conclusion holds for every coefficient vector at the same comparison.
Only corresponding entries are compared. The allowance and output lower
are independent of the input vector.
-/
public theorem rectangular_action_lower_of_entry_le (reference actual : Rectangular Canonical rows columns)
    {lower : Rational} (positive : 0 < lower)
    (referenceLower : ∀ values : Vec Canonical columns,
      lower * vector values ≤ vector (reference.apply values))
    (near : ∀ row column, normSq (actual row column - reference row column) ≤
      perturbationAllowance rows columns lower)
    (values : Vec Canonical columns) :
    (lower / 4) * vector values ≤ vector (actual.apply values) := by
  let delta := perturbationAllowance rows columns lower
  let v := vector values
  let a := vector (actual.apply values)
  let w := entryWeight rows columns
  have deltaNonnegative := (perturbationAllowance_pos rows columns positive).le
  have rowBound (row : Fin rows) :
      normSq (reference.apply values row - actual.apply values row) ≤ (columns : Rational) * (delta * v) := by
    rw [Rectangular.apply_at, Rectangular.apply_at]
    have termBound (column : Fin columns) :
        normSq (reference row column * values column - actual row column * values column) ≤
          delta * normSq (values column) := by
      rw [← sub_mul, normSq_mul, Bounds.normSq_sub_symm]
      exact mul_le_mul_of_nonneg_right_direct (near row column) (Basic.normSq_nonneg (values column))
    exact (Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin _ _ _ termBound).trans_eq
      (congrArg (fun amount => (columns : Rational) * amount) (sumFin_mul_left _ _))
  have weight : (rows : Rational) * (columns : Rational) ≤ w :=
    mul_le_mul_direct (le_add_of_nonneg_right (by decide)) (le_add_of_nonneg_right (by decide))
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le columns))
      ((Fraction.Cast.Order.natCast_le_direct (Nat.zero_le rows)).trans
        (le_add_of_nonneg_right (by decide)))
  have cost : w * delta = lower / 4 := by
    have nonzero := (mul_pos_direct (by decide : (0 : Rational) < 4) (entryWeight_pos rows columns)).ne'
    have cancel := Fraction.Field.div_mul_cancel_of_ne lower (4 * w) nonzero
    change delta * (4 * w) = lower at cancel
    have equal : (w * delta) * 4 = lower := (by ring1 :
      (w * delta) * 4 = delta * (4 * w)).trans cancel
    apply le_antisymm
    · exact (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Rational) < 4)).mpr equal.le
    · exact (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr equal.ge
  have sumError : (sumFin fun row => normSq (reference.apply values row - actual.apply values row)) ≤
      (lower / 4) * v := by
    calc
      _ ≤ (sumFin fun _ : Fin rows => (columns : Rational) * (delta * v)) := sumFin_le rowBound
      _ = ((rows : Rational) * (columns : Rational)) * (delta * v) := by rw [sum_constant]; ring1
      _ ≤ w * (delta * v) := mul_le_mul_of_nonneg_right_direct weight
        (mul_nonneg_direct deltaNonnegative (vector_nonnegative values))
      _ = (lower / 4) * v := by rw [← mul_assoc, cost]
  have difference : vector (reference.apply values) ≤ 2 * a + 2 * ((lower / 4) * v) := by
    unfold vector a
    calc
      _ ≤ sumFin (fun row => 2 * (normSq (actual.apply values row) +
          normSq (reference.apply values row - actual.apply values row))) := sumFin_le (fun row => by
            have read : reference.apply values row =
                actual.apply values row + (reference.apply values row - actual.apply values row) := by ring1
            exact (congrArg normSq read).trans_le (Bounds.normSq_add_le_two _ _))
      _ = 2 * (sumFin fun row => normSq (actual.apply values row)) +
          2 * (sumFin fun row => normSq (reference.apply values row - actual.apply values row)) := by
        rw [sumFin_mul_left, sumFin_add, mul_add]
      _ ≤ _ := add_le_add_direct le_rfl (mul_le_mul_of_nonneg_left_direct sumError (by decide))
  have left := (referenceLower values).trans difference
  apply le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
  apply le_of_add_le_add_right_direct (c := 2 * ((lower / 4) * v))
  calc
    _ = lower * v := by
      change (lower / 4) * v * 2 + 2 * ((lower / 4) * v) = lower * v
      calc
        _ = ((lower / 4) * 4) * v := by ring1
        _ = _ := by
          rw [Fraction.Field.div_mul_cancel_of_ne lower 4 (by decide)]
    _ ≤ 2 * a + 2 * ((lower / 4) * v) := left
    _ = _ := by rw [mul_comm (2 : Rational) a]

end Purelib.LinearAlgebra.Gaussian.Norm
