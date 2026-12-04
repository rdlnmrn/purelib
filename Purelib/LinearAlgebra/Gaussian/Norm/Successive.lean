module

public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Squared displacement along a finite ordered vector family -/

public section

namespace Purelib.LinearAlgebra.Gaussian.Norm

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_neg)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (normSq_sumFin_le_count_mul_sumFin)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct)
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)

/-- Squared endpoint displacement is bounded by the count times the sum of successive squared errors. -/
theorem vector_successive_le {count size : Nat} (values : Fin (count + 1) → Vec Canonical size)
    (charges : Fin count → Rational)
    (paid : ∀ index, vector (zipWith (· - ·) (values index.castSucc) (values index.succ)) ≤ charges index) :
    vector (zipWith (· - ·) (values 0) (values (Fin.last count))) ≤ (count : Rational) * sumFin charges := by
  let differences := fun (index : Fin count) (row : Fin size) => values index.castSucc row - values index.succ row
  have read (row : Fin size) :
      (zipWith (· - ·) (values 0) (values (Fin.last count))) row =
        sumFin (fun index => differences index row) := by
    rw [zipWith_apply]
    have telescoped := sumFin_successive_differences (fun index => values index row)
    have reversed := sumFin_congr (fun index : Fin count =>
      show differences index row = -(values index.succ row - values index.castSucc row) by
        dsimp only [differences]
        ring1)
    rw [reversed, sumFin_neg, telescoped]
    ring1
  have countNonnegative := Cast.Order.natCast_le_direct (m := 0) (n := count) (Nat.zero_le count)
  calc
    _ = sumFin (fun row => normSq (sumFin (fun index => differences index row))) :=
      sumFin_congr (fun row => congrArg normSq (read row))
    _ ≤ sumFin (fun row => (count : Rational) * sumFin (fun index => normSq (differences index row))) :=
      sumFin_le (fun row => normSq_sumFin_le_count_mul_sumFin _ _ (fun _ => Order.Basic.le_refl _))
    _ = (count : Rational) * sumFin (fun index =>
        vector (zipWith (· - ·) (values index.castSucc) (values index.succ))) := by
      rw [sumFin_mul_left, sumFin_swap]
      apply congrArg ((count : Rational) * ·)
      exact sumFin_congr (fun index => sumFin_congr (fun row =>
        congrArg normSq (zipWith_apply (fun first last : Canonical => first - last)
          (values index.castSucc) (values index.succ) row).symm))
    _ ≤ _ := mul_le_mul_of_nonneg_left_direct (sumFin_le paid) countNonnegative

/-- Bound the squared difference of two vectors by the two actual differences through an intermediate vector. -/
theorem vector_sub_le_via {size : Nat} (first middle last : Vec Canonical size) :
    vector (zipWith (· - ·) first last) ≤
      2 * (vector (zipWith (· - ·) first middle) + vector (zipWith (· - ·) middle last)) := by
  unfold vector
  rewrite [← sumFin_add, ← sumFin_mul_left]
  apply sumFin_le
  intro row
  simp only [zipWith_apply]
  exact Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_le_via (first row) (middle row) (last row)

/-- The quadrance of the difference of two actual endpoint vectors is symmetric. -/
theorem vector_sub_swap {size : Nat} (first last : Vec Canonical size) :
    vector (zipWith (· - ·) first last) = vector (zipWith (· - ·) last first) := by
  unfold vector
  apply sumFin_congr
  intro row
  rewrite [zipWith_apply, zipWith_apply]
  exact (congrArg normSq
    (show first row - last row = -(last row - first row) by ring1)).trans (normSq_neg _)

end Purelib.LinearAlgebra.Gaussian.Norm

end
