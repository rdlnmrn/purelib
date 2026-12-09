module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Comparing the original Horner fold to a common coefficient ceiling -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Horner

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order

/-- Bound both original Horner accumulators by the fold with a uniformly larger coefficient quadrance.

The two folds have the exact same length. The actual coefficients may
vary from entry to entry. A common reference coefficient supplies only
a norm ceiling, with the retained larger radius and both starting bounds.
-/
public theorem fold_bounds_le_of_uniform (coefficients : List Canonical)
    {small large : Rational} (smallNonnegative : 0 ≤ small) (radiusBound : small ≤ large)
    (reference : Canonical) (uniform : ∀ coefficient ∈ coefficients, normSq coefficient ≤ normSq reference)
    (left right : Bounds.Horner) (valueNonnegative : 0 ≤ left.value) (slopeNonnegative : 0 ≤ left.slope)
    (valueBound : left.value ≤ right.value) (slopeBound : left.slope ≤ right.slope) :
    let ceiling := (List.replicate coefficients.length reference).foldl (step large) right
    let actual := coefficients.foldl (step small) left
    actual.value ≤ ceiling.value ∧ actual.slope ≤ ceiling.slope := by
  induction coefficients generalizing left right with
  | nil => exact ⟨valueBound, slopeBound⟩
  | cons coefficient coefficients ih =>
      have nextValue : 0 ≤ (step small left coefficient).value :=
        Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
          (Arithmetic.mul_nonneg_direct valueNonnegative smallNonnegative) (normSq_nonneg coefficient))
      have nextSlope : 0 ≤ (step small left coefficient).slope :=
        Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
          (Arithmetic.mul_nonneg_direct slopeNonnegative smallNonnegative) valueNonnegative)
      have headBound := uniform coefficient (.head _)
      have valueRead : (step small left coefficient).value ≤ (step large right reference).value :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (add_le_add (Arithmetic.mul_le_mul_direct valueBound radiusBound smallNonnegative
            (valueNonnegative.trans valueBound)) headBound) (by decide)
      have slopeRead : (step small left coefficient).slope ≤ (step large right reference).slope :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (add_le_add (Arithmetic.mul_le_mul_direct slopeBound radiusBound smallNonnegative
            (slopeNonnegative.trans slopeBound)) valueBound) (by decide)
      simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
      exact ih (fun value member => uniform value (.tail _ member)) _ _ nextValue nextSlope valueRead slopeRead

end Purelib.Polynomial.Dense.Gaussian.Bounds.Horner
