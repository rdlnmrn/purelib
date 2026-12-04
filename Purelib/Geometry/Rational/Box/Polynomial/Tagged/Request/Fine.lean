module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Request
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Fineness of the original tagged request mesh -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational

/-- The original requested mesh is fine at the square of its own positive radius.

The selected model's nonnegative slope makes its weighted tolerance no larger
than the original squared-radius budget. No new mesh or model is selected.
-/
theorem requestMesh_fine_radius (box : Box) (model : Sparse Rational 2)
    (radius : Rational) (positive : 0 < radius) :
    (requestMesh box model radius).Fine (radius ^ 2) := by
  let slope := (Sparse.Bounds.bounds model box.coordinateSqBound).slope
  let budget := requestBudget radius
  let tolerance := requestTolerance box model radius
  have slopeNonnegative : 0 ≤ slope :=
    (Sparse.Bounds.nonnegative model box.coordinateSqBound box.coordinateSqBound_nonneg).2
  have budgetPositive : 0 < budget := by
    apply Fraction.Order.Field.div_pos_direct _ (by decide +kernel)
    rw [pow_two]
    exact Arithmetic.mul_pos_direct positive positive
  have tolerancePositive : 0 < tolerance := Budget.Weighted.allowance_positive budgetPositive slopeNonnegative
  have denominatorPositive : 0 < slope + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct slopeNonnegative (by decide)
  have denominatorLower : 1 ≤ slope + 1 := by
    have lower := Arithmetic.add_le_add_direct slopeNonnegative (le_refl (1 : Rational))
    exact (show (1 : Rational) = 0 + 1 by ring1).trans_le lower
  have toleranceBound : tolerance ≤ budget := by
    calc
      tolerance = 1 * tolerance := by ring1
      _ ≤ (slope + 1) * tolerance :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct denominatorLower tolerancePositive.le
      _ = budget := by
        change (slope + 1) * (budget / (slope + 1)) = budget
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  have budgetBound : budget ≤ radius ^ 2 := by
    apply (Fraction.Order.Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 80)).2
    calc
      radius ^ 2 = radius ^ 2 * 1 := by ring1
      _ ≤ radius ^ 2 * 80 := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (by decide +kernel : (1 : Rational) ≤ 80) (Arithmetic.sq_nonneg_direct radius)
  exact Tagged.Mesh.Fine.mono (requestMesh box model radius)
    (Tagged.Mesh.forTolerance_fine box tolerance tolerancePositive) (toleranceBound.trans budgetBound)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

end
