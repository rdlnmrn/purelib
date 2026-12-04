module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Request
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Bounds for the actual whole-box source

The original family certificate supplies the same polynomial residual at every
point of the original box. Its finite coefficients and endpoint bounds give
an executable magnitude and an oscillation request without a compactness premise.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}

/-- The actual differentiated polynomial at the original family's given depth. -/
@[expose] def sourceModel (horizontal vertical : Nat → Sparse Rational 2) (depth : Nat) : Sparse Rational 2 :=
  Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))

/-- A finite squared magnitude bound derived from the original depth-zero model and residual. -/
@[expose] def sourceMagnitude (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) : Rational :=
  2 * (quarterRadius scale 0 +
    (Sparse.Bounds.bounds (sourceModel horizontal vertical 0) box.coordinateSqBound).value)

/-- The radius request corresponding to a positive squared oscillation allowance. -/
@[expose] def sourceRadius (target : Rational) : Rational := target / (target + 1)

/-- The same request-selected original model determines a positive coordinate-square tolerance. -/
@[expose] def sourceTolerance (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale target : Rational) : Rational :=
  let radius := sourceRadius target
  requestTolerance box (sourceModel horizontal vertical (requestDepth scale radius)) radius

/-- Every original box point obeys the endpoint-computed coordinate square bound. -/
private theorem coordinate_sq_le (box : Box) (point : Canonical) (inside : box.Contains point)
    (index : Fin 2) :
    (if index.val = 0 then point.re else point.im) ^ 2 ≤ box.coordinateSqBound := by
  by_cases zero : index.val = 0
  · rw [ite_eq_left zero, Box.coordinateSqBound_eq_original]
    exact (Box.sq_le_endpoint_max inside.1 inside.2.1).trans (Basic.le_max_left _ _)
  · rw [ite_eq_right zero, Box.coordinateSqBound_eq_original]
    exact (Box.sq_le_endpoint_max inside.2.2.1 inside.2.2.2).trans (Basic.le_max_right _ _)

/-- The original source value at every actual box point has the computed finite magnitude bound. -/
theorem source_sq_le (integrates : Integrates family source scale program)
    (point : Canonical) (inside : box.Contains point) :
    source point ^ 2 ≤ sourceMagnitude box horizontal vertical scale := by
  let model := sourceModel horizontal vertical 0
  let value := model.eval (fun index => if index.val = 0 then point.re else point.im)
  have residual := integrates.residual 0 point inside
  have polynomial := Sparse.Bounds.value_sq_le model box.coordinateSqBound box.coordinateSqBound_nonneg
    (fun index => if index.val = 0 then point.re else point.im) (coordinate_sq_le box point inside)
  calc
    source point ^ 2 = ((source point - value) + value) ^ 2 := by ring1
    _ ≤ 2 * ((source point - value) ^ 2 + value ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct residual polynomial) (by decide)

/-- Every positive squared-error request yields a positive tolerance, including zero slope. -/
theorem sourceTolerance_pos (_integrates : Integrates family source scale program)
    (target : Rational) (positive : 0 < target) :
    0 < sourceTolerance box horizontal vertical scale target := by
  let radius := sourceRadius target
  let model := sourceModel horizontal vertical (requestDepth scale radius)
  have radiusPositive : 0 < radius := Request.Square.gapTarget_pos positive
  have budgetPositive : 0 < requestBudget radius := by
    apply Fraction.Order.Field.div_pos_direct _ (by decide +kernel)
    rw [pow_two]
    exact Arithmetic.mul_pos_direct radiusPositive radiusPositive
  have slopeNonnegative := (Sparse.Bounds.nonnegative model box.coordinateSqBound box.coordinateSqBound_nonneg).2
  exact Budget.Weighted.allowance_positive budgetPositive slopeNonnegative

/-- Close original box points have source oscillation below every positive squared allowance.

The depth, polynomial and coordinate tolerance are exactly those selected from
the original family and request. The proof uses the two actual source residuals
and the computed coefficient slope at the box's endpoint-derived radius.
-/
theorem source_difference_sq_lt (integrates : Integrates family source scale program)
    (target : Rational) (positive : 0 < target) (first last : Canonical)
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (movement : ∀ index : Fin 2,
      ((if index.val = 0 then first.re else first.im) -
        (if index.val = 0 then last.re else last.im)) ^ 2 ≤
          sourceTolerance box horizontal vertical scale target) :
    (source first - source last) ^ 2 < target := by
  let radius := sourceRadius target
  let budget := requestBudget radius
  let depth := requestDepth scale radius
  let model := sourceModel horizontal vertical depth
  let slope := (Sparse.Bounds.bounds model box.coordinateSqBound).slope
  let tolerance := sourceTolerance box horizontal vertical scale target
  have radiusPositive : 0 < radius := Request.Square.gapTarget_pos positive
  have budgetPositive : 0 < budget := by
    apply Fraction.Order.Field.div_pos_direct _ (by decide +kernel)
    rw [pow_two]
    exact Arithmetic.mul_pos_direct radiusPositive radiusPositive
  have residual := (Geometric.Search.firstQuarterBelow_accurate scale integrates.nonnegative 0 budget budgetPositive).le
  have slopeNonnegative : 0 ≤ slope :=
    (Sparse.Bounds.nonnegative model box.coordinateSqBound box.coordinateSqBound_nonneg).2
  have tolerancePositive : 0 < tolerance := integrates.sourceTolerance_pos target positive
  have spatial := Budget.Weighted.mul_allowance_le budgetPositive.le slopeNonnegative
  have sumBound := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct residual spatial) residual
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound (by decide : (0 : Rational) ≤ 3)
  have radiusSquare := Request.Square.gapTarget_sq_lt_target positive
  have budgetEq : 80 * budget = radius ^ 2 := by
    change 80 * (radius ^ 2 / 80) = radius ^ 2
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have small : 3 * (budget + budget + budget) ≤ radius ^ 2 := by
    calc
      _ = 9 * budget := by ring1
      _ ≤ 80 * budget := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by decide +kernel : (9 : Rational) ≤ 80) budgetPositive.le
      _ = _ := budgetEq
  have variation := Tagged.source_variation_sq_le source model first last box.coordinateSqBound tolerance
    (quarterRadius scale depth) box.coordinateSqBound_nonneg tolerancePositive.le
    (coordinate_sq_le box first firstInside) (coordinate_sq_le box last lastInside) movement
    (integrates.residual depth first firstInside) (integrates.residual depth last lastInside)
  exact (variation.trans (paid.trans small)).trans_lt radiusSquare

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

end
