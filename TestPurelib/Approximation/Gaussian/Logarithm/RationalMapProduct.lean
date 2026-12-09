module

import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm.Product
import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Request

import Purelib.RationalFunctions.Curve.Turning.RationalMapProduct
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Independent scans of an actual nonconstant rational circle and its product. -/

namespace TestPurelib.Approximation.Gaussian.Logarithm.RationalMapProduct

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve
open RationalCurve
open RationalCurve.Turning
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane
open Turn.Path

/-- The original quarter circle and its actual rational-curve square. -/
private def factor := Circle.circle 1
private def square := factor.mul factor

/-- The three original polynomial preparations. -/
private def left := Prepared.ofCurve factor 0 1
private def right := Prepared.ofCurve factor 0 1
private def product := Prepared.ofCurve square 0 1

/-- Both factor and product denominators are defined at every physical time. -/
private theorem factor_defined (time : Rational) : factor.denominatorAt time ≠ 0 :=
  Circle.circle_denominator_ne 1 time

private theorem square_defined (time : Rational) : square.denominatorAt time ≠ 0 :=
  denominatorAt_mul_ne factor factor time (factor_defined time) (factor_defined time)

/-- The original circle denominator has unit lower quadrance. -/
private theorem factor_denominator_bound (time : Rational) : 1 ≤ (factor.denominatorAt time).normSq := by
  change 1 ≤ ((Circle.circle 1).denominatorAt time).normSq
  rewrite [Circle.circle_denominatorAt]
  change 1 ≤ (time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0
  have floor : (1 : Rational) ≤ time ^ 2 + 1 :=
    (show (1 : Rational) = 0 + 1 by decide).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl 1))
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) floor 2
  rewrite [one_pow] at squared
  exact squared.trans_eq (by ring1)

/-- Product denominator clearance is derived from the two original denominators. -/
private theorem square_denominator_bound (time : Rational) : 1 ≤ (square.denominatorAt time).normSq := by
  change 1 ≤ ((factor.mul factor).denominatorAt time).normSq
  rewrite [denominatorAt_mul, Canonical.normSq_mul]
  exact (show (1 : Rational) = 1 * 1 by decide).trans_le
    (Arithmetic.mul_le_mul_direct (factor_denominator_bound time) (factor_denominator_bound time)
      (by decide) (Canonical.normSq_nonneg _))

/-- The actual product point has unit quadrance throughout the original domain. -/
private theorem square_point_bound (time : Rational) : 1 ≤ (square.point time).normSq := by
  change 1 ≤ ((factor.mul factor).point time).normSq
  rewrite [point_mul factor factor time (factor_defined time) (factor_defined time), Canonical.normSq_mul]
  change 1 ≤ ((Circle.circle 1).point time).normSq * ((Circle.circle 1).point time).normSq
  rewrite [Circle.normSq_circle_point]
  decide

/-- The product's own scanner consumes a whole-interval clearance certificate. -/
private def clearance := product.clearance (⟨0, 1, by decide⟩ : Rat.Interval.Bounds)
  1 1 (by decide) (by decide) (fun time _ => square_defined time)
  (fun time _ => square_denominator_bound time) (fun time _ => square_point_bound time)

/-- The two factor scans and the actual product scan are independently retained. -/
private def leftScan := Circle.comparison 1 (by decide) left (by decide)
private def rightScan := Circle.comparison 1 (by decide) right (by decide)
private def productScan := Winding.Comparison.scan product.edge (parameter := (1 : Rational)) (by decide)
  (by rewrite [product.edge_start, product.edge_stop]; decide) clearance

/-- Two closed intervals with the same endpoints retain the same bounds. -/
private theorem bounds_eq (first second : Rat.Interval.Bounds)
    (lower : first.lower = second.lower) (upper : first.upper = second.upper) : first = second := by
  cases first with
  | mk firstLower firstUpper firstValid =>
    cases second with
    | mk secondLower secondUpper secondValid =>
      cases lower
      cases upper
      rfl

/-- The retained scans cover the same physical unit interval. -/
private theorem right_interval : rightScan.interval = leftScan.interval :=
  bounds_eq _ _ ((rightScan.start_eq.trans right.edge_start).trans
    (leftScan.start_eq.trans left.edge_start).symm)
    ((rightScan.stop_eq.trans right.edge_stop).trans (leftScan.stop_eq.trans left.edge_stop).symm)

/-- The product scan covers that same original interval. -/
private theorem product_interval : productScan.interval = leftScan.interval :=
  bounds_eq _ _ ((productScan.start_eq.trans product.edge_start).trans
    (leftScan.start_eq.trans left.edge_start).symm)
    ((productScan.stop_eq.trans product.edge_stop).trans (leftScan.stop_eq.trans left.edge_stop).symm)

/-- The original common interval has distinct endpoints. -/
private theorem proper : leftScan.interval.lower < leftScan.interval.upper := by
  rewrite [leftScan.start_eq, left.edge_start, leftScan.stop_eq, left.edge_stop]
  decide

/-- The actual product travels from the positive to the negative real axis. -/
theorem product_axis_endpoints : square.point 0 = 1 ∧ square.point 1 = -1 := by
  constructor
  · change ((factor.mul factor).point 0) = 1
    rewrite [point_mul factor factor 0 (factor_defined 0) (factor_defined 0)]
    change (Circle.circle 1).point 0 * (Circle.circle 1).point 0 = 1
    rewrite [Circle.circle_point_zero]
    decide
  · change ((factor.mul factor).point 1) = -1
    rewrite [point_mul factor factor 1 (factor_defined 1) (factor_defined 1)]
    change (Circle.circle 1).point 1 * (Circle.circle 1).point 1 = -1
    rewrite [Circle.circle_point_one]
    decide

/-- The same actual three scans retain the product of their original endpoint directions. -/
theorem actual_product_directions :
    productScan.traversal.initial.direction = Turn.Direction.multiply leftScan.traversal.positive
      leftScan.traversal.initial.direction rightScan.traversal.initial.direction ∧
    productScan.traversal.terminal.direction = Turn.Direction.multiply leftScan.traversal.positive
      leftScan.traversal.terminal.direction rightScan.traversal.terminal.direction :=
  Prepared.product_directions left right product leftScan rightScan productScan
    right_interval product_interval (fun time _ => factor_defined time) (fun time _ => factor_defined time)

/-- Any actual synchronized cells on these original curves read their actual product position. -/
theorem actual_cell_positions
    {leftSource leftTarget rightSource rightTarget : Logarithm.BranchAt factor}
    {productSource productTarget : Logarithm.BranchAt square}
    (leftCell : Logarithm.Cell.Oriented left.differential leftSource leftTarget)
    (rightCell : Logarithm.Cell.Oriented right.differential rightSource rightTarget)
    (productCell : Logarithm.Cell.Oriented product.differential productSource productTarget)
    (rightMap : Logarithm.Cell.Oriented.map rightCell = Logarithm.Cell.Oriented.map leftCell)
    (productMap : Logarithm.Cell.Oriented.map productCell = Logarithm.Cell.Oriented.map leftCell)
    (rightDirection : rightCell.isBackward = leftCell.isBackward)
    (productDirection : productCell.isBackward = leftCell.isBackward)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    product.position 1 (Logarithm.Cell.Oriented.sortedReading productCell time) =
      left.position 1 (Logarithm.Cell.Oriented.sortedReading leftCell time) *
        right.position 1 (Logarithm.Cell.Oriented.sortedReading rightCell time) :=
  Prepared.product_position_at_cells left right product leftCell rightCell productCell
    rightMap productMap rightDirection productDirection time lower upper

/-- The independently scanned actual product has the original factor turns and endpoint carries. -/
theorem actual_product :
    Turn.Lifted.compose leftScan.traversal.turn rightScan.traversal.turn = productScan.traversal.turn ∧
      productScan.traversal.crossings = leftScan.traversal.crossings + rightScan.traversal.crossings +
        Turn.Direction.carry leftScan.traversal.positive leftScan.traversal.terminal.direction
          rightScan.traversal.terminal.direction -
        Turn.Direction.carry leftScan.traversal.positive leftScan.traversal.initial.direction
          rightScan.traversal.initial.direction := by
  exact Prepared.product_readings left right product leftScan rightScan productScan
    right_interval product_interval proper (fun time _ => factor_defined time) (fun time _ => factor_defined time)

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent (exact)
open Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic (ChannelCursor)
open Purelib.Approximation.Gaussian.Name.Coherent.CCL.Request (CompatibleRequests)

/-- Opposite positive dyadic factors give compatible native requests for log one and the sum, at any bit count. -/
def reciprocalFactorRequests (target : Rational) (positive : 0 < target) (bits : Nat) :
    CompatibleRequests (ChannelCursor.initial (exact 1 (by decide)))
      (ChannelCursor.initial ((exact 2 (by decide)).add (exact (1 / 2) (by decide))))
      [] [] target positive bits := by
  have law := Approximation.Gaussian.Logarithm.Positive.exact_mul 2 (1 / 2) (by decide) (by decide)
  have unit : exact (2 * (1 / 2)) (Arithmetic.mul_pos_direct (by decide) (by decide)) = exact 1 (by decide) := rfl
  rw [unit] at law
  exact law.request [] [] target positive bits

end TestPurelib.Approximation.Gaussian.Logarithm.RationalMapProduct
