module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Dense.Derivative
import Purelib.Approximation.Rational.Segment.Increment
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # First-order real interval bounds of a retained rational quotient -/

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Rational.Bounds

set_option genInjectivity false in
/-- A uniform slope and first-order remainder bound for the exact original rational function.

The same reduced denominator floor certifies both bounds. Both compare the
actual scalar evaluations with their original quotient-rule derivative.
-/
public structure FirstOrderBounds {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} (floor : ReducedFloor expression interval rangeBound) where
  /-- The bound on the original function's absolute secant slope. -/
  slope : Rational
  /-- The originally selected slope is nonnegative. -/
  slopeNonnegative : 0 ≤ slope
  /-- The bound on the first-order remainder divided by the squared displacement. -/
  remainder : Rational
  /-- The originally selected remainder coefficient is nonnegative. -/
  remainderNonnegative : 0 ≤ remainder
  /-- The original two values differ by at most the slope times their parameter distance. -/
  difference : ∀ first last, interval.Contains first → interval.Contains last →
    Fraction.abs ((expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re) ≤
      slope * Fraction.abs (first - last)
  /-- The original first derivative pays the retained quadratic remainder at every pair of points. -/
  firstOrder : ∀ first last, interval.Contains first → interval.Contains last →
    Fraction.abs ((expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re -
      (expression.derivativeEval (ofCoordinate last)).re * (first - last)) ≤ remainder * (first - last) ^ 2

/-- The larger of one and a rational square coefficient gives a nonnegative rational magnitude ceiling. -/
private theorem factor_le_ceiling_sq (factor : Rational) : factor ≤ (max 1 factor) ^ 2 := by
  have positive : (1 : Rational) ≤ max 1 factor := Basic.le_max_left _ _
  have nonnegative : 0 ≤ max 1 factor := (by decide +kernel : (0 : Rational) ≤ 1).trans positive
  calc
    _ ≤ max 1 factor := Basic.le_max_right _ _
    _ = 1 * max 1 factor := by ring1
    _ ≤ max 1 factor * max 1 factor := Arithmetic.mul_le_mul_of_nonneg_right_direct positive nonnegative
    _ = _ := by ring1

/-- Move a coefficient times a square bound to an absolute bound using only rational comparison. -/
private theorem abs_le_of_scaled_sq {value delta scale : Rational} (positive : 0 ≤ delta)
    (paid : value ^ 2 ≤ scale * delta ^ 2) : Fraction.abs value ≤ max 1 scale * delta := by
  have ceiling : 0 ≤ max 1 scale := (by decide +kernel : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  apply Arithmetic.le_of_sq_le_sq_direct (Arithmetic.mul_nonneg_direct ceiling positive)
  rw [Bounds.Abs.abs_sq_direct]
  calc
    _ ≤ scale * delta ^ 2 := paid
    _ ≤ (max 1 scale) ^ 2 * delta ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (factor_le_ceiling_sq scale) (Arithmetic.sq_nonneg_direct delta)
    _ = _ := by ring1

/-- Compute both original interval bounds from one exact reduced denominator preparation.

The Horner and Taylor values consume the same original reduced factors.
Their square coefficients yield rational ceilings by comparison with one.
-/
@[noinline] public def ReducedFloor.firstOrderBounds {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} (floor : ReducedFloor expression interval rangeBound)
    (defined : ∀ point, interval.Contains point → expression.Defined (ofCoordinate point)) :
    FirstOrderBounds floor := by
  let result := floor.result
  let numerator := result.pFactor
  let denominator := result.qFactor
  let numeratorDerivative := Dense.Derivative.derivative numerator
  let denominatorDerivative := Dense.Derivative.derivative denominator
  let values := Quotient.Values.ofPolynomials numerator denominator numeratorDerivative denominatorDerivative interval
  let change := Quotient.differenceBound values.numeratorBounds values.denominatorBounds floor.floor
  let remainder := Quotient.remainderBound values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorTaylor values.denominatorTaylor floor.floor
  have nonnegative (scale : Rational) : 0 ≤ max 1 scale :=
    (by decide +kernel : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  have firstFactor : Dense.Rational.Factorization (Dense.toDense expression.numerator) result.gcd numerator := by
    apply Dense.Rational.Factorization.factorizationOfEvals
    exact result.pIdentity
  have lastFactor : Dense.Rational.Factorization (Dense.toDense expression.denominator) result.gcd denominator := by
    apply Dense.Rational.Factorization.factorizationOfEvals
    exact result.qIdentity
  refine ⟨max 1 change, nonnegative change, max 1 remainder, nonnegative remainder, ?_, ?_⟩
  · intro first last firstInside lastInside
    have estimate := Quotient.difference_sq_le numerator denominator interval
      values.numeratorBounds values.denominatorBounds values.numeratorBounds_original values.denominatorBounds_original
      floor.floor floor.positive floor.lower firstInside lastInside
    have paid := abs_le_of_scaled_sq (Arithmetic.abs_nonneg_direct (first - last))
      ((Bounds.Abs.abs_sq_direct (first - last)).symm ▸ estimate)
    rw [floor.readback first firstInside, floor.readback last lastInside]
    exact paid
  · intro first last firstInside lastInside
    have estimate := Quotient.remainder_sq_le numerator denominator numeratorDerivative denominatorDerivative
      interval rfl rfl values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
      values.denominatorDerivativeBounds values.numeratorBounds_original values.denominatorBounds_original
      values.numeratorDerivativeBounds_original values.denominatorDerivativeBounds_original
      values.numeratorTaylor values.denominatorTaylor values.numeratorTaylor_original values.denominatorTaylor_original
      floor.floor floor.positive floor.lower firstInside lastInside
    have squared : (first - last) ^ 4 = ((first - last) ^ 2) ^ 2 := by ring1
    rw [squared] at estimate
    have paid := abs_le_of_scaled_sq (Arithmetic.sq_nonneg_direct (first - last)) estimate
    rw [floor.readback first firstInside, floor.readback last lastInside,
      expression.dense_derivativeEval_factor _ _ rfl rfl result.gcd numerator denominator firstFactor lastFactor last
        (defined last lastInside)]
    exact paid

/-- A genuine nonpositive derivative makes the original rational function nonincreasing.

A finite subdivision removes the quadratic remainder using the same
original rational clock. The proof requires only the retained first-order
bound and the sign of the actual derivative on the original interval.
-/
public theorem FirstOrderBounds.nonincreasing {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} {floor : ReducedFloor expression interval rangeBound}
    (rates : FirstOrderBounds floor)
    (sign : ∀ time, interval.Contains time → (expression.derivativeEval (ofCoordinate time)).re ≤ 0)
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (ordered : first ≤ last) :
    (expression.eval (ofCoordinate last)).re ≤ (expression.eval (ofCoordinate first)).re := by
  let span : Interval := ⟨interval.lower, interval.upper, interval.valid⟩
  let read (time : Rational) := (expression.eval (ofCoordinate time)).re
  let opposite (time : Rational) := -read time
  have localBound : ∀ {x y}, span.Contains x → span.Contains y → y ≤ x →
      0 * (x - y) - rates.remainder * (x - y) ^ 2 ≤ opposite x - opposite y := by
    intro x y xIn yIn xy
    have estimate := rates.firstOrder x y xIn yIn
    let tangent := (expression.derivativeEval (ofCoordinate y)).re
    let width := x - y
    let error := read x - read y - tangent * width
    have upper : error ≤ rates.remainder * width ^ 2 :=
      (Basic.le_max_left error (-error)).trans estimate
    have tangentNonpositive : tangent * width ≤ 0 :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (sign y yIn) (Arithmetic.sub_nonneg_direct xy)).trans_eq
        (by ring1)
    have remainder := Arithmetic.add_le_add_direct (Arithmetic.neg_le_neg_direct upper)
      (Arithmetic.neg_le_neg_direct tangentNonpositive)
    calc
      _ = -(rates.remainder * width ^ 2) + -0 := by dsimp only [width]; ring1
      _ ≤ -error + -(tangent * width) := remainder
      _ = _ := by dsimp only [error, opposite]; ring1
  have paid := Purelib.Approximation.Rational.Segment.Increment.remove_quadratic opposite span 0
    rates.remainder rates.remainderNonnegative localBound lastInside firstInside ordered
  have exactDifference : (expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re =
      opposite last - opposite first := by dsimp only [opposite, read]; ring1
  rw [show (0 : Rational) * (last - first) = 0 by ring1, ← exactDifference] at paid
  exact Arithmetic.le_of_sub_nonneg_direct paid

/-- A uniform inverse secant bound excludes a zero derivative on a proper interval.

The original first-order remainder makes a zero derivative incompatible
with the inverse bound at a sufficiently close rational point. A point
at the right endpoint uses the same estimate from the left.
-/
public theorem FirstOrderBounds.derivative_ne_zero {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} {floor : ReducedFloor expression interval rangeBound}
    (rates : FirstOrderBounds floor) (proper : interval.lower < interval.upper)
    (inverseSlope : Rational) (nonnegative : 0 ≤ inverseSlope)
    (inverseBound : ∀ first last, interval.Contains first → interval.Contains last →
      Fraction.abs (first - last) ≤
        inverseSlope *
          Fraction.abs ((expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re))
    (time : Rational) (inside : interval.Contains time) :
    (expression.derivativeEval (ofCoordinate time)).re ≠ 0 := by
  intro zero
  let scale := inverseSlope * rates.remainder
  let step := (1 + scale)⁻¹
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct nonnegative rates.remainderNonnegative
  have scalePositive : 0 < 1 + scale := calc
    (0 : Rational) < 1 := by decide +kernel
    (1 : Rational) = 0 + 1 := by ring1
    _ ≤ scale + 1 := Arithmetic.add_le_add_right_direct scaleNonnegative 1
    _ = 1 + scale := by ring1
  have stepPositive : 0 < step := Field.inv_pos_direct scalePositive
  have stepProduct : (1 + scale) * step = 1 := Fraction.Field.mul_inv_cancel _ scalePositive.ne'
  have contradict (other : Rational) (otherInside : interval.Contains other)
      (widthPositive : 0 < Fraction.abs (other - time)) (widthSmall : Fraction.abs (other - time) ≤ step) : False := by
    let width := Fraction.abs (other - time)
    have remainder := rates.firstOrder other time otherInside inside
    have zeroMul (t : Rational) : 0 * t = 0 := by ring1
    have subZero (t : Rational) : t - 0 = t := by ring1
    rw [zero, zeroMul, subZero, ← Bounds.Abs.abs_sq_direct] at remainder
    have lower := (inverseBound other time otherInside inside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct remainder nonnegative)
    have product := Arithmetic.mul_le_mul_of_nonneg_left_direct widthSmall scalePositive.le
    rw [stepProduct, show (1 + scale) * width = scale * width + width by ring1] at product
    have enlarged : scale * width < scale * width + width := calc
      _ = scale * width + 0 := by ring1
      _ < _ := Arithmetic.add_lt_add_left_direct widthPositive (scale * width)
    have productSmall := enlarged.trans_le product
    have tooSmall := Arithmetic.mul_lt_mul_of_pos_right_direct productSmall widthPositive
    rw [show (scale * width) * width = inverseSlope * (rates.remainder * width ^ 2) by dsimp only [scale]; ring1,
      Fraction.Field.one_mul] at tooSmall
    exact tooSmall.2 lower
  by_cases before : time < interval.upper
  · let width := min step (interval.upper - time)
    have widthPositive : 0 < width := Basic.lt_min stepPositive (Arithmetic.sub_pos_direct before)
    have advances : time ≤ time + width := calc
      _ = 0 + time := by ring1
      _ ≤ width + time := Arithmetic.add_le_add_right_direct widthPositive.le time
      _ = _ := by ring1
    have source : interval.Contains (time + width) :=
      ⟨inside.1.trans advances,
        Arithmetic.le_of_sub_nonneg_direct (by
          have bound := Arithmetic.sub_nonneg_direct (Basic.min_le_right step (interval.upper - time))
          exact (show (interval.upper - time) - width = interval.upper - (time + width) by ring1) ▸ bound)⟩
    have exactWidth : Fraction.abs (time + width - time) = width := by
      rw [show time + width - time = width by ring1, Bounds.Abs.abs_of_nonnegative widthPositive.le]
    exact contradict (time + width) source (exactWidth.symm ▸ widthPositive)
      (exactWidth.symm ▸ Basic.min_le_left step (interval.upper - time))
  · have last : time = interval.upper :=
      Basic.le_antisymm _ _ inside.2 (Arithmetic.le_of_not_gt_direct before)
    let width := min step (time - interval.lower)
    have widthPositive : 0 < width := Basic.lt_min stepPositive (Arithmetic.sub_pos_direct (last.symm ▸ proper))
    have source : interval.Contains (time - width) := by
      constructor
      · apply Arithmetic.le_of_sub_nonneg_direct
        have bound := Arithmetic.sub_nonneg_direct (Basic.min_le_right step (time - interval.lower))
        exact (show (time - interval.lower) - width = time - width - interval.lower by ring1) ▸ bound
      · apply (Arithmetic.le_of_sub_nonneg_direct ?_).trans inside.2
        rw [show time - (time - width) = width by ring1]
        exact widthPositive.le
    have exactWidth : Fraction.abs (time - width - time) = width := by
      rw [show time - width - time = -width by ring1, Bounds.Abs.abs_neg_direct,
        Bounds.Abs.abs_of_nonnegative widthPositive.le]
    exact contradict (time - width) source (exactWidth.symm ▸ widthPositive)
      (exactWidth.symm ▸ Basic.min_le_left step (time - interval.lower))

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
