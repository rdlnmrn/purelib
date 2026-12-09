module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Interval.Increment
public import Purelib.RationalFunctions.Ascending.Rational.Derivative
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
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (ordered : first ≤ last)
    (sign : ∀ time, first ≤ time → time ≤ last → (expression.derivativeEval (ofCoordinate time)).re ≤ 0) :
    (expression.eval (ofCoordinate last)).re ≤ (expression.eval (ofCoordinate first)).re := by
  let span : Interval := ⟨first, last, ordered⟩
  let read (time : Rational) := (expression.eval (ofCoordinate time)).re
  let opposite (time : Rational) := -read time
  have localBound : ∀ {x y}, span.Contains x → span.Contains y → y ≤ x →
      0 * (x - y) - rates.remainder * (x - y) ^ 2 ≤ opposite x - opposite y := by
    intro x y xIn yIn xy
    have estimate := rates.firstOrder x y
      ⟨firstInside.1.trans xIn.1, xIn.2.trans lastInside.2⟩
      ⟨firstInside.1.trans yIn.1, yIn.2.trans lastInside.2⟩
    let tangent := (expression.derivativeEval (ofCoordinate y)).re
    let width := x - y
    let error := read x - read y - tangent * width
    have upper : error ≤ rates.remainder * width ^ 2 :=
      (Basic.le_max_left error (-error)).trans estimate
    have tangentNonpositive : tangent * width ≤ 0 :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (sign y yIn.1 yIn.2) (Arithmetic.sub_nonneg_direct xy)).trans_eq
        (by ring1)
    have remainder := Arithmetic.add_le_add_direct (Arithmetic.neg_le_neg_direct upper)
      (Arithmetic.neg_le_neg_direct tangentNonpositive)
    calc
      _ = -(rates.remainder * width ^ 2) + -0 := by dsimp only [width]; ring1
      _ ≤ -error + -(tangent * width) := remainder
      _ = _ := by dsimp only [error, opposite]; ring1
  have paid := Purelib.Data.Rat.Interval.Increment.remove_quadratic opposite span 0
    rates.remainder localBound
    ⟨ordered, Basic.le_refl _⟩ ⟨Basic.le_refl _, ordered⟩ ordered
  have exactDifference : (expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re =
      opposite last - opposite first := by dsimp only [opposite, read]; ring1
  rw [show (0 : Rational) * (last - first) = 0 by ring1, ← exactDifference] at paid
  exact Arithmetic.le_of_sub_nonneg_direct paid

/-- The squared denominator preserves a nonpositive derivative numerator on the original domain. -/
private theorem derivativeEval_re_nonpositive_of_defined (expression : RationalPolynomial) (time : Rational)
    (defined : expression.Defined (ofCoordinate time))
    (sign : Evaluation.scalarEval time expression.derivative.numerator ≤ 0) :
    (expression.derivativeEval (ofCoordinate time)).re ≤ 0 := by
  have nonzero : Evaluation.scalarEval time expression.denominator ≠ 0 := by
    intro zero
    apply defined
    exact (GaussianEvaluation.eval_scalar time expression.denominator).trans (by rw [zero]; rfl)
  have positive := Arithmetic.exact_rational_sq_pos nonzero
  have denominator :
      Evaluation.scalarEval time expression.derivative.denominator =
        Evaluation.scalarEval time expression.denominator ^ 2 := by
    change Evaluation.scalarEval time
      (Polynomial.Ascending.Rational.Basic.mul expression.denominator expression.denominator) = _
    rw [Evaluation.scalarEval_mul]
    ring1
  have derivativeNonzero : Evaluation.scalarEval time expression.derivative.denominator ≠ 0 := by
    rw [denominator]
    exact positive.ne'
  rw [← expression.derivative_eval]
  change (expression.derivative.eval ⟨time, 0⟩).re ≤ 0
  rw [expression.derivative.eval_scalar time derivativeNonzero]
  change Evaluation.scalarEval time expression.derivative.numerator /
    Evaluation.scalarEval time expression.derivative.denominator ≤ 0
  rw [denominator, Fraction.Field.div_eq_mul_inv_direct]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct sign
    (Field.inv_pos_direct positive).le).trans_eq (Fraction.Field.zero_mul_direct _)

/-- A nonpositive cleared numerator gives a nonpositive total quotient-rule evaluation.

At a zero denominator the total evaluator returns zero.
-/
public theorem derivativeEval_re_nonpositive (expression : RationalPolynomial) (time : Rational)
    (sign : Evaluation.scalarEval time expression.derivative.numerator ≤ 0) :
    (expression.derivativeEval (ofCoordinate time)).re ≤ 0 := by
  by_cases zero : GaussianEvaluation.eval expression.denominator (ofCoordinate time) = 0
  · have derivativeZero : expression.derivativeEval (ofCoordinate time) = 0 := by
      dsimp only [derivativeEval]
      rw [zero, Purelib.Data.Gaussian.Basic.mul_zero,
        Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv, Purelib.Data.Gaussian.Basic.mul_zero,
        show (0 : Canonical)⁻¹ = 0 from
          (Purelib.Data.Gaussian.Field.inv_eq 0).trans Purelib.Data.Gaussian.Field.inv_zero,
        Purelib.Data.Gaussian.Basic.mul_zero]
    rw [derivativeZero]
    exact Basic.le_refl 0
  · exact expression.derivativeEval_re_nonpositive_of_defined time zero sign

/-- The retained first-order bound and the cleared numerator sign on the segment imply nonincrease. -/
public theorem FirstOrderBounds.nonincreasing_of_numerator_nonpositive
    {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} {floor : ReducedFloor expression interval rangeBound}
    (rates : FirstOrderBounds floor)
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (ordered : first ≤ last)
    (sign : ∀ time, first ≤ time → time ≤ last →
      Evaluation.scalarEval time expression.derivative.numerator ≤ 0) :
    (expression.eval (ofCoordinate last)).re ≤ (expression.eval (ofCoordinate first)).re :=
  rates.nonincreasing firstInside lastInside ordered (fun time lower upper =>
    expression.derivativeEval_re_nonpositive time (sign time lower upper))

/-- A uniform inverse secant bound yields the reciprocal lower bound on the absolute derivative
everywhere on a proper interval. -/
public theorem FirstOrderBounds.one_le_inverseSlope_mul_abs_derivative
    {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} {floor : ReducedFloor expression interval rangeBound}
    (rates : FirstOrderBounds floor) (proper : interval.lower < interval.upper)
    (inverseSlope : Rational)
    (inverseBound : ∀ first last, interval.Contains first → interval.Contains last →
      Fraction.abs (first - last) ≤
        inverseSlope *
          Fraction.abs ((expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re))
    (time : Rational) (inside : interval.Contains time) :
    1 ≤ inverseSlope * Fraction.abs ((expression.derivativeEval (ofCoordinate time)).re) := by
  have nonnegative : 0 ≤ inverseSlope := by
    by_cases nonneg : 0 ≤ inverseSlope
    · exact nonneg
    · have neg : inverseSlope < 0 := Arithmetic.lt_of_not_ge_direct nonneg
      have endpointBound := inverseBound interval.upper interval.lower
        ⟨proper.le, Basic.le_refl _⟩ ⟨Basic.le_refl _, proper.le⟩
      have distPos : 0 < Fraction.abs (interval.upper - interval.lower) := by
        rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_pos_direct proper).le]
        exact Arithmetic.sub_pos_direct proper
      let valueGap := (expression.eval (ofCoordinate interval.upper)).re -
        (expression.eval (ofCoordinate interval.lower)).re
      have rhsNonpos : inverseSlope * Fraction.abs valueGap ≤ 0 := by
        have negPos : 0 < -inverseSlope := by
          have subPos := Arithmetic.sub_pos_direct neg
          rwa [show (0 : Rational) - inverseSlope = -inverseSlope by ring1] at subPos
        have scaled := Arithmetic.mul_nonneg_direct negPos.le
          (Arithmetic.abs_nonneg_direct valueGap)
        have flipped := Arithmetic.neg_le_neg_direct scaled
        rw [show -(-inverseSlope * Fraction.abs valueGap) = inverseSlope * Fraction.abs valueGap by ring1,
          show -(0 : Rational) = 0 by ring1] at flipped
        exact flipped
      exact ((distPos.trans_le endpointBound).trans_le rhsNonpos).2 (Basic.le_refl 0) |>.elim
  by_cases strong : 1 ≤ inverseSlope * Fraction.abs ((expression.derivativeEval (ofCoordinate time)).re)
  · exact strong
  · exfalso
    let deriv := (expression.derivativeEval (ofCoordinate time)).re
    let gap := 1 - inverseSlope * Fraction.abs deriv
    have gapPositive : 0 < gap := Arithmetic.sub_pos_direct (Arithmetic.lt_of_not_ge_direct strong)
    let scale := inverseSlope * rates.remainder
    let step := gap / (1 + scale)
    have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct nonnegative rates.remainderNonnegative
    have scalePositive : 0 < 1 + scale := calc
      (0 : Rational) < 1 := zero_lt_one
      (1 : Rational) = 0 + 1 := by ring1
      _ ≤ scale + 1 := Arithmetic.add_le_add_right_direct scaleNonnegative 1
      _ = 1 + scale := by ring1
    have stepPositive : 0 < step := Field.div_pos_direct gapPositive scalePositive
    have stepProduct : (1 + scale) * step = gap := by
      dsimp only [step]
      rw [mul_comm]
      exact Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne'
    have contradict (other : Rational) (otherInside : interval.Contains other)
        (widthPositive : 0 < Fraction.abs (other - time))
        (widthSmall : Fraction.abs (other - time) ≤ step) : False := by
      let width := Fraction.abs (other - time)
      have remainder := rates.firstOrder other time otherInside inside
      rw [← Bounds.Abs.abs_sq_direct] at remainder
      have valueDiff :
          Fraction.abs ((expression.eval (ofCoordinate other)).re - (expression.eval (ofCoordinate time)).re) ≤
            Fraction.abs deriv * width + rates.remainder * width ^ 2 := by
        have split :
            (expression.eval (ofCoordinate other)).re - (expression.eval (ofCoordinate time)).re =
              ((expression.eval (ofCoordinate other)).re - (expression.eval (ofCoordinate time)).re -
                deriv * (other - time)) + deriv * (other - time) := by ring1
        rw [split]
        have tri := Bounds.Abs.abs_add_le_direct
          ((expression.eval (ofCoordinate other)).re - (expression.eval (ofCoordinate time)).re -
            deriv * (other - time))
          (deriv * (other - time))
        rw [Bounds.Abs.abs_mul_direct] at tri
        have sumBound := Arithmetic.add_le_add_direct remainder (Basic.le_refl (Fraction.abs deriv * width))
        exact tri.trans (by rw [show Fraction.abs deriv * width + rates.remainder * width ^ 2 =
          rates.remainder * width ^ 2 + Fraction.abs deriv * width by ring1]; exact sumBound)
      have lower := (inverseBound other time otherInside inside).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct valueDiff nonnegative)
      have gapBound : gap * width ≤ scale * width ^ 2 := by
        have sub := Arithmetic.sub_le_sub_right_direct lower (inverseSlope * Fraction.abs deriv * width)
        rw [show width - inverseSlope * Fraction.abs deriv * width = gap * width by dsimp only [gap]; ring1,
          show inverseSlope * (Fraction.abs deriv * width + rates.remainder * width ^ 2) -
            inverseSlope * Fraction.abs deriv * width = scale * width ^ 2 by dsimp only [scale]; ring1] at sub
        exact sub
      have product := Arithmetic.mul_le_mul_of_nonneg_left_direct widthSmall scalePositive.le
      rw [stepProduct, show (1 + scale) * width = scale * width + width by ring1] at product
      have enlarged : scale * width < scale * width + width := calc
        _ = scale * width + 0 := by ring1
        _ < _ := Arithmetic.add_lt_add_left_direct widthPositive (scale * width)
      have productSmall := enlarged.trans_le product
      have tooSmall := Arithmetic.mul_lt_mul_of_pos_right_direct productSmall widthPositive
      rw [show (scale * width) * width = scale * width ^ 2 by ring1] at tooSmall
      exact tooSmall.2 gapBound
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

/-- A uniform inverse secant bound excludes a zero derivative on a proper interval. -/
public theorem FirstOrderBounds.derivative_ne_zero {expression : RationalPolynomial} {interval : Interval.Bounds}
    {rangeBound : Rational} {floor : ReducedFloor expression interval rangeBound}
    (rates : FirstOrderBounds floor) (proper : interval.lower < interval.upper)
    (inverseSlope : Rational)
    (inverseBound : ∀ first last, interval.Contains first → interval.Contains last →
      Fraction.abs (first - last) ≤
        inverseSlope *
          Fraction.abs ((expression.eval (ofCoordinate first)).re - (expression.eval (ofCoordinate last)).re))
    (time : Rational) (inside : interval.Contains time) :
    (expression.derivativeEval (ofCoordinate time)).re ≠ 0 := by
  have bound := rates.one_le_inverseSlope_mul_abs_derivative proper inverseSlope inverseBound time inside
  intro zero
  rw [zero, Bounds.Abs.abs_of_nonnegative (Basic.le_refl 0), mul_zero] at bound
  exact (lt_irrefl 0 (zero_lt_one.trans_le bound)).elim

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
