module

import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Ascending.Rational.Dense.Majorant
import Purelib.Polynomial.Ascending.Rational.Majorant
import Purelib.Polynomial.Dense.Rational.Bounds.Majorant
import Purelib.Polynomial.Multivariate.Rational.Bounds.Line
import Purelib.Geometry.Rational.Box.Refinement

public import Purelib.RationalFunctions.Multivariate.Bounds
public import Purelib.RationalFunctions.Multivariate.Restriction
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Secant
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Geometry.Rational.Box.Intervals
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Actual affine remainders of rational expressions on a box

Use the original horizontal and vertical restrictions for the two coordinate
increments. The same original derivative table pays the change of expansion
point on the crossed coordinate.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Intervals
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Subtract the original value and its actual first-order coordinate term at the same anchor. -/
@[expose] def affineResidual (expression : RationalFunction 2) (anchor point : Point Rational) : Rational :=
  expression.eval (Point.environment point) - expression.eval (Point.environment anchor) -
    ((expression.derivative 0).eval (Point.environment anchor) * (point.x - anchor.x) +
      (expression.derivative 1).eval (Point.environment anchor) * (point.y - anchor.y))

/-- Read the six retained caches of one original line at its actual denominator floor. -/
private def lineScale {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (floor : Rational) : Rational :=
  Quotient.remainderBound attempt.values.numeratorBounds attempt.values.denominatorBounds
    attempt.values.numeratorDerivativeBounds attempt.values.denominatorDerivativeBounds
    attempt.values.numeratorTaylor attempt.values.denominatorTaylor floor

/-- Combine the two actual original line scales and the crossed second-coordinate partial scale.

The original first denominator floor squares for the original quotient-rule
derivative. The two line attempts consume their own retained coefficient
bounds and derivatives.
-/
def affineScale {expression : RationalFunction 2} {box : Box} {anchor point : Point Rational}
    (horizontal : RationalPolynomial.SecantAttempt (expression.horizontal anchor.y) (horizontalInterval box))
    (vertical : RationalPolynomial.SecantAttempt (expression.vertical point.x) (verticalInterval box))
    (numerator denominator : Horner) (floor : Rational) : Rational :=
  3 * (lineScale horizontal floor + lineScale vertical floor +
    Quotient.differenceBound numerator denominator (floor ^ 2))

/-- A saved dense denominator has the real evaluation of its original coordinate-line table. -/
private theorem line_denominator {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (time : Rational) :
    attempt.denominator.val.eval time = (GaussianEvaluation.eval expression.denominator ⟨time, 0⟩).re := by
  have actual := attempt.denominator.property.trans
    (congrArg (fun original : RationalPolynomial => Dense.toDense original.denominator) attempt.original.property)
  rewrite [actual, Dense.eval]
  exact (congrArg Canonical.re (GaussianEvaluation.eval_scalar time expression.denominator)).symm

/-- The same line floor and original attempt certify the actual original restricted remainder. -/
private theorem line_residual {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, interval.Contains time → floor ≤ attempt.denominator.val.eval time ^ 2)
    (defined : ∀ time, interval.Contains time → expression.Defined ⟨time, 0⟩)
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last) :
    ((expression.eval ⟨last, 0⟩).re - (expression.eval ⟨first, 0⟩).re -
      (expression.derivativeEval ⟨first, 0⟩).re * (last - first)) ^ 2 ≤
        lineScale attempt floor * (last - first) ^ 4 := by
  have originalDomain : ∀ time, interval.Contains time → attempt.original.val.Defined ⟨time, 0⟩ := by
    intro time inside
    rewrite [attempt.original.property]
    exact defined time inside
  have paid := attempt.original.val.dense_remainder_sq_le attempt.numerator.val attempt.denominator.val
    attempt.numerator.property attempt.denominator.property attempt.numeratorDerivative.val
    attempt.denominatorDerivative.val attempt.numeratorDerivative.property attempt.denominatorDerivative.property
    interval attempt.values floor positive lower originalDomain lastInside firstInside
  have actual := congrArg (fun input : RationalPolynomial =>
    ((input.eval ⟨last, 0⟩).re - (input.eval ⟨first, 0⟩).re -
      (input.derivativeEval ⟨first, 0⟩).re * (last - first)) ^ 2) attempt.original.property
  exact actual.symm.trans_le paid

/-- The original box diagonal bounds the square of each original coordinate increment. -/
private theorem displacement_sq_le (box : Box) (first last : Point Rational)
    (firstInside : box.Contains ⟨first.x, first.y⟩) (lastInside : box.Contains ⟨last.x, last.y⟩)
    (index : Fin 2) :
    (Point.environment first index - Point.environment last index) ^ 2 ≤ box.diagonalSq :=
  (first.environment_sub_sq_le_normSq last index).trans (Box.normSq_sub_le_diagonalSq firstInside lastInside)

/-- The original denominator floor excludes zero at the same actual point. -/
private theorem defined_by_floor (expression : RationalFunction 2) (point : Point Rational) {floor : Rational}
    (positive : 0 < floor) (lower : floor ≤ expression.denominator.eval (Point.environment point) ^ 2) :
    expression.Defined (Point.environment point) := by
  intro zero
  rewrite [zero] at lower
  exact (not_lt_of_ge lower) positive

/-- The crossed partial uses the same original denominator squared and its own genuine Horner tables. -/
private theorem partial_displacement (expression : RationalFunction 2) (box : Box)
    (numerator denominator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds (expression.derivative 1).numerator box.coordinateSqBound)
    (denominatorOriginal : denominator =
      Sparse.Bounds.bounds (expression.derivative 1).denominator box.coordinateSqBound)
    {floor : Rational} (positive : 0 < floor)
    (lower : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ →
      floor ≤ expression.denominator.eval (Point.environment point) ^ 2)
    (anchor point : Point Rational) (anchorInside : box.Contains ⟨anchor.x, anchor.y⟩)
    (pointInside : box.Contains ⟨point.x, point.y⟩) :
    ((expression.derivative 1).eval (Point.environment point) -
      (expression.derivative 1).eval (Point.environment anchor)) ^ 2 ≤
        Quotient.differenceBound numerator denominator (floor ^ 2) * box.diagonalSq := by
  have derivativeFloor (parameter : Point Rational) (inside : box.Contains ⟨parameter.x, parameter.y⟩) :
      floor ^ 2 ≤ (expression.derivative 1).denominator.eval (Point.environment parameter) ^ 2 := by
    change floor ^ 2 ≤ (Sparse.mul expression.denominator expression.denominator).eval (Point.environment parameter) ^ 2
    rewrite [Sparse.eval_mul]
    exact (Arithmetic.pow_le_pow_direct positive.le (lower parameter inside) 2).trans_eq (by ring1)
  exact (expression.derivative 1).difference_sq_le box.coordinateSqBound box.diagonalSq
    box.coordinateSqBound_nonneg box.diagonalSq_nonneg numerator denominator numeratorOriginal denominatorOriginal
    (floor ^ 2) (Arithmetic.pow_pos_direct positive 2) (Point.environment point) (Point.environment anchor)
    (derivativeFloor point pointInside) (derivativeFloor anchor anchorInside)
    (point.environment_sq_le_coordinateSqBound box pointInside)
    (anchor.environment_sq_le_coordinateSqBound box anchorInside)
    (displacement_sq_le box point anchor pointInside anchorInside)

/-- The original two-coordinate residual is bounded by actual retained quotient and derivative scales.

The anchor, crossed point and final point all lie in the original box. Use
the original horizontal quotient Taylor bound, then the original vertical
one at the crossed anchor. Variation of the genuine second partial pays
the difference between the two anchor choices. The full squared error
decays with the fourth power of the same original box width.
-/
theorem affineResidual_sq_le (expression : RationalFunction 2) (box : Box) (anchor point : Point Rational)
    (anchorInside : box.Contains ⟨anchor.x, anchor.y⟩) (pointInside : box.Contains ⟨point.x, point.y⟩)
    (horizontal : RationalPolynomial.SecantAttempt (expression.horizontal anchor.y) (horizontalInterval box))
    (vertical : RationalPolynomial.SecantAttempt (expression.vertical point.x) (verticalInterval box))
    (numerator denominator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds (expression.derivative 1).numerator box.coordinateSqBound)
    (denominatorOriginal : denominator =
      Sparse.Bounds.bounds (expression.derivative 1).denominator box.coordinateSqBound)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ parameter : Point Rational, box.Contains ⟨parameter.x, parameter.y⟩ →
      floor ≤ expression.denominator.eval (Point.environment parameter) ^ 2) :
    expression.affineResidual anchor point ^ 2 ≤
      affineScale horizontal vertical numerator denominator floor * box.diagonalSq ^ 2 := by
  let crossed : Point Rational := ⟨point.x, anchor.y⟩
  have crossedInside : box.Contains ⟨crossed.x, crossed.y⟩ :=
    ⟨pointInside.1, pointInside.2.1, anchorInside.2.2.1, anchorInside.2.2.2⟩
  have horizontalInside (time : Rational) (inside : (horizontalInterval box).Contains time) :
      box.Contains ⟨time, anchor.y⟩ := ⟨inside.1, inside.2, anchorInside.2.2.1, anchorInside.2.2.2⟩
  have verticalInside (time : Rational) (inside : (verticalInterval box).Contains time) :
      box.Contains ⟨point.x, time⟩ := ⟨pointInside.1, pointInside.2.1, inside.1, inside.2⟩
  have horizontalFloor (time : Rational) (inside : (horizontalInterval box).Contains time) :
      floor ≤ horizontal.denominator.val.eval time ^ 2 := by
    rewrite [line_denominator horizontal time]
    change floor ≤ (GaussianEvaluation.eval (Sparse.horizontal anchor.y expression.denominator) ⟨time, 0⟩).re ^ 2
    rewrite [Sparse.horizontal_eval]
    exact lower ⟨time, anchor.y⟩ (horizontalInside time inside)
  have verticalFloor (time : Rational) (inside : (verticalInterval box).Contains time) :
      floor ≤ vertical.denominator.val.eval time ^ 2 := by
    rewrite [line_denominator vertical time]
    change floor ≤ (GaussianEvaluation.eval (Sparse.vertical point.x expression.denominator) ⟨time, 0⟩).re ^ 2
    rewrite [Sparse.vertical_eval]
    exact lower ⟨point.x, time⟩ (verticalInside time inside)
  have horizontalDomain (time : Rational) (inside : (horizontalInterval box).Contains time) :
      (expression.horizontal anchor.y).Defined ⟨time, 0⟩ :=
    (expression.horizontal_defined anchor.y time).mpr
      (defined_by_floor expression ⟨time, anchor.y⟩ positive (lower _ (horizontalInside time inside)))
  have verticalDomain (time : Rational) (inside : (verticalInterval box).Contains time) :
      (expression.vertical point.x).Defined ⟨time, 0⟩ :=
    (expression.vertical_defined point.x time).mpr
      (defined_by_floor expression ⟨point.x, time⟩ positive (lower _ (verticalInside time inside)))
  have anchorDefined := defined_by_floor expression anchor positive (lower anchor anchorInside)
  have crossedDefined := defined_by_floor expression crossed positive (lower crossed crossedInside)
  have pointDefined := defined_by_floor expression point positive (lower point pointInside)
  have first := line_residual horizontal floor positive horizontalFloor horizontalDomain
    (first := anchor.x) (last := point.x) ⟨anchorInside.1, anchorInside.2.1⟩ ⟨pointInside.1, pointInside.2.1⟩
  rewrite [expression.horizontal_eval anchor.y point.x crossedDefined,
    expression.horizontal_eval anchor.y anchor.x anchorDefined,
    expression.horizontal_derivative_eval anchor.y anchor.x anchorDefined] at first
  have second := line_residual vertical floor positive verticalFloor verticalDomain
    (first := anchor.y) (last := point.y) ⟨anchorInside.2.2.1, anchorInside.2.2.2⟩
      ⟨pointInside.2.2.1, pointInside.2.2.2⟩
  rewrite [expression.vertical_eval point.x point.y pointDefined,
    expression.vertical_eval point.x anchor.y crossedDefined,
    expression.vertical_derivative_eval point.x anchor.y crossedDefined] at second
  let dx := point.x - anchor.x
  let dy := point.y - anchor.y
  let h := expression.eval (Point.environment crossed) - expression.eval (Point.environment anchor) -
    (expression.derivative 0).eval (Point.environment anchor) * dx
  let v := expression.eval (Point.environment point) - expression.eval (Point.environment crossed) -
    (expression.derivative 1).eval (Point.environment crossed) * dy
  let shift := (expression.derivative 1).eval (Point.environment crossed) -
    (expression.derivative 1).eval (Point.environment anchor)
  let horizontalScale := lineScale horizontal floor
  let verticalScale := lineScale vertical floor
  let variationScale := Quotient.differenceBound numerator denominator (floor ^ 2)
  change h ^ 2 ≤ horizontalScale * dx ^ 4 at first
  change v ^ 2 ≤ verticalScale * dy ^ 4 at second
  have horizontalNonnegative : 0 ≤ horizontalScale := horizontal.values.remainder_nonnegative floor positive
  have verticalNonnegative : 0 ≤ verticalScale := vertical.values.remainder_nonnegative floor positive
  have variationNonnegative : 0 ≤ variationScale := by
    have top := Sparse.Bounds.nonnegative (expression.derivative 1).numerator box.coordinateSqBound
      box.coordinateSqBound_nonneg
    have bottom := Sparse.Bounds.nonnegative (expression.derivative 1).denominator box.coordinateSqBound
      box.coordinateSqBound_nonneg
    rewrite [← numeratorOriginal] at top
    rewrite [← denominatorOriginal] at bottom
    exact Quotient.differenceBound_nonnegative numerator denominator _ (Arithmetic.pow_pos_direct positive 2)
      top.1 top.2 bottom.1 bottom.2
  have dxSq : dx ^ 2 ≤ box.diagonalSq := displacement_sq_le box point anchor pointInside anchorInside 0
  have dySq : dy ^ 2 ≤ box.diagonalSq := displacement_sq_le box point anchor pointInside anchorInside 1
  have dxFourth : dx ^ 4 ≤ box.diagonalSq ^ 2 :=
    (show dx ^ 4 = (dx ^ 2) ^ 2 by ring1).trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct dx) dxSq 2)
  have dyFourth : dy ^ 4 ≤ box.diagonalSq ^ 2 :=
    (show dy ^ 4 = (dy ^ 2) ^ 2 by ring1).trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct dy) dySq 2)
  have shiftBound : shift ^ 2 ≤ variationScale * box.diagonalSq :=
    partial_displacement expression box numerator denominator numeratorOriginal denominatorOriginal
      positive lower anchor crossed anchorInside crossedInside
  have shiftTerm : (shift * dy) ^ 2 ≤ variationScale * box.diagonalSq ^ 2 := by
    calc
      _ = shift ^ 2 * dy ^ 2 := by ring1
      _ ≤ (variationScale * box.diagonalSq) * dy ^ 2 :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct shiftBound (Arithmetic.sq_nonneg_direct dy)
      _ ≤ (variationScale * box.diagonalSq) * box.diagonalSq :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct dySq
          (Arithmetic.mul_nonneg_direct variationNonnegative box.diagonalSq_nonneg)
      _ = _ := by ring1
  have residual : expression.affineResidual anchor point = h + v + shift * dy := by
    dsimp only [affineResidual, h, v, shift, dx, dy]
    ring1
  rewrite [residual]
  calc
    _ ≤ 3 * (h ^ 2 + v ^ 2 + (shift * dy) ^ 2) := Rat.Bounds.Square.Boundary.add_sq_le_three h v (shift * dy)
    _ ≤ 3 * (horizontalScale * box.diagonalSq ^ 2 + verticalScale * box.diagonalSq ^ 2 +
        variationScale * box.diagonalSq ^ 2) := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
        (first.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct dxFourth horizontalNonnegative))
        (second.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct dyFourth verticalNonnegative))) shiftTerm)
      (by decide)
    _ = _ := by change _ = 3 * (horizontalScale + verticalScale + variationScale) * box.diagonalSq ^ 2; ring1

/-- The original quotient scale evaluated on the two fixed line majorants over the outer interval. -/
private def lineUpperScale (numerator denominator : Basic.CoefficientPolynomial)
    (outer : Rat.Interval.Bounds) (floor : Rational) : Rational :=
  let n := Dense.toDense numerator
  let d := Dense.toDense denominator
  let nd := Dense.toDense (Derivative.derivative numerator)
  let dd := Dense.toDense (Derivative.derivative denominator)
  Quotient.remainderBound (Lipschitz.denseHornerSqBounds n outer) (Lipschitz.denseHornerSqBounds d outer)
    (Lipschitz.denseHornerSqBounds nd outer) (Lipschitz.denseHornerSqBounds dd outer)
    (Taylor.taylorRemainderBound n outer) (Taylor.taylorRemainderBound d outer) floor

/-- The real-axis interval boxes refine whenever the original closed intervals refine. -/
private theorem line_normSq_le {interval outer : Rat.Interval.Bounds} (refines : interval.Refines outer) :
    (Box.Interval.intervalBox interval).normSqBound ≤ (Box.Interval.intervalBox outer).normSqBound :=
  Rat.Bounds.Square.twice_le_twice
    (Box.coordinateSqBound_le_of_refines ⟨refines.1, refines.2, Basic.le_refl 0, Basic.le_refl 0⟩)

/-- Original rational line coefficients and their matched majorants order the six-value quotient scale. -/
private theorem lineUpperScale_le {firstN firstD upperN upperD : Basic.CoefficientPolynomial}
    (n : CoefficientMajorant firstN.coefficients upperN.coefficients)
    (d : CoefficientMajorant firstD.coefficients upperD.coefficients)
    {interval outer : Rat.Interval.Bounds} (refines : interval.Refines outer)
    {floor : Rational} (positive : 0 < floor) :
    lineUpperScale firstN firstD interval floor ≤ lineUpperScale upperN upperD outer floor := by
  let nf := Dense.toDense firstN
  let df := Dense.toDense firstD
  let nd := Dense.toDense (Derivative.derivative firstN)
  let dd := Dense.toDense (Derivative.derivative firstD)
  have radiusLe := interval.squareBound_le_of_refines refines
  have nHorner := horner_le_of_majorant (Dense.toDense_majorant n) radiusLe
  have dHorner := horner_le_of_majorant (Dense.toDense_majorant d) radiusLe
  have ndHorner := horner_le_of_majorant (Dense.toDense_majorant (derivative_majorant n)) radiusLe
  have ddHorner := horner_le_of_majorant (Dense.toDense_majorant (derivative_majorant d)) radiusLe
  have nTaylor := taylor_le_of_majorant (Dense.toDense_majorant n) (line_normSq_le refines)
  have dTaylor := taylor_le_of_majorant (Dense.toDense_majorant d) (line_normSq_le refines)
  have nNonnegative := Lipschitz.denseHornerSqBounds_nonneg nf interval
  have dNonnegative := Lipschitz.denseHornerSqBounds_nonneg df interval
  have ndNonnegative := Lipschitz.denseHornerSqBounds_nonneg nd interval
  have ddNonnegative := Lipschitz.denseHornerSqBounds_nonneg dd interval
  exact Quotient.remainderBound_le _ _ _ _ _ _ _ _ _ _ _ _ positive
    nHorner.1 dHorner.1 dHorner.2 ndHorner.1 ddHorner.1 nTaylor dTaylor
    nNonnegative.1 dNonnegative.1 dNonnegative.2 ndNonnegative.1 ddNonnegative.1
    (Taylor.taylorRemainderBound_pos nf interval).le (Taylor.taylorRemainderBound_pos df interval).le

/-- Recover the paired Horner bounds of the exact original ascending derivative table from its dense derivative. -/
private theorem derivativeHorner_eq (source : Basic.CoefficientPolynomial) (interval : Rat.Interval.Bounds) :
    Lipschitz.denseHornerSqBounds (Purelib.Polynomial.Dense.Derivative.derivative (Dense.toDense source)) interval =
      Lipschitz.denseHornerSqBounds (Dense.toDense (Derivative.derivative source)) interval := by
  rewrite [Dense.toDense_derivative_normalize, horner_normalize]
  rfl

/-- Equality of the six input caches preserves their exact quotient remainder readback. -/
private theorem remainder_congr {n d nd dd n' d' nd' dd' : Horner}
    {nt dt nt' dt' : Rational} (floor : Rational)
    (hn : n = n') (hd : d = d') (hnd : nd = nd') (hdd : dd = dd') (hnt : nt = nt') (hdt : dt = dt') :
    Quotient.remainderBound n d nd dd nt dt floor = Quotient.remainderBound n' d' nd' dd' nt' dt' floor := by
  cases hn
  cases hd
  cases hnd
  cases hdd
  cases hnt
  cases hdt
  rfl

/-- All six original attempt caches retain their displays, including the values of both formal derivatives. -/
private theorem lineScale_eq {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (floor : Rational) :
    lineScale attempt floor = lineUpperScale expression.numerator expression.denominator interval floor := by
  have nEq := attempt.numerator.property.trans
    (congrArg (fun original : RationalPolynomial => Dense.toDense original.numerator) attempt.original.property)
  have dEq := attempt.denominator.property.trans
    (congrArg (fun original : RationalPolynomial => Dense.toDense original.denominator) attempt.original.property)
  have ndEq := attempt.numeratorDerivative.property.trans (congrArg Purelib.Polynomial.Dense.Derivative.derivative nEq)
  have ddEq := attempt.denominatorDerivative.property.trans
    (congrArg Purelib.Polynomial.Dense.Derivative.derivative dEq)
  have nHorner := attempt.values.numeratorBounds_original.trans
    (congrArg (fun original => Lipschitz.denseHornerSqBounds original interval) nEq)
  have dHorner := attempt.values.denominatorBounds_original.trans
    (congrArg (fun original => Lipschitz.denseHornerSqBounds original interval) dEq)
  have ndHorner := attempt.values.numeratorDerivativeBounds_original.trans
    ((congrArg (fun original => Lipschitz.denseHornerSqBounds original interval) ndEq).trans
      (derivativeHorner_eq expression.numerator interval))
  have ddHorner := attempt.values.denominatorDerivativeBounds_original.trans
    ((congrArg (fun original => Lipschitz.denseHornerSqBounds original interval) ddEq).trans
      (derivativeHorner_eq expression.denominator interval))
  have nTaylor := attempt.values.numeratorTaylor_original.trans
    (congrArg (fun original => Taylor.taylorRemainderBound original interval) nEq)
  have dTaylor := attempt.values.denominatorTaylor_original.trans
    (congrArg (fun original => Taylor.taylorRemainderBound original interval) dEq)
  exact remainder_congr floor nHorner dHorner ndHorner ddHorner nTaylor dTaylor

/-- Compare an original rational line attempt to the two fixed majorant coefficient tables. -/
private theorem lineScale_le {expression : RationalPolynomial} {interval outer : Rat.Interval.Bounds}
    (attempt : RationalPolynomial.SecantAttempt expression interval) (refines : interval.Refines outer)
    {numerator denominator : Basic.CoefficientPolynomial}
    (n : CoefficientMajorant expression.numerator.coefficients numerator.coefficients)
    (d : CoefficientMajorant expression.denominator.coefficients denominator.coefficients)
    {floor : Rational} (positive : 0 < floor) :
    lineScale attempt floor ≤ lineUpperScale numerator denominator outer floor :=
  (lineScale_eq attempt floor).trans_le (lineUpperScale_le n d refines positive)

/-- A single finite rational radius majorizes the absolute coordinates throughout the whole box. -/
private def lineRadius (outer : Box) : Rational := max 1 outer.coordinateSqBound

/-- The parent squared coordinate ceiling implies its common line-parameter magnitude ceiling. -/
private theorem abs_le_lineRadius (outer : Box) {value : Rational} (square : value ^ 2 ≤ outer.coordinateSqBound) :
    Fraction.abs value ≤ lineRadius outer := by
  have atLeastOne : 1 ≤ lineRadius outer := Basic.le_max_left _ _
  have nonnegative : 0 ≤ lineRadius outer := (by decide : (0 : Rational) ≤ 1).trans atLeastOne
  apply Arithmetic.nonnegative_le_of_sq_le_sq nonnegative
  rewrite [Rat.Bounds.Abs.abs_sq_direct]
  exact square.trans ((Basic.le_max_right 1 _).trans (by
    have product := Arithmetic.mul_le_mul_of_nonneg_right_direct atLeastOne nonnegative
    rewrite [Fraction.one_mul] at product
    rewrite [pow_two]
    exact product))

/-- Compute one upper bound for the original affine remainder scale across all refining boxes.

Both coordinate directions use majorants of the actual line coefficient
tables over the parent box. The crossed partial reads the same original
quotient-rule polynomial banks at the parent squared coordinate bound.
The supplied positive floor is common to the original quotient throughout.
-/
def affineScaleUpper (expression : RationalFunction 2) (outer : Box) (floor : Rational) : Rational :=
  let radius := lineRadius outer
  let horizontal := lineUpperScale (expression.numerator.horizontalMajorant radius)
    (expression.denominator.horizontalMajorant radius) (horizontalInterval outer) floor
  let vertical := lineUpperScale (expression.numerator.verticalMajorant radius)
    (expression.denominator.verticalMajorant radius) (verticalInterval outer) floor
  let verticalPartial := expression.derivative 1
  3 * (horizontal + vertical + Quotient.differenceBound
    (Sparse.Bounds.bounds verticalPartial.numerator outer.coordinateSqBound)
    (Sparse.Bounds.bounds verticalPartial.denominator outer.coordinateSqBound) (floor ^ 2))

/-- Each actual affine-scale output on a refining box is bounded by the parent scale.

The anchor, endpoint and both original retained line attempts may vary
arbitrarily with the cell. The derivative Horner pairs retain their actual
local radius. The only common scalar input is the original denominator floor.
-/
theorem affineScale_le_of_refines (expression : RationalFunction 2) {box outer : Box}
    (refines : box.Refines outer) (anchor point : Point Rational)
    (anchorInside : box.Contains ⟨anchor.x, anchor.y⟩) (pointInside : box.Contains ⟨point.x, point.y⟩)
    (horizontal : RationalPolynomial.SecantAttempt (expression.horizontal anchor.y) (horizontalInterval box))
    (vertical : RationalPolynomial.SecantAttempt (expression.vertical point.x) (verticalInterval box))
    (numerator denominator : Horner)
    (numeratorOriginal : numerator = Sparse.Bounds.bounds (expression.derivative 1).numerator box.coordinateSqBound)
    (denominatorOriginal : denominator =
      Sparse.Bounds.bounds (expression.derivative 1).denominator box.coordinateSqBound)
    (floor : Rational) (positive : 0 < floor) :
    affineScale horizontal vertical numerator denominator floor ≤ expression.affineScaleUpper outer floor := by
  have horizontalFixed := abs_le_lineRadius outer
    (Point.environment_sq_le_coordinateSqBound anchor outer (Box.Refines.contains refines anchorInside) 1)
  have verticalFixed := abs_le_lineRadius outer
    (Point.environment_sq_le_coordinateSqBound point outer (Box.Refines.contains refines pointInside) 0)
  change Fraction.abs anchor.y ≤ lineRadius outer at horizontalFixed
  change Fraction.abs point.x ≤ lineRadius outer at verticalFixed
  have horizontalPaid := lineScale_le horizontal (outer := horizontalInterval outer) ⟨refines.1, refines.2.1⟩
    (expression.numerator.horizontal_coefficients_le horizontalFixed)
    (expression.denominator.horizontal_coefficients_le horizontalFixed) positive
  have verticalPaid := lineScale_le vertical (outer := verticalInterval outer) ⟨refines.2.2.1, refines.2.2.2⟩
    (expression.numerator.vertical_coefficients_le verticalFixed)
    (expression.denominator.vertical_coefficients_le verticalFixed) positive
  let verticalPartial := expression.derivative 1
  have nonnegative := box.coordinateSqBound_nonneg
  have radiusLe := box.coordinateSqBound_le_of_refines refines
  have numeratorPaid := Sparse.Bounds.bounds_le verticalPartial.numerator nonnegative radiusLe
  have denominatorPaid := Sparse.Bounds.bounds_le verticalPartial.denominator nonnegative radiusLe
  have variationPaid := Quotient.differenceBound_le
    (Sparse.Bounds.bounds verticalPartial.numerator box.coordinateSqBound)
    (Sparse.Bounds.bounds verticalPartial.denominator box.coordinateSqBound)
    (Sparse.Bounds.bounds verticalPartial.numerator outer.coordinateSqBound)
    (Sparse.Bounds.bounds verticalPartial.denominator outer.coordinateSqBound)
    (Arithmetic.pow_pos_direct positive 2)
    (Sparse.Bounds.nonnegative verticalPartial.numerator box.coordinateSqBound nonnegative)
    (Sparse.Bounds.nonnegative verticalPartial.denominator box.coordinateSqBound nonnegative)
    numeratorPaid.1 numeratorPaid.2 denominatorPaid.1 denominatorPaid.2
  unfold affineScale affineScaleUpper
  rewrite [numeratorOriginal, denominatorOriginal]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct horizontalPaid verticalPaid) variationPaid)
    (by decide : (0 : Rational) ≤ 3)

/-- The whole-source coefficient also pays the actual residual at an arbitrary original anchor.

The original two line attempts and derivative terms run through the
local remainder proof before comparison with the same parent majorants.
The anchor and target only need to lie in the same refining box.
-/
theorem affineResidual_sq_le_of_refines (expression : RationalFunction 2) {box outer : Box}
    (refines : box.Refines outer) (anchor point : Point Rational)
    (anchorInside : box.Contains ⟨anchor.x, anchor.y⟩) (pointInside : box.Contains ⟨point.x, point.y⟩)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ parameter : Point Rational, outer.Contains ⟨parameter.x, parameter.y⟩ →
      floor ≤ expression.denominator.eval (Point.environment parameter) ^ 2) :
    expression.affineResidual anchor point ^ 2 ≤ expression.affineScaleUpper outer floor * box.diagonalSq ^ 2 := by
  let horizontal := RationalPolynomial.prepareSecant (expression.horizontal anchor.y) (horizontalInterval box)
  let vertical := RationalPolynomial.prepareSecant (expression.vertical point.x) (verticalInterval box)
  let verticalPartial := expression.derivative 1
  let numerator := Sparse.Bounds.bounds verticalPartial.numerator box.coordinateSqBound
  let denominator := Sparse.Bounds.bounds verticalPartial.denominator box.coordinateSqBound
  have localPaid := expression.affineResidual_sq_le box anchor point anchorInside pointInside horizontal vertical
    numerator denominator rfl rfl floor positive (fun parameter inside => lower parameter (refines.contains inside))
  have uniform := expression.affineScale_le_of_refines refines anchor point anchorInside pointInside horizontal vertical
    numerator denominator rfl rfl floor positive
  exact localPaid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct uniform (Arithmetic.sq_nonneg_direct _))

/-- A rational upper bound on the absolute affine remainder coefficient. -/
@[expose] def affineResidualScale (expression : RationalFunction 2) (box : Box) (floor : Rational) : Rational :=
  max 1 (expression.affineScaleUpper box floor)

/-- The affine remainder coefficient is nonnegative. -/
theorem affineResidualScale_nonnegative (expression : RationalFunction 2) (box : Box) (floor : Rational) :
    0 ≤ expression.affineResidualScale box floor :=
  (by decide +kernel : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)

/-- Convert the retained square estimate to an absolute estimate over the same refining box. -/
theorem affineResidual_abs_le_of_refines (expression : RationalFunction 2) {box outer : Box}
    (refines : box.Refines outer) (anchor point : Point Rational)
    (anchorInside : box.Contains ⟨anchor.x, anchor.y⟩) (pointInside : box.Contains ⟨point.x, point.y⟩)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ parameter : Point Rational, outer.Contains ⟨parameter.x, parameter.y⟩ →
      floor ≤ expression.denominator.eval (Point.environment parameter) ^ 2) :
    Fraction.abs (expression.affineResidual anchor point) ≤
      expression.affineResidualScale outer floor * box.diagonalSq := by
  let scale := expression.affineResidualScale outer floor
  have nonnegative : 0 ≤ scale := expression.affineResidualScale_nonnegative outer floor
  have squares : expression.affineScaleUpper outer floor ≤ scale ^ 2 := calc
    _ ≤ scale := Basic.le_max_right _ _
    _ = scale * 1 := (Fraction.Field.mul_one_direct _).symm
    _ ≤ scale * scale := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left _ _) nonnegative
    _ = _ := by ring1
  apply Arithmetic.le_of_sq_le_sq_direct (Arithmetic.mul_nonneg_direct nonnegative box.diagonalSq_nonneg)
  rw [Rat.Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct]
  exact (expression.affineResidual_sq_le_of_refines refines anchor point anchorInside pointInside floor positive
    lower).trans (Arithmetic.mul_le_mul_of_nonneg_right_direct squares (Arithmetic.sq_nonneg_direct _))

/-- The first partial pays the original forward horizontal increment on the same box. -/
theorem horizontal_increment_le (expression : RationalFunction 2) (box : Box) (first last y floor : Rational)
    (ordered : first ≤ last) (left : box.Contains ⟨first, y⟩) (right : box.Contains ⟨last, y⟩)
    (positive : 0 < floor)
    (lower : ∀ parameter : Point Rational, box.Contains ⟨parameter.x, parameter.y⟩ →
      floor ≤ expression.denominator.eval (Point.environment parameter) ^ 2) :
    Fraction.abs (expression.eval (Point.environment ⟨last, y⟩) - expression.eval (Point.environment ⟨first, y⟩) -
      (last - first) * (expression.derivative 0).eval (Point.environment ⟨first, y⟩)) ≤
        expression.affineResidualScale box floor * (last - first) ^ 2 := by
  let segment : Box := ⟨first, last, y, y, ordered, Basic.le_refl _⟩
  have refines : segment.Refines box := ⟨left.1, right.2.1, left.2.2.1, left.2.2.2⟩
  have paid := expression.affineResidual_abs_le_of_refines refines ⟨first, y⟩ ⟨last, y⟩
    ⟨Basic.le_refl _, ordered, Basic.le_refl _, Basic.le_refl _⟩
    ⟨ordered, Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩ floor positive lower
  have residual : expression.affineResidual ⟨first, y⟩ ⟨last, y⟩ =
      expression.eval (Point.environment ⟨last, y⟩) - expression.eval (Point.environment ⟨first, y⟩) -
        (last - first) * (expression.derivative 0).eval (Point.environment ⟨first, y⟩) := by
    dsimp only [affineResidual]
    ring1
  rw [segment.diagonalSq_eq_original, residual] at paid
  exact paid.trans_eq (by change _ * ((last - first) ^ 2 + (y - y) ^ 2) = _; ring1)

/-- The second partial pays the original forward vertical increment on the same box. -/
theorem vertical_increment_le (expression : RationalFunction 2) (box : Box) (x first last floor : Rational)
    (ordered : first ≤ last) (bottom : box.Contains ⟨x, first⟩) (top : box.Contains ⟨x, last⟩)
    (positive : 0 < floor)
    (lower : ∀ parameter : Point Rational, box.Contains ⟨parameter.x, parameter.y⟩ →
      floor ≤ expression.denominator.eval (Point.environment parameter) ^ 2) :
    Fraction.abs (expression.eval (Point.environment ⟨x, last⟩) - expression.eval (Point.environment ⟨x, first⟩) -
      (last - first) * (expression.derivative 1).eval (Point.environment ⟨x, first⟩)) ≤
        expression.affineResidualScale box floor * (last - first) ^ 2 := by
  let segment : Box := ⟨x, x, first, last, Basic.le_refl _, ordered⟩
  have refines : segment.Refines box := ⟨bottom.1, bottom.2.1, bottom.2.2.1, top.2.2.2⟩
  have paid := expression.affineResidual_abs_le_of_refines refines ⟨x, first⟩ ⟨x, last⟩
    ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _, ordered⟩
    ⟨Basic.le_refl _, Basic.le_refl _, ordered, Basic.le_refl _⟩ floor positive lower
  have residual : expression.affineResidual ⟨x, first⟩ ⟨x, last⟩ =
      expression.eval (Point.environment ⟨x, last⟩) - expression.eval (Point.environment ⟨x, first⟩) -
        (last - first) * (expression.derivative 1).eval (Point.environment ⟨x, first⟩) := by
    dsimp only [affineResidual]
    ring1
  rw [segment.diagonalSq_eq_original, residual] at paid
  exact paid.trans_eq (by change _ * ((x - x) ^ 2 + (last - first) ^ 2) = _; ring1)

end Purelib.RationalFunctions.Multivariate.RationalFunction
