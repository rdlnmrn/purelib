module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
public import Purelib.Geometry.Plane.Quadrant
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Rational charts of an original positive quadratic unit circle

The original quadratic parameter determines two actual rational curves. Their
finite numerator and denominator tables give unit norm for that parameter.
The two forward arcs on minus one to one meet at rational original points
and close, including parameters without a rational square root. At parameter
one they are the existing original opposite stereographic circle charts.

These functions construct existing RationalCurve owners. Their original
Differential caches remain the sole tangent owners; no second curve or
differential record is introduced.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Gaussian.Cast
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending

/-- Construct the original stereographic chart of the unit circle for the supplied quadratic norm parameter. -/
@[expose] def quadratic (parameter : Rational) : RationalCurve :=
  ⟨⟨[⟨-parameter, 0⟩, ⟨0, 2⟩, 1]⟩, ⟨[⟨parameter, 0⟩, 0, 1]⟩⟩

/-- Construct the complementary forward chart of the same original quadratic unit circle.

Its minus-one and one parameters meet the primary chart's one and minus-one
parameters respectively. The numerator's imaginary sign fixes the same
positive traversal orientation for both arcs.
-/
@[expose] def complementaryQuadratic (parameter : Rational) : RationalCurve :=
  ⟨⟨[1, ⟨0, -2⟩, ⟨-parameter, 0⟩]⟩, ⟨[1, 0, ⟨parameter, 0⟩]⟩⟩

/-- At parameter one the actual primary table is the original unit-circle owner. -/
theorem quadratic_one : quadratic 1 = circle 1 := by
  apply congrArg₂ RationalCurve.mk <;> decide

/-- At parameter one the complementary table is the original opposite-circle owner. -/
theorem complementaryQuadratic_one : complementaryQuadratic 1 = circle (-1) := by
  apply congrArg₂ RationalCurve.mk <;> decide

/-- The actual primary numerator reads its two original quadratic stereographic coordinates. -/
theorem quadratic_numeratorAt (parameter time : Rational) :
    (quadratic parameter).numeratorAt time = ⟨1 - parameter * time ^ 2, 2 * time⟩ := by
  dsimp only [quadratic, RationalCurve.numeratorAt, Basic.DensePolynomial.eval,
    Basic.DensePolynomial.evalCoeffs, List.foldl, Gaussian.Cast.Path.ofCoordinate,
    CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The actual primary denominator reads the original real scalar one plus parameter times time squared. -/
theorem quadratic_denominatorAt (parameter time : Rational) :
    (quadratic parameter).denominatorAt time = ⟨1 + parameter * time ^ 2, 0⟩ := by
  dsimp only [quadratic, RationalCurve.denominatorAt, Basic.DensePolynomial.eval,
    Basic.DensePolynomial.evalCoeffs, List.foldl, Gaussian.Cast.Path.ofCoordinate,
    CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The actual complementary numerator reads the original complementary coordinates with their retained sign. -/
theorem complementaryQuadratic_numeratorAt (parameter time : Rational) :
    (complementaryQuadratic parameter).numeratorAt time = ⟨time ^ 2 - parameter, -(2 * time)⟩ := by
  dsimp only [complementaryQuadratic, RationalCurve.numeratorAt, Basic.DensePolynomial.eval,
    Basic.DensePolynomial.evalCoeffs, List.foldl, Gaussian.Cast.Path.ofCoordinate,
    CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The actual complementary denominator reads the original real scalar time squared plus parameter. -/
theorem complementaryQuadratic_denominatorAt (parameter time : Rational) :
    (complementaryQuadratic parameter).denominatorAt time = ⟨time ^ 2 + parameter, 0⟩ := by
  dsimp only [complementaryQuadratic, RationalCurve.denominatorAt, Basic.DensePolynomial.eval,
    Basic.DensePolynomial.evalCoeffs, List.foldl, Gaussian.Cast.Path.ofCoordinate,
    CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The primary real denominator is positive for every original time in a positive quadratic parameter. -/
theorem quadratic_denominator_pos {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    0 < 1 + parameter * time ^ 2 := by
  have nonnegative := Arithmetic.mul_nonneg_direct positive.le
    (Arithmetic.sq_nonneg_direct time)
  have strictly := Arithmetic.add_lt_add_right_direct (by decide : (0 : Rational) < 1)
    (parameter * time ^ 2)
  rewrite [Rat.Fraction.Field.zero_add] at strictly
  exact nonnegative.trans_lt strictly

/-- The complementary real denominator is positive for every original time in the same positive parameter. -/
theorem complementaryQuadratic_denominator_pos {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    0 < time ^ 2 + parameter := by
  have strictly := Arithmetic.add_lt_add_left_direct positive (time ^ 2)
  have same : time ^ 2 + 0 = time ^ 2 := by ring1
  rewrite [same] at strictly
  exact (Arithmetic.sq_nonneg_direct time).trans_lt strictly

/-- The actual original primary denominator is at least one at every original rational time. -/
theorem quadratic_denominator_lower {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    1 ≤ 1 + parameter * time ^ 2 := by
  have nonnegative := Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct time)
  have translated := Arithmetic.add_le_add_right_direct nonnegative (1 : Rational)
  have same : parameter * time ^ 2 + 1 = 1 + parameter * time ^ 2 := by ring1
  rewrite [Rat.Fraction.Field.zero_add, same] at translated
  exact translated

/-- The actual original complementary denominator is at least its retained positive parameter. -/
theorem complementaryQuadratic_denominator_lower {parameter : Rational} (time : Rational) :
    parameter ≤ time ^ 2 + parameter := by
  have translated := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) parameter
  rewrite [Rat.Fraction.Field.zero_add] at translated
  exact translated

/-- The original primary curve has its actual nonzero Gaussian denominator at every original time. -/
theorem quadratic_defined {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (quadratic parameter).denominatorAt time ≠ 0 := by
  rewrite [quadratic_denominatorAt]
  intro zero
  exact (quadratic_denominator_pos positive time).ne' (congrArg Gaussian.Basic.re zero)

/-- The original complementary curve has its actual nonzero Gaussian denominator at every original time. -/
theorem complementaryQuadratic_defined {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (complementaryQuadratic parameter).denominatorAt time ≠ 0 := by
  rewrite [complementaryQuadratic_denominatorAt]
  intro zero
  exact (complementaryQuadratic_denominator_pos positive time).ne' (congrArg Gaussian.Basic.re zero)

/-- The actual numerator and real denominator identify the quadratic norm of the original quotient point. -/
private theorem quotient_norm_one (curve : RationalCurve) (parameter time real imaginary denominator : Rational)
    (numerator_eq : curve.numeratorAt time = ⟨real, imaginary⟩)
    (denominator_eq : curve.denominatorAt time = ⟨denominator, 0⟩)
    (defined : curve.denominatorAt time ≠ 0) (denominatorNonzero : denominator ≠ 0)
    (norm_eq : real * real + parameter * imaginary * imaginary = denominator * denominator) :
    (⟨(curve.point time).re, (curve.point time).im⟩ : Pair Rational parameter).norm = 1 := by
  have source := curve.numeratorAt_eq_point_mul_denominatorAt time defined
  rewrite [numerator_eq, denominator_eq] at source
  have realSource := congrArg Gaussian.Basic.re source
  have imaginarySource := congrArg Gaussian.Basic.im source
  change real = (curve.point time).re * denominator - (curve.point time).im * 0 at realSource
  change imaginary = (curve.point time).re * 0 + (curve.point time).im * denominator at imaginarySource
  apply Rat.Fraction.Field.mul_right_cancel_of_ne
    (Rat.Fraction.Field.mul_ne_zero_direct denominatorNonzero denominatorNonzero)
  change ((curve.point time).re * (curve.point time).re +
      parameter * (curve.point time).im * (curve.point time).im) * (denominator * denominator) =
    1 * (denominator * denominator)
  calc
    _ = ((curve.point time).re * denominator - (curve.point time).im * 0) ^ 2 +
        parameter * ((curve.point time).re * 0 + (curve.point time).im * denominator) ^ 2 := by ring1
    _ = real ^ 2 + parameter * imaginary ^ 2 := by rewrite [← realSource, ← imaginarySource]; rfl
    _ = _ := by rewrite [← norm_eq]; ring1

/-- The actual original primary quotient curve has unit norm in its retained positive quadratic parameter. -/
theorem quadratic_point_norm {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (⟨((quadratic parameter).point time).re,
      ((quadratic parameter).point time).im⟩ : Pair Rational parameter).norm = 1 :=
  quotient_norm_one _ parameter time _ _ _ (quadratic_numeratorAt parameter time)
    (quadratic_denominatorAt parameter time) (quadratic_defined positive time)
    (quadratic_denominator_pos positive time).ne' (by ring1)

/-- The actual original complementary quotient curve has unit norm in that same retained quadratic parameter. -/
theorem complementaryQuadratic_point_norm {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (⟨((complementaryQuadratic parameter).point time).re,
      ((complementaryQuadratic parameter).point time).im⟩ : Pair Rational parameter).norm = 1 :=
  quotient_norm_one _ parameter time _ _ _ (complementaryQuadratic_numeratorAt parameter time)
    (complementaryQuadratic_denominatorAt parameter time) (complementaryQuadratic_defined positive time)
    (complementaryQuadratic_denominator_pos positive time).ne' (by ring1)

/-- The actual primary curve position is nonzero in the original positive quadratic parameter. -/
theorem quadratic_point_nonzero {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (⟨((quadratic parameter).point time).re,
      ((quadratic parameter).point time).im⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  have norm := quadratic_point_norm positive time
  rewrite [zero] at norm
  change (0 : Rational) * 0 + parameter * 0 * 0 = 1 at norm
  have cleared : (0 : Rational) * 0 + parameter * 0 * 0 = 0 := by ring1
  exact (show (0 : Rational) ≠ 1 by decide) (cleared.symm.trans norm)

/-- The actual complementary position is nonzero in the same retained positive quadratic parameter. -/
theorem complementaryQuadratic_point_nonzero {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (⟨((complementaryQuadratic parameter).point time).re,
      ((complementaryQuadratic parameter).point time).im⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  have norm := complementaryQuadratic_point_norm positive time
  rewrite [zero] at norm
  change (0 : Rational) * 0 + parameter * 0 * 0 = 1 at norm
  have cleared : (0 : Rational) * 0 + parameter * 0 * 0 = 0 := by ring1
  exact (show (0 : Rational) ≠ 1 by decide) (cleared.symm.trans norm)

/-- The two actual forward quadratic arcs meet and close at their original rational endpoint parameters. -/
theorem quadratic_meetings (parameter : Rational) :
    (quadratic parameter).point 1 = (complementaryQuadratic parameter).point (-1) ∧
      (complementaryQuadratic parameter).point 1 = (quadratic parameter).point (-1) := by
  constructor
  all_goals
    dsimp only [RationalCurve.point]
    rewrite [quadratic_numeratorAt, complementaryQuadratic_numeratorAt,
      quadratic_denominatorAt, complementaryQuadratic_denominatorAt]
    apply congrArg₂ (fun numerator denominator : Canonical => numerator * denominator⁻¹)
    all_goals apply Gaussian.Basic.ext <;> dsimp only <;> ring1

/-- The retained primary numerator derivative reads the original formal derivative of its actual quadratic table. -/
theorem quadratic_numeratorDerivative (parameter time : Rational)
    (differential : RationalCurve.Differential (quadratic parameter)) :
    differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨-(2 * parameter * time), 2⟩ := by
  rewrite [differential.numeratorDerivative_eq]
  change (Derivative.derivative (quadratic parameter).numerator).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [quadratic, Derivative.evalDerivativeCoeffs, List.foldl, Derivative.evalDerivativeStep,
    Gaussian.Cast.Path.ofCoordinate, CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- The actual original primary denominator derivative has its retained real scalar reading. -/
theorem quadratic_denominatorDerivative (parameter time : Rational)
    (differential : RationalCurve.Differential (quadratic parameter)) :
    differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨2 * parameter * time, 0⟩ := by
  rewrite [differential.denominatorDerivative_eq]
  change (Derivative.derivative (quadratic parameter).denominator).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [quadratic, Derivative.evalDerivativeCoeffs, List.foldl, Derivative.evalDerivativeStep,
    Gaussian.Cast.Path.ofCoordinate, CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- The retained complementary numerator derivative reads its actual original table with the opposite imaginary sign. -/
theorem complementaryQuadratic_numeratorDerivative (parameter time : Rational)
    (differential : RationalCurve.Differential (complementaryQuadratic parameter)) :
    differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨2 * time, -2⟩ := by
  rewrite [differential.numeratorDerivative_eq]
  change (Derivative.derivative (complementaryQuadratic parameter).numerator).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [complementaryQuadratic, Derivative.evalDerivativeCoeffs, List.foldl, Derivative.evalDerivativeStep,
    Gaussian.Cast.Path.ofCoordinate, CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The original complementary denominator derivative reads twice the original parameter time. -/
theorem complementaryQuadratic_denominatorDerivative (parameter time : Rational)
    (differential : RationalCurve.Differential (complementaryQuadratic parameter)) :
    differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨2 * time, 0⟩ := by
  rewrite [differential.denominatorDerivative_eq]
  change (Derivative.derivative (complementaryQuadratic parameter).denominator).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [complementaryQuadratic, Derivative.evalDerivativeCoeffs, List.foldl, Derivative.evalDerivativeStep,
    Gaussian.Cast.Path.ofCoordinate, CurveCanonical.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The actual primary original curve tangent pulls back its retained quadratic turning form to its original kernel.

The numerator and denominator derivative readings come from the original
Differential cache. Unit norm, original denominator nonvanishing and the
same-parameter quotient rule derive the kernel; no winding or integral
interpretation is assumed.
-/
theorem quadratic_turning_pullback {parameter : Rational} (positive : 0 < parameter)
    (differential : RationalCurve.Differential (quadratic parameter)) (time : Rational) :
    Turn.Differential.eta
      (⟨((quadratic parameter).point time).re, ((quadratic parameter).point time).im⟩ : Pair Rational parameter)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = 2 / (1 + parameter * time ^ 2) := by
  let point := (quadratic parameter).point time
  let tangent := differential.tangent time
  let denominator := 1 + parameter * time ^ 2
  have denominatorNonzero : denominator ≠ 0 := (quadratic_denominator_pos positive time).ne'
  have source := (quadratic parameter).numeratorAt_eq_point_mul_denominatorAt time
    (quadratic_defined positive time)
  rewrite [quadratic_numeratorAt, quadratic_denominatorAt] at source
  have sourceRe := congrArg Gaussian.Basic.re source
  have sourceIm := congrArg Gaussian.Basic.im source
  change 1 - parameter * time ^ 2 = point.re * denominator - point.im * 0 at sourceRe
  change 2 * time = point.re * 0 + point.im * denominator at sourceIm
  have tangentSource := differential.tangent_mul_denominator time (quadratic_defined positive time)
  rewrite [quadratic_numeratorDerivative, quadratic_denominatorDerivative, quadratic_denominatorAt] at tangentSource
  have tangentRe := congrArg Gaussian.Basic.re tangentSource
  have tangentIm := congrArg Gaussian.Basic.im tangentSource
  change tangent.re * denominator - tangent.im * 0 =
    -(2 * parameter * time) - (point.re * (2 * parameter * time) - point.im * 0) at tangentRe
  change tangent.re * 0 + tangent.im * denominator =
    2 - (point.re * 0 + point.im * (2 * parameter * time)) at tangentIm
  have slope : point.re + parameter * time * point.im = 1 := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
    calc
      _ = (point.re * denominator - point.im * 0) +
        parameter * time * (point.re * 0 + point.im * denominator) := by ring1
      _ = (1 - parameter * time ^ 2) + parameter * time * (2 * time) := by
        rewrite [← sourceRe, ← sourceIm]
        rfl
      _ = 1 * denominator := by dsimp only [denominator]; ring1
  have numerator : (point.re * tangent.im - point.im * tangent.re) * denominator = 2 := by
    calc
      _ = point.re * (tangent.re * 0 + tangent.im * denominator) -
        point.im * (tangent.re * denominator - tangent.im * 0) := by ring1
      _ = point.re * (2 - (point.re * 0 + point.im * (2 * parameter * time))) -
        point.im * (-(2 * parameter * time) - (point.re * (2 * parameter * time) - point.im * 0)) := by
        rewrite [tangentIm, tangentRe]
        rfl
      _ = 2 * (point.re + parameter * time * point.im) := by ring1
      _ = 2 := by rewrite [slope, Rat.Fraction.Field.mul_one_direct]; rfl
  dsimp only [Turn.Differential.eta]
  rewrite [quadratic_point_norm positive time, Rat.Fraction.Field.div_eq_mul_inv_direct]
  have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [inverseOne, Rat.Fraction.Field.mul_one_direct]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  exact numerator

/-- The actual complementary tangent pulls back the same quadratic turning form to its complementary original kernel.

The complementary numerator's original imaginary sign and its retained
quotient-rule derivative give the positive kernel two divided by time squared
plus the quadratic parameter. Original denominator and position domains are
proved before cancellation.
-/
theorem complementaryQuadratic_turning_pullback {parameter : Rational} (positive : 0 < parameter)
    (differential : RationalCurve.Differential (complementaryQuadratic parameter)) (time : Rational) :
    Turn.Differential.eta
      (⟨((complementaryQuadratic parameter).point time).re,
        ((complementaryQuadratic parameter).point time).im⟩ : Pair Rational parameter)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = 2 / (time ^ 2 + parameter) := by
  let point := (complementaryQuadratic parameter).point time
  let tangent := differential.tangent time
  let denominator := time ^ 2 + parameter
  have denominatorNonzero : denominator ≠ 0 := (complementaryQuadratic_denominator_pos positive time).ne'
  have source := (complementaryQuadratic parameter).numeratorAt_eq_point_mul_denominatorAt time
    (complementaryQuadratic_defined positive time)
  rewrite [complementaryQuadratic_numeratorAt, complementaryQuadratic_denominatorAt] at source
  have sourceRe := congrArg Gaussian.Basic.re source
  have sourceIm := congrArg Gaussian.Basic.im source
  change time ^ 2 - parameter = point.re * denominator - point.im * 0 at sourceRe
  change -(2 * time) = point.re * 0 + point.im * denominator at sourceIm
  have tangentSource := differential.tangent_mul_denominator time (complementaryQuadratic_defined positive time)
  rewrite [complementaryQuadratic_numeratorDerivative, complementaryQuadratic_denominatorDerivative,
    complementaryQuadratic_denominatorAt] at tangentSource
  have tangentRe := congrArg Gaussian.Basic.re tangentSource
  have tangentIm := congrArg Gaussian.Basic.im tangentSource
  change tangent.re * denominator - tangent.im * 0 =
    2 * time - (point.re * (2 * time) - point.im * 0) at tangentRe
  change tangent.re * 0 + tangent.im * denominator =
    -2 - (point.re * 0 + point.im * (2 * time)) at tangentIm
  have slope : point.re + time * point.im = -1 := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
    calc
      _ = (point.re * denominator - point.im * 0) +
        time * (point.re * 0 + point.im * denominator) := by ring1
      _ = (time ^ 2 - parameter) + time * (-(2 * time)) := by
        rewrite [← sourceRe, ← sourceIm]
        rfl
      _ = -1 * denominator := by dsimp only [denominator]; ring1
  have numerator : (point.re * tangent.im - point.im * tangent.re) * denominator = 2 := by
    calc
      _ = point.re * (tangent.re * 0 + tangent.im * denominator) -
        point.im * (tangent.re * denominator - tangent.im * 0) := by ring1
      _ = point.re * (-2 - (point.re * 0 + point.im * (2 * time))) -
        point.im * (2 * time - (point.re * (2 * time) - point.im * 0)) := by
        rewrite [tangentIm, tangentRe]
        rfl
      _ = -2 * (point.re + time * point.im) := by ring1
      _ = 2 := by rewrite [slope]; decide
  dsimp only [Turn.Differential.eta]
  rewrite [complementaryQuadratic_point_norm positive time, Rat.Fraction.Field.div_eq_mul_inv_direct]
  have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [inverseOne, Rat.Fraction.Field.mul_one_direct]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  exact numerator

/-- Retain the original rational turning expression of the primary quadratic circle chart. -/
@[expose] def quadraticKernel (parameter : Rational) : RationalPolynomial := ⟨⟨[2]⟩, ⟨[1, 0, parameter]⟩⟩

/-- Retain the original rational turning expression of the complementary quadratic circle chart. -/
@[expose] def complementaryQuadraticKernel (parameter : Rational) : RationalPolynomial :=
  ⟨⟨[2]⟩, ⟨[parameter, 0, 1]⟩⟩

/-- The actual primary kernel numerator is the retained Gaussian embedding of two. -/
theorem quadraticKernel_numerator (parameter time : Rational) :
    Rational.GaussianEvaluation.eval (quadraticKernel parameter).numerator (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate 2 := by
  change Rational.GaussianEvaluation.eval (quadraticKernel parameter).numerator
    (Gaussian.RationalEmbedding.ComplexLog.scalar time) = _
  rewrite [Rational.GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 2 + time * 0 = (2 : Rational)
    ring1
  · rfl

/-- The actual primary kernel denominator reads the same original real scalar as the original curve denominator. -/
theorem quadraticKernel_denominator (parameter time : Rational) :
    Rational.GaussianEvaluation.eval (quadraticKernel parameter).denominator (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate (1 + parameter * time ^ 2) := by
  change Rational.GaussianEvaluation.eval (quadraticKernel parameter).denominator
    (Gaussian.RationalEmbedding.ComplexLog.scalar time) = _
  rewrite [Rational.GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 1 + time * (0 + time * (parameter + time * 0)) = 1 + parameter * time ^ 2
    ring1
  · rfl

/-- The complementary kernel retains the same original numerator two. -/
theorem complementaryQuadraticKernel_numerator (parameter time : Rational) :
    Rational.GaussianEvaluation.eval (complementaryQuadraticKernel parameter).numerator
      (Gaussian.Cast.Path.ofCoordinate time) = PolynomialEmbedding.coordinate 2 :=
  quadraticKernel_numerator parameter time

/-- The actual complementary kernel denominator reads the same original real scalar as the complementary curve. -/
theorem complementaryQuadraticKernel_denominator (parameter time : Rational) :
    Rational.GaussianEvaluation.eval (complementaryQuadraticKernel parameter).denominator
      (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate (time ^ 2 + parameter) := by
  change Rational.GaussianEvaluation.eval (complementaryQuadraticKernel parameter).denominator
    (Gaussian.RationalEmbedding.ComplexLog.scalar time) = _
  rewrite [Rational.GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change parameter + time * (0 + time * (1 + time * 0)) = time ^ 2 + parameter
    ring1
  · rfl

/-- The original primary turning expression has its actual denominator domain at every original time. -/
theorem quadraticKernel_defined {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (quadraticKernel parameter).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalPolynomial.Defined]
  rewrite [quadraticKernel_denominator]
  intro zero
  exact (quadratic_denominator_pos positive time).ne' (congrArg Gaussian.Basic.re zero)

/-- The original complementary turning expression has its actual denominator domain at every original time. -/
theorem complementaryQuadraticKernel_defined {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (complementaryQuadraticKernel parameter).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalPolynomial.Defined]
  rewrite [complementaryQuadraticKernel_denominator]
  intro zero
  exact (complementaryQuadratic_denominator_pos positive time).ne' (congrArg Gaussian.Basic.re zero)

/-- The original primary rational expression evaluates to its exact actual quadratic turning kernel. -/
theorem quadraticKernel_eval {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (quadraticKernel parameter).eval (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate (2 / (1 + parameter * time ^ 2)) := by
  dsimp only [RationalPolynomial.eval]
  rewrite [quadraticKernel_numerator, quadraticKernel_denominator]
  exact (Gaussian.RationalEmbedding.coordinate_div 2 _ (quadratic_denominator_pos positive time).ne').symm

/-- The original complementary rational expression evaluates to its exact actual quadratic turning kernel. -/
theorem complementaryQuadraticKernel_eval {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    (complementaryQuadraticKernel parameter).eval (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate (2 / (time ^ 2 + parameter)) := by
  dsimp only [RationalPolynomial.eval]
  rewrite [complementaryQuadraticKernel_numerator, complementaryQuadraticKernel_denominator]
  exact (Gaussian.RationalEmbedding.coordinate_div 2 _ (complementaryQuadratic_denominator_pos positive time).ne').symm

/-- Adopt the original primary preparation and derive the same-parameter rational expression's actual pullback.

The original derivative and denominator-cleared path caches are consumed
unchanged. Original curve and expression domains, nonzero position and the
actual differential identity hold throughout the supplied interval.
-/
theorem quadratic_pullback {parameter start stop : Rational} (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) start stop) (interval : Rat.Interval.Bounds) :
    Turning.Pullback prepared (quadraticKernel parameter) parameter interval := by
  refine ⟨positive, fun time _ => quadratic_defined positive time,
    fun time _ => quadratic_point_nonzero positive time, fun time _ => quadraticKernel_defined positive time, ?_⟩
  intro time _
  rewrite [quadraticKernel_eval positive time]
  exact congrArg PolynomialEmbedding.coordinate
    (quadratic_turning_pullback positive prepared.differential time).symm

/-- Adopt the complementary original preparation and derive its original expression's actual pullback on the same
domain. -/
theorem complementaryQuadratic_pullback {parameter start stop : Rational} (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) (interval : Rat.Interval.Bounds) :
    Turning.Pullback prepared (complementaryQuadraticKernel parameter) parameter interval := by
  refine ⟨positive, fun time _ => complementaryQuadratic_defined positive time,
    fun time _ => complementaryQuadratic_point_nonzero positive time,
    fun time _ => complementaryQuadraticKernel_defined positive time, ?_⟩
  intro time _
  rewrite [complementaryQuadraticKernel_eval positive time]
  exact congrArg PolynomialEmbedding.coordinate
    (complementaryQuadratic_turning_pullback positive prepared.differential time).symm

/-- The same original quadratic-circle quotient differential has its full parameter-valued tangent generator.

The retained numerator and denominator derivative banks determine both
coordinates. Actual positive-denominator cancellation derives the generator
in the original quadratic pair, including nonsquare positive parameters.
-/
theorem quadratic_tangent_generator {parameter : Rational} (positive : 0 < parameter)
    (differential : RationalCurve.Differential (quadratic parameter)) (time : Rational) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Pair Rational parameter) =
      (⟨0, 2 / (1 + parameter * time ^ 2)⟩ : Pair Rational parameter) *
        ⟨((quadratic parameter).point time).re, ((quadratic parameter).point time).im⟩ := by
  let point := (quadratic parameter).point time
  let tangent := differential.tangent time
  let denominator := 1 + parameter * time ^ 2
  have nonzero : denominator ≠ 0 := (quadratic_denominator_pos positive time).ne'
  have source := (quadratic parameter).numeratorAt_eq_point_mul_denominatorAt time
    (quadratic_defined positive time)
  rewrite [quadratic_numeratorAt, quadratic_denominatorAt] at source
  have sourceRe := congrArg Gaussian.Basic.re source
  have sourceIm := congrArg Gaussian.Basic.im source
  change 1 - parameter * time ^ 2 = point.re * denominator - point.im * 0 at sourceRe
  change 2 * time = point.re * 0 + point.im * denominator at sourceIm
  have first : point.re + parameter * time * point.im = 1 := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (point.re * denominator - point.im * 0) +
          parameter * time * (point.re * 0 + point.im * denominator) := by ring1
      _ = (1 - parameter * time ^ 2) + parameter * time * (2 * time) := by
        rewrite [← sourceRe, ← sourceIm]; rfl
      _ = _ := by dsimp only [denominator]; ring1
  have second : time * (1 + point.re) = point.im := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = time * denominator + time * (point.re * denominator - point.im * 0) := by ring1
      _ = time * denominator + time * (1 - parameter * time ^ 2) := by rewrite [← sourceRe]; rfl
      _ = 2 * time := by dsimp only [denominator]; ring1
      _ = point.im * denominator := sourceIm.trans (by ring1)
  have derivative := differential.tangent_mul_denominator time (quadratic_defined positive time)
  rewrite [quadratic_numeratorDerivative, quadratic_denominatorDerivative, quadratic_denominatorAt] at derivative
  have realDerivative := congrArg Gaussian.Basic.re derivative
  have imaginaryDerivative := congrArg Gaussian.Basic.im derivative
  change tangent.re * denominator - tangent.im * 0 =
    -(2 * parameter * time) - (point.re * (2 * parameter * time) - point.im * 0) at realDerivative
  change tangent.re * 0 + tangent.im * denominator =
    2 - (point.re * 0 + point.im * (2 * parameter * time)) at imaginaryDerivative
  apply Pair.ext
  · change tangent.re = 0 * point.re - parameter * (2 / denominator) * point.im
    apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = tangent.re * denominator - tangent.im * 0 := by ring1
      _ = -(2 * parameter * time) - (point.re * (2 * parameter * time) - point.im * 0) := realDerivative
      _ = -2 * parameter * (time * (1 + point.re)) := by ring1
      _ = -2 * parameter * point.im := congrArg (-2 * parameter * ·) second
      _ = -parameter * point.im * ((2 / denominator) * denominator) := by
        rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1
      _ = _ := by ring1
  · change tangent.im = 0 * point.im + (2 / denominator) * point.re
    apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = tangent.re * 0 + tangent.im * denominator := by ring1
      _ = 2 - (point.re * 0 + point.im * (2 * parameter * time)) := imaginaryDerivative
      _ = 2 * (point.re + parameter * time * point.im) - 2 * parameter * time * point.im := by
        rewrite [first]; ring1
      _ = 2 * point.re := by ring1
      _ = point.re * ((2 / denominator) * denominator) := by
        rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1
      _ = _ := by ring1

/-- The actual original quadratic point clears its same positive real denominator in both coordinates. -/
theorem quadratic_point_coordinates {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    ((quadratic parameter).point time).re * (1 + parameter * time ^ 2) = 1 - parameter * time ^ 2 ∧
      ((quadratic parameter).point time).im * (1 + parameter * time ^ 2) = 2 * time := by
  have source := (quadratic parameter).numeratorAt_eq_point_mul_denominatorAt time
    (quadratic_defined positive time)
  rewrite [quadratic_numeratorAt, quadratic_denominatorAt] at source
  constructor
  · have real := congrArg Gaussian.Basic.re source.symm
    change ((quadratic parameter).point time).re * (1 + parameter * time ^ 2) -
      ((quadratic parameter).point time).im * 0 = 1 - parameter * time ^ 2 at real
    exact (show ((quadratic parameter).point time).re * (1 + parameter * time ^ 2) =
      ((quadratic parameter).point time).re * (1 + parameter * time ^ 2) -
        ((quadratic parameter).point time).im * 0 by ring1).trans real
  · have imaginary := congrArg Gaussian.Basic.im source.symm
    change ((quadratic parameter).point time).re * 0 +
      ((quadratic parameter).point time).im * (1 + parameter * time ^ 2) = 2 * time at imaginary
    exact (show ((quadratic parameter).point time).im * (1 + parameter * time ^ 2) =
      ((quadratic parameter).point time).re * 0 +
        ((quadratic parameter).point time).im * (1 + parameter * time ^ 2) by ring1).trans imaginary

/-- Three actual quadratic-circle points have an exact denominator-cleared norm of their product difference.

The original parameter is positive and all three retained stereographic
denominators are genuine. Their product alone is cancelled; no nonzero
hypothesis on one minus the parameter times the two factor times is needed.
-/
theorem quadratic_product_difference_norm {parameter : Rational} (positive : 0 < parameter)
    (coarse first second : Rational) :
    ((⟨((quadratic parameter).point coarse).re, ((quadratic parameter).point coarse).im⟩ : Pair Rational parameter) -
      (⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational parameter) *
        ⟨((quadratic parameter).point second).re, ((quadratic parameter).point second).im⟩).norm *
      ((1 + parameter * coarse ^ 2) * (1 + parameter * first ^ 2) * (1 + parameter * second ^ 2)) =
        4 * parameter * (coarse * (1 - parameter * first * second) - (first + second)) ^ 2 := by
  let position (time : Rational) : Pair Rational parameter :=
    ⟨((quadratic parameter).point time).re, ((quadratic parameter).point time).im⟩
  let denominator := (1 + parameter * coarse ^ 2) * (1 + parameter * first ^ 2) * (1 + parameter * second ^ 2)
  let numerator : Pair Rational parameter :=
    ⟨(1 - parameter * coarse ^ 2) * (1 + parameter * first ^ 2) * (1 + parameter * second ^ 2) -
        (1 + parameter * coarse ^ 2) *
          ((1 - parameter * first ^ 2) * (1 - parameter * second ^ 2) -
            parameter * (2 * first) * (2 * second)),
      (2 * coarse) * (1 + parameter * first ^ 2) * (1 + parameter * second ^ 2) -
        (1 + parameter * coarse ^ 2) *
          ((1 - parameter * first ^ 2) * (2 * second) + (2 * first) * (1 - parameter * second ^ 2))⟩
  have cleared : (position coarse - position first * position second) *
      (⟨denominator, 0⟩ : Pair Rational parameter) = numerator := by
    apply Pair.ext
    · change (_ - (_ * _ - parameter * _ * _)) * denominator - parameter * _ * 0 = _
      calc
        _ = (((quadratic parameter).point coarse).re * (1 + parameter * coarse ^ 2)) *
              (1 + parameter * first ^ 2) * (1 + parameter * second ^ 2) -
            (1 + parameter * coarse ^ 2) *
              ((((quadratic parameter).point first).re * (1 + parameter * first ^ 2)) *
                  (((quadratic parameter).point second).re * (1 + parameter * second ^ 2)) -
                parameter * (((quadratic parameter).point first).im * (1 + parameter * first ^ 2)) *
                  (((quadratic parameter).point second).im * (1 + parameter * second ^ 2))) := by
          dsimp only [denominator, position]
          ring1
        _ = _ := by
          rewrite [(quadratic_point_coordinates positive coarse).1, (quadratic_point_coordinates positive first).1,
            (quadratic_point_coordinates positive second).1, (quadratic_point_coordinates positive first).2,
            (quadratic_point_coordinates positive second).2]
          rfl
    · change _ * 0 + (_ - (_ * _ + _ * _)) * denominator = _
      calc
        _ = (((quadratic parameter).point coarse).im * (1 + parameter * coarse ^ 2)) *
              (1 + parameter * first ^ 2) * (1 + parameter * second ^ 2) -
            (1 + parameter * coarse ^ 2) *
              ((((quadratic parameter).point first).re * (1 + parameter * first ^ 2)) *
                  (((quadratic parameter).point second).im * (1 + parameter * second ^ 2)) +
                (((quadratic parameter).point first).im * (1 + parameter * first ^ 2)) *
                  (((quadratic parameter).point second).re * (1 + parameter * second ^ 2))) := by
          dsimp only [denominator, position]
          ring1
        _ = _ := by
          rewrite [(quadratic_point_coordinates positive coarse).2, (quadratic_point_coordinates positive first).1,
            (quadratic_point_coordinates positive second).2, (quadratic_point_coordinates positive first).2,
            (quadratic_point_coordinates positive second).1]
          rfl
  have denominatorPositive : 0 < denominator :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (quadratic_denominator_pos positive coarse) (quadratic_denominator_pos positive first))
        (quadratic_denominator_pos positive second)
  have norm := congrArg Pair.norm cleared
  rewrite [Pair.norm_mul] at norm
  change _ * (denominator * denominator + parameter * 0 * 0) = numerator.norm at norm
  have numeratorNorm : numerator.norm =
      4 * parameter * (coarse * (1 - parameter * first * second) - (first + second)) ^ 2 * denominator := by
    dsimp only [numerator, denominator, Pair.norm]
    ring1
  apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorPositive.ne'
  calc
    _ = numerator.norm := (show _ = _ * (denominator * denominator + parameter * 0 * 0) by ring1).trans norm
    _ = _ := numeratorNorm

/-- The actual three-point quadratic product error is bounded by its cleared stereographic parameter discrepancy.

Each original denominator is at least one and the same positive quadratic
norm is nonnegative. This retains the true parameter factor and remains
valid at restoring-chart poles, without a new circle or product operation.
-/
theorem quadratic_product_difference_norm_le {parameter : Rational} (positive : 0 < parameter)
    (coarse first second : Rational) :
    ((⟨((quadratic parameter).point coarse).re, ((quadratic parameter).point coarse).im⟩ : Pair Rational parameter) -
      (⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational parameter) *
        ⟨((quadratic parameter).point second).re, ((quadratic parameter).point second).im⟩).norm ≤
      4 * parameter * (coarse * (1 - parameter * first * second) - (first + second)) ^ 2 := by
  have firstProduct : 1 ≤ (1 + parameter * coarse ^ 2) * (1 + parameter * first ^ 2) := by
    have bound := Arithmetic.mul_le_mul_direct
      (quadratic_denominator_lower positive coarse) (quadratic_denominator_lower positive first)
      (show (0 : Rational) ≤ 1 by decide)
      ((show (0 : Rational) ≤ 1 by decide).trans (quadratic_denominator_lower positive coarse))
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le bound
  have product : 1 ≤ (1 + parameter * coarse ^ 2) * (1 + parameter * first ^ 2) *
      (1 + parameter * second ^ 2) := by
    have bound := Arithmetic.mul_le_mul_direct firstProduct (quadratic_denominator_lower positive second)
      (show (0 : Rational) ≤ 1 by decide) ((show (0 : Rational) ≤ 1 by decide).trans firstProduct)
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le bound
  calc
    _ = _ * 1 := (Rat.Fraction.Field.mul_one_direct _).symm
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct product (Pair.norm_nonneg positive.le _)
    _ = _ := quadratic_product_difference_norm positive _ _ _

end Purelib.RationalFunctions.Curve.Canonical.Circle

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Quadrant)

/-- The actual quadratic circle point belongs to the closed fourth quadrant on its true signed sector.

The original cleared coordinate identities and positive denominator derive
both coordinate signs. The zero argument remains the included positive
axis; no endpoint selector, scan count or source reading is a premise.
-/
theorem quadratic_fourth_quadrant {parameter : Rational} (positive : 0 < parameter) (time : Rational)
    (nonpositive : time ≤ 0) (bounded : parameter * time ^ 2 ≤ 1) :
    Quadrant.Contains 3 ⟨((quadratic parameter).point time).re, ((quadratic parameter).point time).im⟩ := by
  let denominator := 1 + parameter * time ^ 2
  have denominatorPositive := quadratic_denominator_pos positive time
  have coordinates := quadratic_point_coordinates positive time
  have realNonnegative : 0 ≤ ((quadratic parameter).point time).re :=
    Arithmetic.le_of_mul_le_mul_right_direct
      ((show (0 : Rational) * denominator = 0 by ring1).trans_le
        ((Arithmetic.sub_nonneg_direct bounded).trans_eq coordinates.1.symm)) denominatorPositive
  have imaginaryNonpositive : ((quadratic parameter).point time).im ≤ 0 :=
    Arithmetic.le_of_mul_le_mul_right_direct
      (coordinates.2.trans_le ((Arithmetic.mul_le_mul_of_nonneg_left_direct nonpositive
        (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))) denominatorPositive
  change 0 ≤ -((quadratic parameter).point time).im ∧ 0 ≤ ((quadratic parameter).point time).re
  exact ⟨(Arithmetic.neg_le_neg_direct imaginaryNonpositive).trans_eq (by ring1), realNonnegative⟩

end Purelib.RationalFunctions.Curve.Canonical.Circle

end
