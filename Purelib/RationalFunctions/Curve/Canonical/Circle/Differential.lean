module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Power
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original stereographic circle differentials

The original Gaussian numerator and denominator derivatives are read from
the same retained curve differential. The turning pullback is proved on the
actual quotient curve, with its original parameter and nonzero denominator.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn

/-- The retained original circle numerator derivative has its actual stereographic coordinate reading. -/
theorem numeratorDerivative_readback (base : Canonical)
    (differential : RationalCurve.Differential (circle base)) (parameter : Rational) :
    differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      base * ⟨-(2 * parameter), 2⟩ := by
  rewrite [differential.numeratorDerivative_eq]
  change (Derivative.derivative (circle base).numerator).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [circle, Derivative.evalDerivativeCoeffs, List.foldl,
    Derivative.evalDerivativeStep, Gaussian.Cast.Path.ofCoordinate,
    Gaussian.Cast.CurveCanonical.ofCoordinate, Gaussian.Constants.imaginaryUnit]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.neg_re, Gaussian.Basic.neg_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- The retained original circle denominator derivative is twice the original parameter on the real axis. -/
theorem denominatorDerivative_readback (base : Canonical)
    (differential : RationalCurve.Differential (circle base)) (parameter : Rational) :
    differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) = ⟨2 * parameter, 0⟩ := by
  rewrite [differential.denominatorDerivative_eq]
  change (Derivative.derivative (circle base).denominator).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [circle, Derivative.evalDerivativeCoeffs, List.foldl,
    Derivative.evalDerivativeStep, Gaussian.Cast.Path.ofCoordinate]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- The supplied circle tangent clears its original squared denominator to the differentiated coordinates. -/
theorem tangent_denominator_square (base : Canonical)
    (differential : RationalCurve.Differential (circle base)) (parameter : Rational) :
    differential.tangent parameter * ⟨(parameter ^ 2 + 1) * (parameter ^ 2 + 1), 0⟩ =
      base * ⟨-(4 * parameter), 2 * (1 - parameter ^ 2)⟩ := by
  have first := differential.tangent_mul_denominator parameter (circle_denominator_ne base parameter)
  rewrite [numeratorDerivative_readback, denominatorDerivative_readback, circle_denominatorAt] at first
  have second := (circle base).numeratorAt_eq_point_mul_denominatorAt parameter (circle_denominator_ne base parameter)
  rewrite [circle_numeratorAt, circle_denominatorAt] at second
  let tangent := differential.tangent parameter
  let position := (circle base).point parameter
  let denominator := parameter ^ 2 + 1
  have tangentRe := congrArg Gaussian.Basic.re first
  have tangentIm := congrArg Gaussian.Basic.im first
  have pointRe := congrArg Gaussian.Basic.re second
  have pointIm := congrArg Gaussian.Basic.im second
  change tangent.re * denominator - tangent.im * 0 =
    (base.re * (-(2 * parameter)) - base.im * 2) -
      (position.re * (2 * parameter) - position.im * 0) at tangentRe
  change tangent.re * 0 + tangent.im * denominator =
    (base.re * 2 + base.im * (-(2 * parameter))) -
      (position.re * 0 + position.im * (2 * parameter)) at tangentIm
  change base.re * (1 - parameter ^ 2) - base.im * (2 * parameter) =
    position.re * denominator - position.im * 0 at pointRe
  change base.re * (2 * parameter) + base.im * (1 - parameter ^ 2) =
    position.re * 0 + position.im * denominator at pointIm
  apply Gaussian.Basic.ext
  · change tangent.re * (denominator * denominator) - tangent.im * 0 =
      base.re * (-(4 * parameter)) - base.im * (2 * (1 - parameter ^ 2))
    calc
      _ = (tangent.re * denominator - tangent.im * 0) * denominator := by ring1
      _ = ((base.re * (-(2 * parameter)) - base.im * 2) -
          (position.re * (2 * parameter) - position.im * 0)) * denominator :=
        congrArg (fun value : Rational => value * denominator) tangentRe
      _ = (base.re * (-(2 * parameter)) - base.im * 2) * denominator -
          (2 * parameter) * (position.re * denominator - position.im * 0) := by ring1
      _ = _ := by rewrite [← pointRe]; dsimp only [denominator]; ring1
  · change tangent.re * 0 + tangent.im * (denominator * denominator) =
      base.re * (2 * (1 - parameter ^ 2)) + base.im * (-(4 * parameter))
    calc
      _ = (tangent.re * 0 + tangent.im * denominator) * denominator := by ring1
      _ = ((base.re * 2 + base.im * (-(2 * parameter))) -
          (position.re * 0 + position.im * (2 * parameter))) * denominator :=
        congrArg (fun value : Rational => value * denominator) tangentIm
      _ = (base.re * 2 + base.im * (-(2 * parameter))) * denominator -
          (2 * parameter) * (position.re * 0 + position.im * denominator) := by ring1
      _ = _ := by rewrite [← pointIm]; dsimp only [denominator]; ring1

/-- Every point of the original unit circle is nonzero, before any turning-form cancellation. -/
theorem unit_point_nonzero (parameter : Rational) : (circle 1).point parameter ≠ 0 := by
  intro zero
  have norm := normSq_circle_point 1 parameter
  rewrite [zero, Gaussian.Basic.Canonical.normSq_zero, Gaussian.Basic.Canonical.normSq_one] at norm
  exact (show (0 : Rational) ≠ 1 by decide) norm

/-- The original circle denominator's real coordinate is nonzero at every original rational parameter. -/
theorem denominator_real_nonzero (parameter : Rational) : parameter ^ 2 + 1 ≠ 0 := by
  intro zero
  apply circle_denominator_ne 1 parameter
  rewrite [circle_denominatorAt, zero]
  rfl

/-- The actual retained unit-circle quotient tangent is its genuine alternating scalar action.

The generator follows from the original numerator and denominator derivative
caches. Its positive real denominator is the same original circle denominator;
no angular integral, differential equation or winding identity is an input.
-/
theorem tangent_generator (differential : RationalCurve.Differential (circle 1)) (parameter : Rational) :
    differential.tangent parameter =
      (⟨0, 2 / (parameter ^ 2 + 1)⟩ : Canonical) * (circle 1).point parameter := by
  let denominator := parameter ^ 2 + 1
  have nonzero : denominator ≠ 0 := denominator_real_nonzero parameter
  have point := (circle 1).numeratorAt_eq_point_mul_denominatorAt parameter (circle_denominator_ne 1 parameter)
  rewrite [circle_numeratorAt, circle_denominatorAt, Gaussian.Basic.one_mul] at point
  have cancel : (⟨0, 2 / denominator⟩ : Canonical) * ⟨denominator, 0⟩ = ⟨0, 2⟩ := by
    apply Gaussian.Basic.ext
    · change 0 * denominator - (2 / denominator) * 0 = 0
      ring1
    · change 0 * 0 + (2 / denominator) * denominator = 2
      rewrite [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1
  have gaussianNonzero : (⟨denominator, 0⟩ : Canonical) ≠ 0 := by
    intro zero
    exact nonzero (congrArg Gaussian.Basic.re zero)
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct gaussianNonzero gaussianNonzero)
  have square : (⟨denominator, 0⟩ : Canonical) * ⟨denominator, 0⟩ = ⟨denominator * denominator, 0⟩ := by
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  calc
    _ = ⟨-(4 * parameter), 2 * (1 - parameter ^ 2)⟩ := by
      rewrite [square, tangent_denominator_square, Gaussian.Basic.one_mul]
      rfl
    _ = (⟨0, 2⟩ : Canonical) * ⟨1 - parameter ^ 2, 2 * parameter⟩ := by
      apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
    _ = (⟨0, 2⟩ : Canonical) * ((circle 1).point parameter * ⟨denominator, 0⟩) :=
      congrArg (fun value : Canonical => (⟨0, 2⟩ : Canonical) * value) point
    _ = _ := by rewrite [← cancel]; ring1

/-- The actual supplied original circle velocity has zero radial component at that same original curve point. -/
theorem tangent_orthogonal (base : Canonical) (differential : RationalCurve.Differential (circle base))
    (time : Rational) :
    ((circle base).point time).re * (differential.tangent time).re +
      ((circle base).point time).im * (differential.tangent time).im = 0 := by
  let point := (circle base).point time
  let velocity := differential.tangent time
  let denominator := time ^ 2 + 1
  have pointProduct := (circle base).numeratorAt_eq_point_mul_denominatorAt time
    (circle_denominator_ne base time)
  rewrite [circle_numeratorAt, circle_denominatorAt] at pointProduct
  have velocityProduct := tangent_denominator_square base differential time
  have pointRe := congrArg Gaussian.Basic.re pointProduct
  have pointIm := congrArg Gaussian.Basic.im pointProduct
  have velocityRe := congrArg Gaussian.Basic.re velocityProduct
  have velocityIm := congrArg Gaussian.Basic.im velocityProduct
  change base.re * (1 - time ^ 2) - base.im * (2 * time) = point.re * denominator - point.im * 0 at pointRe
  change base.re * (2 * time) + base.im * (1 - time ^ 2) = point.re * 0 + point.im * denominator at pointIm
  change velocity.re * (denominator * denominator) - velocity.im * 0 =
    base.re * (-(4 * time)) - base.im * (2 * (1 - time ^ 2)) at velocityRe
  change velocity.re * 0 + velocity.im * (denominator * denominator) =
    base.re * (2 * (1 - time ^ 2)) + base.im * (-(4 * time)) at velocityIm
  have nonzero : denominator ≠ 0 := denominator_real_nonzero time
  apply Fraction.Field.mul_right_cancel_of_ne
    (Fraction.Field.mul_ne_zero_direct nonzero (Fraction.Field.mul_ne_zero_direct nonzero nonzero))
  change (point.re * velocity.re + point.im * velocity.im) * (denominator * (denominator * denominator)) = _
  calc
    _ = (point.re * denominator - point.im * 0) *
          (velocity.re * (denominator * denominator) - velocity.im * 0) +
        (point.re * 0 + point.im * denominator) *
          (velocity.re * 0 + velocity.im * (denominator * denominator)) := by ring1
    _ = _ := by rewrite [← pointRe, ← pointIm, velocityRe, velocityIm]; ring1

/-- The actual unit circle quotient tangent pulls the turning form back to its original rational kernel.

The tangent is read from the retained original numerator and denominator
derivative caches. Both sides use the same original rational parameter, and
the original denominator and point are nonzero at every such parameter.
-/
theorem unit_turning_pullback (differential : RationalCurve.Differential (circle 1)) (parameter : Rational) :
    Differential.eta
      (⟨((circle 1).point parameter).re, ((circle 1).point parameter).im⟩ : Pair Rational 1)
      ⟨(differential.tangent parameter).re, (differential.tangent parameter).im⟩ =
      2 / (1 + parameter ^ 2) := by
  let point := (circle 1).point parameter
  let tangent := differential.tangent parameter
  let denominator := parameter ^ 2 + 1
  have denominatorNonzero : denominator ≠ 0 := denominator_real_nonzero parameter
  have source := (circle 1).numeratorAt_eq_point_mul_denominatorAt parameter (circle_denominator_ne 1 parameter)
  rewrite [circle_numeratorAt, circle_denominatorAt, Gaussian.Basic.one_mul] at source
  have sourceRe := congrArg Gaussian.Basic.re source
  have sourceIm := congrArg Gaussian.Basic.im source
  change 1 - parameter ^ 2 = point.re * denominator - point.im * 0 at sourceRe
  change 2 * parameter = point.re * 0 + point.im * denominator at sourceIm
  have tangentSource := differential.tangent_mul_denominator parameter (circle_denominator_ne 1 parameter)
  rewrite [numeratorDerivative_readback, denominatorDerivative_readback,
    circle_denominatorAt, Gaussian.Basic.one_mul] at tangentSource
  have tangentRe := congrArg Gaussian.Basic.re tangentSource
  have tangentIm := congrArg Gaussian.Basic.im tangentSource
  change tangent.re * denominator - tangent.im * 0 =
    -(2 * parameter) - (point.re * (2 * parameter) - point.im * 0) at tangentRe
  change tangent.re * 0 + tangent.im * denominator =
    2 - (point.re * 0 + point.im * (2 * parameter)) at tangentIm
  have slope : point.re + parameter * point.im = 1 := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
    calc
      (point.re + parameter * point.im) * denominator =
        (point.re * denominator - point.im * 0) +
          parameter * (point.re * 0 + point.im * denominator) := by ring1
      _ = (1 - parameter ^ 2) + parameter * (2 * parameter) := by rewrite [← sourceRe, ← sourceIm]; rfl
      _ = 1 * denominator := by dsimp only [denominator]; ring1
  have numerator : (point.re * tangent.im - point.im * tangent.re) * denominator = 2 := by
    calc
      _ = point.re * (tangent.re * 0 + tangent.im * denominator) -
        point.im * (tangent.re * denominator - tangent.im * 0) := by ring1
      _ = point.re * (2 - (point.re * 0 + point.im * (2 * parameter))) -
        point.im * (-(2 * parameter) - (point.re * (2 * parameter) - point.im * 0)) := by
          rewrite [tangentIm, tangentRe]; rfl
      _ = 2 * (point.re + parameter * point.im) := by ring1
      _ = 2 := by rewrite [slope, Rat.Fraction.Field.mul_one_direct]; rfl
  have norm := normSq_circle_point 1 parameter
  rewrite [Gaussian.Basic.Canonical.normSq_one] at norm
  dsimp only [Differential.eta, Pair.norm]
  change (point.re * tangent.im - point.im * tangent.re) /
    (point.re * point.re + 1 * point.im * point.im) = _
  rewrite [Rat.Fraction.one_mul]
  change (point.re * tangent.im - point.im * tangent.re) / point.normSq = _
  rewrite [norm, Rat.Fraction.Field.div_eq_mul_inv_direct]
  have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [inverseOne, Rat.Fraction.Field.mul_one_direct]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  have order : 1 + parameter ^ 2 = denominator := by dsimp only [denominator]; ring1
  rewrite [order, Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  exact numerator

/-- The actual retained circle tangent rotates and scales by the same original Gaussian base. -/
theorem tangent_mul_base (base : Canonical) (differential : RationalCurve.Differential (circle base))
    (unitDifferential : RationalCurve.Differential (circle 1)) (parameter : Rational) :
    differential.tangent parameter = base * unitDifferential.tangent parameter := by
  apply Gaussian.Field.mul_right_cancel_of_ne (circle_denominator_ne base parameter)
  have unitSource := unitDifferential.tangent_mul_denominator parameter (circle_denominator_ne 1 parameter)
  rewrite [numeratorDerivative_readback, denominatorDerivative_readback,
    circle_denominatorAt, Gaussian.Basic.one_mul] at unitSource
  have source := differential.tangent_mul_denominator parameter (circle_denominator_ne base parameter)
  rewrite [numeratorDerivative_readback, denominatorDerivative_readback,
    circle_denominatorAt, circle_point_scale] at source
  rewrite [circle_denominatorAt]
  calc
    _ = base * ⟨-(2 * parameter), 2⟩ -
      (base * (circle 1).point parameter) * ⟨2 * parameter, 0⟩ := source
    _ = base * (⟨-(2 * parameter), 2⟩ - (circle 1).point parameter * ⟨2 * parameter, 0⟩) := by ring1
    _ = base * (unitDifferential.tangent parameter * ⟨parameter ^ 2 + 1, 0⟩) :=
      congrArg (fun value => base * value) unitSource.symm
    _ = _ := (Gaussian.Basic.mul_assoc _ _ _).symm

/-- Converting original Gaussian coordinates to parameter-one pairs preserves the actual product. -/
private theorem pair_product (left right : Canonical) :
    (⟨(left * right).re, (left * right).im⟩ : Pair Rational 1) =
      (⟨left.re, left.im⟩ : Pair Rational 1) * ⟨right.re, right.im⟩ := by
  apply Pair.ext
  · change left.re * right.re - left.im * right.im = left.re * right.re - 1 * left.im * right.im
    rewrite [Rat.Fraction.one_mul]
    rfl
  · rfl

/-- The original nonzero Gaussian value gives a nonzero pair of those same two coordinates. -/
theorem pair_nonzero (value : Canonical) (nonzero : value ≠ 0) :
    (⟨value.re, value.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  exact nonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))

/-- Every original nonzero-base circle has the same actual turning pullback, including the opposite semicircle.

The original circle point and cached tangent are multiplied by the same
actual base. The invariant form cancels that base's nonzero norm, while
retaining the original parameter, denominator domain and derivative caches.
-/
theorem turning_pullback (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (parameter : Rational) :
    Differential.eta
      (⟨((circle base).point parameter).re, ((circle base).point parameter).im⟩ : Pair Rational 1)
      ⟨(differential.tangent parameter).re, (differential.tangent parameter).im⟩ =
      2 / (1 + parameter ^ 2) := by
  let unitDifferential := RationalCurve.Differential.ofCurve (circle 1)
  have point := circle_point_scale base parameter
  have tangent := tangent_mul_base base differential unitDifferential parameter
  rewrite [point, tangent, pair_product, pair_product]
  rewrite [Differential.multiply (by decide) _ _ _
    (pair_nonzero base baseNonzero) (pair_nonzero _ (unit_point_nonzero parameter))]
  exact unit_turning_pullback unitDifferential parameter

/-- The same original nonzero-base circle differential has its full imaginary logarithmic coefficient.

The real coordinate vanishes by the actual point/tangent orthogonality.
The imaginary coordinate is the original turning form, derived from the
same formal derivative caches. No source integral or winding is assumed.
-/
theorem logarithmic_derivative (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (parameter : Rational) :
    differential.tangent parameter / (circle base).point parameter =
      (⟨0, 2 / (1 + parameter ^ 2)⟩ : Canonical) := by
  let position := (circle base).point parameter
  let tangent := differential.tangent parameter
  apply Gaussian.Basic.ext
  · change tangent.re * (position.re / position.normSq) -
      tangent.im * (-position.im / position.normSq) = 0
    have radial := tangent_orthogonal base differential parameter
    change position.re * tangent.re + position.im * tangent.im = 0 at radial
    calc
      _ = (position.re * tangent.re + position.im * tangent.im) * position.normSq⁻¹ := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = 0 := by rewrite [radial, Fraction.Field.zero_mul_direct]; rfl
  · exact (Differential.Gaussian.quotient_imaginary position tangent).trans
      (turning_pullback base baseNonzero differential parameter)

/-- The same numerator derivative table has its genuine constant second formal coefficient. -/
private theorem numerator_second (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (time : Rational) :
    (Derivative.derivative source.numeratorDerivative).eval (Gaussian.Cast.Path.ofCoordinate time) =
      base * (⟨-2, 0⟩ : Canonical) := by
  rewrite [source.numeratorDerivative_eq]
  change (Derivative.derivative ((Derivative.derivativeStep
    (Derivative.derivativeStep (Derivative.derivativeStep (0, 0) (-base))
      ((Gaussian.Cast.CurveCanonical.ofCoordinate 2 * Gaussian.Constants.imaginaryUnit) * base)) base).2)).eval
      (Gaussian.Cast.Path.ofCoordinate time) = _
  dsimp only [Derivative.derivativeStep]
  simp only [-eq_self, -iff_self, Derivative.eval_derivative_add, Derivative.eval_derivative_shift_one,
    Power.eval_derivative_constant, Power.eval_derivative_zero, DensePolynomial.eval_add,
    DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero, pow_one]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.neg_re,
      Gaussian.Basic.neg_im] <;> ring1

/-- The original denominator derivative table has its genuine constant second formal coefficient. -/
private theorem denominator_second (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (time : Rational) :
    (Derivative.derivative source.denominatorDerivative).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨2, 0⟩ : Canonical) := by
  rewrite [source.denominatorDerivative_eq]
  change (Derivative.derivative ((Derivative.derivativeStep
    (Derivative.derivativeStep (Derivative.derivativeStep (0, 0) 1) 0) 1).2)).eval
      (Gaussian.Cast.Path.ofCoordinate time) = _
  dsimp only [Derivative.derivativeStep]
  simp only [-eq_self, -iff_self, Derivative.eval_derivative_add, Derivative.eval_derivative_shift_one,
    Power.eval_derivative_constant, Power.eval_derivative_zero, DensePolynomial.eval_add,
    DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero, pow_one]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re,
      Gaussian.Basic.one_im] <;> ring1

/-- The original velocity denominator is exactly the original real circle denominator squared. -/
private theorem velocity_denominator (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (time : Rational) :
    source.tangentCurve.denominatorAt time = (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) := by
  rewrite [source.tangentCurve_denominatorAt, circle_denominatorAt]
  apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- Both genuine formal derivative banks read the velocity numerator's actual derivative. -/
private theorem velocity_numeratorDerivative (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (velocity : RationalCurve.Differential source.tangentCurve)
    (time : Rational) : velocity.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      base * (⟨-4, -(4 * time)⟩ : Canonical) := by
  let point := Gaussian.Cast.Path.ofCoordinate time
  have firstN : (Derivative.derivative (circle base).numerator).eval point = base * ⟨-(2 * time), 2⟩ :=
    (congrArg (fun polynomial => polynomial.eval point) source.numeratorDerivative_eq).symm.trans
      (numeratorDerivative_readback base source time)
  have firstD : (Derivative.derivative (circle base).denominator).eval point = (⟨2 * time, 0⟩ : Canonical) :=
    (congrArg (fun polynomial => polynomial.eval point) source.denominatorDerivative_eq).symm.trans
      (denominatorDerivative_readback base source time)
  rewrite [velocity.numeratorDerivative_eq]
  change (Derivative.derivative (source.numeratorDerivative * (circle base).denominator -
    (circle base).numerator * source.denominatorDerivative)).eval point = _
  rewrite [Derivative.eval_derivative_sub, Derivative.eval_derivative_mul, Derivative.eval_derivative_mul,
    numerator_second, denominator_second, firstN, firstD, numeratorDerivative_readback,
    denominatorDerivative_readback]
  rewrite [show (circle base).denominator.eval point = _ from circle_denominatorAt base time,
    show (circle base).numerator.eval point = _ from circle_numeratorAt base time]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- Both genuine formal derivative banks read the velocity denominator's actual derivative. -/
private theorem velocity_denominatorDerivative (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (velocity : RationalCurve.Differential source.tangentCurve)
    (time : Rational) : velocity.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨4 * time * (time ^ 2 + 1), 0⟩ : Canonical) := by
  let point := Gaussian.Cast.Path.ofCoordinate time
  have firstD : (Derivative.derivative (circle base).denominator).eval point = (⟨2 * time, 0⟩ : Canonical) :=
    (congrArg (fun polynomial => polynomial.eval point) source.denominatorDerivative_eq).symm.trans
      (denominatorDerivative_readback base source time)
  rewrite [velocity.denominatorDerivative_eq]
  change (Derivative.derivative ((circle base).denominator * (circle base).denominator)).eval point = _
  rewrite [Derivative.eval_derivative_mul, firstD,
    show (circle base).denominator.eval point = _ from circle_denominatorAt base time]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re,
      Gaussian.Basic.add_im] <;> ring1

/-- The actual retained circle velocity never vanishes for a nonzero original base. -/
theorem tangent_nonzero (base : Canonical) (baseNonzero : base ≠ 0)
    (source : RationalCurve.Differential (circle base)) (time : Rational) : source.tangent time ≠ 0 := by
  intro zero
  have actual := logarithmic_derivative base baseNonzero source time
  rewrite [zero] at actual
  have imaginary := congrArg Gaussian.Basic.im actual
  change (0 * _ + 0 * _ : Rational) = 2 / (1 + time ^ 2) at imaginary
  rewrite [Rat.Fraction.Field.zero_mul_direct, Rat.Fraction.Field.zero_mul_direct,
    Rat.Fraction.zero_add] at imaginary
  have nonzero : 1 + time ^ 2 ≠ (0 : Rational) := by
    have same : 1 + time ^ 2 = time ^ 2 + 1 := by ring1
    exact same ▸ denominator_real_nonzero time
  have contradiction := (Rat.Fraction.Field.div_mul_cancel_of_ne 2 _ nonzero).symm.trans
    ((congrArg (fun value : Rational => value * (1 + time ^ 2)) imaginary.symm).trans
      (Rat.Fraction.Field.zero_mul_direct _))
  exact (by decide : (2 : Rational) ≠ 0) contradiction

/-- The two retained formal derivative banks derive the true acceleration with the original cubic denominator. -/
theorem acceleration_cleared (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (velocity : RationalCurve.Differential source.tangentCurve)
    (time : Rational) :
    velocity.tangent time * (⟨(time ^ 2 + 1) * ((time ^ 2 + 1) * (time ^ 2 + 1)), 0⟩ : Canonical) =
      base * (⟨4 * (3 * time ^ 2 - 1), 4 * time * (time ^ 2 - 3)⟩ : Canonical) := by
  let d := time ^ 2 + 1
  have actual := velocity.tangent_mul_denominator time
    (source.tangentCurve_defined time (circle_denominator_ne base time))
  rewrite [velocity_denominator, velocity_numeratorDerivative, velocity_denominatorDerivative,
    source.tangentCurve_point] at actual
  have first := tangent_denominator_square base source time
  calc
    _ = (velocity.tangent time * (⟨d * d, 0⟩ : Canonical)) * (⟨d, 0⟩ : Canonical) := by
      apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im] <;> ring1
    _ = (base * (⟨-4, -(4 * time)⟩ : Canonical) -
          source.tangent time * (⟨4 * time * d, 0⟩ : Canonical)) * (⟨d, 0⟩ : Canonical) :=
      congrArg (fun value : Canonical => value * (⟨d, 0⟩ : Canonical)) actual
    _ = (base * (⟨-4, -(4 * time)⟩ : Canonical)) * (⟨d, 0⟩ : Canonical) -
        (source.tangent time * (⟨d * d, 0⟩ : Canonical)) * (⟨4 * time, 0⟩ : Canonical) := by
      apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
    _ = _ := by
      rewrite [first]
      apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> dsimp only [d] <;> ring1

/-- The same retained acceleration and velocity give their actual linear logarithmic coefficient after clearing. -/
private theorem acceleration_generator (base : Canonical)
    (source : RationalCurve.Differential (circle base)) (velocity : RationalCurve.Differential source.tangentCurve)
    (time : Rational) :
    velocity.tangent time * (⟨time ^ 2 + 1, 0⟩ : Canonical) =
      source.tangent time * (⟨-(2 * time), 2⟩ : Canonical) := by
  let d := time ^ 2 + 1
  have nonzero : (⟨d, 0⟩ : Canonical) ≠ 0 := by
    intro zero
    exact denominator_real_nonzero time (congrArg Gaussian.Basic.re zero)
  have squared : (⟨d * d, 0⟩ : Canonical) = (⟨d, 0⟩ : Canonical) * ⟨d, 0⟩ := by
    apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im] <;> ring1
  apply Gaussian.Field.mul_right_cancel_of_ne (factor := (⟨d * d, 0⟩ : Canonical))
    (squared.symm ▸ Gaussian.Field.mul_ne_zero_direct nonzero nonzero)
  calc
    _ = velocity.tangent time * (⟨d * (d * d), 0⟩ : Canonical) := by
      apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im] <;> ring1
    _ = base * (⟨4 * (3 * time ^ 2 - 1), 4 * time * (time ^ 2 - 3)⟩ : Canonical) :=
      acceleration_cleared base source velocity time
    _ = (base * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical)) * ⟨-(2 * time), 2⟩ := by
      apply Gaussian.Basic.ext <;> simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im] <;> ring1
    _ = (source.tangent time * (⟨d * d, 0⟩ : Canonical)) * ⟨-(2 * time), 2⟩ :=
      congrArg (fun value : Canonical => value * (⟨-(2 * time), 2⟩ : Canonical))
        (tangent_denominator_square base source time).symm
    _ = _ := by ring1

/-- The genuine velocity curve has its own retained logarithmic derivative, including the actual radial term. -/
private theorem velocity_logarithmic (base : Canonical) (baseNonzero : base ≠ 0)
    (source : RationalCurve.Differential (circle base)) (velocity : RationalCurve.Differential source.tangentCurve)
    (time : Rational) : velocity.tangent time / source.tangent time =
      (⟨-(2 * time) / (time ^ 2 + 1), 2 / (time ^ 2 + 1)⟩ : Canonical) := by
  let d := time ^ 2 + 1
  let scalar : Canonical := ⟨d, 0⟩
  let coefficient : Canonical := ⟨-(2 * time) / d, 2 / d⟩
  have scalarNonzero : scalar ≠ 0 := by
    intro zero
    exact denominator_real_nonzero time (congrArg Gaussian.Basic.re zero)
  have coefficientProduct : coefficient * scalar = (⟨-(2 * time), 2⟩ : Canonical) := by
    apply Gaussian.Basic.ext
    · change (-(2 * time) / d) * d - (2 / d) * 0 = _
      rewrite [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.div_mul_cancel_of_ne _ _
        (denominator_real_nonzero time)]
      ring1
    · change (-(2 * time) / d) * 0 + (2 / d) * d = _
      rewrite [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.div_mul_cancel_of_ne _ _
        (denominator_real_nonzero time), Rat.Fraction.zero_add]
      rfl
  have velocityNonzero := tangent_nonzero base baseNonzero source time
  apply Gaussian.Field.mul_right_cancel_of_ne (factor := source.tangent time * scalar)
    (Gaussian.Field.mul_ne_zero_direct velocityNonzero scalarNonzero)
  calc
    _ = velocity.tangent time * scalar := by
      rewrite [← Gaussian.Basic.mul_assoc,
        Purelib.Algebra.Field.ExplicitField.div_mul_cancel _ velocityNonzero]
      rfl
    _ = source.tangent time * (⟨-(2 * time), 2⟩ : Canonical) := acceleration_generator base source velocity time
    _ = source.tangent time * (coefficient * scalar) := congrArg (fun value : Canonical => source.tangent time * value)
      coefficientProduct.symm
    _ = _ := by ring1

/-- The true original velocity curve pulls the angular form back to the same circle kernel.

Both original formal derivative banks remain explicit operands. Finite
coefficient differentiation and the true acceleration quotient derive the
identity; neither overlap-frame turning nor endpoint phase is substituted
for the ordinary tangent coefficient.
-/
theorem tangent_turning_pullback (base : Canonical) (baseNonzero : base ≠ 0)
    (source : RationalCurve.Differential (circle base)) (velocity : RationalCurve.Differential source.tangentCurve)
    (time : Rational) :
    Purelib.Geometry.Rational.Plane.Turn.Differential.eta
      (⟨(source.tangent time).re, (source.tangent time).im⟩ : Purelib.Algebra.Quadratic.Pair Rational 1)
      ⟨(velocity.tangent time).re, (velocity.tangent time).im⟩ = 2 / (1 + time ^ 2) := by
  have actual := congrArg Gaussian.Basic.im (velocity_logarithmic base baseNonzero source velocity time)
  have quotient := Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian.quotient_imaginary
    (source.tangent time) (velocity.tangent time)
  exact quotient.symm.trans (actual.trans (congrArg (fun value : Rational => 2 / value) (by ring1)))

end Purelib.RationalFunctions.Curve.Canonical.Circle
