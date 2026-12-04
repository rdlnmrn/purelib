module

public import Purelib.RationalFunctions.Curve.Conjugate
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.RationalFunctions.Curve.Product
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Components.Differential
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Real coordinate readings of the original norm-radius curve

The actual squared-norm numerator and denominator are real on the original
parameter axis. Their scalar coordinate tables and supplied formal derivatives
therefore read the same original quotient-rule differential. No replacement
curve, derivative bank, source program or logarithm is constructed.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Dense.Gaussian
open Dense.Rational.Bounds

/-- The actual norm-radius numerator is the real squared norm of the original numerator. -/
theorem numeratorAt_normSq (curve : RationalCurve) (time : Rational) :
    curve.normSq.numeratorAt time = ⟨Gaussian.Norm.Basic.normSq (curve.numeratorAt time), 0⟩ := by
  rewrite [← normSq_of_conjugate curve curve.conjugate rfl, numeratorAt_mul, numeratorAt_conjugate,
    Gaussian.Norm.Basic.normSq_eq_canonical]
  exact Canonical.mul_conj _

/-- The actual norm-radius denominator is the real squared norm of the original denominator. -/
theorem denominatorAt_normSq (curve : RationalCurve) (time : Rational) :
    curve.normSq.denominatorAt time = ⟨Gaussian.Norm.Basic.normSq (curve.denominatorAt time), 0⟩ := by
  rewrite [← normSq_of_conjugate curve curve.conjugate rfl, denominatorAt_mul, denominatorAt_conjugate,
    Gaussian.Norm.Basic.normSq_eq_canonical]
  exact Canonical.mul_conj _

/-- Actual real coefficient projections retain the original radius numerator and denominator readings. -/
private theorem coordinate_readings (curve : RationalCurve) (numerator denominator : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator) (time : Rational) :
    curve.normSq.numeratorAt time = coordinate (numerator.eval time) ∧
      curve.normSq.denominatorAt time = coordinate (denominator.eval time) := by
  rewrite [numeratorOriginal, denominatorOriginal, Components.eval_realPart, Components.eval_realPart]
  constructor
  · have original := numeratorAt_normSq curve time
    exact original.trans (congrArg coordinate (congrArg Canonical.re original).symm)
  · have original := denominatorAt_normSq curve time
    exact original.trans (congrArg coordinate (congrArg Canonical.re original).symm)

/-- The original scalar radius denominator remains nonzero on the same actual physical denominator domain. -/
theorem normSq_coordinate_denominator_ne (curve : RationalCurve) (denominator : DensePolynomial Rational)
    (original : denominator = Components.realPart curve.normSq.denominator) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : denominator.eval time ≠ 0 := by
  rewrite [original, Components.eval_realPart]
  change (curve.normSq.denominatorAt time).re ≠ 0
  rewrite [denominatorAt_normSq]
  exact (Gaussian.Norm.Basic.normSq_pos defined).ne'

/-- The actual scalar quotient of the retained radius coordinate tables reads the original physical squared norm. -/
theorem normSq_coordinate_point (curve : RationalCurve) (numerator denominator : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    numerator.eval time / denominator.eval time = Gaussian.Norm.Basic.normSq (curve.point time) := by
  have actual := coordinate_readings curve numerator denominator numeratorOriginal denominatorOriginal time
  have quotient : curve.normSq.point time = coordinate (numerator.eval time / denominator.eval time) := by
    change curve.normSq.numeratorAt time / curve.normSq.denominatorAt time = _
    rewrite [actual.1, actual.2]
    exact (Gaussian.RationalEmbedding.coordinate_div _ _
      (normSq_coordinate_denominator_ne curve denominator denominatorOriginal time defined)).symm
  exact (congrArg Canonical.re quotient).symm.trans (congrArg Canonical.re (point_normSq curve time defined))

/-- Normalize the original squared-radius tables at their actual physical curve point.

The supplied identity-interval equations preserve the original parameter.
The genuine denominator exclusion identifies the retained scalar quotient
with that point's squared norm; no source or endpoint-integral comparison
is assumed. A shared normalization therefore reads the same physical
radius even when different original curves meet at that point.
-/
theorem normSq_normalize_point (curve : RationalCurve) (numerator denominator : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (interval : Rat.Interval.Bounds) (intervalLower : interval.lower = 0) (intervalUpper : interval.upper = 1)
    (offset factor time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    Quotient.normalize numerator denominator interval offset factor time =
      factor * (Gaussian.Norm.Basic.normSq (curve.point time) + offset) := by
  rewrite [Quotient.normalize_eq, intervalLower, intervalUpper,
    show (0 + (1 - 0) * time : Rational) = time by ring1,
    normSq_coordinate_point curve numerator denominator numeratorOriginal denominatorOriginal time defined]
  rfl

namespace Differential

/-- The original radius derivative tables have zero imaginary coordinate along the real parameter axis. -/
private theorem normSq_derivatives_real {curve : RationalCurve} (source : Differential curve)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq) (time : Rational) :
    (radius.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im = 0 ∧
      (radius.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im = 0 := by
  have numerator := source.numerator_mul conjugated
    (radius.cast (normSq_of_conjugate curve curve.conjugate rfl).symm) time
  have denominator := source.denominator_mul conjugated
    (radius.cast (normSq_of_conjugate curve curve.conjugate rfl).symm) time
  rewrite [cast_numeratorDerivative, numeratorAt_conjugate, source.numerator_conjugate conjugated] at numerator
  rewrite [cast_denominatorDerivative, denominatorAt_conjugate, source.denominator_conjugate conjugated] at denominator
  constructor
  · rewrite [numerator]
    simp only [Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Canonical.conj]
    ring1
  · rewrite [denominator]
    simp only [Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Canonical.conj]
    ring1

/-- Original scalar coordinate derivatives recover the same retained radius quotient-rule tangent.

The four scalar tables are adopted with their literal coefficient-projection
and formal-derivative equations. All Gaussian differential banks remain the
supplied original values; this proof constructs no curve or derivative cache.
-/
theorem normSq_coordinate_tangent {curve : RationalCurve} (source : Differential curve)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    radius.tangent time = ⟨(numeratorDerivative.eval time * denominator.eval time -
      numerator.eval time * denominatorDerivative.eval time) / (denominator.eval time ^ 2), 0⟩ := by
  have actual := coordinate_readings curve numerator denominator numeratorOriginal denominatorOriginal time
  have real := source.normSq_derivatives_real conjugated radius time
  have numeratorReading : radius.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (numeratorDerivative.eval time) := by
    apply Canonical.ext
    · rewrite [numeratorDerivativeOriginal, numeratorOriginal, Components.realPart_derivative_eval,
        radius.numeratorDerivative_eq]
      rfl
    · exact real.1
  have denominatorReading : radius.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (denominatorDerivative.eval time) := by
    apply Canonical.ext
    · rewrite [denominatorDerivativeOriginal, denominatorOriginal, Components.realPart_derivative_eval,
        radius.denominatorDerivative_eq]
      rfl
    · exact real.2
  have top : coordinate (numeratorDerivative.eval time) * coordinate (denominator.eval time) -
      coordinate (numerator.eval time) * coordinate (denominatorDerivative.eval time) =
      coordinate (numeratorDerivative.eval time * denominator.eval time -
        numerator.eval time * denominatorDerivative.eval time) := by
    apply Canonical.ext <;> dsimp only [coordinate, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
  have bottom : coordinate (denominator.eval time) * coordinate (denominator.eval time) =
      coordinate (denominator.eval time ^ 2) := by
    rewrite [← Gaussian.RationalEmbedding.coordinate_mul]
    apply congrArg coordinate
    ring1
  dsimp only [tangent]
  rewrite [actual.1, actual.2, numeratorReading, denominatorReading, top, bottom]
  have nonzero := normSq_coordinate_denominator_ne curve denominator denominatorOriginal time defined
  have squareNonzero : denominator.eval time ^ 2 ≠ 0 := by
    rewrite [show denominator.eval time ^ 2 = denominator.eval time * denominator.eval time by ring1]
    exact Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero
  exact (Gaussian.RationalEmbedding.coordinate_div _ _ squareNonzero).symm

/-- The same actual scalar radius logarithmic quotient is the real trace of the original dz/z coefficient.

Original denominator and point zero exclusions pay both genuine quotient
cancellations. No source, integral, output or winding equation is assumed.
-/
theorem normSq_coordinate_logarithmic {curve : RationalCurve} (source : Differential curve)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) (nonzero : curve.point time ≠ 0) :
    ((numeratorDerivative.eval time * denominator.eval time -
      numerator.eval time * denominatorDerivative.eval time) / (denominator.eval time ^ 2)) /
      (numerator.eval time / denominator.eval time) = 2 * (source.tangent time / curve.point time).re := by
  have actual := source.logarithmic_normSq conjugated radius time defined nonzero
  have point := normSq_coordinate_point curve numerator denominator numeratorOriginal denominatorOriginal time defined
  have nonzeroRadius : numerator.eval time / denominator.eval time ≠ 0 :=
    point ▸ (Gaussian.Norm.Basic.normSq_pos nonzero).ne'
  rewrite [source.normSq_coordinate_tangent conjugated radius numerator denominator numeratorDerivative
    denominatorDerivative numeratorOriginal denominatorOriginal numeratorDerivativeOriginal
    denominatorDerivativeOriginal
    time defined,
    point_normSq curve time defined, ← point] at actual
  change coordinate ((numeratorDerivative.eval time * denominator.eval time -
      numerator.eval time * denominatorDerivative.eval time) / (denominator.eval time ^ 2)) /
      coordinate (numerator.eval time / denominator.eval time) =
    coordinate (2 * (source.tangent time / curve.point time).re) at actual
  rewrite [← Gaussian.RationalEmbedding.coordinate_div _ _ nonzeroRadius] at actual
  exact congrArg Canonical.re actual

/-- A genuine real parameter Jacobian pulls the original logarithmic trace back through its same normalized radius.

The retained norm-radius tables and formal derivatives determine the
positive-line kernel and tangent. The supplied unit interval only makes
its original affine coordinate the identity; original point and denominator
exclusions pay the actual physical logarithmic coefficient. No source,
integral, winding or endpoint comparison is assumed.
-/
theorem normSq_coordinate_pullback {curve : RationalCurve} (source : Differential curve)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (interval : Rat.Interval.Bounds) (intervalLower : interval.lower = 0) (intervalUpper : interval.upper = 1)
    (lowerValue upperValue factor time weight : Rational)
    (ordered : lowerValue < upperValue) (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (defined : curve.denominatorAt time ≠ 0) (nonzero : curve.point time ≠ 0) :
    (source.tangent time / curve.point time) * (⟨weight, 0⟩ : Canonical) +
        Canonical.conj ((source.tangent time / curve.point time) * (⟨weight, 0⟩ : Canonical)) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) *
        Quotient.normalize numerator denominator interval (-lowerValue) factor time), 0⟩ : Canonical) *
      (⟨Quotient.normalizeTangent numerator denominator numeratorDerivative
        denominatorDerivative interval factor time * weight, 0⟩ : Canonical) := by
  have kernel := Quotient.normalize_logarithmic numerator denominator
    numeratorDerivative denominatorDerivative interval lowerValue upperValue factor time ordered factorOriginal
  have pointIdentity : interval.lower + (interval.upper - interval.lower) * time = time := by
    rewrite [intervalLower, intervalUpper]
    ring1
  rewrite [pointIdentity, intervalLower, intervalUpper] at kernel
  have scalarIdentity : (denominator.eval time * numeratorDerivative.eval time -
      numerator.eval time * denominatorDerivative.eval time) =
      numeratorDerivative.eval time * denominator.eval time -
        numerator.eval time * denominatorDerivative.eval time := by
    ring1
  rewrite [scalarIdentity] at kernel
  have logarithmic := source.normSq_coordinate_logarithmic conjugated radius numerator denominator
    numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
    numeratorDerivativeOriginal denominatorDerivativeOriginal time defined nonzero
  have scalar := kernel.trans (by
    rewrite [show (1 - 0 : Rational) = 1 by decide, Rat.Fraction.Field.one_mul]
    exact logarithmic)
  apply Canonical.ext
  · change (source.tangent time / curve.point time).re * weight -
        (source.tangent time / curve.point time).im * 0 +
        ((source.tangent time / curve.point time).re * weight -
          (source.tangent time / curve.point time).im * 0) = _
    change _ = ((upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) *
      Quotient.normalize numerator denominator interval (-lowerValue) factor time)) *
      (Quotient.normalizeTangent numerator denominator numeratorDerivative
        denominatorDerivative interval factor time * weight) - 0 * 0
    calc
      _ = (2 * (source.tangent time / curve.point time).re) * weight := by ring1
      _ = _ := by rewrite [← scalar]; ring1
  · change (source.tangent time / curve.point time).re * 0 +
        (source.tangent time / curve.point time).im * weight +
        -((source.tangent time / curve.point time).re * 0 +
          (source.tangent time / curve.point time).im * weight) = _
    change _ = ((upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) *
      Quotient.normalize numerator denominator interval (-lowerValue) factor time)) * 0 +
      0 * (Quotient.normalizeTangent numerator denominator numeratorDerivative
        denominatorDerivative interval factor time * weight)
    ring1

end Differential

end Purelib.RationalFunctions.Curve.RationalCurve
