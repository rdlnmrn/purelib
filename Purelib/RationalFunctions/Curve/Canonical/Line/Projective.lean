module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.Ring

/-! # Rational projective clocks on the original straight segment -/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data
open Purelib.Data.Gaussian
open Gaussian.Basic (Canonical)
open Gaussian.Cast.Path (ofCoordinate)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Polynomial.Dense.Gaussian.Derivative (derivative)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense

/-- Construct the original weighted segment with its affine-linear denominator in the stated unit clock. -/
@[expose] def projectiveSegment (first last : Canonical) (firstWeight lastWeight : Rational) : RationalCurve :=
  ⟨(segment (ofCoordinate firstWeight * first) (ofCoordinate lastWeight * last)).numerator,
    (segment (ofCoordinate firstWeight) (ofCoordinate lastWeight)).numerator⟩

/-- The affine normalizer is the exact weighted combination of the original endpoint weights. -/
theorem projectiveSegment_denominator (first last : Canonical) (firstWeight lastWeight time : Rational) :
    (projectiveSegment first last firstWeight lastWeight).denominatorAt time =
      ofCoordinate ((1 - time) * firstWeight + time * lastWeight) := by
  change (segment (ofCoordinate firstWeight) (ofCoordinate lastWeight)).numeratorAt time = _
  rw [segment_numerator]
  apply Gaussian.Basic.ext
  · change firstWeight + time * (lastWeight - firstWeight) = (1 - time) * firstWeight + time * lastWeight
    ring1
  · change 0 + time * (0 - 0) = 0
    ring1

/-- The same original physical endpoints give the original projective segment numerator readings. -/
theorem projectiveSegment_numerator (first last : Canonical) (firstWeight lastWeight time : Rational) :
    (projectiveSegment first last firstWeight lastWeight).numeratorAt time =
      ⟨(1 - time) * firstWeight * first.re + time * lastWeight * last.re,
        (1 - time) * firstWeight * first.im + time * lastWeight * last.im⟩ := by
  change (segment (ofCoordinate firstWeight * first) (ofCoordinate lastWeight * last)).numeratorAt time = _
  rw [segment_numerator]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- A nonzero normalizer is exactly the original weighted segment's quotient domain. -/
theorem projectiveSegment_defined (first last : Canonical) (firstWeight lastWeight time : Rational)
    (nonzero : (1 - time) * firstWeight + time * lastWeight ≠ 0) :
    (projectiveSegment first last firstWeight lastWeight).denominatorAt time ≠ 0 := by
  rw [projectiveSegment_denominator]
  exact fun zero => nonzero (congrArg Canonical.re zero)

/-- The actual weighted segment point is the same normalized weighted endpoint combination. -/
theorem projectiveSegment_point (first last : Canonical) (firstWeight lastWeight time : Rational)
    (nonzero : (1 - time) * firstWeight + time * lastWeight ≠ 0) :
    let normal := (1 - time) * firstWeight + time * lastWeight
    (projectiveSegment first last firstWeight lastWeight).point time =
      ⟨normal⁻¹ * ((1 - time) * firstWeight * first.re + time * lastWeight * last.re),
        normal⁻¹ * ((1 - time) * firstWeight * first.im + time * lastWeight * last.im)⟩ := by
  let normal := (1 - time) * firstWeight + time * lastWeight
  dsimp only
  let curve := projectiveSegment first last firstWeight lastWeight
  have domain := projectiveSegment_defined first last firstWeight lastWeight time nonzero
  apply Gaussian.Field.mul_right_cancel_of_ne domain
  rw [← curve.numeratorAt_eq_point_mul_denominatorAt time domain,
    projectiveSegment_numerator, projectiveSegment_denominator]
  have unit : normal⁻¹ * normal = 1 := Rat.Fraction.Field.inv_mul_cancel _ nonzero
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;>
    first
    | calc
        _ = (normal⁻¹ * normal) *
          ((1 - time) * firstWeight * first.re + time * lastWeight * last.re) := by rw [unit]; ring1
        _ = _ := by ring1
    | calc
        _ = (normal⁻¹ * normal) *
          ((1 - time) * firstWeight * first.im + time * lastWeight * last.im) := by rw [unit]; ring1
        _ = _ := by ring1

/-- The retained formal tangent is the original constant displacement times the projective clock derivative. -/
theorem projectiveSegment_tangent (first last : Canonical) (firstWeight lastWeight time : Rational)
    (differential : RationalCurve.Differential (projectiveSegment first last firstWeight lastWeight))
    (nonzero : (1 - time) * firstWeight + time * lastWeight ≠ 0) :
    let normal := (1 - time) * firstWeight + time * lastWeight
    let factor := firstWeight * lastWeight / (normal * normal)
    differential.tangent time = ⟨factor * (last.re - first.re), factor * (last.im - first.im)⟩ := by
  let normal := (1 - time) * firstWeight + time * lastWeight
  let denominator := normal * normal
  let factor := firstWeight * lastWeight / denominator
  have nz : denominator ≠ 0 := Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have valid : ofCoordinate normal * ofCoordinate normal ≠ 0 :=
    Gaussian.Field.mul_ne_zero_direct
      (fun zero => nonzero (congrArg Canonical.re zero)) (fun zero => nonzero (congrArg Canonical.re zero))
  have top :
      (derivative (projectiveSegment first last firstWeight lastWeight).numerator).eval
        (ofCoordinate time) = ofCoordinate lastWeight * last - ofCoordinate firstWeight * first :=
    segment_numerator_derivative _ _ _
  have bottom :
      (derivative (projectiveSegment first last firstWeight lastWeight).denominator).eval
        (ofCoordinate time) = ofCoordinate lastWeight - ofCoordinate firstWeight :=
    segment_numerator_derivative _ _ _
  dsimp only
  rw [differential.tangent_readback, top, bottom, projectiveSegment_numerator, projectiveSegment_denominator]
  apply Gaussian.Field.mul_right_cancel_of_ne valid
  rw [ExplicitField.div_mul_cancel _ valid]
  have factorPaid : factor * denominator = firstWeight * lastWeight :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nz
  apply Gaussian.Basic.ext
  · simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    calc
      _ = (firstWeight * lastWeight) * (last.re - first.re) := by ring1
      _ = (factor * denominator) * (last.re - first.re) := by rw [factorPaid]
      _ = _ := by dsimp only [denominator, normal, factor]; ring1
  · simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    calc
      _ = (firstWeight * lastWeight) * (last.im - first.im) := by ring1
      _ = (factor * denominator) * (last.im - first.im) := by rw [factorPaid]
      _ = _ := by dsimp only [denominator, normal, factor]; ring1

/-- The literal affine polynomial has its exact constant formal derivative table. -/
private theorem segment_derivative_table (first last : Canonical) :
    derivative (segment first last).numerator = (DensePolynomial.constant (last - first)).normalize := by
  change Derivative.derivative (⟨[last - first, first]⟩ : DensePolynomial Canonical) = _
  dsimp only [Derivative.derivative, Derivative.derivativeState, List.foldl_cons, List.foldl_nil,
    Derivative.derivativeStep]
  simp only [-eq_self, -iff_self, DensePolynomial.shift_zero, DensePolynomial.zero_add_normalize,
    DensePolynomial.normalize_zero, DensePolynomial.normalize_normalize]
  rfl

/-- The actual second jet of a straight projective segment is parallel to its original first jet.

The scalar change comes from differentiating the exact affine
normalizer. The original first and second formal derivative caches
are both retained.
-/
theorem projectiveSegment_acceleration_parallel (first last : Canonical) (firstWeight lastWeight time : Rational)
    (differential : RationalCurve.Differential (projectiveSegment first last firstWeight lastWeight))
    (acceleration : RationalCurve.Differential differential.tangentCurve)
    (nonzero : (1 - time) * firstWeight + time * lastWeight ≠ 0) :
    let normal := (1 - time) * firstWeight + time * lastWeight
    acceleration.tangent time = ofCoordinate (-(2 * (lastWeight - firstWeight)) / normal) *
      differential.tangent time := by
  let curve := projectiveSegment first last firstWeight lastWeight
  let point := ofCoordinate time
  let normal := (1 - time) * firstWeight + time * lastWeight
  let denominator := curve.denominatorAt time
  let slope := differential.denominatorDerivative.eval point
  let firstNumerator := differential.numeratorDerivative.eval point * denominator - curve.numeratorAt time * slope
  let second := denominator * denominator
  let factor := ofCoordinate (-(2 * (lastWeight - firstWeight)) / normal)
  have domain : denominator ≠ 0 := projectiveSegment_defined first last firstWeight lastWeight time nonzero
  have secondDomain : second ≠ 0 := Gaussian.Field.mul_ne_zero_direct domain domain
  have fourthDomain : second * second ≠ 0 := Gaussian.Field.mul_ne_zero_direct secondDomain secondDomain
  have numeratorSecond : (0 : DensePolynomial Canonical) = derivative differential.numeratorDerivative := by
    rw [differential.numeratorDerivative_eq]
    change 0 = derivative (derivative (segment (ofCoordinate firstWeight * first)
      (ofCoordinate lastWeight * last)).numerator)
    rw [segment_derivative_table]
    change 0 = Derivative.derivative (DensePolynomial.constant _).normalize
    rw [Derivative.derivative_normalize]
    exact (Derivative.derivative_constant _).symm
  have denominatorSecond : (0 : DensePolynomial Canonical) = derivative differential.denominatorDerivative := by
    rw [differential.denominatorDerivative_eq]
    change 0 = derivative (derivative (segment (ofCoordinate firstWeight) (ofCoordinate lastWeight)).numerator)
    rw [segment_derivative_table]
    change 0 = Derivative.derivative (DensePolynomial.constant _).normalize
    rw [Derivative.derivative_normalize]
    exact (Derivative.derivative_constant _).symm
  have exactSlope : slope = ofCoordinate lastWeight - ofCoordinate firstWeight := by
    unfold slope
    rw [differential.denominatorDerivative_eq]
    exact segment_numerator_derivative _ _ _
  have factorPaid : factor * second = -(slope * denominator + denominator * slope) := by
    unfold second denominator
    rw [projectiveSegment_denominator, exactSlope]
    let rate := -(2 * (lastWeight - firstWeight)) / normal
    have division : rate * normal = -(2 * (lastWeight - firstWeight)) :=
      Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
    apply Gaussian.Basic.ext
    · dsimp only [factor]
      simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.neg_re, Gaussian.Cast.ofCoordinate_re,
        Gaussian.Cast.ofCoordinate_im]
      calc
        _ = (rate * normal) * normal := by ring1
        _ = _ := by rw [division]; ring1
    · simp only [-eq_self, -iff_self, factor, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im, Gaussian.Basic.add_im, Gaussian.Basic.neg_im, Gaussian.Cast.ofCoordinate_re,
        Gaussian.Cast.ofCoordinate_im]
      ring1
  have tangent : differential.tangent time * second = firstNumerator := by
    unfold RationalCurve.Differential.tangent
    exact ExplicitField.div_mul_cancel _ secondDomain
  dsimp only
  change acceleration.tangent time = factor * differential.tangent time
  apply Gaussian.Field.mul_right_cancel_of_ne fourthDomain
  rw [differential.acceleration_readback acceleration 0 0 numeratorSecond denominatorSecond]
  change _ / (second * second) * (second * second) = _
  rw [ExplicitField.div_mul_cancel _ fourthDomain, DensePolynomial.eval_zero]
  calc
    _ = firstNumerator * (-(slope * denominator + denominator * slope)) := by
      dsimp only [firstNumerator, slope, denominator, second, point, curve]
      ring1
    _ = (differential.tangent time * second) * (factor * second) := by rw [tangent, factorPaid]
    _ = _ := by ring1

end Purelib.RationalFunctions.Curve.Canonical.Line

end
