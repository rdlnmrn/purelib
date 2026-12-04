module

public import Purelib.RationalFunctions.Curve.Canonical.Line
import Purelib.RationalFunctions.Curve.Differential
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring

/-!
# Original affine segment curves

Two retained original Gaussian endpoints construct the finite numerator and
constant-one denominator. Actual quotient readings, endpoint recovery and
parameter reversal consume that same original rational-curve owner.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Plane.Turn

/-- Construct the original affine segment curve from its two original Gaussian endpoints. -/
@[expose] def segment (start finish : Canonical) : RationalCurve where
  numerator := ⟨[finish - start, start]⟩
  denominator := DensePolynomial.constant 1

/-- The original segment denominator reads one at every actual rational parameter. -/
theorem segment_denominator (start finish : Canonical) (parameter : Rational) :
    (segment start finish).denominatorAt parameter = 1 := by
  dsimp only [segment, RationalCurve.denominatorAt]
  rewrite [DensePolynomial.eval_constant]
  rfl

/-- The original segment denominator is nonzero at every actual parameter, including both endpoint readings. -/
theorem segment_defined (start finish : Canonical) (parameter : Rational) :
    (segment start finish).denominatorAt parameter ≠ 0 := by
  rewrite [segment_denominator]
  exact Gaussian.BoundaryCanonical.one_ne_zero

/-- The original finite segment numerator reads its same two endpoint coordinates and actual parameter. -/
theorem segment_numerator (start finish : Canonical) (parameter : Rational) :
    (segment start finish).numeratorAt parameter =
      ⟨start.re + parameter * (finish.re - start.re), start.im + parameter * (finish.im - start.im)⟩ := by
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, segment, RationalCurve.numeratorAt, DensePolynomial.eval,
      DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil, Gaussian.Cast.Path.ofCoordinate,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_re,
      Gaussian.Basic.zero_im] <;> ring1

/-- The same original segment quotient reads the actual affine endpoint interpolation. -/
theorem segment_point (start finish : Canonical) (parameter : Rational) :
    (segment start finish).point parameter =
      ⟨start.re + parameter * (finish.re - start.re), start.im + parameter * (finish.im - start.im)⟩ := by
  have inverseOne : (1 : Canonical)⁻¹ = 1 := Gaussian.Field.inv_one_direct
  rewrite [RationalCurve.point, segment_numerator, segment_denominator, inverseOne, Gaussian.Basic.mul_one]
  rfl

/-- Every actual unit segment point has quadrance at most the sum of its original endpoint quadrances.

The original affine coordinate readback transports the finite pair-norm
identity. Only the supplied unit-time bounds are needed; equal, reversed
or collinear endpoint data require no separate geometric case.
-/
theorem segment_norm_le_endpoints (start finish : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((segment start finish).point time).normSq ≤ start.normSq + finish.normSq := by
  have original := Pair.norm_affine_le_endpoints (parameter := 1) (by decide)
    (⟨start.re, start.im⟩ : Pair Rational 1) ⟨finish.re, finish.im⟩ time lower upper
  rewrite [segment_point]
  apply (show (⟨start.re + time * (finish.re - start.re),
      start.im + time * (finish.im - start.im)⟩ : Canonical).normSq =
      (Pair.scale (1 - time) (⟨start.re, start.im⟩ : Pair Rational 1) +
        Pair.scale time ⟨finish.re, finish.im⟩).norm by
      dsimp only [Canonical.normSq, Pair.norm, Pair.scale]
      change _ = ((1 - time) * start.re + time * finish.re) *
        ((1 - time) * start.re + time * finish.re) +
          1 * ((1 - time) * start.im + time * finish.im) * ((1 - time) * start.im + time * finish.im)
      ring1).trans_le
  exact original.trans_eq (by dsimp only [Pair.norm, Canonical.normSq]; ring1)

/-- The original segment has its two actual original endpoint readings. -/
theorem segment_endpoints (start finish : Canonical) :
    (segment start finish).point 0 = start ∧ (segment start finish).point 1 = finish := by
  constructor <;> rewrite [segment_point] <;> apply Gaussian.Basic.ext <;> ring1

/-- Reversing the same original segment endpoints reverses its actual rational parameter reading. -/
theorem segment_reverse (start finish : Canonical) (parameter : Rational) :
    (segment finish start).point parameter = (segment start finish).point (1 - parameter) := by
  rewrite [segment_point, segment_point]
  apply Gaussian.Basic.ext <;> ring1

/-- The original affine numerator has the constant formal derivative given by its endpoint displacement. -/
theorem segment_numerator_derivative (start finish : Canonical) (parameter : Rational) :
    (Gaussian.Derivative.derivative (segment start finish).numerator).eval
      (Gaussian.Cast.Path.ofCoordinate parameter) = finish - start := by
  change (Derivative.derivative (segment start finish).numerator).eval _ = _
  rewrite [Derivative.eval_derivative]
  simp only [-eq_self, -iff_self, segment, Derivative.evalDerivativeCoeffs, List.foldl_cons,
    List.foldl_nil, Derivative.evalDerivativeStep,
    Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add, Gaussian.Basic.add_zero]
  rfl

/-- Any supplied original affine-segment derivative cache reads its actual original endpoint displacement. -/
theorem segment_tangent (start finish : Canonical) (differential : RationalCurve.Differential (segment start finish))
    (parameter : Rational) : differential.tangent parameter = finish - start := by
  rewrite [differential.tangent_readback, segment_numerator_derivative, segment_denominator]
  have derivative : (Gaussian.Derivative.derivative (segment start finish).denominator).eval
      (Gaussian.Cast.Path.ofCoordinate parameter) = 0 := by
    change (Derivative.derivative (DensePolynomial.constant (1 : Canonical))).eval _ = 0
    rewrite [Derivative.eval_derivative]
    simp only [-eq_self, -iff_self, DensePolynomial.constant, Derivative.evalDerivativeCoeffs,
      List.foldl_cons, List.foldl_nil, Derivative.evalDerivativeStep, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add]
    rfl
  rewrite [derivative]
  have inverseOne : (1 : Canonical)⁻¹ = 1 := Gaussian.Field.inv_one_direct
  change ((finish - start) * 1 - (segment start finish).numeratorAt parameter * 0) * (1 * 1)⁻¹ = _
  rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero,
    Gaussian.Basic.one_mul, inverseOne, Gaussian.Basic.mul_one]
  rfl

/-- The retained prepared segment's actual cleared real polynomial has its original affine coordinate reading. -/
theorem segment_edge_real (start finish : Canonical)
    (prepared : RationalCurve.Turning.Prepared (segment start finish) lower upper) (time : Rational) :
    prepared.edge.realPart.eval time = start.re + time * (finish.re - start.re) := by
  have actual := congrArg (fun value : Pair Rational 1 => value.re)
    (prepared.value_eq 1 time (segment_defined start finish time))
  change prepared.edge.realPart.eval time =
    ((segment start finish).denominatorAt time).normSq * ((segment start finish).point time).re at actual
  rewrite [segment_denominator, show (1 : Canonical).normSq = 1 by decide,
    Purelib.Data.Rat.Fraction.one_mul, segment_point] at actual
  exact actual

/-- The retained prepared segment's actual cleared imaginary polynomial has its original affine coordinate reading. -/
theorem segment_edge_imaginary (start finish : Canonical)
    (prepared : RationalCurve.Turning.Prepared (segment start finish) lower upper) (time : Rational) :
    prepared.edge.imagPart.eval time = start.im + time * (finish.im - start.im) := by
  have actual := congrArg (fun value : Pair Rational 1 => value.im)
    (prepared.value_eq 1 time (segment_defined start finish time))
  change prepared.edge.imagPart.eval time =
    ((segment start finish).denominatorAt time).normSq * ((segment start finish).point time).im at actual
  rewrite [segment_denominator, show (1 : Canonical).normSq = 1 by decide,
    Purelib.Data.Rat.Fraction.one_mul, segment_point] at actual
  exact actual

/-- The original segment preparation retains its exact lower parameter endpoint. -/
theorem segment_edge_start (start finish : Canonical)
    (prepared : RationalCurve.Turning.Prepared (segment start finish) lower upper) : prepared.edge.start = lower := by
  rewrite [prepared.edge_eq]
  rfl

/-- The original segment preparation retains its exact upper parameter endpoint. -/
theorem segment_edge_stop (start finish : Canonical)
    (prepared : RationalCurve.Turning.Prepared (segment start finish) lower upper) : prepared.edge.stop = upper := by
  rewrite [prepared.edge_eq]
  rfl

section AffineIntervals

variable (source : RationalCurve) (start finish : Canonical) (source_original : source = segment start finish)
  (first last : Rational) (initial terminal : Canonical)
  (initial_original : initial = source.point first) (terminal_original : terminal = source.point last)

include source_original initial_original terminal_original

/-- An actual segment through retained points of the original affine curve reads the same affine parameter map.

The original curve, actual endpoint point caches and their defining
readbacks remain supplied. The source interval can be increasing,
descending or constant; no denominator, orientation or turn assumption is
needed for this affine coordinate identity.
-/
theorem segment_interval_point (time : Rational) :
    (segment initial terminal).point time = source.point (first + (last - first) * time) := by
  cases source_original
  rewrite [initial_original, terminal_original, segment_point, segment_point, segment_point, segment_point]
  apply Gaussian.Basic.ext <;> ring1

/-- Supplied original derivative caches derive the true interval-width tangent of the actual endpoint segment.

Both genuine derivative owners are retained. The original affine
endpoint displacement and actual endpoint readbacks derive the tangent
factor, including zero and negative widths, rather than differentiating a
pointwise agreement premise.
-/
theorem segment_interval_tangent
    (original : RationalCurve.Differential source) (restricted : RationalCurve.Differential (segment initial terminal))
    (time : Rational) :
    restricted.tangent time = (⟨last - first, 0⟩ : Canonical) *
      original.tangent (first + (last - first) * time) := by
  cases source_original
  rewrite [segment_tangent initial terminal restricted,
    segment_tangent start finish original, initial_original, terminal_original, segment_point, segment_point]
  apply Gaussian.Basic.ext <;> dsimp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The actual unit-parameter endpoint segment retains the original prepared interval's genuine turning coefficient.

The same original curve and supplied preparation, both actual endpoint
caches, and the actual new segment preparation remain inputs. Point and
true derivative transport supply the chain rule. Its total rational
identity includes descending and zero-width original intervals, without
requiring a nonzero point or a positive quadratic parameter.
-/
theorem segment_interval_coefficient
    (original : RationalCurve.Turning.Prepared source first last)
    (restricted : RationalCurve.Turning.Prepared (segment initial terminal) 0 1)
    (parameter time : Rational) :
    restricted.turningCoefficient parameter time = original.turningCoefficient parameter time := by
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have position : restricted.position parameter time =
      original.position parameter (first + (last - first) * time) := by
    dsimp only [RationalCurve.Turning.Prepared.position]
    rewrite [segment_interval_point source start finish source_original first last initial terminal
      initial_original terminal_original time]
    rfl
  have tangent : restricted.tangent parameter time = Pair.scale (last - first)
      (original.tangent parameter (first + (last - first) * time)) := by
    dsimp only [RationalCurve.Turning.Prepared.tangent]
    rewrite [segment_interval_tangent source start finish source_original first last initial terminal
      initial_original terminal_original original.differential restricted.differential time]
    apply Pair.ext <;> dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.scale] <;> ring1
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  rewrite [argument, position, tangent, Differential.tangent_scale]
  apply Gaussian.Basic.ext
  · change (1 - 0) * ((last - first) * _) = (last - first) * _
    ring1
  · rfl

/-- Nested cells of the actual endpoint segment retain the original affine preimage interval coefficient.

Both supplied preparations and their genuine derivatives remain inputs.
The original endpoint readbacks derive the actual nested affine point map,
tangent factor and signed width identity. No orientation, nonzero width,
positive parameter or desired coefficient comparison is assumed.
-/
theorem segment_interval_restrict_coefficient (lower upper : Rational)
    (original : Prepared source
      (first + (last - first) * lower) (first + (last - first) * upper))
    (restricted : Prepared (segment initial terminal) lower upper)
    (parameter time : Rational) :
    restricted.turningCoefficient parameter time = original.turningCoefficient parameter time := by
  let argument := lower + (upper - lower) * time
  have mapped : first + (last - first) * argument =
      first + (last - first) * lower +
        (first + (last - first) * upper - (first + (last - first) * lower)) * time := by
    dsimp only [argument]
    ring1
  have position : restricted.position parameter argument =
      original.position parameter (first + (last - first) * argument) := by
    dsimp only [Prepared.position]
    rewrite [segment_interval_point source start finish source_original first last initial terminal
      initial_original terminal_original argument]
    rfl
  have tangent : restricted.tangent parameter argument = Pair.scale (last - first)
      (original.tangent parameter (first + (last - first) * argument)) := by
    dsimp only [Prepared.tangent]
    rewrite [segment_interval_tangent source start finish source_original first last initial terminal
      initial_original terminal_original original.differential restricted.differential argument]
    apply Pair.ext <;> dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.scale] <;> ring1
  dsimp only [Prepared.turningCoefficient]
  change (⟨(upper - lower) *
      (Differential.eta (restricted.position parameter argument) (restricted.tangent parameter argument)),
      0⟩ : Canonical) = _
  rewrite [position, tangent, Differential.tangent_scale, mapped]
  apply Gaussian.Basic.ext
  · change (upper - lower) * ((last - first) * _) =
      (first + (last - first) * upper - (first + (last - first) * lower)) * _
    ring1
  · rfl

end AffineIntervals

/-- A fixed nonzero quadratic-pair product preserves two supplied affine preparations' angular coefficients.

The actual endpoint product equations determine the full affine positions
and the formal tangents from both retained differential banks. The common
signed interval and original quadratic parameter remain unchanged; only
the genuine nonzero factor is cancelled from the turning form.
-/
theorem segment_product_coefficient {parameter lower upper : Rational}
    (first last imageFirst imageLast : Canonical)
    (source : Prepared (segment first last) lower upper)
    (image : Prepared (segment imageFirst imageLast) lower upper)
    (factor : Pair Rational parameter)
    (initial : (⟨imageFirst.re, imageFirst.im⟩ : Pair Rational parameter) =
      factor * ⟨first.re, first.im⟩)
    (terminal : (⟨imageLast.re, imageLast.im⟩ : Pair Rational parameter) =
      factor * ⟨last.re, last.im⟩)
    (positive : 0 < parameter) (factorNonzero : factor ≠ 0) (time : Rational)
    (nonzero : source.position parameter (lower + (upper - lower) * time) ≠ 0) :
    image.turningCoefficient parameter time = source.turningCoefficient parameter time := by
  have firstReal : imageFirst.re = factor.re * first.re - parameter * factor.im * first.im :=
    congrArg Pair.re initial
  have firstImaginary : imageFirst.im = factor.re * first.im + factor.im * first.re :=
    congrArg Pair.im initial
  have lastReal : imageLast.re = factor.re * last.re - parameter * factor.im * last.im :=
    congrArg Pair.re terminal
  have lastImaginary : imageLast.im = factor.re * last.im + factor.im * last.re :=
    congrArg Pair.im terminal
  let argument := lower + (upper - lower) * time
  have position : image.position parameter argument = factor * source.position parameter argument := by
    dsimp only [Prepared.position]
    rewrite [segment_point, segment_point]
    apply Pair.ext
    · change imageFirst.re + argument * (imageLast.re - imageFirst.re) =
        factor.re * (first.re + argument * (last.re - first.re)) -
          parameter * factor.im * (first.im + argument * (last.im - first.im))
      rewrite [firstReal, lastReal]
      ring1
    · change imageFirst.im + argument * (imageLast.im - imageFirst.im) =
        factor.re * (first.im + argument * (last.im - first.im)) +
          factor.im * (first.re + argument * (last.re - first.re))
      rewrite [firstImaginary, lastImaginary]
      ring1
  have tangent : image.tangent parameter argument = factor * source.tangent parameter argument := by
    dsimp only [Prepared.tangent]
    rewrite [segment_tangent, segment_tangent]
    apply Pair.ext
    · change imageLast.re - imageFirst.re =
        factor.re * (last.re - first.re) - parameter * factor.im * (last.im - first.im)
      rewrite [firstReal, lastReal]
      ring1
    · change imageLast.im - imageFirst.im =
        factor.re * (last.im - first.im) + factor.im * (last.re - first.re)
      rewrite [firstImaginary, lastImaginary]
      ring1
  have scalar := Differential.multiply positive factor (source.position parameter argument)
    (source.tangent parameter argument) factorNonzero nonzero
  apply Gaussian.Basic.ext
  · change (upper - lower) * Differential.eta (image.position parameter argument)
        (image.tangent parameter argument) =
      (upper - lower) * Differential.eta (source.position parameter argument) (source.tangent parameter argument)
    rewrite [position, tangent, scalar]
    rfl
  · rfl

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- A retained polynomial edge with the actual whole affine values gives the same original endpoint segment curve.

Finite real-axis coefficient extensionality identifies the normalized
Gaussian numerator. Distinct endpoints keep the original two-coefficient
segment numerator normalized, including zero real or imaginary slope.
The complete constant-one denominator is retained. No preparation,
derivative, scan, programme or observation is constructed.
-/
theorem polynomialCurve_eq_segment (edge : PolynomialEdge) {lower upper : Rational}
    (prepared : Prepared (Prepared.polynomialCurve edge) lower upper) (first last : Canonical)
    (distinct : last ≠ first)
    (values : ∀ time : Rational, Path.value edge 1 time =
      (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1)) :
    Prepared.polynomialCurve edge = segment first last := by
  have leading : last - first ≠ 0 := by
    intro zero
    exact distinct (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero)
  have numerator : (Prepared.polynomialCurve edge).numerator = (segment first last).numerator := by
    apply Polynomial.Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
      (Prepared.polynomialCurve_numerator_normalized edge)
      (DensePolynomial.normalize_linear_of_leading_ne_zero leading)
    intro time
    have denominator : (Prepared.polynomialCurve edge).denominatorAt time = 1 := by
      change (Prepared.polynomialCurve edge).denominator.eval (Gaussian.Cast.Path.ofCoordinate time) = 1
      rewrite [Prepared.polynomialCurve_denominator_polynomial]
      exact DensePolynomial.eval_constant _ _
    have numeratorPoint := (Prepared.polynomialCurve edge).numeratorAt_eq_point_mul_denominatorAt time
      (Prepared.polynomialCurve_defined edge time)
    rewrite [denominator, Gaussian.Basic.mul_one] at numeratorPoint
    have actual := (Prepared.polynomialCurve_position edge prepared 1 time).trans (values time)
    have point : (Prepared.polynomialCurve edge).point time =
        (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Canonical) :=
      Gaussian.Basic.ext (congrArg Pair.re actual) (congrArg Pair.im actual)
    change (Prepared.polynomialCurve edge).numeratorAt time = (segment first last).numeratorAt time
    exact numeratorPoint.trans (point.trans (segment_numerator first last time).symm)
  exact congrArg₂ RationalCurve.mk numerator (Prepared.polynomialCurve_denominator_polynomial edge)

end Purelib.RationalFunctions.Curve.Canonical.Line
