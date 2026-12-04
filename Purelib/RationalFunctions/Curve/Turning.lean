module

public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.RationalFunctions.Path.Polynomial
public import Purelib.RationalFunctions.Ascending.Rational.Evaluation
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Map.Basic
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Data.Gaussian.Constants
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original rational-curve turning pullbacks

Preparation adopts the original curve differential and computes the original
denominator-cleared polynomial edge once. A pullback retains a distinct
original rational expression, both denominator domains, point zero exclusion
and the checked differential identity at the same original parameter.

The differential owner already retains the two formal derivative caches;
the path comparison already retains whole-cell winding and endpoint caches.
Preparation links those computations to the original curve without copying
either owner. Reduction adopts a comparison and pullback together. Its reading
is a geometric lifted displacement; no analytic integral claim is made here.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning

open Purelib.Data
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions

set_option genInjectivity false in
/-- Retain the original rational curve's differential and actual denominator-cleared path computation.

The curve and both oriented endpoints remain indices. The exact existing
differential and polynomial edge are retained; their defining equations bind
the two computations to the same original numerator, denominator and parameter.
-/
structure Prepared (curve : RationalCurve) (start stop : Rational) where
  /-- The retained existing original-curve differential cache. -/
  differential : Differential curve
  /-- The retained actual denominator-cleared polynomial path. -/
  edge : PolynomialEdge
  /-- This path comes from the same original curve and original parameter endpoints. -/
  edge_eq : edge = Path.Polynomial.quotientEdge curve.numerator curve.denominator 0 1 start stop

constructive_injectivity Prepared

namespace Prepared

/-- Adopt an actual original derivative cache and compute only its original denominator-cleared edge once. -/
@[expose] def ofDifferential {curve : RationalCurve} (differential : Differential curve) (start stop : Rational) :
    Prepared curve start stop :=
  let edge := Path.Polynomial.quotientEdge curve.numerator curve.denominator 0 1 start stop
  ⟨differential, edge, rfl⟩

/-- Preparation from a supplied differential consumes that exact original derivative cache. -/
theorem ofDifferential_differential {curve : RationalCurve} (differential : Differential curve)
    (start stop : Rational) :
    (ofDifferential differential start stop).differential = differential := rfl

/-- Compute the original derivative cache and original polynomial path once for the supplied curve and endpoints. -/
@[expose] def ofCurve (curve : RationalCurve) (start stop : Rational) : Prepared curve start stop :=
  let differential := Differential.ofCurve curve
  let edge := Path.Polynomial.quotientEdge curve.numerator curve.denominator 0 1 start stop
  ⟨differential, edge, rfl⟩

variable {curve : RationalCurve} {start stop : Rational}

/-- Adopt the complete original preparation under a proved equality of its original curve index. -/
@[expose] def cast {target : RationalCurve} (prepared : Prepared curve start stop) (same : curve = target) :
    Prepared target start stop := same ▸ prepared

/-- Curve-index adoption retains the complete original preparation and its exact caches. -/
theorem cast_original {target : RationalCurve} (prepared : Prepared curve start stop) (same : curve = target) :
    HEq (prepared.cast same) prepared := by
  cases same
  rfl

/-- Curve-index adoption keeps the exact original denominator-cleared polynomial edge. -/
theorem cast_edge {target : RationalCurve} (prepared : Prepared curve start stop) (same : curve = target) :
    (prepared.cast same).edge = prepared.edge := by
  cases same
  rfl

/-- Curve-index adoption keeps the same original quotient differential under its original owner's index transport. -/
theorem cast_differential {target : RationalCurve} (prepared : Prepared curve start stop) (same : curve = target) :
    (prepared.cast same).differential = prepared.differential.cast same := by
  cases same
  rfl

/-- The retained original cleared edge has the same original initial parameter index. -/
theorem edge_start (prepared : Prepared curve start stop) : prepared.edge.start = start :=
  congrArg PolynomialEdge.start prepared.edge_eq

/-- The retained original cleared edge has the same original terminal parameter index. -/
theorem edge_stop (prepared : Prepared curve start stop) : prepared.edge.stop = stop :=
  congrArg PolynomialEdge.stop prepared.edge_eq

/-- Read the actual original quotient position in the retained turning parameter. -/
@[expose] def position (_prepared : Prepared curve start stop) (parameter time : Rational) : Pair Rational parameter :=
  let point := curve.point time
  ⟨point.re, point.im⟩

/-- Read the actual original quotient tangent from the same retained derivative cache. -/
@[expose] def tangent (prepared : Prepared curve start stop) (parameter time : Rational) : Pair Rational parameter :=
  let tangent := prepared.differential.tangent time
  ⟨tangent.re, tangent.im⟩

/-- Curve-index adoption reads the same original quotient position at every actual parameter. -/
theorem cast_position {target : RationalCurve} (prepared : Prepared curve start stop) (same : curve = target)
    (parameter time : Rational) : (prepared.cast same).position parameter time = prepared.position parameter time := by
  cases same
  rfl

/-- Curve-index adoption reads the same original retained quotient tangent without rebuilding its derivative tables. -/
theorem cast_tangent {target : RationalCurve} (prepared : Prepared curve start stop) (same : curve = target)
    (parameter time : Rational) : (prepared.cast same).tangent parameter time = prepared.tangent parameter time := by
  cases same
  rfl

/-- Read the genuine turning coefficient on the unit coordinate of the same original oriented interval.

The actual interval width multiplies the turning form of the same original
quotient position and supplied derivative cache. This is a coefficient view;
it constructs neither a rational approximation nor an integration program.
-/
@[expose] def turningCoefficient (prepared : Prepared curve start stop) (parameter : Rational) :
    Rational → Canonical :=
  let width := stop - start
  fun time =>
    let original := start + width * time
    ⟨width * Turn.Differential.eta (prepared.position parameter original)
      (prepared.tangent parameter original), 0⟩

/-- Retain the original differential and both coordinate polynomials while replacing only the oriented endpoints. -/
@[expose] def restrict (prepared : Prepared curve start stop) (newStart newStop : Rational) :
    Prepared curve newStart newStop :=
  ⟨prepared.differential, prepared.edge.restrict newStart newStop, by rewrite [prepared.edge_eq]; rfl⟩

/-- An original endpoint restriction consumes the same retained derivative cache. -/
theorem restrict_differential (prepared : Prepared curve start stop) (newStart newStop : Rational) :
    (prepared.restrict newStart newStop).differential = prepared.differential := rfl

/-- Endpoint restriction retains the same original point at every original parameter. -/
theorem restrict_position (prepared : Prepared curve start stop) (newStart newStop parameter time : Rational) :
    (prepared.restrict newStart newStop).position parameter time = prepared.position parameter time := rfl

/-- Endpoint restriction consumes the same retained original tangent cache at every original parameter. -/
theorem restrict_tangent (prepared : Prepared curve start stop) (newStart newStop parameter time : Rational) :
    (prepared.restrict newStart newStop).tangent parameter time = prepared.tangent parameter time := rfl

/-- The denominator-cleared original polynomial path is a positive scalar multiple of the same original curve position.

The scalar is the quadrance of the original denominator at the same original
parameter. The actual cached edge is used; neither endpoint replacement nor
an unrelated projected curve enters the identity.
-/
theorem value_eq (prepared : Prepared curve start stop) (parameter time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    Turn.Path.value prepared.edge parameter time =
      Pair.scale (curve.denominatorAt time).normSq (prepared.position parameter time) := by
  have source := curve.numeratorAt_eq_point_mul_denominatorAt time defined
  have real := congrArg Gaussian.Basic.re source
  have imaginary := congrArg Gaussian.Basic.im source
  change (curve.numeratorAt time).re =
    (curve.point time).re * (curve.denominatorAt time).re -
      (curve.point time).im * (curve.denominatorAt time).im at real
  change (curve.numeratorAt time).im =
    (curve.point time).re * (curve.denominatorAt time).im +
      (curve.point time).im * (curve.denominatorAt time).re at imaginary
  have coordinate : Purelib.Geometry.Rational.Affine.line 0 1 time = Gaussian.Cast.Path.ofCoordinate time := by
    dsimp only [Purelib.Geometry.Rational.Affine.line]
    rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
    rfl
  apply Pair.ext
  · change prepared.edge.realPart.eval time = _
    rewrite [prepared.edge_eq]
    change (Path.Polynomial.quotientPathReal curve.numerator curve.denominator 0 1).eval time = _
    rewrite [Path.Polynomial.eval_quotientPathReal, coordinate]
    change (curve.numeratorAt time).re * (curve.denominatorAt time).re +
      (curve.numeratorAt time).im * (curve.denominatorAt time).im = _
    rewrite [real, imaginary]
    dsimp only [position, Pair.scale, Gaussian.Basic.Canonical.normSq]
    ring1
  · change prepared.edge.imagPart.eval time = _
    rewrite [prepared.edge_eq]
    change (Path.Polynomial.quotientPathImag curve.numerator curve.denominator 0 1).eval time = _
    rewrite [Path.Polynomial.eval_quotientPathImag, coordinate]
    change (curve.numeratorAt time).im * (curve.denominatorAt time).re -
      (curve.numeratorAt time).re * (curve.denominatorAt time).im = _
    rewrite [real, imaginary]
    dsimp only [position, Pair.scale, Gaussian.Basic.Canonical.normSq]
    ring1

/-- The actual retained denominator scale is positive on the original curve denominator domain. -/
theorem scale_positive (_prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : 0 < (curve.denominatorAt time).normSq := by
  have positive := Gaussian.Norm.Basic.normSq_pos defined
  rewrite [Gaussian.Norm.Basic.normSq_eq_canonical] at positive
  exact positive

/-- An independently retained original scan excludes zero on the same defined rational curve.

The denominator-cleared path is the actual positive denominator multiple
of the original quotient position. The original whole-interval cover,
rather than sampled endpoint signs, excludes a zero at every supplied
parameter in the original oriented interval.
-/
theorem point_nonzero_of_comparison (prepared : Prepared curve start stop) (parameter : Rational)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) (time : Rational)
    (inside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop)
    (defined : curve.denominatorAt time ≠ 0) : curve.point time ≠ 0 := by
  intro zero
  have reading := prepared.value_eq parameter time defined
  have original := comparison.eval_ne_zero inside
  have pointReal := congrArg Gaussian.Basic.re zero
  have pointImaginary := congrArg Gaussian.Basic.im zero
  change (curve.point time).re = 0 at pointReal
  change (curve.point time).im = 0 at pointImaginary
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  change prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).re at real
  change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).im at imaginary
  rewrite [pointReal, mul_zero] at real
  rewrite [pointImaginary, mul_zero] at imaginary
  cases original with
  | inl nonzero => exact nonzero real
  | inr nonzero => exact nonzero imaginary

/-- A retained sample of a defined rational curve has a nonzero quotient position. -/
private theorem position_ne_zero_of_sample (prepared : Prepared curve start stop) (parameter time : Rational)
    (sample : Turn.Path.Sample prepared.edge parameter time) (defined : curve.denominatorAt time ≠ 0) :
    prepared.position parameter time ≠ 0 := by
  intro zero
  apply sample.nonzero
  rewrite [prepared.value_eq parameter time defined, zero]
  apply Pair.ext <;> change _ * 0 = 0 <;> exact mul_zero _

/-- The actual sample's original normalization agrees with its defined quotient-curve point. -/
theorem normalized_sample (prepared : Prepared curve start stop) (parameter time : Rational)
    (sample : Turn.Path.Sample prepared.edge parameter time) (defined : curve.denominatorAt time ≠ 0) :
    Turn.Direction.normalizedPair (Turn.Path.value prepared.edge parameter time) =
      Turn.Direction.normalizedPair (prepared.position parameter time) := by
  have nonzero := position_ne_zero_of_sample prepared parameter time sample defined
  exact (congrArg Turn.Direction.normalizedPair (prepared.value_eq parameter time defined)).trans
    (congrArg Turn.Direction.value
      (Turn.Direction.ofPair_scale _ (prepared.scale_positive time defined) _ nonzero))

/-- A nonzero phase relating two defined quotient positions also relates their retained sample directions.

Both samples keep their original polynomial paths and normalizations.
Their original positive denominator clearings cancel separately before
the positive-parameter direction product is applied.
-/
theorem sample_direction_mul_of_position_eq {otherCurve : RationalCurve} {otherStart otherStop : Rational}
    (prepared : Prepared curve start stop) (other : Prepared otherCurve otherStart otherStop)
    (parameter time otherTime : Rational) (positive : 0 < parameter)
    (sample : Turn.Path.Sample prepared.edge parameter time)
    (otherSample : Turn.Path.Sample other.edge parameter otherTime)
    (defined : curve.denominatorAt time ≠ 0) (otherDefined : otherCurve.denominatorAt otherTime ≠ 0)
    (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0)
    (same : other.position parameter otherTime = phase * prepared.position parameter time) :
    otherSample.direction = Turn.Direction.multiply positive (Turn.Direction.ofPair phase phaseNonzero)
      sample.direction := by
  have sourceNonzero := position_ne_zero_of_sample prepared parameter time sample defined
  have sourceDirection : sample.direction =
      Turn.Direction.ofPair (prepared.position parameter time) sourceNonzero := by
    apply Turn.Direction.ext
    exact (congrArg Turn.Direction.value sample.direction_eq).symm.trans
      (prepared.normalized_sample parameter time sample defined)
  rewrite [sourceDirection, Turn.Direction.ofPair_mul]
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.value otherSample.direction_eq).symm.trans
    ((other.normalized_sample parameter otherTime otherSample otherDefined).trans
      (congrArg Turn.Direction.normalizedPair same))

/-- Equal defined physical points identify two original sample directions without rebuilding either normalization.

Both samples retain their distinct polynomial-path owners and cached
normalizations. Their positive denominator scales are derived from the
same original quotient curves at the supplied actual parameters.
-/
theorem sample_direction_eq_of_point_eq {otherCurve : RationalCurve} {otherStart otherStop : Rational}
    (prepared : Prepared curve start stop) (other : Prepared otherCurve otherStart otherStop)
    (parameter time otherTime : Rational) (sample : Turn.Path.Sample prepared.edge parameter time)
    (otherSample : Turn.Path.Sample other.edge parameter otherTime)
    (defined : curve.denominatorAt time ≠ 0) (otherDefined : otherCurve.denominatorAt otherTime ≠ 0)
    (same : curve.point time = otherCurve.point otherTime) : sample.direction = otherSample.direction := by
  have physical : prepared.position parameter time = other.position parameter otherTime := by
    apply Pair.ext
    · exact congrArg Gaussian.Basic.re same
    · exact congrArg Gaussian.Basic.im same
  apply Turn.Direction.ext
  have first := congrArg Turn.Direction.value sample.direction_eq
  have second := congrArg Turn.Direction.value otherSample.direction_eq
  exact first.symm.trans ((prepared.normalized_sample parameter time sample defined).trans
    ((congrArg Turn.Direction.normalizedPair physical).trans
      ((other.normalized_sample parameter otherTime otherSample otherDefined).symm.trans second)))

end Prepared

set_option genInjectivity false in
/-- A checked differential pullback of an original rational expression along the same prepared original rational curve.

Both original denominator domains and original point zero exclusion are
retained over the whole parameter interval. The actual expression evaluation
equals the same curve's turning form on its retained quotient-rule tangent.
-/
structure Pullback {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (expression : RationalPolynomial)
    (parameter : Rational) (interval : Interval.Bounds) : Prop where
  /-- Positivity of the original turning parameter. -/
  positive : 0 < parameter
  /-- The same original curve denominator is nonzero throughout the interval. -/
  curveDefined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0
  /-- The same original curve point is nonzero throughout the interval. -/
  pointNonzero : ∀ time, interval.Contains time → prepared.position parameter time ≠ 0
  /-- The same original expression denominator is nonzero throughout the interval. -/
  expressionDefined : ∀ time, interval.Contains time → expression.Defined (Gaussian.Cast.Path.ofCoordinate time)
  /-- The checked original expression and actual original tangent share the same differential reading. -/
  identity : ∀ time, interval.Contains time →
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
      (Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time))

namespace Pullback

variable {curve : RationalCurve} {start stop parameter : Rational} {interval : Interval.Bounds}
variable {prepared : Prepared curve start stop} {expression : RationalPolynomial}

/-- Restrict the checked identity and all original domains to a refining original parameter interval. -/
theorem restrict (pullback : Pullback prepared expression parameter interval)
    (target : Interval.Bounds) (refines : target.Refines interval) : Pullback prepared expression parameter target :=
  ⟨pullback.positive,
    fun time inside => pullback.curveDefined time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩,
    fun time inside => pullback.pointNonzero time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩,
    fun time inside => pullback.expressionDefined time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩,
    fun time inside => pullback.identity time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩⟩

/-- Restrict both oriented endpoint ownership and the parameter domain while adopting the same original curve caches. -/
theorem restrictEndpoints (pullback : Pullback prepared expression parameter interval)
    (newStart newStop : Rational) (target : Interval.Bounds) (refines : target.Refines interval) :
    Pullback (prepared.restrict newStart newStop) expression parameter target :=
  ⟨pullback.positive,
    fun time inside => pullback.curveDefined time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩,
    fun time inside => pullback.pointNonzero time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩,
    fun time inside => pullback.expressionDefined time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩,
    fun time inside => pullback.identity time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩⟩

/-- The actual polynomial path value has the same original normalized direction as the actual original curve point. -/
theorem direction_eq (pullback : Pullback prepared expression parameter interval) (time : Rational)
    (inside : interval.Contains time) :
    Turn.Direction.ofPair (Turn.Path.value prepared.edge parameter time)
      (by rewrite [prepared.value_eq parameter time (pullback.curveDefined time inside)]
          exact Turn.Direction.scale_nonzero _ (prepared.scale_positive time (pullback.curveDefined time inside))
            _ (pullback.pointNonzero time inside)) =
      Turn.Direction.ofPair (prepared.position parameter time) (pullback.pointNonzero time inside) := by
  have defined := pullback.curveDefined time inside
  have positive := prepared.scale_positive time defined
  have relation := prepared.value_eq parameter time defined
  have same := Turn.Direction.ofPair_scale _ positive _ (pullback.pointNonzero time inside)
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.normalizedPair relation).trans (congrArg Turn.Direction.value same)

/-- An original retained polynomial sample adopts the actual curve's direction through the checked positive scale.

The sample's original normalization cache is consumed directly. No original
endpoint sample or normalization is recomputed by this comparison theorem.
-/
theorem sample_direction_eq (pullback : Pullback prepared expression parameter interval) (time : Rational)
    (inside : interval.Contains time) (sample : Turn.Path.Sample prepared.edge parameter time) :
    sample.direction = Turn.Direction.ofPair (prepared.position parameter time) (pullback.pointNonzero time inside) :=
  sample.direction_eq.symm.trans (pullback.direction_eq time inside)

/-- Read an original cached sample as a supplied direction whose value is the actual original curve position. -/
theorem sample_direction_eq_of_position_eq (pullback : Pullback prepared expression parameter interval)
    (time : Rational) (inside : interval.Contains time) (sample : Turn.Path.Sample prepared.edge parameter time)
    (direction : Turn.Direction parameter) (value_eq : prepared.position parameter time = direction.value) :
    sample.direction = direction := by
  apply Turn.Direction.ext
  have original := congrArg Turn.Direction.value (pullback.sample_direction_eq time inside sample)
  exact original.trans ((congrArg Turn.Direction.normalizedPair value_eq).trans
    (congrArg Turn.Direction.value (Turn.Direction.ofPair_value direction)))

end Pullback

/-- Retain an original winding comparison together with the checked same-interval original differential pullback.

This dependent pair adopts both original certificates. Its geometric reading
does not assert an analytic integral or an unproved primitive endpoint law.
-/
abbrev Reduction {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (expression : RationalPolynomial) (parameter : Rational) :=
  { comparison : Turn.Path.Winding.Comparison prepared.edge parameter //
    Pullback prepared expression parameter comparison.interval }

namespace Reduction

variable {curve : RationalCurve} {start stop parameter : Rational}
variable {prepared : Prepared curve start stop} {expression : RationalPolynomial}

/-- Adopt the original path comparison and checked differential identity without recomputing caches. -/
@[expose] def ofComparison (comparison : Turn.Path.Winding.Comparison prepared.edge parameter)
    (pullback : Pullback prepared expression parameter comparison.interval) : Reduction prepared expression parameter :=
  ⟨comparison, pullback⟩

/-- Adopt the same original comparison and pullback under a proof-only curve-index transport. -/
@[expose] def cast {target : RationalCurve} (reduction : Reduction prepared expression parameter)
    (same : curve = target) : Reduction (prepared.cast same) expression parameter := by
  cases same
  exact reduction

/-- Curve-index adoption keeps the complete original comparison, domains and pullback certificate. -/
theorem cast_original {target : RationalCurve} (reduction : Reduction prepared expression parameter)
    (same : curve = target) : HEq (reduction.cast same) reduction := by
  cases same
  rfl

/-- Curve-index adoption keeps the same actual original comparison interval. -/
theorem cast_interval {target : RationalCurve} (reduction : Reduction prepared expression parameter)
    (same : curve = target) : (reduction.cast same).1.interval = reduction.1.interval := by
  cases same
  rfl

/-- Curve-index adoption keeps the same actual original whole-path crossing count. -/
theorem cast_crossings {target : RationalCurve} (reduction : Reduction prepared expression parameter)
    (same : curve = target) : (reduction.cast same).1.traversal.crossings = reduction.1.traversal.crossings := by
  cases same
  rfl

/-- Read the independent geometric lifted displacement from the same original retained path comparison. -/
@[expose] def turn (reduction : Reduction prepared expression parameter) : Turn.Lifted parameter :=
  reduction.1.traversal.turn

/-- Curve-index adoption reads the same independently computed original lifted displacement. -/
theorem cast_turn {target : RationalCurve} (reduction : Reduction prepared expression parameter)
    (same : curve = target) : (reduction.cast same).turn = reduction.turn := by
  cases same
  rfl

/-- The reduction's same retained initial endpoint cache has the direction of the actual original curve point. -/
theorem initial_direction_eq (reduction : Reduction prepared expression parameter) :
    reduction.1.traversal.initial.direction =
      Turn.Direction.ofPair (prepared.position parameter reduction.1.interval.lower)
        (reduction.2.pointNonzero _ ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, reduction.1.interval.valid⟩) :=
  reduction.2.sample_direction_eq _
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, reduction.1.interval.valid⟩ reduction.1.traversal.initial

/-- The reduction's same retained terminal endpoint cache has the direction of the actual original curve point. -/
theorem terminal_direction_eq (reduction : Reduction prepared expression parameter) :
    reduction.1.traversal.terminal.direction =
      Turn.Direction.ofPair (prepared.position parameter reduction.1.interval.upper)
        (reduction.2.pointNonzero _ ⟨reduction.1.interval.valid, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩) :=
  reduction.2.sample_direction_eq _
    ⟨reduction.1.interval.valid, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩ reduction.1.traversal.terminal

/-- The actual open original polynomial path retains its endpoint cut phases and the authoritative factor four. -/
theorem raw_eq (reduction : Reduction prepared expression parameter) :
    prepared.edge.doubledWinding =
      Turn.Path.Winding.quarterPhase prepared.edge prepared.edge.stop -
      Turn.Path.Winding.quarterPhase prepared.edge prepared.edge.start + 4 * reduction.1.traversal.crossings :=
  reduction.1.raw_eq

/-- Actual closing quotient-curve endpoints identify the same retained original normalized endpoint samples.

The original polynomial pair values may differ by their positive denominator
scales. The original pullback domains and zero exclusions identify the
normalized quotient positions without recomputing either endpoint sample.
-/
theorem endpoint_direction_of_closed (reduction : Reduction prepared expression parameter)
    (closed : curve.point stop = curve.point start) :
    reduction.1.traversal.terminal.direction = reduction.1.traversal.initial.direction := by
  have original : curve.point reduction.1.interval.upper = curve.point reduction.1.interval.lower := by
    rewrite [reduction.1.stop_eq, reduction.1.start_eq, prepared.edge_eq]
    exact closed
  have points : prepared.position parameter reduction.1.interval.upper =
      prepared.position parameter reduction.1.interval.lower :=
    Pair.ext (congrArg Gaussian.Basic.re original) (congrArg Gaussian.Basic.im original)
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.value reduction.terminal_direction_eq).trans
    ((congrArg Turn.Direction.normalizedPair points).trans
      (congrArg Turn.Direction.value reduction.initial_direction_eq).symm)

/-- An actual closed quotient curve retains its independently computed integer period through its original samples. -/
theorem turn_of_closed (reduction : Reduction prepared expression parameter)
    (closed : curve.point stop = curve.point start) :
    reduction.turn = Turn.Lifted.integerTurns reduction.1.traversal.positive reduction.1.traversal.crossings :=
  reduction.1.traversal.turn_of_closed (reduction.endpoint_direction_of_closed closed)

/-- The actual closed original quotient curve has raw reading four times its same retained signed integer period.

Closure cancels the phases of the original normalized endpoint samples.
The factor four and independent whole-path crossings are preserved even
when the original denominator-cleared endpoint pair values are unequal.
-/
theorem closed_raw_eq_four_mul (reduction : Reduction prepared expression parameter)
    (closed : curve.point stop = curve.point start) :
    prepared.edge.doubledWinding = 4 * reduction.turn.winding := by
  have phases := reduction.1.traversal.terminal.quarterPhase_eq_of_direction_eq
    reduction.1.traversal.initial (reduction.endpoint_direction_of_closed closed)
  rewrite [reduction.1.stop_eq, reduction.1.start_eq] at phases
  rewrite [reduction.raw_eq, phases, reduction.turn_of_closed closed]
  change _ = 4 * reduction.1.traversal.crossings
  omega0

/-- The reduction carries the checked actual differential identity at every original parameter in its domain. -/
theorem differential_eq (reduction : Reduction prepared expression parameter) (time : Rational)
    (inside : reduction.1.interval.Contains time) :
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
      (Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time)) :=
  reduction.2.identity time inside

section ScalarResidual

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- A polynomial test of the actual retained tangent form is a test of the same checked rational expression.

The supplied reduction retains its original independent comparison and
whole-interval differential pullback. Scalar projection of that actual
identity transports the residual, without constructing a primitive,
assigning an integral or deriving a count from endpoint equality.
-/
theorem scalar_residual_eq (reduction : Reduction prepared expression parameter)
    (polynomial : CoefficientPolynomial) (time : Rational) (inside : reduction.1.interval.Contains time) :
    ((expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re -
      Evaluation.scalarEval time polynomial) ^ 2 =
    (Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time) -
      Evaluation.scalarEval time polynomial) ^ 2 := by
  have actual := congrArg Canonical.re (reduction.differential_eq time inside)
  change (expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re =
    Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time) at actual
  exact congrArg (fun value : Rational => (value - Evaluation.scalarEval time polynomial) ^ 2) actual

end ScalarResidual

end Reduction

end Purelib.RationalFunctions.Curve.RationalCurve.Turning

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Extensionality
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- Assemble a denominator-one Gaussian curve from the same two retained polynomial coordinate tables.

Only the missing Gaussian numerator is formed. The original ordered
rational coefficient tables and oriented endpoint indices remain inputs;
no scan, normalization sample or source program is constructed.
-/
def polynomialCurve (edge : PolynomialEdge) : RationalCurve :=
  let realPart := Map.map Gaussian.Cast.Path.ofCoordinate edge.realPart
  let imagPart := Map.map Gaussian.Cast.Path.ofCoordinate edge.imagPart
  ⟨realPart + DensePolynomial.scale Gaussian.Constants.imaginaryUnit imagPart,
    DensePolynomial.constant 1⟩

/-- The actual coefficient embedding preserves the original rational Horner value. -/
private theorem coordinate_map_eval (polynomial : DensePolynomial Rational) (time : Rational) :
    (Map.map Gaussian.Cast.Path.ofCoordinate polynomial).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate (polynomial.eval time) := by
  exact (Map.map_eval Gaussian.Cast.Path.ofCoordinate rfl
    Gaussian.Cast.ofCoordinate_add Gaussian.Cast.ofCoordinate_mul polynomial time).symm

/-- The assembled numerator reads exactly the same original real and imaginary polynomial values. -/
private theorem polynomialCurve_numerator (edge : PolynomialEdge) (time : Rational) :
    (polynomialCurve edge).numeratorAt time = ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ := by
  change (Map.map Gaussian.Cast.Path.ofCoordinate edge.realPart +
    DensePolynomial.scale Gaussian.Constants.imaginaryUnit
      (Map.map Gaussian.Cast.Path.ofCoordinate edge.imagPart)).eval
        (Gaussian.Cast.Path.ofCoordinate time) = _
  rewrite [DensePolynomial.eval_add, DensePolynomial.eval_scale, coordinate_map_eval, coordinate_map_eval]
  apply Gaussian.Basic.ext
  · change edge.realPart.eval time + (0 * edge.imagPart.eval time - 1 * 0) = _
    ring1
  · change (0 : Rational) + (0 * 0 + 1 * edge.imagPart.eval time) = _
    ring1

/-- The same polynomial-curve denominator is one at every original parameter. -/
private theorem polynomialCurve_denominator (edge : PolynomialEdge) (time : Rational) :
    (polynomialCurve edge).denominatorAt time = 1 :=
  DensePolynomial.eval_constant 1 (Gaussian.Cast.Path.ofCoordinate time)

/-- The polynomial coordinate view is genuinely defined at every original parameter. -/
theorem polynomialCurve_defined (edge : PolynomialEdge) (time : Rational) :
    (polynomialCurve edge).denominatorAt time ≠ 0 := by
  rewrite [polynomialCurve_denominator]
  exact Gaussian.BoundaryCanonical.one_ne_zero

/-- The assembled rational curve has the complete same coordinate value at every original parameter. -/
private theorem polynomialCurve_point (edge : PolynomialEdge) (time : Rational) :
    (polynomialCurve edge).point time = ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ := by
  dsimp only [RationalCurve.point]
  rewrite [polynomialCurve_numerator, polynomialCurve_denominator]
  have inverseOne : (1 : Canonical)⁻¹ = 1 := Gaussian.Field.inv_one_direct
  rewrite [inverseOne, Gaussian.Basic.mul_one]
  rfl

/-- The zero-origin unit-direction affine parameter is the original coordinate embedding. -/
private theorem unit_coordinate (time : Rational) :
    Purelib.Geometry.Rational.Affine.line 0 1 time = Gaussian.Cast.Path.ofCoordinate time := by
  dsimp only [Purelib.Geometry.Rational.Affine.line]
  rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
  rfl

/-- Read the actual cleared real-coordinate table of the same polynomial curve. -/
private theorem polynomialCurve_edge_real (edge : PolynomialEdge) (time : Rational) :
    (Path.Polynomial.quotientPathReal (polynomialCurve edge).numerator
      (polynomialCurve edge).denominator 0 1).eval time = edge.realPart.eval time := by
  rewrite [Path.Polynomial.eval_quotientPathReal, unit_coordinate]
  change ((polynomialCurve edge).numeratorAt time).re * ((polynomialCurve edge).denominatorAt time).re +
    ((polynomialCurve edge).numeratorAt time).im * ((polynomialCurve edge).denominatorAt time).im = _
  rewrite [polynomialCurve_numerator, polynomialCurve_denominator]
  change edge.realPart.eval time * 1 + edge.imagPart.eval time * 0 = _
  ring1

/-- Read the actual cleared imaginary-coordinate table of the same polynomial curve. -/
private theorem polynomialCurve_edge_imaginary (edge : PolynomialEdge) (time : Rational) :
    (Path.Polynomial.quotientPathImag (polynomialCurve edge).numerator
      (polynomialCurve edge).denominator 0 1).eval time = edge.imagPart.eval time := by
  rewrite [Path.Polynomial.eval_quotientPathImag, unit_coordinate]
  change ((polynomialCurve edge).numeratorAt time).im * ((polynomialCurve edge).denominatorAt time).re -
    ((polynomialCurve edge).numeratorAt time).re * ((polynomialCurve edge).denominatorAt time).im = _
  rewrite [polynomialCurve_numerator, polynomialCurve_denominator]
  change edge.imagPart.eval time * 1 - edge.realPart.eval time * 0 = _
  ring1

/-- The cleared real-coordinate table is exactly the normalized retained input table. -/
private theorem polynomialCurve_real_normalize (edge : PolynomialEdge) :
    Path.Polynomial.quotientPathReal (polynomialCurve edge).numerator
      (polynomialCurve edge).denominator 0 1 = edge.realPart.normalize := by
  apply rational_normalized_eq_of_eval_eq
    (Path.Polynomial.quotientPathReal_normalized _ _ _ _) (DensePolynomial.normalize_normalize _)
  intro time
  exact (polynomialCurve_edge_real edge time).trans (DensePolynomial.eval_normalize _ time).symm

/-- The cleared imaginary-coordinate table is exactly the normalized retained input table. -/
private theorem polynomialCurve_imaginary_normalize (edge : PolynomialEdge) :
    Path.Polynomial.quotientPathImag (polynomialCurve edge).numerator
      (polynomialCurve edge).denominator 0 1 = edge.imagPart.normalize := by
  apply rational_normalized_eq_of_eval_eq
    (Path.Polynomial.quotientPathImag_normalized _ _ _ _) (DensePolynomial.normalize_normalize _)
  intro time
  exact (polynomialCurve_edge_imaginary edge time).trans (DensePolynomial.eval_normalize _ time).symm

/-- Any genuine preparation of the polynomial curve reads the complete same original path value.

The source view retains its own normalized coordinate tables, including
an empty zero table when the original coordinate was displayed as `[0]`.
Both original endpoints, axes and every whole-interval value remain equal;
no scan or desired crossing count enters the construction.
-/
theorem polynomialCurve_value (edge : PolynomialEdge) {first last : Rational}
    (prepared : Prepared (polynomialCurve edge) first last) (parameter time : Rational) :
    Turn.Path.value prepared.edge parameter time = Turn.Path.value edge parameter time := by
  apply Pair.ext
  · change prepared.edge.realPart.eval time = edge.realPart.eval time
    rewrite [prepared.edge_eq]
    exact polynomialCurve_edge_real edge time
  · change prepared.edge.imagPart.eval time = edge.imagPart.eval time
    rewrite [prepared.edge_eq]
    exact polynomialCurve_edge_imaginary edge time

/-- The source curve has the same complete original polynomial position in every retained quadratic parameter. -/
theorem polynomialCurve_position (edge : PolynomialEdge) {first last : Rational}
    (prepared : Prepared (polynomialCurve edge) first last) (parameter time : Rational) :
    prepared.position parameter time = Turn.Path.value edge parameter time := by
  dsimp only [position]
  rewrite [polynomialCurve_point]
  rfl

/-- Leading-zero normalization preserves the complete genuine coordinate derivative bank.

Both representations retain their own original tables. The finite formal
derivative law removes only leading-zero display differences; it neither
differentiates a pointwise equality nor constructs a second derivative bank.
-/
theorem polynomialCurve_derivatives (edge : PolynomialEdge) {first last : Rational}
    (prepared : Prepared (polynomialCurve edge) first last) :
    prepared.edge.derivatives = edge.derivatives := by
  have realSame : prepared.edge.realPart = edge.realPart.normalize := by
    rewrite [prepared.edge_eq]
    exact polynomialCurve_real_normalize edge
  have imaginarySame : prepared.edge.imagPart = edge.imagPart.normalize := by
    rewrite [prepared.edge_eq]
    exact polynomialCurve_imaginary_normalize edge
  have realDerivative : Derivative.derivative prepared.edge.realPart = Derivative.derivative edge.realPart :=
    (congrArg Derivative.derivative realSame).trans (Derivative.derivative_normalize _)
  have imaginaryDerivative : Derivative.derivative prepared.edge.imagPart = Derivative.derivative edge.imagPart :=
    (congrArg Derivative.derivative imaginarySame).trans (Derivative.derivative_normalize _)
  exact congrArg₂ (fun real imaginary => vectorOfFn
    (fun direction : Fin 2 => if direction.val = 0 then real else imaginary)) realDerivative imaginaryDerivative

/-- The original and polynomial-source representations have the same raw Cauchy reading on their retained endpoints.

Finite normalized coefficient equality transports the original signed
remainder computation, preserving its full raw normalization. The supplied
edge and any original independent comparison remain separate execution
parents; this theorem constructs neither a comparison nor a winding value.
-/
theorem polynomialCurve_raw (edge : PolynomialEdge) {first last : Rational}
    (prepared : Prepared (polynomialCurve edge) first last)
    (initial : first = edge.start) (terminal : last = edge.stop) :
    prepared.edge.doubledWinding = edge.doubledWinding := by
  cases initial
  cases terminal
  change CauchyIndex.Basic.Sturm.cauchyIndex2
    prepared.edge.realPart prepared.edge.imagPart prepared.edge.start prepared.edge.stop = _
  rewrite [prepared.edge_start, prepared.edge_stop]
  apply CauchyIndex.Basic.cauchyIndex2_eq_of_eval_eq
  · intro time
    exact congrArg (fun point : Pair Rational 1 => point.re)
      (polynomialCurve_value edge prepared 1 time)
  · intro time
    exact congrArg (fun point : Pair Rational 1 => point.im)
      (polynomialCurve_value edge prepared 1 time)

/-- Exact original curve and preparation transport preserves every scalar turning coefficient.

The equality identifies the nominal quotient curve, and the heterogeneous
cache equation retains its same derivative and cleared-edge payloads.
Equality elimination changes only indices; no preparation is rebuilt.
-/
theorem turningCoefficient_heq {first last : RationalCurve} {start stop : Rational}
    (same : first = last) (before : Prepared first start stop) (after : Prepared last start stop)
    (retained : HEq before after) (parameter time : Rational) :
    before.turningCoefficient parameter time = after.turningCoefficient parameter time := by
  cases same
  cases eq_of_heq retained
  rfl

/-- A unit-interval preparation reads its actual retained position and tangent at the same original parameter.

The exact endpoint substitution and scalar width reduce before any closed
curve factory or derivative cache is unfolded. The same original curve,
preparation, quadratic parameter and quotient differential remain indexed.
-/
theorem turningCoefficient_unit {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter time : Rational) : prepared.turningCoefficient parameter time =
      (⟨Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time), 0⟩ : Canonical)
      := by
  dsimp only [turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1,
    show (1 - 0 : Rational) = 1 by decide]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (Purelib.Data.Rat.Fraction.Field.one_mul _)

/-- A polynomial source preparation retains the complete original edge when both original tables are normalized.

The original normalized coefficient readbacks identify both complete
coordinate tables. Actual endpoint equations identify the two oriented
parameter fields. No comparison, cover, sample or source factory runs.
-/
theorem polynomialCurve_edge_of_normalized (original : PolynomialEdge) {first last : Rational}
    (prepared : Prepared (polynomialCurve original) first last)
    (realNormalized : original.realPart.normalize = original.realPart)
    (imaginaryNormalized : original.imagPart.normalize = original.imagPart)
    (initial : first = original.start) (terminal : last = original.stop) : prepared.edge = original := by
  have realSame : prepared.edge.realPart = original.realPart := by
    rewrite [prepared.edge_eq]
    exact (polynomialCurve_real_normalize original).trans realNormalized
  have imaginarySame : prepared.edge.imagPart = original.imagPart := by
    rewrite [prepared.edge_eq]
    exact (polynomialCurve_imaginary_normalize original).trans imaginaryNormalized
  have firstSame := prepared.edge_start.trans initial
  have lastSame := prepared.edge_stop.trans terminal
  exact (congrArg₂ (fun real imaginary =>
    (⟨real, imaginary, prepared.edge.start, prepared.edge.stop⟩ : PolynomialEdge)) realSame imaginarySame).trans
      (congrArg₂ (fun start stop =>
        (⟨original.realPart, original.imagPart, start, stop⟩ : PolynomialEdge)) firstSame lastSame)

/-- The original polynomial-curve numerator retains its normalized finite Gaussian coefficient table. -/
theorem polynomialCurve_numerator_normalized (edge : PolynomialEdge) :
    (polynomialCurve edge).numerator.normalize = (polynomialCurve edge).numerator := by
  exact DensePolynomial.normalize_add _ _

/-- The complete original polynomial-curve denominator is the unchanged constant-one polynomial. -/
theorem polynomialCurve_denominator_polynomial (edge : PolynomialEdge) :
    (polynomialCurve edge).denominator = DensePolynomial.constant 1 := by rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)

/-- A genuinely positive quotient-point real coordinate gives the SAME cleared polynomial its positive real sign.

The supplied actual denominator domain makes its original squared norm
scale positive. The retained quotient/cleared-edge value law then transfers
that sign; no coefficient, scanner, half-plane certificate or new curve
preparation is supplied or constructed.
-/
theorem realPart_pos {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (positive : 0 < (curve.point time).re) :
    0 < prepared.edge.realPart.eval time := by
  have actual := congrArg (fun value : Pair Rational 1 => value.re) (prepared.value_eq 1 time defined)
  exact (Arithmetic.mul_pos_direct (prepared.scale_positive time defined) positive).trans_eq actual.symm

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)

/-- A positive quotient-point imaginary coordinate gives the SAME cleared polynomial its positive imaginary sign.

The actual denominator domain makes the retained squared norm scale
positive. Its original quotient/cleared-edge reading transfers the sign,
without constructing a curve, preparation, scan or sign-check certificate.
-/
theorem imagPart_pos {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (positive : 0 < (curve.point time).im) :
    0 < prepared.edge.imagPart.eval time := by
  have actual := congrArg (fun value : Pair Rational 1 => value.im) (prepared.value_eq 1 time defined)
  exact (Arithmetic.mul_pos_direct (prepared.scale_positive time defined) positive).trans_eq actual.symm

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end
