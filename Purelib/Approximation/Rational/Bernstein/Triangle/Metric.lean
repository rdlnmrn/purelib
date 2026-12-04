module

public import Purelib.Approximation.Rational.Bernstein.Triangle
public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Geometry.Space.Face.Chart
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Radial
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Geometry.Triangles.Containment
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Induced metric checks for quadratic triangular polynomial maps

Differentiate the actual coordinate polynomials and retain their dot
products as the original metric expressions. A bounded check on the
exact triangular parameter domain pays their principal-minor floors.
-/

namespace Purelib.Approximation.Rational.Bernstein.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Arithmetic (add add_contains)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The positive oriented parameter triangle of the three barycentric weights. -/
public def parameters : Stellar.Triangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, by decide +kernel⟩

namespace Quadratic

/-- Form the three original sparse coordinate expressions once. -/
private def polynomials (controls : Quadratic) : Vector3 (Sparse Rational 2) :=
  ⟨controls.coordinate Vector3.t, controls.coordinate Vector3.r, controls.coordinate Vector3.s⟩

/-- Differentiate all three exact coordinate expressions in one original direction. -/
private def derivative (polynomials : Vector3 (Sparse Rational 2)) (direction : Fin 2) :
    Vector3 (Sparse Rational 2) :=
  ⟨Sparse.derivative direction polynomials.t, Sparse.derivative direction polynomials.r,
    Sparse.derivative direction polynomials.s⟩

/-- Evaluate the three actual coordinate polynomials at their common parameter. -/
private def evaluate (polynomials : Vector3 (Sparse Rational 2)) (point : Point Rational) : Vector3 Rational :=
  let read := environment point
  ⟨polynomials.t.eval read, polynomials.r.eval read, polynomials.s.eval read⟩

/-- Evaluate the exact three partial derivatives of this quadratic parameter map. -/
public def tangent (controls : Quadratic) (direction : Fin 2) (point : Point Rational) :
    Vector3 Rational :=
  evaluate (derivative controls.polynomials direction) point

/-- The tangent retains the three actual sparse partial evaluations of the exact coordinate polynomials. -/
public theorem tangent_coordinates (controls : Quadratic) (direction : Fin 2) (point : Point Rational) :
    controls.tangent direction point =
      ⟨(Sparse.derivative direction (controls.coordinate Vector3.t)).eval (environment point),
        (Sparse.derivative direction (controls.coordinate Vector3.r)).eval (environment point),
        (Sparse.derivative direction (controls.coordinate Vector3.s)).eval (environment point)⟩ := by
  unfold tangent evaluate derivative polynomials
  rfl

/-- Dot two actual sparse vector expressions using the ambient Euclidean metric. -/
private def dot (left right : Vector3 (Sparse Rational 2)) : Sparse Rational 2 :=
  ((left.t.mul right.t).add (left.r.mul right.r)).add (left.s.mul right.s)

/-- Materialize the induced metric by taking the dot products of the two exact polynomial partials. -/
public def metric (controls : Quadratic) : Field :=
  let polynomials := controls.polynomials
  let first := derivative polynomials 0
  let second := derivative polynomials 1
  ⟨RationalFunction.ofPolynomial (dot first first), RationalFunction.ofPolynomial (dot first second),
    RationalFunction.ofPolynomial (dot second second)⟩

/-- The field evaluates to the original spatial Gram of the two polynomial tangents. -/
public theorem metric_formAt (controls : Quadratic) (point : Point Rational) :
    controls.metric.formAt point = Face.Chart.gram (controls.tangent 0 point) (controls.tangent 1 point) := by
  dsimp only [metric, Field.formAt, Face.Chart.gram, dot, tangent, evaluate, Vector3.dot]
  repeat first
    | rewrite [RationalFunction.eval_ofPolynomial]
    | rewrite [Sparse.eval_add]
    | rewrite [Sparse.eval_mul]
  rfl

/-- The determinant is precisely the squared Euclidean area of the actual polynomial tangents. -/
public theorem metric_determinant (controls : Quadratic) (point : Point Rational) :
    (controls.metric.formAt point).determinant =
      ((controls.tangent 0 point).cross (controls.tangent 1 point)).quadrance := by
  rw [controls.metric_formAt, Face.Chart.gram_determinant]

/-- Form the polynomial cross product of the two retained sparse tangent fields. -/
private def cross (left right : Vector3 (Sparse Rational 2)) : Vector3 (Sparse Rational 2) :=
  ⟨(left.r.mul right.s).sub (right.r.mul left.s),
    (left.s.mul right.t).sub (right.s.mul left.t),
    (left.t.mul right.r).sub (right.t.mul left.r)⟩

/-- The computed cross product evaluates to the actual cross product of the tangents. -/
private theorem evaluate_cross (left right : Vector3 (Sparse Rational 2)) (point : Point Rational) :
    evaluate (cross left right) point = (evaluate left point).cross (evaluate right point) := by
  apply Vector3.ext <;> dsimp only [evaluate, cross, Vector3.cross]
  all_goals rw [Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_mul]

/-- Both standard triangle coordinates lie between zero and one. -/
private theorem parameters_coordinate (point : Point Rational) (inside : parameters.Contains point) :
    ∀ axis : Fin 2, (⟨0, 1, by decide +kernel⟩ : Bounds).Contains (environment point axis) := by
  change LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ at inside
  obtain ⟨a, b, c, first, second, third, total, position⟩ := inside
  have coordinates : Affine.affineCombinationThree a (⟨0, 0⟩ : Point Rational) b ⟨1, 0⟩ c ⟨0, 1⟩ =
      ⟨b, c⟩ := by
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  rw [coordinates] at position
  cases position
  have bUpper := add_le_add_direct (add_le_add_direct first (show b ≤ b from le_rfl)) third
  have cUpper := add_le_add_direct (add_le_add_direct first second) (show c ≤ c from le_rfl)
  rw [total, zero_add, add_zero] at bUpper
  rw [total, zero_add, zero_add] at cUpper
  have all : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide +kernel
  intro axis
  rcases all axis with same | same <;> subst axis
  · exact ⟨second, bUpper⟩
  · exact ⟨third, cUpper⟩

/-- Enclose the sum of component squares separately to preserve their individual nonnegativity. -/
private def quadranceRange (coordinates : Vector3 (Sparse Rational 2)) : Bounds :=
  let domain := fun _ : Fin 2 => (⟨0, 1, by decide +kernel⟩ : Bounds)
  let first := (coordinates.t.enclose domain).square
  let second := (coordinates.r.enclose domain).square
  let third := (coordinates.s.enclose domain).square
  add (add first second) third

/-- Every actual vector quadrance belongs to the computed sum of square enclosures. -/
private theorem quadranceRange_contains (coordinates : Vector3 (Sparse Rational 2))
    (point : Point Rational) (inside : parameters.Contains point) :
    (quadranceRange coordinates).Contains (evaluate coordinates point).quadrance := by
  let domain := fun _ : Fin 2 => (⟨0, 1, by decide +kernel⟩ : Bounds)
  have enclosed (polynomial : Sparse Rational 2) :=
    Bounds.square_contains (polynomial.eval_mem_enclose domain (environment point) (parameters_coordinate point inside))
  have combined := add_contains _ _ (add_contains _ _ (enclosed coordinates.t) (enclosed coordinates.r))
    (enclosed coordinates.s)
  dsimp only [evaluate, Vector3.quadrance, Vector3.dot]
  rw [← pow_two (coordinates.t.eval _), ← pow_two (coordinates.r.eval _), ← pow_two (coordinates.s.eval _)]
  exact combined

/-- Polynomial coordinate products of the metric have unit denominator everywhere. -/
private def polynomialDenominator (value : Sparse Rational 2) :
    Field.FloorOn parameters.Contains
      (fun point => (RationalFunction.ofPolynomial value).denominator.eval (environment point) ^ 2) :=
  ⟨1, by decide +kernel, fun point _ => by
    change 1 ≤ (Sparse.constant (1 : Rational)).eval (environment point) ^ 2
    rw [Sparse.eval_constant]
    decide +kernel⟩

/-- Try complementary squared-coordinate bounds on the original first tangent and its normal. -/
private def enclosingMetric (controls : Quadratic) : Option (controls.metric.Admission parameters.Contains) := by
  let polynomials := controls.polynomials
  let first := derivative polynomials 0
  let last := derivative polynomials 1
  let normal := cross first last
  let firstRange := quadranceRange first
  let normalRange := quadranceRange normal
  if firstPositive : 0 < firstRange.lower then
    if areaPositive : 0 < normalRange.lower then
      refine some ⟨polynomialDenominator (dot first first), polynomialDenominator (dot first last),
        polynomialDenominator (dot last last), ⟨firstRange.lower, firstPositive, ?_⟩,
        ⟨normalRange.lower, areaPositive, ?_⟩⟩
      · intro point inside
        change firstRange.lower ≤ (controls.metric.formAt point).matrix.a
        rw [controls.metric_formAt, Face.Chart.gram, Gram.ofCoefficients_matrix]
        exact (quadranceRange_contains first point inside).1
      · intro point inside
        change normalRange.lower ≤ (controls.metric.formAt point).determinant
        rw [controls.metric_determinant]
        have bounded := (quadranceRange_contains normal point inside).1
        rw [evaluate_cross] at bounded
        exact bounded
    else exact none
  else exact none

/-- Compose the original five certified margins into the exact radial square. -/
private def radialAdmission {controls : Quadratic} (saved : controls.metric.Admission parameters.Contains) :
    (controls.metric.compose parameters.radialMap).Admission (Admission.BoxDomain Box.unit) :=
  saved.compose parameters.radialMap (fun _ => 1) (fun _ => by decide +kernel)
    (fun point _ => parameters.radialMap_defined point) (fun point inside => by
      rw [parameters.radialMap_eval]
      exact parameters.radialPoint_contains point ⟨inside.1, inside.2.1⟩ inside.2.2)
    (fun point _ index => by
      rw [parameters.radialMap_unitDenominators.coordinate_denominator, Sparse.eval_constant]
      decide +kernel)

/-- Inspect the actual quadratic map's induced metric on the exact closed parameter triangle.

The check first encloses the sums of squares of the original first
tangent and cross product. It then uses the original bounded radial
inspection when those intervals do not supply positive floors. A failed
radial attempt retains its original depth, boxes and failed checks.
-/
public def checkMetric (controls : Quadratic) (depth : Nat) :
    Admission.BoxCheck Box.unit
      (controls.metric.compose parameters.radialMap) depth :=
  match enclosingMetric controls with
  | some saved => .certified (radialAdmission saved)
  | none => parameters.checkRadialMetric controls.metric depth

/-- Transfer the paid radial inspection to the original quadratic map's parameter triangle. -/
public def metricAdmission {controls : Quadratic}
    (paid : (controls.metric.compose parameters.radialMap).Admission (Admission.BoxDomain Box.unit)) :
    controls.metric.Admission parameters.Contains :=
  parameters.radialMetricAdmission paid

/-- The paid metric floor bounds the actual squared area of the two sparse polynomial derivatives. -/
public theorem areaSq_lower {controls : Quadratic} (saved : controls.metric.Admission parameters.Contains)
    (point : Point Rational) (inside : parameters.Contains point) :
    saved.determinantLower ≤ ((controls.tangent 0 point).cross (controls.tangent 1 point)).quadrance := by
  rw [← controls.metric_determinant]
  exact saved.determinant.property.2 point inside

/-- The difference of the two exact polynomial positions is their midpoint tangent on the same displacement. -/
public theorem position_sub_eq_midpoint_tangent (controls : Quadratic) (first last : Point Rational) :
    let middle := Affine.midpoint first last
    (controls.position (environment last)).sub (controls.position (environment first)) =
      Face.Chart.coordinates (controls.tangent 0 middle) (controls.tangent 1 middle)
        (Vector.displacement first last) := by
  let middle := Affine.midpoint first last
  have two : (2 : Rational) ≠ 0 := by decide +kernel
  have midX := Affine.midpoint_twice_x first last two
  have midY := Affine.midpoint_twice_y first last two
  dsimp only
  rw [controls.position_eval, controls.position_eval]
  apply Vector3.ext
  · exact controls.coordinate_sub_eq_midpoint_derivative Vector3.t _ _ (environment middle) midX midY
  · exact controls.coordinate_sub_eq_midpoint_derivative Vector3.r _ _ (environment middle) midX midY
  · exact controls.coordinate_sub_eq_midpoint_derivative Vector3.s _ _ (environment middle) midX midY

/-- A rational midpoint stays in the same displayed closed parameter triangle. -/
private theorem midpoint_inside {first last : Point Rational}
    (firstIn : parameters.Contains first) (lastIn : parameters.Contains last) :
    parameters.Contains (Affine.midpoint first last) := by
  have inverse : (2 : Rational)⁻¹ = 1 / 2 := by decide +kernel
  have complement : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
  have readback : Affine.affineCombination (1 - 1 / 2) first (1 / 2) last = Affine.midpoint first last := by
    rw [complement]
    apply Point.ext
    · change (1 / 2) * first.x + (1 / 2) * last.x = (first.x + last.x) / 2
      rw [div_eq_mul_inv_direct (first.x + last.x), inverse]
      ring1
    · change (1 / 2) * first.y + (1 / 2) * last.y = (first.y + last.y) / 2
      rw [div_eq_mul_inv_direct (first.y + last.y), inverse]
      ring1
  exact readback ▸ LiesOnTriangle.segment (1 / 2) (by decide +kernel) (by decide +kernel) firstIn lastIn

/-- A positive induced determinant floor makes the quadratic map injective on its closed parameter triangle.

If two image points coincide, their parameter displacement has zero
spatial tangent at their midpoint. That midpoint belongs to the same
triangle, where the original Gram form gives positive quadrance to every
nonzero displacement.
-/
public theorem position_injective {controls : Quadratic}
    (determinant : Field.FloorOn parameters.Contains (fun point => (controls.metric.formAt point).determinant))
    {first last : Point Rational} (firstIn : parameters.Contains first) (lastIn : parameters.Contains last)
    (images : controls.position (environment first) = controls.position (environment last)) :
    first = last := by
  let middle := Affine.midpoint first last
  let step := Vector.displacement first last
  by_cases same : first = last
  · exact same
  have nonzero : step ≠ ⟨0, 0⟩ := by
    intro zero
    apply same
    have x : last.x - first.x = 0 := congrArg Point.x zero
    have y : last.y - first.y = 0 := congrArg Point.y zero
    apply Point.ext
    · calc
        first.x = (last.x - first.x) + first.x := by rw [x, zero_add]
        _ = last.x := by ring1
    · calc
        first.y = (last.y - first.y) + first.y := by rw [y, zero_add]
        _ = last.y := by ring1
  let firstTangent := controls.tangent 0 middle
  let lastTangent := controls.tangent 1 middle
  have area : 0 < (controls.metric.formAt middle).determinant :=
    determinant.property.1.trans_le (determinant.property.2 middle (midpoint_inside firstIn lastIn))
  have nonparallel : firstTangent.cross lastTangent ≠ ⟨0, 0, 0⟩ := by
    intro vanished
    change (controls.tangent 0 middle).cross (controls.tangent 1 middle) = ⟨0, 0, 0⟩ at vanished
    rw [controls.metric_determinant, vanished] at area
    exact absurd area (by decide +kernel)
  have gramPositive := Face.Chart.gram_positive firstTangent lastTangent nonparallel
  have positive := (Face.Chart.gram firstTangent lastTangent).quadrance_pos gramPositive step nonzero
  rw [Face.Chart.gram_quadrance] at positive
  have secant := controls.position_sub_eq_midpoint_tangent first last
  dsimp only at secant
  rw [← secant, images] at positive
  have cancel (point : Vector3 Rational) : point.sub point = ⟨0, 0, 0⟩ := by
    apply Vector3.ext <;> dsimp only [Vector3.sub] <;> ring1
  rw [cancel] at positive
  exact absurd positive (by decide +kernel)

/-- An invalid check gives a point where the original induced metric fails on its actual triangle. -/
public theorem metricViolation {controls : Quadratic}
    (witness : Admission.BoxViolation Box.unit
      (controls.metric.compose parameters.radialMap)) :
    parameters.Contains (parameters.radialMap.eval witness.point) ∧
      ¬ controls.metric.Admitted (parameters.radialMap.eval witness.point) :=
  parameters.radialMetricViolation controls.metric witness

/-- The three original side controls give the ambient derivative of the directed edge clock. -/
public def velocityOnEdge (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    Vector3 Rational :=
  edgeVelocity (controls.vertices.get side) (controls.sides.get side)
    (controls.vertices.get (Corner.nextPosition side)) clock

/-- The same three original side controls give the constant ambient second derivative. -/
public def accelerationOnEdge (controls : Quadratic) (side : Fin 3) : Vector3 Rational :=
  edgeAcceleration (controls.vertices.get side) (controls.sides.get side)
    (controls.vertices.get (Corner.nextPosition side))

/-- Read the directed velocity from its same three retained controls. -/
public theorem velocityOnEdge_controls (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    controls.velocityOnEdge side clock =
      edgeVelocity (controls.vertices.get side) (controls.sides.get side)
        (controls.vertices.get (Corner.nextPosition side)) clock :=
  (rfl)

/-- Read the constant acceleration from its same three retained controls. -/
public theorem accelerationOnEdge_controls (controls : Quadratic) (side : Fin 3) :
    controls.accelerationOnEdge side =
      edgeAcceleration (controls.vertices.get side) (controls.sides.get side)
        (controls.vertices.get (Corner.nextPosition side)) :=
  (rfl)

/-- The constant side acceleration is the difference of its two original endpoint velocities. -/
public theorem accelerationOnEdge_velocityDifference (controls : Quadratic) (side : Fin 3) :
    controls.accelerationOnEdge side = (controls.velocityOnEdge side 1).sub (controls.velocityOnEdge side 0) := by
  apply Vector3.ext <;> dsimp only [accelerationOnEdge, velocityOnEdge, edgeAcceleration, edgeVelocity,
    Vector3.add, Vector3.scale, Vector3.sub] <;> ring1

/-- The ordered sparse second partial of the actual three coordinate polynomials. -/
public def secondPartial (controls : Quadratic) (outer inner : Fin 2) (point : Point Rational) :
    Vector3 Rational :=
  ⟨(((controls.coordinate Vector3.t).derivative inner).derivative outer).eval (environment point),
    (((controls.coordinate Vector3.r).derivative inner).derivative outer).eval (environment point),
    (((controls.coordinate Vector3.s).derivative inner).derivative outer).eval (environment point)⟩

/-- The ordered mixed partials of each actual sparse coordinate commute. -/
public theorem secondPartial_commute (controls : Quadratic) (point : Point Rational) (outer inner : Fin 2) :
    controls.secondPartial outer inner point = controls.secondPartial inner outer point := by
  apply Vector3.ext <;> exact Sparse.eval_partial_commute outer inner (environment point) _

/-- Differentiating the sparse dot product gives the two exact derivative-field contributions. -/
private theorem dot_derivative_eval (left right : Vector3 (Sparse Rational 2)) (point : Point Rational)
    (direction : Fin 2) :
    ((RationalFunction.ofPolynomial (dot left right)).derivative direction).eval (environment point) =
      (evaluate (derivative left direction) point).dot (evaluate right point) +
        (evaluate left point).dot (evaluate (derivative right direction) point) := by
  rw [RationalFunction.derivative_eval_ofPolynomial]
  dsimp only [dot, evaluate, derivative, Vector3.dot]
  repeat first | rw [Sparse.eval_partial_add] | rw [Sparse.eval_partial_mul]
  ring1

/-- The original metric partial pairs each first tangent with the ordered second partial of the other.

The metric's symmetric rational expression derivatives give the same
three coefficients as differentiating the actual ambient Gram dot products.
-/
public theorem metric_derivative (controls : Quadratic) (point : Point Rational) (direction : Fin 2) :
    let first := controls.tangent 0 point
    let last := controls.tangent 1 point
    let firstVariation := controls.secondPartial direction 0 point
    let lastVariation := controls.secondPartial direction 1 point
    controls.metric.derivative point direction =
      ⟨firstVariation.dot first + first.dot firstVariation,
        firstVariation.dot last + first.dot lastVariation,
        firstVariation.dot last + first.dot lastVariation,
        lastVariation.dot last + last.dot lastVariation⟩ := by
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix, metric]
  repeat rw [dot_derivative_eval]
  rfl

/-- The ordered third readback of the same coordinate expressions, before alternating metric derivatives. -/
private def thirdPartial (controls : Quadratic) (outer middle inner : Fin 2) (point : Point Rational) :
    Vector3 Rational :=
  evaluate (derivative (derivative (derivative controls.polynomials inner) middle) outer) point

/-- Commute the two inner partials in a retained ordered third readback. -/
private theorem thirdPartial_inner_commute (controls : Quadratic) (point : Point Rational)
    (outer middle inner : Fin 2) :
    controls.thirdPartial outer middle inner point = controls.thirdPartial outer inner middle point := by
  apply Vector3.ext <;> exact Sparse.eval_partial_commute_after outer middle inner (environment point) _

/-- Commute the two outer partials on the same first-derivative polynomial. -/
private theorem thirdPartial_outer_commute (controls : Quadratic) (point : Point Rational)
    (outer middle inner : Fin 2) :
    controls.thirdPartial outer middle inner point = controls.thirdPartial middle outer inner point := by
  apply Vector3.ext <;> exact Sparse.eval_partial_commute outer middle (environment point) _

/-- The second derivative of a retained polynomial dot product has its four actual ordered product terms. -/
private theorem dot_second_eval (left right : Vector3 (Sparse Rational 2)) (point : Point Rational)
    (outer inner : Fin 2) :
    (((RationalFunction.ofPolynomial (dot left right)).derivative inner).derivative outer).eval
      (environment point) =
        (evaluate (derivative (derivative left inner) outer) point).dot (evaluate right point) +
        (evaluate (derivative left inner) point).dot (evaluate (derivative right outer) point) +
        (evaluate (derivative left outer) point).dot (evaluate (derivative right inner) point) +
        (evaluate left point).dot (evaluate (derivative (derivative right inner) outer) point) := by
  rw [RationalFunction.derivative_eval_second_ofPolynomial]
  dsimp only [dot, evaluate, derivative, Vector3.dot]
  repeat first | rw [Sparse.eval_partial_second_add] | rw [Sparse.eval_partial_second_mul]
  ring1

/-- The alternating original metric partials reduce to the ambient second-partial pairing.

All three actual original metric entries are differentiated in their
original order. The ordered third readbacks commute and cancel, leaving
the second-partial dot products of the same parametrization.
-/
public theorem metric_alternating_second (controls : Quadratic) (point : Point Rational) :
    2 * (controls.metric.secondDerivative point 0 1).b -
        (controls.metric.secondDerivative point 0 0).d - (controls.metric.secondDerivative point 1 1).a =
      2 * ((controls.secondPartial 0 0 point).dot (controls.secondPartial 1 1 point) -
        (controls.secondPartial 0 1 point).quadrance) := by
  let first := controls.tangent 0 point
  let last := controls.tangent 1 point
  let xx := controls.secondPartial 0 0 point
  let xy := controls.secondPartial 0 1 point
  let yx := controls.secondPartial 1 0 point
  let yy := controls.secondPartial 1 1 point
  have cross : (controls.metric.secondDerivative point 0 1).b =
      (controls.thirdPartial 0 1 0 point).dot last + yx.dot xy + xx.dot yy +
        first.dot (controls.thirdPartial 0 1 1 point) :=
    dot_second_eval (derivative controls.polynomials 0) (derivative controls.polynomials 1) point 0 1
  have firstEntry : (controls.metric.secondDerivative point 0 0).d =
      (controls.thirdPartial 0 0 1 point).dot last + xy.dot xy + xy.dot xy +
        last.dot (controls.thirdPartial 0 0 1 point) :=
    dot_second_eval (derivative controls.polynomials 1) (derivative controls.polynomials 1) point 0 0
  have lastEntry : (controls.metric.secondDerivative point 1 1).a =
      (controls.thirdPartial 1 1 0 point).dot first + yx.dot yx + yx.dot yx +
        first.dot (controls.thirdPartial 1 1 0 point) :=
    dot_second_eval (derivative controls.polynomials 0) (derivative controls.polynomials 0) point 1 1
  have mixed : yx = xy := controls.secondPartial_commute point 1 0
  have thirdFirst := controls.thirdPartial_inner_commute point 0 1 0
  have thirdLast := (controls.thirdPartial_outer_commute point 0 1 1).trans
    (controls.thirdPartial_inner_commute point 1 0 1)
  rw [cross, firstEntry, lastEntry, mixed, thirdFirst, thirdLast]
  dsimp only [Vector3.quadrance, Vector3.dot]
  ring1

/-- The affine chart edge and the control restriction use the same two parameter coordinates. -/
public theorem edge_coordinates (side : Fin 3) (clock : Rational) :
    parameters.edge side clock = ⟨edgePoint side clock 0, edgePoint side clock 1⟩ := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases all side with rfl | rfl | rfl <;> apply Point.ext
  all_goals
    unfold parameters
    first
    | change (1 - clock) * 0 + clock * 1 = clock
    | change (1 - clock) * 0 + clock * 0 = 0
    | change (1 - clock) * 1 + clock * 0 = 1 - clock
  all_goals ring1

/-- The affine geometric edge direction equals the two differences of control restriction parameters. -/
public theorem direction_coordinates (side : Fin 3) :
    parameters.edgeDirection side = ⟨edgeDirection side 0, edgeDirection side 1⟩ := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  unfold parameters edgeDirection
  rcases all side with rfl | rfl | rfl <;> rfl

/-- The two chart tangents recover the exact ambient velocity of the same directed affine edge. -/
public theorem velocityOnEdge_tangents (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    controls.velocityOnEdge side clock =
      Face.Chart.coordinates (controls.tangent 0 (parameters.edge side clock))
        (controls.tangent 1 (parameters.edge side clock)) (parameters.edgeDirection side) := by
  rw [direction_coordinates, controls.tangent_coordinates, controls.tangent_coordinates]
  have first : environment (parameters.edge side clock) 0 = edgePoint side clock 0 := by
    rw [edge_coordinates]
    rfl
  have last : environment (parameters.edge side clock) 1 = edgePoint side clock 1 := by
    rw [edge_coordinates]
    rfl
  apply Vector3.ext
  all_goals
    dsimp only [velocityOnEdge, edgeVelocity, Face.Chart.coordinates, Vector3.add, Vector3.scale, Vector3.sub]
    first
    | exact (controls.coordinate_edgeVelocity Vector3.t side clock _ first last).symm
    | exact (controls.coordinate_edgeVelocity Vector3.r side clock _ first last).symm
    | exact (controls.coordinate_edgeVelocity Vector3.s side clock _ first last).symm

/-- Contract the actual ordered sparse Hessian with a repeated affine parameter direction. -/
@[expose] public def directionalSecond (controls : Quadratic) (point direction : Point Rational) :
    Vector3 Rational :=
  ((((controls.secondPartial 0 0 point).scale (direction.x * direction.x)).add
    ((controls.secondPartial 0 1 point).scale (direction.x * direction.y))).add
    ((controls.secondPartial 1 0 point).scale (direction.y * direction.x))).add
    ((controls.secondPartial 1 1 point).scale (direction.y * direction.y))

/-- The actual ordered sparse second partials recover the constant ambient side acceleration. -/
public theorem accelerationOnEdge_partials (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    let point := parameters.edge side clock
    let direction := parameters.edgeDirection side
    controls.accelerationOnEdge side =
      controls.directionalSecond point direction := by
  dsimp only [directionalSecond]
  rw [direction_coordinates]
  apply Vector3.ext
  all_goals
    dsimp only [accelerationOnEdge, edgeAcceleration, secondPartial, Vector3.add, Vector3.scale, Vector3.sub]
    first
    | exact (controls.coordinate_edgeAcceleration Vector3.t side (environment (parameters.edge side clock))).symm
    | exact (controls.coordinate_edgeAcceleration Vector3.r side (environment (parameters.edge side clock))).symm
    | exact (controls.coordinate_edgeAcceleration Vector3.s side (environment (parameters.edge side clock))).symm

/-- The actual induced metric reads the squared magnitude of the original ambient edge velocity. -/
public theorem edge_quadrance (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    (controls.metric.formAt (parameters.edge side clock)).quadrance (parameters.edgeDirection side) =
      (controls.velocityOnEdge side clock).quadrance := by
  rw [controls.metric_formAt, Face.Chart.gram_quadrance, controls.velocityOnEdge_tangents]

/-- Retrace identical side controls with the opposite clock on another quadratic triangle.

The first and final controls exchange their roles. The constant
acceleration stays fixed and the directed velocity changes sign.
-/
public theorem reversedEdgeDerivatives (first last : Quadratic) (source target : Fin 3)
    (start : first.vertices.get source = last.vertices.get (Corner.nextPosition target))
    (middle : first.sides.get source = last.sides.get target)
    (finish : first.vertices.get (Corner.nextPosition source) = last.vertices.get target)
    (clock : Rational) :
    first.velocityOnEdge source clock = (last.velocityOnEdge target (1 - clock)).scale (-1) ∧
      first.accelerationOnEdge source = last.accelerationOnEdge target := by
  dsimp only [velocityOnEdge, accelerationOnEdge]
  rw [start, middle, finish]
  exact ⟨edgeVelocity_reverse _ _ _ _, edgeAcceleration_reverse _ _ _⟩

end Quadratic

end Purelib.Approximation.Rational.Bernstein.Triangle
