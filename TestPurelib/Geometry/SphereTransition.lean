module

import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Winding
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Face.Chart
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Quadrant
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Data.Rat.Fraction.Cast

/-!
# Original opposite sphere chart and retained overlap caches

The actual non-affine overlap identifies both original ambient chart positions
and induced metrics. The off-axis client constructs one map differential and
both original metric differentials, retaining its Jacobian, inverse and actual
partial banks throughout their readbacks.
-/

namespace TestPurelib.Geometry.SphereTransition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation

/-- The actual nonzero off-axis source point for both retained chart constructions. -/
private def point : Point Rational := ⟨1, 1⟩

/-- The original squared-radius domain is checked at that same source point. -/
private theorem overlap : Transition.Overlap point := by
  change 0 < Stereographic.radiusSquared.eval (Point.environment point)
  rewrite [Stereographic.radiusSquared_eval]
  decide

/-- Construct the original numeric overlap caches from its same retained expression bank. -/
private def mapData := Transition.differential point overlap

/-- The same retained original image lies in the actual overlap domain for the reverse chart. -/
private theorem image_overlap : Transition.Overlap mapData.image := by
  rewrite [mapData.image_eq]
  exact Transition.image_overlap point overlap

/-- Retain the original reverse-chart differential at the first map's same cached image. -/
private def returnData := Transition.differential mapData.image image_overlap

/-- The actual original reverse-chart Jacobian is the first map differential's same retained inverse cache. -/
example : returnData.jacobian = mapData.inverse := Transition.image_jacobian_inverse mapData returnData overlap

/-- The actual Jacobian cocycle consumes both original source and image differential caches. -/
example : Matrix.mul returnData.jacobian mapData.jacobian = Matrix.identity :=
  Transition.jacobian_cocycle mapData returnData overlap

/-- The same original Jacobian caches satisfy the actual reverse cocycle as well. -/
example : Matrix.mul mapData.jacobian returnData.jacobian = Matrix.identity :=
  Transition.jacobian_cocycle_reverse mapData returnData overlap

/-- The builder retains the original map expression bank and actual source point as its indices. -/
example : mapData.image = Transition.map.eval point := mapData.image_eq

/-- The original overlap image is the actual reflected half-coordinate point. -/
private theorem image_value : mapData.image = ⟨1 / 2, -1 / 2⟩ := by
  rewrite [mapData.image_eq, Transition.map_eval point overlap]
  decide

/-- Both actual retained chart positions agree on every original nonzero source point. -/
example (original : Point Rational) (nonzero : original ≠ ⟨0, 0⟩) :
    Opposite.position (Transition.map.eval original) = Stereographic.position original :=
  Transition.position_agreement original (Transition.overlap_of_ne_zero original nonzero)

/-- The same retained numeric image identifies both independently read ambient chart positions. -/
example : Opposite.position mapData.image = Stereographic.position point := Transition.position_cached mapData overlap

/-- The actual opposite chart origin reads the north pole, keeping its original ambient expression owner. -/
example : Opposite.position ⟨0, 0⟩ = ⟨0, 0, 1⟩ := by
  rewrite [Opposite.position_reflection, Stereographic.position_readback]
  decide

/-- The original overlap center is rejected by its actual squared-radius domain condition. -/
example : ¬ Transition.Overlap ⟨0, 0⟩ := by
  intro overlap
  exact Transition.overlap_ne_zero _ overlap rfl

/-- The original admitted map is its own actual inverse on the same cached image. -/
example : Transition.map.eval mapData.image = point := Transition.inverse_image mapData overlap

/-- The same original Jacobian reads the exact non-affine off-axis matrix. -/
private theorem jacobian_value : mapData.jacobian = ⟨0, -1 / 2, 1 / 2, 0⟩ := by
  rewrite [Transition.jacobian_cached mapData overlap]
  decide

/-- Its actual original positive signed factor is one quarter. -/
private theorem factor_value : mapData.factor = 1 / 4 := by
  rewrite [mapData.factor_original, Transition.determinant_eval point overlap]
  decide

/-- Positive overlap orientation is derived from its retained determinant expression. -/
example : 0 < mapData.factor := Transition.factor_positive mapData overlap

/-- The actual retained inverse has the independently proved polynomial entry reading. -/
private theorem inverse_value : mapData.inverse = ⟨0, 2, -2, 0⟩ := by
  rewrite [Transition.inverse_cached mapData overlap]
  decide

/-- The original inverse cache is a true left inverse of the same original Jacobian. -/
example : Matrix.mul mapData.inverse mapData.jacobian = Matrix.identity := mapData.inverse_mul

/-- The original inverse cache is also a true right inverse of that same original Jacobian. -/
example : Matrix.mul mapData.jacobian mapData.inverse = Matrix.identity := mapData.mul_inverse

/-- The original first Jacobian-partial cache keeps its actual non-affine variation. -/
private theorem first_variation : mapData.derivatives.get 0 = ⟨-1 / 2, 1 / 2, -1 / 2, -1 / 2⟩ := by
  rewrite [mapData.derivative_original]
  decide

/-- The same retained second Jacobian-partial cache has its actual mixed variation. -/
private theorem second_variation : mapData.derivatives.get 1 = ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩ := by
  rewrite [mapData.derivative_original]
  decide

/-- Construct the original source metric expression bank once for its same sphere coefficient owner. -/
private def sourceExpressions := Field.Expressions.ofMetric Stereographic.metric

/-- The original source differential consumes that same retained bank at the original point. -/
private def sourceData := Field.Differential.ofPoint sourceExpressions point (Stereographic.metric_admitted point)

/-- Construct the opposite metric's original expression bank at its actual retained image. -/
private def targetExpressions := Field.Expressions.ofMetric Opposite.metric

/-- The opposite original differential consumes its retained bank at the actual original map image. -/
private def targetData := Field.Differential.ofPoint targetExpressions mapData.image
  (Stereographic.metric_admitted mapData.image)

/-- The actual original source and target metric caches use the same stored Jacobian pullback. -/
example : sourceData.form = targetData.form.pullback mapData.jacobian := by
  rewrite [sourceData.form_eq, targetData.form_eq]
  exact Transition.metric_pullback mapData overlap

/-- The actual induced tangent Gram forms of both chart owners use the same original Jacobian. -/
example : Face.Chart.gram (Stereographic.tangent point 0) (Stereographic.tangent point 1) =
    (Face.Chart.gram (Opposite.tangent mapData.image 0) (Opposite.tangent mapData.image 1)).pullback mapData.jacobian :=
  Transition.induced_pullback mapData overlap

/-- The constructed original rational metric pullback source has the same original sphere form reading. -/
example : Transition.pullback.source.formAt point = Stereographic.metric.formAt point :=
  Transition.source_form mapData overlap

/-- The same original density owners have the actual signed-factor scale of their admitted overlap. -/
example : Stereographic.density.eval (Point.environment mapData.image) * mapData.factor =
    Stereographic.density.eval (Point.environment point) := Transition.density_factor mapData overlap

/-- Adopt the original opposite differential and positive density in its actual retained coordinate frame. -/
private def targetFrame := densityFactor.frame targetData

/-- Retain the actual original connection expression bank on the same original opposite metric partials. -/
private def targetConnectionExpressions := Connection.Expressions.ofPartials targetExpressions

/-- Build the original curvature expressions from that same supplied connection bank. -/
private def targetCurvatureExpressions := Curvature.Expressions.ofConnection targetConnectionExpressions

/-- Retain the original supplied sphere density with that same actual curvature bank. -/
private def targetScaled := Connection.Scaled.ofCurvature targetCurvatureExpressions densityFactor.factorization

/-- Cache the actual original overlap frame coordinates and derivatives once for that same scaled owner. -/
private def frameChange := Connection.Scaled.FrameChange.ofPullback targetScaled Transition.pullback

/-- The original off-axis Jacobian and opposite frame read the actual positive-imaginary coordinate vector. -/
private theorem frame_coordinates_value : frameChange.coordinates.eval point = ⟨0, 8 / 9⟩ := by
  rewrite [Transition.frame_coordinates mapData targetFrame frameChange overlap, Stereographic.density_eval]
  change (⟨(4 / (3 * 3)) * (1 * 1 - 1 * 1), (4 / (3 * 3)) * (2 * 1 * 1)⟩ : Point Rational) = _
  decide

/-- The same retained actual coordinate norm reads the squared eight-ninths value. -/
private theorem frame_norm_value : frameChange.norm.eval (Point.environment point) =
    Fraction.Cast.fromInt 64 / Fraction.Cast.fromInt 81 := by
  rewrite [frameChange.norm_value (factor := densityFactor)
    mapData (targetAdmitted := Stereographic.metric_admitted mapData.image),
    frame_coordinates_value]
  change (8 / 9 : Rational) * (8 / 9) = Fraction.Cast.fromInt 64 / Fraction.Cast.fromInt 81
  decide

/-- That same actual overlap frame norm remains positive through the original Jacobian and admitted opposite metric. -/
example : 0 < frameChange.norm.eval (Point.environment point) := frameChange.norm_positive mapData targetFrame

/-- Construct the original quarter-boundary coefficient bank once for the actual equatorial trace. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- Compute the four original quotient-rule derivative caches from that same stored coefficient bank once. -/
private def arcDifferentials := Sector.Boundaries.Differentials.ofCurves boundaries

/-- Adopt those exact original derivative caches and materialize their actual original polynomial paths once. -/
private def arcPreparations := Sector.Boundaries.Preparations.ofDifferentials arcDifferentials

/-- Store the actual negative-conjugate-square coefficient tables once from those same original preparations. -/
private def frameEdges := Transition.FramePath.Edges.ofPreparations arcPreparations

/-- Independently scan those exact stored frame edges using original circle clearance. -/
private def frameComparisons := Transition.FramePath.Comparisons.ofEdges frameEdges

/-- Actual consecutive frame paths retain their original axis-normalization meetings. -/
example (index : Quadrant) :
    (frameComparisons.get index).traversal.terminal.direction =
      (frameComparisons.get (Quadrant.next index)).traversal.initial.direction :=
  frameComparisons.meeting index

/-- The actual retained equatorial frame trace has two negative complete turns. -/
example : frameComparisons.wholeTurn = Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) (-2) :=
  frameComparisons.wholeTurn_eq

/-- The raw program on those same stored quadratic edges has its original value minus eight. -/
example : frameEdges.raw = -8 := frameComparisons.wholeRaw_eq

/-- The same independent traversal caches count minus two actual positive-real-cut crossings. -/
example : frameComparisons.wholeCrossings = -2 := frameComparisons.wholeCrossings_eq

/-- Reversal consumes those same original comparison caches and gives two positive complete turns. -/
example : frameComparisons.reversedTurn = Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 :=
  frameComparisons.reversedTurn_eq

/-- The actual reversed original edge programs retain raw reading eight. -/
example : frameEdges.reversedRaw = 8 := frameComparisons.reversedRaw_eq

/-- The geometric tangent charge agrees with the independent Euler law of the original finite surface owner. -/
example : -frameComparisons.wholeTurn.winding =
    Octahedron.owner.eulerCharacteristic := frameComparisons.winding_euler

/-- The same original stored first arc supplies a genuine off-axis equatorial point. -/
private def equatorPoint : Point Rational := boundaries.point 0 1 (1 / 2)

/-- Its original overlap differential retains the actual original point and map expression bank. -/
private def equatorMap := Transition.differential equatorPoint (boundaries.arc_overlap 0 (1 / 2))

/-- The original target metric expression bank is reused for the differential at this actual retained image. -/
private def equatorTargetData := Field.Differential.ofPoint targetExpressions equatorMap.image
  (Stereographic.metric_admitted equatorMap.image)

/-- The actual target frame consumes that original admitted metric differential and its retained density. -/
private def equatorFrame := densityFactor.frame equatorTargetData

/-- The stored quadratic path reads the same original frame-change bank at that actual equatorial point. -/
example : Turn.Path.value (frameEdges.get 0).val 1 (1 / 2) =
    Pair.scale (((boundaries.curve 0 1).denominatorAt (1 / 2)).normSq *
      ((boundaries.curve 0 1).denominatorAt (1 / 2)).normSq)
      ⟨(frameChange.coordinates.eval equatorPoint).x, (frameChange.coordinates.eval equatorPoint).y⟩ :=
  (congrArg (fun edge => Turn.Path.value edge 1 (1 / 2)) (frameEdges.get 0).property).trans
    (Transition.FramePath.frame_value (arcPreparations.get 0) (1 / 2) equatorMap equatorFrame frameChange)

/-- The same original frame-change bank has its actual non-axis unit-circle phase coordinates. -/
example : frameChange.coordinates.eval equatorPoint = (⟨7 / 25, 24 / 25⟩ : Point Rational) := by
  rewrite [Transition.frame_coordinates_unit equatorMap equatorFrame frameChange (boundaries.arc_radius 0 (1 / 2))]
  change (⟨(boundaries.point 0 1 (1 / 2)).y * (boundaries.point 0 1 (1 / 2)).y -
      (boundaries.point 0 1 (1 / 2)).x * (boundaries.point 0 1 (1 / 2)).x,
    2 * (boundaries.point 0 1 (1 / 2)).x * (boundaries.point 0 1 (1 / 2)).y⟩ : Point Rational) = _
  rewrite [boundaries.arc_coordinates, Quadrant.rotate_zero]
  apply Point.ext <;> decide

end TestPurelib.Geometry.SphereTransition
