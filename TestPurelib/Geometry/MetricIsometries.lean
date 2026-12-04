module

import Purelib.Geometry.Triangles.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Turning.Frame
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Scale
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Actual metric-chart transport regressions

An original rational shear maps a nonidentity pullback Gram chart into its
original target chart. Cached vectors, corner coordinates, normalized turns
and lifted sums follow that same map. Preparation identifies a bad metric
matrix and rejects a reflected map for the oriented-chart contract.
-/

namespace TestPurelib.Geometry.MetricIsometries

open Purelib.Geometry
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic
open Point.Vector (transform displacement)
open Point.Determinant (positionDeterminant)

/-- The original target chart has a nonzero off-diagonal Gram coefficient. -/
private def target : Gram Rational := Gram.ofCoefficients 2 1 3

/-- The original target Gram matrix is positive. -/
private theorem target_positive : target.Positive := by
  constructor <;> decide

/-- The original coordinate shear retains its displayed matrix and nonzero determinant. -/
private def shear : Matrix2.Invertible Rational := ⟨⟨2, 1, 0, 1⟩, by decide⟩

/-- The source chart is the actual metric pullback along the retained original shear. -/
private def source : Gram Rational := target.pullback shear.matrix

/-- The actual source pullback is positive because the original shear is invertible. -/
private theorem source_positive : source.Positive := target.pullback_positive target_positive shear

/-- The checked isometry adopts the already retained source pullback and original determinant factor. -/
private def isometry : Gram.Isometry source target shear := Gram.Isometry.ofPullback 2 rfl (by decide) source rfl rfl

/-- The source and target determinant caches keep their original square-factor relation. -/
theorem parameter_relation : source.determinant = 2 * 2 * target.determinant := isometry.parameter_eq

/-- The source frame adopts the original isometry's factor-two parameter map and cached ray quadrance. -/
private def sourceFrame : Gram.Frame source isometry.parameterMap (⟨1, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance isometry.parameterMap isometry.positive ⟨1, 0⟩ 8 (by decide) (by decide)

/-- The target frame uses its original unit parameter map and the same cached quadrance on the transformed ray. -/
private def targetFrame : Gram.Frame target (Pair.ParameterMap.identity target.determinant (by decide))
    (⟨2, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance (Pair.ParameterMap.identity target.determinant (by decide)) (by decide)
    ⟨2, 0⟩ 8 (by decide) (by decide)

/-- The actual frame product retains the two original rays and their identical quadrance caches. -/
private def frameTransition := Gram.Frame.Transition.ofFrames sourceFrame targetFrame rfl

/-- The computed frame transition recovers the original nonidentity shear, including its nonunit determinant. -/
theorem frame_matrix : frameTransition.map.matrix = shear.matrix := by
  apply Matrix2.ext <;> decide

/-- Unequal original parameter factors give the actual transition factor two. -/
theorem frame_factor : frameTransition.isometry.factor = 2 :=
  frameTransition.factor_readback.trans (by decide)

/-- The source half-ray keeps its original metric and parameter map with quadrance scaled by one ninth. -/
private def halfSourceFrame : Gram.Frame source isometry.parameterMap (⟨1 / 3, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance isometry.parameterMap isometry.positive ⟨1 / 3, 0⟩ (8 / 9) (by decide) (by decide)

/-- The matched target half-ray keeps the same original nonidentity target metric and unit parameter map. -/
private def halfTargetFrame : Gram.Frame target (Pair.ParameterMap.identity target.determinant (by decide))
    (⟨2 / 3, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance (Pair.ParameterMap.identity target.determinant (by decide)) (by decide)
    ⟨2 / 3, 0⟩ (8 / 9) (by decide) (by decide)

/-- The actual transition uses the two retained half-ray frames and their same computed quadrance. -/
private def halfFrameTransition := Gram.Frame.Transition.ofFrames halfSourceFrame halfTargetFrame rfl

/-- Splitting the actual paired rays preserves the same nonidentity shear and its unequal original parameter factors. -/
theorem half_frame_matrix : halfFrameTransition.map.matrix = shear.matrix := by
  have sourceScale : halfSourceFrame.map.matrix = Matrix2.scalarScale (1 / 3) sourceFrame.map.matrix :=
    sourceFrame.map_eq_of_axis_scale halfSourceFrame (1 / 3) rfl rfl (by apply Point.ext <;> decide)
  have targetScale : halfTargetFrame.map.matrix = Matrix2.scalarScale (1 / 3) targetFrame.map.matrix :=
    targetFrame.map_eq_of_axis_scale halfTargetFrame (1 / 3) rfl rfl (by apply Point.ext <;> decide)
  have retained := frameTransition.map_eq_of_scaled_frames halfFrameTransition (1 / 3) (by decide)
    sourceScale targetScale
  exact (congrArg Matrix2.Invertible.matrix retained).trans frame_matrix

/-- The certificate consumes the exact existing source pullback cache. -/
theorem adopted_cache : isometry.pullback = source := rfl

/-- Every original pair of vectors has its source pairing read in the actual target coordinates. -/
theorem actual_pairing (left right : Point Rational) :
    target.pairing (transform shear.matrix left) (transform shear.matrix right) = source.pairing left right :=
  isometry.pairing left right

/-- Retain the original shear's computed inverse as the nominal inverse-map parent. -/
private def inverseMap := shear.inverse

/-- The reversed chart certificate consumes that same retained computed inverse map. -/
private def inverseIsometry := isometry.inverse inverseMap rfl

/-- The inverse chart map reads arbitrary actual vectors back in the original metric. -/
theorem inverse_pairing (left right : Point Rational) :
    source.pairing (transform inverseMap.matrix left) (transform inverseMap.matrix right) = target.pairing left right :=
  inverseIsometry.pairing left right

/-- Retain the original matrix product of the shear and its already retained inverse. -/
private def compositeMap := Matrix2.Invertible.mul inverseMap shear

/-- The composed chart certificate uses that exact original matrix product parent. -/
private def composedIsometry := isometry.compose inverseIsometry compositeMap rfl

/-- The two actual original maps compose to the identity on every original vector. -/
theorem inverse_roundtrip (vector : Point Rational) : transform compositeMap.matrix vector = vector := by
  change transform (Matrix2.mul shear.inverse.matrix shear.matrix) vector = vector
  rewrite [Point.Vector.transform_mul]
  exact Point.Vector.transform_inverse_after shear vector

/-- The composed original chart retains the product factor one. -/
theorem composed_factor : composedIsometry.factor = 1 := by decide

/-- The original standard source triangle has strictly positive orientation. -/
private theorem orientation : 0 < positionDeterminant
    (displacement (⟨0, 0⟩ : Point Rational) ⟨1, 0⟩) (displacement ⟨0, 0⟩ ⟨0, 1⟩) := by decide

/-- Construct the original three-corner dissection in that actual source chart. -/
private def triangle : Triangles.Metric.Dissection source ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ :=
  Triangles.Metric.Dissection.ofVertices source source_positive _ _ _ orientation

/-- Transport the actual original corner caches through the checked chart isometry. -/
private def transported := triangle.transport isometry target_positive

/-- The source corner keeps its nonorthonormal pairing and original orientation coordinate. -/
theorem source_corner : triangle.first.turn.re = 6 ∧ triangle.first.turn.im = 1 := by
  constructor <;> decide

/-- The transported corner keeps the pairing and multiplies the original orientation by the retained factor. -/
theorem target_corner : transported.first.turn.re = 6 ∧ transported.first.turn.im = 2 := by
  constructor <;> decide

/-- The transported vectors use the actual original shear and the original cached endpoint vectors. -/
theorem transported_vectors : transported.first.left = ⟨2, 0⟩ ∧ transported.first.right = ⟨1, 1⟩ := by
  constructor <;> apply Point.ext <;> decide

/-- Every original vector has the same actual first-corner sector membership after isometric chart transport. -/
theorem corner_membership (vector : Point Rational) :
    Sector.Contains transported.first.left transported.first.right (transform shear.matrix vector) ↔
      Sector.Contains triangle.first.left triangle.first.right vector :=
  isometry.sectorContains_iff triangle.first.left triangle.first.right vector

/-- Every original vector keeps its actual included-half-plane membership through the same chart isometry. -/
theorem half_plane_membership (vector : Point Rational) :
    Sector.HalfTurnContains target transported.first.left (transform shear.matrix vector) ↔
      Sector.HalfTurnContains source triangle.first.left vector :=
  isometry.halfTurnContains_iff triangle.first.left vector

/-- Canonical normalization reads the actual transported corner rather than reusing its source coordinates. -/
theorem target_direction : transported.first.direction.value.re = 3 / 4 ∧
    transported.first.direction.value.im = 1 / 4 := by
  constructor <;> decide

/-- The transported actual triangle retains the original lifted sum through the same parameter map. -/
theorem transported_sum : transported.liftedSum target_positive =
    Lifted.transport isometry.parameterMap isometry.positive target_positive.2 (triangle.liftedSum source_positive) :=
  triangle.transport_liftedSum isometry source_positive target_positive

/-- The transported actual triangle still has a lifted half-turn sum with zero complete winding. -/
theorem transported_half_turn : transported.liftedSum target_positive = Lifted.halfTurn target_positive.2 :=
  transported.liftedSum_eq_halfTurn target_positive

/-- Successful preparation retains the original determinant and the actual source-matching pullback matrix. -/
theorem prepare_success :
    (match Gram.Isometry.prepare source target shear with
    | .isometry value => value.factor = 2 ∧ value.pullback.matrix = source.matrix
    | _ => False) := by
  constructor
  · rfl
  · rfl

/-- Checking the same shear against the unchanged target metric identifies a metric mismatch. -/
theorem prepare_metric_mismatch :
    (match Gram.Isometry.prepare target target shear with
    | .metricMismatch _ _ _ _ _ _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- A reflected invertible matrix fails the positive-orientation chart contract. -/
private def reflected : Matrix2.Invertible Rational := ⟨⟨1, 0, 0, -1⟩, by decide⟩

/-- Reflection is reported as the actual nonpositive determinant violation of oriented preparation. -/
theorem prepare_reflection :
    (match Gram.Isometry.prepare target target reflected with
    | .nonpositiveDeterminant factor _ _ => factor = -1
    | _ => False) := by
  rfl

/-- The original one-face topology parent retains its ordered original vertex bank. -/
private def topology := Purelib.Topology.Mesh.EdgeCancellation.triangulateFaces
  (fun _ : Fin 1 => (⟨0, 1, 2⟩ : Purelib.Topology.Polygon.Stokes.OrientedTriangle 3))

/-- The source face input retains the original pullback metric and original source coordinates. -/
private def sourceInput : Surfaces.Triangulation.FaceData :=
  ⟨source, .cons ⟨0, 0⟩ (.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ .nil))⟩

/-- The source face adopts the same actual original triangle before materializing its face caches. -/
private def sourceFace : Surfaces.Triangulation.Face topology 0 sourceInput :=
  Surfaces.Triangulation.Face.ofTriangle source_positive orientation triangle

/-- The original chart translation is supplied separately from its retained shear matrix. -/
private def shift : Point Rational := ⟨3, -4⟩

/-- The actual supplied target face input keeps its original target Gram form and translated shear coordinates. -/
private def targetInput : Surfaces.Triangulation.FaceData :=
  ⟨target, .cons ⟨3, -4⟩ (.cons ⟨5, -4⟩ (.cons ⟨4, -3⟩ .nil))⟩

/-- Every target coordinate is the actual retained shear and translation of its original source occurrence. -/
private theorem target_points : sourceInput.IsometricPoints targetInput shear shift := by
  intro position
  by_cases first : position.val = 0
  · have equal : position = 0 := Fin.ext first
    cases equal
    apply Point.ext <;> decide
  · by_cases second : position.val = 1
    · have equal : position = 1 := Fin.ext second
      cases equal
      apply Point.ext <;> decide
    · have bound := position.isLt
      have equal : position = 2 := Fin.ext (by omega0)
      cases equal
      apply Point.ext <;> decide

/-- The named constructor retains both original inputs, the actual target parent and the original chart isometry. -/
private def faceComparison := Surfaces.Triangulation.Face.Isometry.ofFace sourceFace topology 0 targetInput shear
  isometry shift target_positive rfl target_points

/-- The coordinate relation retains the supplied source and target banks with the original matrix and shift. -/
theorem face_actual_points : sourceInput.IsometricPoints targetInput shear shift := faceComparison.points_eq

/-- The target face adopts the entire original materialized source quadrance bank literally. -/
theorem face_quadrance_bank : faceComparison.face.quadrances = sourceFace.quadrances := faceComparison.quadrances_eq

/-- Every target cached direction is the original direction transported through the same retained parameter map. -/
theorem face_direction_bank (position : Fin 3) : faceComparison.face.directions position =
    Direction.transport isometry.parameterMap (sourceFace.directions position) := faceComparison.direction_eq position

/-- Every actual target corner lift transports the same original source lift from parameter twenty to parameter five. -/
theorem face_actual_corner (position : Fin 3) : faceComparison.face.cornerTurn position =
    Lifted.transport isometry.parameterMap isometry.positive faceComparison.face.positive.2
      (sourceFace.cornerTurn position) := faceComparison.cornerTurn position

/-- The same actual target face has its derived positive half-turn sum. -/
theorem face_half_turn :
    Lifted.compose (Lifted.compose (faceComparison.face.cornerTurn 0) (faceComparison.face.cornerTurn 1))
      (faceComparison.face.cornerTurn 2) = Lifted.halfTurn faceComparison.face.positive.2 :=
  faceComparison.face.cornerTurns_halfTurn

namespace Paths

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

/-- The original source face retains its two actual first-corner rays. -/
private theorem source_rays : sourceFace.triangle.edgeVectorAt 0 = (⟨1, 0⟩ : Point Rational) ∧
    sourceFace.triangle.rightVectorAt 0 = (⟨0, 1⟩ : Point Rational) := by
  constructor
  · exact (sourceFace.edgeVector_readback 0).trans (by apply Point.ext <;> decide)
  · have actual := sourceFace.next_rightVector 2
    change sourceFace.triangle.rightVectorAt 0 = Point.Vector.opposite (sourceFace.triangle.edgeVectorAt 2) at actual
    rewrite [sourceFace.edgeVector_readback 2] at actual
    exact actual.trans (by apply Point.ext <;> decide)

/-- The transported original target face retains its same actual sheared corner rays. -/
private theorem target_rays : faceComparison.face.triangle.edgeVectorAt 0 = (⟨2, 0⟩ : Point Rational) ∧
    faceComparison.face.triangle.rightVectorAt 0 = (⟨1, 1⟩ : Point Rational) := by
  constructor
  · exact (faceComparison.face.edgeVector_readback 0).trans (by apply Point.ext <;> decide)
  · have actual := faceComparison.face.next_rightVector 2
    change faceComparison.face.triangle.rightVectorAt 0 =
      Point.Vector.opposite (faceComparison.face.triangle.edgeVectorAt 2) at actual
    rewrite [faceComparison.face.edgeVector_readback 2] at actual
    exact actual.trans (by apply Point.ext <;> decide)

/-- The supplied source frame reads its actual nonorthonormal coordinate matrix. -/
private theorem source_matrix : sourceFrame.map.matrix = (⟨8, 6, 0, 2⟩ : Matrix2 Rational) :=
  sourceFrame.map_eq.trans (by apply Matrix2.ext <;> decide)

/-- The supplied target frame reads its different actual coordinate matrix. -/
private theorem target_matrix : targetFrame.map.matrix = (⟨4, 2, 0, 2⟩ : Matrix2 Rational) :=
  targetFrame.map_eq.trans (by apply Matrix2.ext <;> decide)

/-- Retain the two actual source-frame corner coordinate endpoints. -/
private def sourceFirst : Canonical :=
  let value := transform sourceFrame.map.matrix (sourceFace.triangle.edgeVectorAt 0)
  ⟨value.x, value.y⟩

/-- Retain the actual source-frame terminal corner endpoint. -/
private def sourceLast : Canonical :=
  let value := transform sourceFrame.map.matrix (sourceFace.triangle.rightVectorAt 0)
  ⟨value.x, value.y⟩

/-- Retain the actual target-frame initial corner endpoint from its distinct original face. -/
private def targetFirst : Canonical :=
  let value := transform targetFrame.map.matrix (faceComparison.face.triangle.edgeVectorAt 0)
  ⟨value.x, value.y⟩

/-- Retain the actual target-frame terminal corner endpoint from that same original target face. -/
private def targetLast : Canonical :=
  let value := transform targetFrame.map.matrix (faceComparison.face.triangle.rightVectorAt 0)
  ⟨value.x, value.y⟩

/-- The original source coordinate endpoints have their exact scalar cache readings. -/
private theorem source_coordinates : sourceFirst = (⟨8, 0⟩ : Canonical) ∧ sourceLast = (⟨6, 2⟩ : Canonical) := by
  constructor
  · dsimp only [sourceFirst]
    rewrite [source_rays.1, source_matrix]
    apply Gaussian.Basic.ext <;> decide
  · dsimp only [sourceLast]
    rewrite [source_rays.2, source_matrix]
    apply Gaussian.Basic.ext <;> decide

/-- The original target frame derives the same normalized coordinate endpoints from its different physical rays. -/
private theorem target_coordinates : targetFirst = (⟨8, 0⟩ : Canonical) ∧ targetLast = (⟨6, 2⟩ : Canonical) := by
  constructor
  · dsimp only [targetFirst]
    rewrite [target_rays.1, target_matrix]
    apply Gaussian.Basic.ext <;> decide
  · dsimp only [targetLast]
    rewrite [target_rays.2, target_matrix]
    apply Gaussian.Basic.ext <;> decide

/-- The source quotient uses its actual affine numerator scaled by two and its original constant-two denominator. -/
private def sourceCurve : RationalCurve :=
  let segment := Line.segment sourceFirst sourceLast
  let scaled := segment.scale 2
  scaled.dividePolynomial (DensePolynomial.constant 2)

/-- The independently retained target quotient uses its different original constant-three denominator. -/
private def targetCurve : RationalCurve :=
  let segment := Line.segment targetFirst targetLast
  let scaled := segment.scale 3
  scaled.dividePolynomial (DensePolynomial.constant 3)

/-- The original source denominator reads two at every parameter. -/
private theorem source_denominator (time : Rational) : sourceCurve.denominatorAt time = (2 : Canonical) := by
  change ((DensePolynomial.constant (1 : Canonical)) * DensePolynomial.constant 2).eval _ = 2
  rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_constant, DensePolynomial.eval_constant,
    Gaussian.Basic.one_mul]
  rfl

/-- The independently retained target denominator reads three at every parameter. -/
private theorem target_denominator (time : Rational) : targetCurve.denominatorAt time = (3 : Canonical) := by
  change ((DensePolynomial.constant (1 : Canonical)) * DensePolynomial.constant 3).eval _ = 3
  rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_constant, DensePolynomial.eval_constant,
    Gaussian.Basic.one_mul]
  rfl

/-- The actual original source quotient traces its nonconstant normalized corner path. -/
private theorem source_point (time : Rational) : sourceCurve.point time = (⟨8 - 2 * time, 2 * time⟩ : Canonical) := by
  change ((Line.segment sourceFirst sourceLast).scale 2).numeratorAt time *
    (sourceCurve.denominatorAt time)⁻¹ = _
  rewrite [RationalCurve.scale_numerator, Line.segment_numerator, source_coordinates.1, source_coordinates.2,
    source_denominator]
  rewrite [Gaussian.Basic.mul_comm (2 : Canonical) _, Gaussian.Basic.mul_assoc,
    Gaussian.Basic.Canonical.mul_inv_cancel (2 : Canonical) (by decide), Gaussian.Basic.mul_one]
  apply Gaussian.Basic.ext
  all_goals ring1

/-- The different target quotient reads its own actual frame-normalized transported corner path. -/
private theorem target_point (time : Rational) : targetCurve.point time = (⟨8 - 2 * time, 2 * time⟩ : Canonical) := by
  change ((Line.segment targetFirst targetLast).scale 3).numeratorAt time *
    (targetCurve.denominatorAt time)⁻¹ = _
  rewrite [RationalCurve.scale_numerator, Line.segment_numerator, target_coordinates.1, target_coordinates.2,
    target_denominator]
  rewrite [Gaussian.Basic.mul_comm (3 : Canonical) _, Gaussian.Basic.mul_assoc,
    Gaussian.Basic.Canonical.mul_inv_cancel (3 : Canonical) (by decide), Gaussian.Basic.mul_one]
  apply Gaussian.Basic.ext
  all_goals ring1

/-- Prepare the original source differential and its actual denominator-cleared polynomial once. -/
private def sourcePrepared := RationalCurve.Turning.Prepared.ofCurve sourceCurve 0 1

/-- Independently prepare the target curve, retaining its own derivative and cleared-edge tables. -/
private def targetPrepared := RationalCurve.Turning.Prepared.ofCurve targetCurve 0 1

/-- The actual affine coordinate line supplies one genuine positive squared floor. -/
private def floor := Point.Vector.affineNormSqFloor (⟨8, 0⟩ : Point Rational) ⟨6, 2⟩

/-- The displayed coordinate endpoints have a genuine nonzero determinant, so their computed floor is positive. -/
private theorem floor_positive : 0 < floor :=
  Point.Vector.affineNormSqFloor_pos _ _ (by decide)

/-- The true affine-coordinate norm stays above that same computed floor at every parameter. -/
private theorem point_lower (time : Rational) : floor ≤ (8 - 2 * time) ^ 2 + (2 * time) ^ 2 :=
  (Point.Vector.affine_normSq_lower (⟨8, 0⟩ : Point Rational) ⟨6, 2⟩ time).trans_eq (by ring1)

/-- The original source curve and its same denominator quadrance derive actual cleared-path clearance. -/
private def sourceClearance : Certificate sourcePrepared.edge.realPart sourcePrepared.edge.imagPart
    (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  sourcePrepared.clearance ⟨0, 1, by decide⟩ 4 floor (by decide) floor_positive
    (by intro time _inside; rewrite [source_denominator]; decide)
    (by intro time _inside; rewrite [source_denominator]; decide)
    (by
      intro time _inside
      rewrite [source_point]
      exact (point_lower time).trans_eq (by dsimp only [Gaussian.Basic.Canonical.normSq]; ring1))

/-- The original target denominator quadrance independently pays its own cleared-path certificate. -/
private def targetClearance : Certificate targetPrepared.edge.realPart targetPrepared.edge.imagPart
    (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  targetPrepared.clearance ⟨0, 1, by decide⟩ 9 floor (by decide) floor_positive
    (by intro time _inside; rewrite [target_denominator]; decide)
    (by intro time _inside; rewrite [target_denominator]; decide)
    (by
      intro time _inside
      rewrite [target_point]
      exact (point_lower time).trans_eq (by dsimp only [Gaussian.Basic.Canonical.normSq]; ring1))

/-- Scan the same retained source edge using its actual quantitative clearance. -/
private def sourceComparison : Comparison sourcePrepared.edge target.determinant :=
  Comparison.scan sourcePrepared.edge target_positive.2
    (by rewrite [sourcePrepared.edge_start, sourcePrepared.edge_stop]; decide) sourceClearance

/-- Independently scan the actual target edge with its separate cover and same common parameter convention. -/
private def targetComparison : Comparison targetPrepared.edge target.determinant :=
  Comparison.scan targetPrepared.edge target_positive.2
    (by rewrite [targetPrepared.edge_start, targetPrepared.edge_stop]; decide) targetClearance

/-- The actual source physical path interpolates the same cached source-face corner rays. -/
private def sourceVector (time : Rational) : Point Rational :=
  let left := sourceFace.triangle.edgeVectorAt 0
  let right := sourceFace.triangle.rightVectorAt 0
  ⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩

/-- The target physical path interpolates the actual transported face's own cached rays. -/
private def targetVector (time : Rational) : Point Rational :=
  let left := faceComparison.face.triangle.edgeVectorAt 0
  let right := faceComparison.face.triangle.rightVectorAt 0
  ⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩

/-- The retained nonidentity transition relates the whole two physical corner paths, not only their endpoints. -/
private theorem transported (time : Rational) : targetVector time = transform frameTransition.map.matrix
    (sourceVector time) := by
  dsimp only [sourceVector, targetVector]
  rewrite [source_rays.1, source_rays.2, target_rays.1, target_rays.2, frame_matrix]
  apply Point.ext
  all_goals dsimp only [transform, shear]; ring1

/-- The actual source preparation reads its same frame coordinates over the whole path. -/
private theorem source_reading (time : Rational) : sourcePrepared.position target.determinant time =
    (let point := transform sourceFrame.map.matrix (sourceVector time);
      (⟨point.x, point.y⟩ : Pair Rational target.determinant)) := by
  change (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Pair Rational target.determinant) = _
  rewrite [source_point]
  dsimp only [sourceVector]
  rewrite [source_rays.1, source_rays.2, source_matrix]
  apply Pair.ext
  all_goals dsimp only [transform]; ring1

/-- The actual target preparation reads its distinct target frame on the transported original vector path. -/
private theorem target_reading (time : Rational) : targetPrepared.position target.determinant time =
    (let point := transform targetFrame.map.matrix (targetVector time);
      (⟨point.x, point.y⟩ : Pair Rational target.determinant)) := by
  change (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Pair Rational target.determinant) = _
  rewrite [target_point]
  dsimp only [targetVector]
  rewrite [target_rays.1, target_rays.2, target_matrix]
  apply Pair.ext
  all_goals dsimp only [transform]; ring1

/-- The two genuine denominator-clearing scales remain different, despite normalized physical agreement. -/
theorem clearing_scales (time : Rational) : (sourceCurve.denominatorAt time).normSq = 4 ∧
    (targetCurve.denominatorAt time).normSq = 9 := by
  rewrite [source_denominator, target_denominator]
  constructor <;> decide

/-- Genuine same-axis whole-path frame geometry identifies both independent full-turn and raw readings. -/
theorem readings : targetComparison.traversal.turn = sourceComparison.traversal.turn ∧
    targetPrepared.edge.doubledWinding = sourcePrepared.edge.doubledWinding := by
  have interval : sourceComparison.interval = targetComparison.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨(sourceComparison.start_eq.trans sourcePrepared.edge_start).trans
        (targetComparison.start_eq.trans targetPrepared.edge_start).symm,
        (sourceComparison.stop_eq.trans sourcePrepared.edge_stop).trans
        (targetComparison.stop_eq.trans targetPrepared.edge_stop).symm⟩
  exact sourcePrepared.frame_transition_readings targetPrepared frameTransition sourceComparison targetComparison
    interval sourceVector targetVector (fun time _inside => transported time)
    (fun time _inside => source_reading time) (fun time _inside => target_reading time)
    (by intro time _inside; rewrite [source_denominator]; decide)
    (by intro time _inside; rewrite [target_denominator]; decide)

/-- Retain the actual source reversal over the same independent forward comparison. -/
private def sourceBackward := Reversal.ofComparison sourceComparison

/-- Retain the target reversal over its separate original forward comparison. -/
private def targetBackward := Reversal.ofComparison targetComparison

/-- Both original reversals retain the signed descending full-turn and raw readings. -/
theorem backward_readings : targetBackward.turn = sourceBackward.turn ∧
    targetPrepared.edge.reverse.doubledWinding = sourcePrepared.edge.reverse.doubledWinding := by
  constructor
  · exact (Reversal.ofComparison_turn targetComparison).trans
      ((congrArg Lifted.inverse readings.1).trans (Reversal.ofComparison_turn sourceComparison).symm)
  · rewrite [targetPrepared.edge.doubledWinding_reverse, sourcePrepared.edge.doubledWinding_reverse]
    exact congrArg Int.neg readings.2

/-- The original compared path is genuinely nonconstant. -/
theorem nonconstant : sourceCurve.point 0 ≠ sourceCurve.point 1 := by
  intro same
  have actual := congrArg Gaussian.Basic.re same
  rewrite [source_point, source_point] at actual
  change (8 : Rational) = 6 at actual
  exact (by decide : (8 : Rational) ≠ 6) actual

end Paths

end TestPurelib.Geometry.MetricIsometries
