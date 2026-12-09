module
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.Ring.Normalization
import Purelib.Algebra.Ring.Multiplication
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Quadratic.Pair.L1
import Purelib.Geometry.Triangles.Metric.Similarity
import Purelib.Geometry.Plane.Metric.Field

import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Fin.Cases
import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Triangles.InteriorPoint
public import TestPurelib.Topology.Surface.Annulus
public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Path
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Actual rational planar annulus metrics

The original six-face annulus reads one retained rational coordinate bank.
Its two boundary components and every internal seam keep their original cell
identities. The exact metric procedure constructs all actual corner caches and
checks every paired edge quadrance; no angle sum is supplied as input.
-/

namespace TestPurelib.Geometry.Annulus

open TestPurelib.Topology
open Purelib.Topology.Polygon
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry
open Purelib.Geometry.Surfaces.Triangulation (Face FaceBank FaceData Realization)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational.Polygon.Turning (point)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression Balance CommonParameter)
open Purelib.Topology.Surface.Triangulation (CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

/-- The same original six vertices have rational outer and inner triangle coordinates. -/
private def positions : VectorData (Point Rational) 6 := vectorOfFn fun vertex =>
  if vertex.val = 0 then ⟨0, 0⟩ else if vertex.val = 1 then ⟨3, 0⟩
  else if vertex.val = 2 then ⟨0, 3⟩ else if vertex.val = 3 then ⟨1 / 2, 1 / 2⟩
  else if vertex.val = 4 then ⟨3 / 2, 1 / 2⟩ else ⟨1 / 2, 3 / 2⟩

/-- The original Euclidean rational form supplies the same positive metric to every local chart. -/
private def euclidean : Gram Rational := Gram.ofCoefficients 1 0 1

/-- Materialize each actual original face's coordinate readbacks once in its retained face input. -/
public def inputs : VectorData FaceData 6 := vectorOfFn fun index =>
  FaceData.ofPlanar Surface.Annulus.owner positions index euclidean

/-- Each retained face input reads the same original materialized planar face data. -/
private theorem inputs_eq (index : Fin 6) :
    inputs index = FaceData.ofPlanar Surface.Annulus.owner positions index euclidean :=
  vectorOfFn_apply (fun index => FaceData.ofPlanar Surface.Annulus.owner positions index euclidean) index

/-- Each actual public input reads the same original Euclidean form retained by the planar annulus fixture. -/
public theorem inputs_form (index : Fin 6) : (inputs index).form = Gram.ofCoefficients 1 0 1 := by
  rewrite [inputs_eq]
  rfl

/-- Each actual original annulus input retains the same positive Euclidean Gram cache. -/
private theorem positive (index : Fin 6) : (inputs index).form.Positive := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  change euclidean.Positive
  constructor <;> decide

/-- Every actual original annulus face has positive rational oriented area in the retained coordinate bank. -/
private theorem oriented : ∀ index : Fin 6, 0 < (inputs index).area := by decide

/-- Each actual original face procedure succeeds by its independently checked metric and area conditions. -/
private theorem facesAccepted (index : Fin 6) :
    (Face.prepare Surface.Annulus.owner index (inputs index)).Accepted := by
  rewrite [Face.prepare_of_conditions (positive index) (oriented index)]
  exact True.intro

/-- Materialize the same original face procedures once using their pointwise admission certificates. -/
private def bank : FaceBank Surface.Annulus.owner inputs :=
  FaceBank.ofConditions Surface.Annulus.owner inputs facesAccepted

/-- The actual original triangle cache used to specify one retained annulus face. -/
private def triangle (index : Fin 6) : (inputs index).Triangle :=
  Triangles.Metric.Dissection.ofVertices (inputs index).form (positive index)
    ((inputs index).points 0) ((inputs index).points 1) ((inputs index).points 2) (oriented index)

/-- The same original face construction specifies the exact retained face-procedure cache. -/
private def preparedFace (index : Fin 6) : Face Surface.Annulus.owner index (inputs index) :=
  Face.ofTriangle (positive index) (oriented index) (triangle index)

/-- Scalar quadrance readback avoids unfolding the retained direction and proof caches. -/
private theorem cachedQuadrance (index : Fin 6) (position : Fin 3) :
    (bank.get index).quadrances position = (inputs index).form.quadrance ((triangle index).edgeVectorAt position) :=
  (congrArg (fun face : Face Surface.Annulus.owner index (inputs index) => face.quadrances position)
    (bank.get_of_prepared index (preparedFace index)
      (Face.prepare_of_conditions (positive index) (oriented index)))).trans
    ((preparedFace index).quadrance_eq position)

/-- The actual opposite original seam vectors have equal Euclidean quadrances in the retained coordinate bank. -/
private theorem scalarMatches : ∀ index : Fin Surface.Annulus.owner.internalEdges.length,
    (inputs (Surface.Annulus.surface.incidence.corner (.interior index false)).face).form.quadrance
      ((triangle (Surface.Annulus.surface.incidence.corner (.interior index false)).face).edgeVectorAt
        (Surface.Annulus.surface.incidence.corner (.interior index false)).position) =
    (inputs (Surface.Annulus.surface.incidence.corner (.interior index true)).face).form.quadrance
      ((triangle (Surface.Annulus.surface.incidence.corner (.interior index true)).face).edgeVectorAt
        (Surface.Annulus.surface.incidence.corner (.interior index true)).position) := by
  intro index
  rewrite [FaceData.ofPlanar_quadrance _ _ _ _ (inputs_eq _) (triangle _) _,
    FaceData.ofPlanar_quadrance _ _ _ _ (inputs_eq _) (triangle _) _]
  have reversed := Surface.Annulus.surface.incidence.mate_edge _ _
    (Surface.Annulus.surface.incidence.mate_internal_corner index false)
  have startEq := congrArg Stokes.OrientedEdge.start reversed
  have finishEq := congrArg Stokes.OrientedEdge.finish reversed
  change (Surface.Annulus.surface.incidence.corner (.interior index true)).vertex =
    (Surface.Annulus.surface.incidence.corner (.interior index false)).next.vertex at startEq
  change (Surface.Annulus.surface.incidence.corner (.interior index true)).next.vertex =
    (Surface.Annulus.surface.incidence.corner (.interior index false)).vertex at finishEq
  rewrite [startEq, finishEq]
  exact euclidean.quadrance_displacement_comm _ _

/-- Every actual original paired seam reads its equality from the same retained face quadrance caches. -/
private theorem matched (index : Fin Surface.Annulus.owner.internalEdges.length) :
    Realization.MatchedEdge Surface.Annulus.surface bank index := by
  unfold Realization.MatchedEdge Realization.edgeQuadrance
  exact (cachedQuadrance _ _).trans ((scalarMatches index).trans (cachedQuadrance _ _).symm)

/-- Read the same retained successful metric annulus instead of rebuilding its original face caches. -/
public def realization : Realization Surface.Annulus.surface inputs := Realization.ofBank bank matched

/-- Every retained original planar annulus face has exact common parameter one. -/
private theorem common_parameter (index : Fin 6) : (inputs index).form.determinant = 1 := by
  rewrite [inputs_eq]
  change euclidean.determinant = 1
  decide

/-- Retain the original annulus face maps in one once-materialized common-parameter bank. -/
public def common : CommonParameter realization.bank 1 := CommonParameter.ofConstant (by decide) common_parameter

/-- The original six-face annulus has a derived geometric balance using all original corner occurrences. -/
private def geometric_balance : Balance realization.bank
    (Expression.totalContribution (orders := Surface.Annulus.orders)
      (realization := realization.bank))
    (Expression.fullTurns Surface.Annulus.owner.eulerCharacteristic) :=
  Balance.gaussBonnet (CornerEnumeration.ofManifold Surface.Annulus.surface)

/-- The actual signed turning over both original annulus boundaries evaluates to zero including winding. -/
private theorem total_turning_zero : (Expression.totalContribution (orders := Surface.Annulus.orders)
      (realization := realization.bank)).evaluate common =
    Lifted.zero common.positive := by
  have original := common.gaussBonnet (CornerEnumeration.ofManifold Surface.Annulus.surface)
  have count : Surface.Annulus.owner.eulerCharacteristic = 0 := rfl
  rewrite [count] at original
  exact original

/-- The original whole-metric procedure succeeds with the same retained constructed annulus bank and seam checks. -/
private theorem accepted : (Realization.prepare Surface.Annulus.surface inputs).Accepted := by
  rewrite [Realization.prepare_of_conditions facesAccepted matched]
  exact True.intro

/-- Every actual original annulus face retains its derived cached-corner lifted half-turn identity. -/
private theorem face_halfTurn (index : Fin 6) :
    Lifted.compose (Lifted.compose ((realization.face index).cornerTurn 0)
      ((realization.face index).cornerTurn 1)) ((realization.face index).cornerTurn 2) =
        Lifted.halfTurn (realization.face index).positive.2 :=
  (realization.face index).cornerTurns_halfTurn

/-- The original first seam's two actual retained corner caches agree on quadrance five halves. -/
private theorem first_seam : (realization.face 0).quadrances 1 = 5 / 2 ∧
    (realization.face 3).quadrances 2 = 5 / 2 := by
  constructor
  · exact (cachedQuadrance 0 1).trans (by decide)
  · exact (cachedQuadrance 3 2).trans (by decide)

/-- Every admitted original seam retains its own checked equality between the same two face caches. -/
private theorem matched_original_seams (index : Fin Surface.Annulus.owner.internalEdges.length) :
    Realization.MatchedEdge Surface.Annulus.surface realization.bank index := realization.matched index

/-- Retain the original annulus's complete signed corner expression in one actual coordinate reference. -/
private def reference := Expression.path common (Expression.totalContribution (orders := Surface.Annulus.orders)
      (realization := realization.bank))
  Direction.one

/-- The same nonempty original annulus expression closes with its independently counted Euler scanner value zero. -/
private theorem reference_count : reference.terminal = Direction.one ∧ reference.original.crossings = 0 := by
  constructor
  · exact Expression.total_path_terminal common (CornerEnumeration.ofManifold Surface.Annulus.surface) Direction.one
  · exact Expression.total_path_crossings common (CornerEnumeration.ofManifold Surface.Annulus.surface)

/-- Both original annulus boundary contributions remain in the reference's actual zero raw index. -/
private theorem reference_raw :
    Basic.chainRaw coordinatePolynomial (point (Direction.one : Direction 1)) reference.points = 0 :=
  Expression.total_path_raw common (CornerEnumeration.ofManifold Surface.Annulus.surface)

namespace InnerBoundary

open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Geometry.Plane.Point.Vector (displacement scale)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Fin
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.List
open Purelib.Geometry.Triangles (LiesOnTriangle InteriorPoint)
open Purelib.Data.Rat.Fraction.Order

/-- A same-form view preserves both actual original corner-ray caches. -/
private theorem cast_rays {source target : Gram Rational} (same : source = target) (sector : Sector source) :
    (same ▸ sector : Sector target).corner.left = sector.corner.left ∧
      (same ▸ sector : Sector target).corner.right = sector.corner.right := by
  cases same
  exact ⟨rfl, rfl⟩

/-- Read one original corner in the same shared planar Gram form without rebuilding its cache. -/
private def planarSector (occurrence : Corner Surface.Annulus.owner) :
    Sector euclidean :=
  let same : (inputs occurrence.face).form = euclidean := inputs_form occurrence.face
  same ▸ (realization.face occurrence.face).sector occurrence.position

/-- Both planar rays are the exact displacements of the same original face input. -/
private theorem planar_rays (occurrence : Corner Surface.Annulus.owner) :
    (planarSector occurrence).corner.left = displacement ((inputs occurrence.face).points occurrence.position)
        ((inputs occurrence.face).points
          (Corner.nextPosition occurrence.position)) ∧
      (planarSector occurrence).corner.right = displacement ((inputs occurrence.face).points occurrence.position)
        ((inputs occurrence.face).points
          (Corner.previousPosition occurrence.position)) := by
  have original := cast_rays (inputs_form occurrence.face)
    ((realization.face occurrence.face).sector occurrence.position)
  exact ⟨original.1.trans ((realization.face occurrence.face).sector_left_readback occurrence.position),
    original.2.trans ((realization.face occurrence.face).sector_right_readback occurrence.position)⟩

/-- The positive open fan retains the actual first inner vertex's original corners 16, 14 and 5. -/
private def occurrences (index : Fin 3) : Corner Surface.Annulus.owner :=
  if index.val = 0 then ⟨5, 1⟩ else if index.val = 1 then ⟨4, 2⟩ else ⟨1, 2⟩

/-- The original positive order is a view of the same three admitted corner sectors. -/
private def sectors (index : Fin 3) : Sector euclidean := planarSector (occurrences index)

/-- The actual original outgoing rays retain their closed rational coordinate readbacks. -/
private theorem left_rays (index : Fin 3) : (sectors index).corner.left =
    if index.val = 0 then ⟨0, 1⟩ else if index.val = 1 then ⟨-1 / 2, 5 / 2⟩ else ⟨-1 / 2, -1 / 2⟩ := by
  rcases Cases.three index with index | index | index <;> cases index
  all_goals exact (planar_rays _).1.trans (by decide)

/-- The actual original incoming rays retain both seams and the final eastward endpoint. -/
private theorem right_rays (index : Fin 3) : (sectors index).corner.right =
    if index.val = 0 then ⟨-1 / 2, 5 / 2⟩ else if index.val = 1 then ⟨-1 / 2, -1 / 2⟩ else ⟨1, 0⟩ := by
  rcases Cases.three index with index | index | index <;> cases index
  all_goals exact (planar_rays _).2.trans (by decide)

/-- The original Euclidean form is positive at the same retained inner-boundary sectors. -/
private theorem planar_positive : euclidean.Positive := by constructor <;> decide

/-- Consecutive original corners share the actual same seam ray with unit positive factor. -/
private theorem joined (index : Fin 2) :
    (sectors index.succ).corner.left = scale 1 (sectors index.castSucc).corner.right := by
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index with rfl | rfl
  all_goals rewrite [left_rays, right_rays]; decide

/-- The included northward cut belongs to the first actual sector. -/
private theorem initial_inside : (sectors 0).Contains (sectors 0).corner.left := by
  change Plane.Sector.Contains _ _ _
  rewrite [left_rays, right_rays]
  exact Plane.Sector.initial_included _ _ (by decide)

/-- Independent original gate readbacks exclude the initial cut from both later sectors. -/
private theorem initial_unique (index : Fin 3)
    (inside : (sectors index).Contains (sectors 0).corner.left) : index = 0 := by
  rcases Cases.three index with index | index | index <;> cases index
  · rfl
  · have gate := inside.1
    rewrite [left_rays, left_rays] at gate
    exact False.elim ((by decide : ¬ (0 : Rational) ≤ -1 / 2) gate)
  · have gate := inside.1
    rewrite [left_rays, left_rays] at gate
    exact False.elim ((by decide : ¬ (0 : Rational) ≤ -1 / 2) gate)

/-- The original open word has the actual endpoint opening and its endpoint-corrected carry.

The northward initial cut is included exactly once. The eastward terminal
ray is retained as a separate endpoint, without a fictitious closing
incidence or a half-turn assumption.
-/
private theorem opening :
    let first := (sectors 0).corner
    let last := (sectors 2).corner
    let endpoint := euclidean.direction planar_positive first.left last.right
      first.vectors_nonzero.1 last.vectors_nonzero.2
    Lifted.sum planar_positive.2 (fun index => (sectors index).lifted planar_positive)
      (List.ofFn (fun index : Fin 3 => index)) =
        Lifted.compose (Lifted.positiveTurn planar_positive.2 endpoint)
          (Lifted.integerTurns planar_positive.2 (if Direction.Before Direction.one endpoint then 0 else 1)) :=
  Sector.lifted_sum_open_of_cover planar_positive sectors (fun index : Fin 3 => index)
    (fun _ : Fin 2 => 1) (fun _ => by decide) joined (by decide) 0
    (Permutation.ofFn_mem (fun index : Fin 3 => index) 0) initial_inside
    (fun index _ inside => initial_unique index inside)

/-- The same-form identity isometry preserves both original corner caches. -/
private def planarChange (occurrence : Corner Surface.Annulus.owner) :
    Sector.Isometry ((realization.face occurrence.face).sector occurrence.position) (planarSector occurrence) := by
  apply Sector.Isometry.ofScaled (inputs_form occurrence.face) 1 1 (by decide) (by decide)
  · exact (cast_rays (inputs_form occurrence.face) _).1.trans
      (by apply Point.ext <;> exact (Purelib.Data.Rat.Fraction.one_mul _).symm)
  · exact (cast_rays (inputs_form occurrence.face) _).2.trans
      (by apply Point.ext <;> exact (Purelib.Data.Rat.Fraction.one_mul _).symm)

/-- The planar sector reads the same original corner through its saved common-parameter map. -/
private theorem common_reading (occurrence : Corner Surface.Annulus.owner) :
    (planarSector occurrence).lifted planar_positive = common.corner occurrence := by
  let targetMap := Purelib.Algebra.Quadratic.Pair.ParameterMap.identity (1 : Rational) (by decide)
  have original := (planarChange occurrence).lifted_common
    (realization.face occurrence.face).positive planar_positive common.positive
    (common.maps.get occurrence.face) targetMap (common.factor_positive occurrence.face)
    (by change (0 : Rational) < 1; decide)
  have identity := Lifted.transport_identity 1 (by decide) common.positive
    ((planarSector occurrence).lifted planar_positive)
  exact identity.symm.trans (original.trans (congrArg
    (Lifted.transport (common.maps.get occurrence.face) (common.factor_positive occurrence.face) common.positive)
    ((realization.face occurrence.face).sector_lifted occurrence.position)))

/-- The positive fan view and the original stored open link retain the same three occurrences in opposite order. -/
private theorem original_word : (List.ofFn occurrences).reverse = (Surface.Annulus.orders 3).corners := by rfl

/-- The saved CommonParameter word is exactly the finite sum of the same planar cached sectors. -/
private theorem word_reading : Lifted.sum common.positive common.corner (Surface.Annulus.orders 3).corners =
    Lifted.sum planar_positive.2 (fun index => (sectors index).lifted planar_positive)
      (List.ofFn (fun index : Fin 3 => index)) := by
  rewrite [← original_word, Lifted.sum_reverse]
  change Lifted.sum common.positive (fun index => common.corner (occurrences index))
    (List.ofFn (fun index : Fin 3 => index)) = _
  exact Lifted.sum_congr common.positive _ _ _ (fun index _ => (common_reading (occurrences index)).symm)

/-- The original open endpoint retains its actual north-to-east Gram direction. -/
private def endpoint : Direction 1 := euclidean.direction planar_positive
  (sectors 0).corner.left (sectors 2).corner.right
    (sectors 0).corner.vectors_nonzero.1 (sectors 2).corner.vectors_nonzero.2

/-- Both original endpoint rays give the downward normalized relative direction, including its reflex branch. -/
private theorem endpoint_value : endpoint.value = ⟨0, -1⟩ := by
  change Direction.normalizedPair (euclidean.turn (sectors 0).corner.left (sectors 2).corner.right) = _
  rewrite [left_rays, right_rays]
  apply Purelib.Algebra.Quadratic.Pair.ext <;> decide

/-- The original first inner boundary opens through three quarters with no complete extra turn.

The word is the original stored open link. The actual endpoint direction
and winding are derived from its proper cached sectors and independent
initial-cut ownership, without a global Euler or balance equation.
-/
private theorem opening_readback :
    (Lifted.sum common.positive common.corner (Surface.Annulus.orders 3).corners).direction.value = ⟨0, -1⟩ ∧
      (Lifted.sum common.positive common.corner (Surface.Annulus.orders 3).corners).winding = 0 := by
  have actual := word_reading.trans opening
  change _ = Lifted.compose (Lifted.positiveTurn planar_positive.2 endpoint)
    (Lifted.integerTurns planar_positive.2 (if Direction.Before Direction.one endpoint then 0 else 1)) at actual
  let south : Direction 1 := Direction.ofPair ⟨0, -1⟩ (by decide)
  have same : endpoint = south := Direction.ext (endpoint_value.trans (by decide))
  rewrite [same] at actual
  constructor
  · exact (congrArg (fun value : Lifted 1 => value.direction.value) actual).trans (by decide)
  · exact (congrArg (fun value : Lifted 1 => value.winding) actual).trans (by decide)

/-- The genuine reflex opening has a negative exterior quarter, retaining its signed complete-turn coordinate. -/
private theorem exterior_readback :
    let opening := Lifted.sum common.positive common.corner (Surface.Annulus.orders 3).corners
    (Lifted.compose (Lifted.halfTurn common.positive) opening.inverse).direction.value = ⟨0, -1⟩ ∧
      (Lifted.compose (Lifted.halfTurn common.positive) opening.inverse).winding = -1 := by
  let opening := Lifted.sum common.positive common.corner (Surface.Annulus.orders 3).corners
  let south : Direction 1 := Direction.ofPair ⟨0, -1⟩ (by decide)
  have same : opening = Lifted.positiveTurn common.positive south := by
    apply Lifted.ext
    · exact Direction.ext (opening_readback.1.trans (by decide))
    · exact opening_readback.2
  change (Lifted.compose (Lifted.halfTurn common.positive) opening.inverse).direction.value = _ ∧ _
  rewrite [same]
  constructor <;> decide

/-- The actual stored corner area reads its original triangle determinant. -/
private theorem area_original (index : Fin 3) : (sectors index).corner.turn.im =
    positionDeterminant (displacement (sectors index).base (sectors index).first)
      (displacement (sectors index).base (sectors index).last) :=
  congrArg (fun pair => pair.im) (sectors index).corner.turn_readback

/-- Original weak corner gates produce a genuine positive short ray in the same original triangle.

The Cramer rates and budget are computed from the old corner rays and
area. The same sample is admitted to the old cell; zero directions and
both original boundary axes remain included.
-/
private theorem weak_sample (index : Fin 3) (direction : Point Rational)
    (gates : 0 ≤ positionDeterminant (sectors index).corner.left direction ∧
      0 ≤ positionDeterminant direction (sectors index).corner.right) :
    let rates := LiesOnTriangle.cornerCoordinates (sectors index).corner.left
      (sectors index).corner.right direction (sectors index).corner.turn.im
    let time := LiesOnTriangle.rayBudget rates
    let sample : Point Rational := ⟨(sectors index).base.x + time * direction.x,
      (sectors index).base.y + time * direction.y⟩
    0 < time ∧ LiesOnTriangle sample (sectors index).first (sectors index).last (sectors index).base := by
  let rates := LiesOnTriangle.cornerCoordinates (sectors index).corner.left
    (sectors index).corner.right direction (sectors index).corner.turn.im
  have nonnegative := LiesOnTriangle.cornerCoordinates_nonnegative _ _ direction _
    (sectors index).corner.oriented rates rfl gates
  have positive := LiesOnTriangle.rayBudget_positive rates nonnegative
  have coordinatesOriginal : rates = LiesOnTriangle.cornerCoordinates
      (displacement (sectors index).base (sectors index).first)
      (displacement (sectors index).base (sectors index).last) direction (sectors index).corner.turn.im := by
    change LiesOnTriangle.cornerCoordinates _ _ _ _ = _
    rewrite [(sectors index).corner.left_eq, (sectors index).corner.right_eq]
    rfl
  have actualGates := gates
  rewrite [(sectors index).corner.left_eq, (sectors index).corner.right_eq] at actualGates
  exact ⟨positive, LiesOnTriangle.corner_ray_contains _ _ _ direction _
    (sectors index).corner.oriented (area_original index) rates coordinatesOriginal _ positive.le
    (Basic.le_refl _) actualGates _ rfl⟩

/-- Strict actual corner gates adopt the same original short sample in the positive barycentric owner. -/
private def strict_sample (index : Fin 3) (direction : Point Rational)
    (gates : 0 < positionDeterminant (sectors index).corner.left direction ∧
      0 < positionDeterminant direction (sectors index).corner.right) :
    InteriorPoint (sectors index).first (sectors index).last (sectors index).base := by
  let rates := LiesOnTriangle.cornerCoordinates (sectors index).corner.left
    (sectors index).corner.right direction (sectors index).corner.turn.im
  let time := LiesOnTriangle.rayBudget rates
  let sample : Point Rational := ⟨(sectors index).base.x + time * direction.x,
    (sectors index).base.y + time * direction.y⟩
  have nonnegative := LiesOnTriangle.cornerCoordinates_nonnegative _ _ direction _
    (sectors index).corner.oriented rates rfl ⟨gates.1.le, gates.2.le⟩
  have positive := LiesOnTriangle.rayBudget_positive rates nonnegative
  have coordinatesOriginal : rates = LiesOnTriangle.cornerCoordinates
      (displacement (sectors index).base (sectors index).first)
      (displacement (sectors index).base (sectors index).last) direction (sectors index).corner.turn.im := by
    change LiesOnTriangle.cornerCoordinates _ _ _ _ = _
    rewrite [(sectors index).corner.left_eq, (sectors index).corner.right_eq]
    rfl
  have actualGates := gates
  rewrite [(sectors index).corner.left_eq, (sectors index).corner.right_eq] at actualGates
  exact InteriorPoint.ofCornerRay _ _ _ direction _ (sectors index).corner.oriented
    (area_original index) rates coordinatesOriginal time positive (Basic.le_refl _)
    actualGates sample rfl

/-- The strict view retains the exact original computed ray sample and its original positive step. -/
private theorem strict_sample_point (index : Fin 3) (direction : Point Rational)
    (gates : 0 < positionDeterminant (sectors index).corner.left direction ∧
      0 < positionDeterminant direction (sectors index).corner.right) :
    let rates := LiesOnTriangle.cornerCoordinates (sectors index).corner.left
      (sectors index).corner.right direction (sectors index).corner.turn.im
    let time := LiesOnTriangle.rayBudget rates
    (strict_sample index direction gates).point =
      ⟨(sectors index).base.x + time * direction.x, (sectors index).base.y + time * direction.y⟩ := by
  dsimp only [strict_sample]
  apply InteriorPoint.ofCornerRay_point

/-- The final terminal tangent is physically admitted to its original cell while angular ownership excludes it. -/
private theorem terminal_sample :
    let direction := (sectors 2).corner.right
    let rates := LiesOnTriangle.cornerCoordinates (sectors 2).corner.left direction direction
      (sectors 2).corner.turn.im
    let time := LiesOnTriangle.rayBudget rates
    let sample : Point Rational := ⟨(sectors 2).base.x + time * direction.x,
      (sectors 2).base.y + time * direction.y⟩
    (0 < time ∧ LiesOnTriangle sample (sectors 2).first (sectors 2).last (sectors 2).base) ∧
      ¬ (sectors 2).Contains direction := by
  refine ⟨weak_sample 2 (sectors 2).corner.right ?_, Plane.Sector.terminal_excluded _ _⟩
  rewrite [left_rays, right_rays]
  constructor <;> decide

end InnerBoundary

end TestPurelib.Geometry.Annulus

namespace TestPurelib.Geometry.Annulus.InnerBoundary.Pointwise

open TestPurelib.Topology
open Purelib.Geometry
open Purelib.Algebra
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Fin
open Purelib.Data.List

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- The exact nominal vertex-corner view adopts the original sector cache using its three point readbacks. -/
private def originalCorner (index : Fin 3) :
    FaceData.VertexCorner (inputs (occurrences index).face) (inputs (occurrences index).face).form
      (occurrences index).position :=
  let face := realization.face (occurrences index).face
  let fields := face.sector_points (occurrences index).position
  (face.sector (occurrences index).position).corner.reindex
    ((inputs (occurrences index).face).points (occurrences index).position)
    ((inputs (occurrences index).face).points
      (Corner.nextPosition (occurrences index).position))
    ((inputs (occurrences index).face).points
      (Corner.previousPosition (occurrences index).position))
    fields.1.symm fields.2.1.symm fields.2.2.symm

/-- Reindexing adopts both original vector pointers and the same original metric pair. -/
private theorem originalCorner_fields (index : Fin 3) :
    (originalCorner index).left =
        ((realization.face (occurrences index).face).sector (occurrences index).position).corner.left ∧
      (originalCorner index).right =
        ((realization.face (occurrences index).face).sector (occurrences index).position).corner.right ∧
      (originalCorner index).turn =
        ((realization.face (occurrences index).face).sector (occurrences index).position).corner.turn :=
  ⟨rfl, rfl, rfl⟩

/-- A retained pointwise corner keeps its exact original annulus face and corner position. -/
private abbrev Corners (form : Gram Rational) := DependentVector (fun index : Fin 3 =>
  FaceData.VertexCorner (inputs (occurrences index).face) form (occurrences index).position)

/-- Compute the three new pointwise turns from the same original admitted annulus corner caches. -/
private def pointwiseCorners (form : Gram Rational) : Corners form := DependentVector.ofFn fun index =>
  Metric.Corner.reform form (originalCorner index)

/-- The complete pointwise factory retains the original occurrences and performs one finite materialization. -/
private theorem pointwiseCorners_factory (form : Gram Rational) : pointwiseCorners form =
    DependentVector.ofFn (fun index => Metric.Corner.reform form (originalCorner index)) := by rfl

/-- Each stored entry is the same original corner with only its metric-pair reading changed. -/
private theorem pointwiseCorners_original (form : Gram Rational) (index : Fin 3) :
    (pointwiseCorners form).get index = Metric.Corner.reform form (originalCorner index) :=
  DependentVector.ofFn_get _ index

/-- Read a stored pointwise corner through the existing geometric sector view. -/
private def view {form : Gram Rational} (saved : Corners form) (index : Fin 3) : Sector form :=
  Sector.ofCorner (saved.get index)

variable {form : Gram Rational} (positive : form.Positive) (saved : Corners form)
  (savedOriginal : saved = pointwiseCorners form)

include savedOriginal in
/-- Both pointwise vectors are the original retained planar rays, independently of the old face metric. -/
private theorem rays (index : Fin 3) :
    (view saved index).corner.left = (sectors index).corner.left ∧
      (view saved index).corner.right = (sectors index).corner.right := by
  have entry := congrArg (fun values : Corners form => values.get index) savedOriginal
  have original := entry.trans (pointwiseCorners_original form index)
  have same := cast_rays (inputs_form (occurrences index).face)
    ((realization.face (occurrences index).face).sector (occurrences index).position)
  exact ⟨((congrArg Metric.Corner.left original).trans (Metric.Corner.reform_fields form _).1).trans
      ((originalCorner_fields index).1.trans same.1.symm),
    ((congrArg Metric.Corner.right original).trans (Metric.Corner.reform_fields form _).2.1).trans
      ((originalCorner_fields index).2.1.trans same.2.symm)⟩

/-- All three nominal corner views keep the same actual inner-boundary physical vertex. -/
private theorem center (index : Fin 3) : (view saved index).base = positions 3 := by
  change (inputs (occurrences index).face).points (occurrences index).position = positions 3
  rcases Cases.three index with index | index | index <;> cases index
  all_goals decide

include savedOriginal in
/-- Reformation preserves every original half-open cone test, including both actual endpoint conventions. -/
private theorem contains_original (index : Fin 3) (vector : Point Rational) :
    (view saved index).Contains vector ↔ (sectors index).Contains vector := by
  have same := rays saved savedOriginal index
  constructor
  · intro inside
    change 0 ≤ positionDeterminant (view saved index).corner.left vector ∧
      0 < positionDeterminant vector (view saved index).corner.right at inside
    rewrite [same.1, same.2] at inside
    exact inside
  · intro inside
    change 0 ≤ positionDeterminant (view saved index).corner.left vector ∧
      0 < positionDeterminant vector (view saved index).corner.right
    rewrite [same.1, same.2]
    exact inside

include savedOriginal in
/-- The two true open seams retain their original positive unit factors, with no terminal closing edge. -/
private theorem pointwise_joined (index : Fin 2) :
    (view saved index.succ).corner.left = Plane.Point.Vector.scale 1 (view saved index.castSucc).corner.right :=
  (rays saved savedOriginal index.succ).1.trans ((joined index).trans
    (congrArg (Plane.Point.Vector.scale 1) (rays saved savedOriginal index.castSucc).2.symm))

include savedOriginal in
/-- The original included initial cut is still owned by its same first sector. -/
private theorem pointwise_initial : (view saved 0).Contains (view saved 0).corner.left := by
  apply (contains_original saved savedOriginal 0 _).mpr
  rewrite [(rays saved savedOriginal 0).1]
  exact initial_inside

include savedOriginal in
/-- Independent original gate exclusions retain unique initial-cut ownership in the new metric views. -/
private theorem pointwise_unique (index : Fin 3)
    (inside : (view saved index).Contains (view saved 0).corner.left) : index = 0 := by
  have original := (contains_original saved savedOriginal index _).mp inside
  rewrite [(rays saved savedOriginal 0).1] at original
  exact initial_unique index original

/-- The actual endpoint direction is measured in the supplied pointwise metric and keeps both original rays. -/
private def pointwiseEndpoint : Direction form.determinant := form.direction positive
  (view saved 0).corner.left (view saved 2).corner.right
    (view saved 0).corner.vectors_nonzero.1 (view saved 2).corner.vectors_nonzero.2

include savedOriginal in
/-- Genuine open geometry derives its full pointwise opening and actual endpoint carry. -/
private theorem pointwise_opening :
    Lifted.sum positive.2 (fun index => (view saved index).lifted positive)
      (List.ofFn (fun index : Fin 3 => index)) =
        Lifted.compose (Lifted.positiveTurn positive.2 (pointwiseEndpoint positive saved))
          (Lifted.integerTurns positive.2
            (if Direction.Before Direction.one (pointwiseEndpoint positive saved) then 0 else 1)) :=
  Sector.lifted_sum_open_of_cover positive (view saved) (fun index : Fin 3 => index)
    (fun _ : Fin 2 => 1) (fun _ => by decide) (pointwise_joined saved savedOriginal) (by decide) 0
    (Permutation.ofFn_mem (fun index : Fin 3 => index) 0) (pointwise_initial saved savedOriginal)
    (fun index _ inside => pointwise_unique saved savedOriginal index inside)

include savedOriginal in
/-- The true Gram-dependent reflex endpoint retains its actual off-diagonal coefficient. -/
private theorem endpoint_pair : (pointwiseEndpoint positive saved).value =
    Direction.normalizedPair (⟨form.matrix.b, -1⟩ : Pair Rational form.determinant) := by
  change Direction.normalizedPair (form.turn (view saved 0).corner.left (view saved 2).corner.right) = _
  rewrite [(rays saved savedOriginal 0).1, (rays saved savedOriginal 2).2, left_rays, right_rays]
  apply congrArg Direction.normalizedPair
  apply Pair.ext
  · change form.matrix.a * 0 * 1 + form.matrix.b * 0 * 0 +
      form.matrix.c * 1 * 1 + form.matrix.d * 1 * 0 = form.matrix.b
    have first : form.matrix.a * 0 * 1 = 0 :=
      (Fraction.Field.mul_one_direct _).trans (Fraction.Field.mul_zero_direct _)
    have second : form.matrix.b * 0 * 0 = 0 := Fraction.Field.mul_zero_direct _
    have third : form.matrix.c * 1 * 1 = form.matrix.b :=
      ((Fraction.Field.mul_one_direct _).trans (Fraction.Field.mul_one_direct _)).trans form.symmetric
    have last : form.matrix.d * 1 * 0 = 0 := Fraction.Field.mul_zero_direct _
    rewrite [first, second, third, last, Fraction.Field.zero_add (0 : Rational),
      Fraction.Field.zero_add form.matrix.b]
    exact (Fraction.Field.add_comm _ _).trans (Fraction.Field.zero_add _)
  · change (0 : Rational) * 0 - 1 * 1 = -1
    decide

include savedOriginal in
/-- The true relative endpoint remains strictly in the lower half for every admitted pointwise Gram form. -/
private theorem endpoint_lower : (pointwiseEndpoint positive saved).value.im < 0 := by
  let original : Pair Rational form.determinant := ⟨form.matrix.b, -1⟩
  have nonzero : original ≠ 0 := by
    intro zero
    have impossible := congrArg (fun pair : Pair Rational form.determinant => pair.im) zero
    exact (by decide : (-1 : Rational) ≠ 0) impossible
  have reciprocal := Fraction.Order.Field.inv_pos_direct (original.l1Norm_pos nonzero)
  have negative : (Direction.normalizedPair original).im < 0 :=
    Arithmetic.mul_neg_of_pos_of_neg_direct reciprocal (by change (-1 : Rational) < 0; decide)
  have same := congrArg (fun pair : Pair Rational form.determinant => pair.im)
    (endpoint_pair positive saved savedOriginal)
  exact same.symm ▸ negative

include savedOriginal in
/-- The actual noncoincident reflex endpoint has no extra complete-turn correction at the included start cut. -/
private theorem endpoint_after_cut : Direction.Before Direction.one (pointwiseEndpoint positive saved) := by
  apply (Direction.one_before_iff _).mpr
  intro identical
  have zero : (pointwiseEndpoint positive saved).value.im = 0 :=
    congrArg (fun direction : Direction form.determinant => direction.value.im) identical
  exact (endpoint_lower positive saved savedOriginal).ne zero

include savedOriginal in
/-- The pointwise open fan has exactly its genuine positive endpoint opening, retaining the reflex branch. -/
private theorem opening_exact :
    Lifted.sum positive.2 (fun index => (view saved index).lifted positive)
      (List.ofFn (fun index : Fin 3 => index)) = Lifted.positiveTurn positive.2 (pointwiseEndpoint positive saved) := by
  have original := pointwise_opening positive saved savedOriginal
  rewrite [ite_eq_left (endpoint_after_cut positive saved savedOriginal)] at original
  exact original.trans (Lifted.compose_zero positive.2 _)

include savedOriginal in
/-- The original reversed stored occurrence order preserves the same complete pointwise lift and zero winding. -/
private theorem stored_opening :
    (Lifted.sum positive.2 (fun index => (view saved index).lifted positive)
      (List.ofFn (fun index : Fin 3 => index)).reverse).direction = pointwiseEndpoint positive saved ∧
      (Lifted.sum positive.2 (fun index => (view saved index).lifted positive)
        (List.ofFn (fun index : Fin 3 => index)).reverse).winding = 0 := by
  have actual := (Lifted.sum_reverse positive.2 _ _).trans (opening_exact positive saved savedOriginal)
  exact ⟨congrArg (fun value : Lifted form.determinant => value.direction) actual,
    congrArg (fun value : Lifted form.determinant => value.winding) actual⟩

include savedOriginal in
/-- The genuine reflex endpoint retains a negative exterior lift through the original half-turn complement. -/
private theorem exterior_reading :
    let total := Lifted.sum positive.2 (fun index => (view saved index).lifted positive)
      (List.ofFn (fun index : Fin 3 => index)).reverse
    (Lifted.compose (Lifted.halfTurn positive.2) total.inverse).direction =
        (pointwiseEndpoint positive saved).conjugate.opposite ∧
      (Lifted.compose (Lifted.halfTurn positive.2) total.inverse).winding = -1 := by
  let endpoint := pointwiseEndpoint positive saved
  let product := endpoint.conjugate.opposite
  have lower : product.value.im < 0 := by
    change - -endpoint.value.im < 0
    rewrite [neg_neg]
    exact endpoint_lower positive saved savedOriginal
  have notUpper : ¬ product.Upper := fun upper => lower.not_ge (Direction.im_nonneg_of_upper product upper)
  have cross : Direction.cross product Direction.one.opposite = product.value.im := by
    change product.value.re * 0 - product.value.im * (-1) = product.value.im
    rewrite [Fraction.Field.mul_zero_direct, Ring.Multiplication.mul_neg, Fraction.Field.mul_one_direct]
    exact Ring.Normalization.sub_pf (neg_neg _) (Fraction.Field.zero_add _)
  have notBefore : ¬ Direction.Before product Direction.one.opposite := by
    intro ordered
    rcases ordered with crossing | same
    · exact notUpper crossing.1
    · have actual := same.2
      rewrite [cross] at actual
      exact lower.not_ge actual.le
  have before := Direction.branchCarry_of_before endpoint Direction.one
    (endpoint_after_cut positive saved savedOriginal)
  have after := Direction.branchCarry_of_not_before Direction.one.opposite product notBefore
  have multiplied : Direction.multiply positive.2 Direction.one.opposite endpoint.conjugate = product :=
    (Direction.multiply_opposite_left positive.2 Direction.one endpoint.conjugate).trans
      (congrArg Direction.opposite (Direction.one_multiply positive.2 endpoint.conjugate))
  have canonical := (Lifted.sum_reverse positive.2 _ _).trans (opening_exact positive saved savedOriginal)
  constructor
  · exact (congrArg (fun value : Lifted form.determinant =>
      (Lifted.compose (Lifted.halfTurn positive.2) value.inverse).direction) canonical).trans multiplied
  · apply (congrArg (fun value : Lifted form.determinant =>
      (Lifted.compose (Lifted.halfTurn positive.2) value.inverse).winding) canonical).trans
    change (0 : Int) + (-0 - Direction.branchCarry endpoint Direction.one) +
      Direction.branchCarry Direction.one.opposite
        (Direction.multiply positive.2 Direction.one.opposite endpoint.conjugate) = -1
    rewrite [multiplied, before, after]
    decide

/-- Same-form transport preserves all actual geometric point owners, as well as the old cached rays. -/
private theorem cast_points {source target : Gram Rational} (same : source = target) (sector : Sector source) :
    (same ▸ sector : Sector target).base = sector.base ∧
      (same ▸ sector : Sector target).first = sector.first ∧
      (same ▸ sector : Sector target).last = sector.last := by
  cases same
  exact ⟨rfl, rfl, rfl⟩

/-- The pointwise bank is indexed by the same three original physical triangle vertices. -/
private theorem vertices (index : Fin 3) :
    (view saved index).base = (sectors index).base ∧
      (view saved index).first = (sectors index).first ∧
      (view saved index).last = (sectors index).last := by
  have original := (realization.face (occurrences index).face).sector_points (occurrences index).position
  have retained := cast_points (inputs_form (occurrences index).face)
    ((realization.face (occurrences index).face).sector (occurrences index).position)
  exact ⟨original.1.symm.trans retained.1.symm, original.2.1.symm.trans retained.2.1.symm,
    original.2.2.symm.trans retained.2.2.symm⟩

include savedOriginal in
/-- The original short terminal ray stays physically admitted while the angular terminal remains excluded.

The original coefficients, positive budget and sample point are retained.
Only the displayed triangle view changes its Gram form; the real physical
point and closed-cell membership witness remain unchanged.
-/
private theorem terminal_physical :
    let direction := (sectors 2).corner.right
    let rates := LiesOnTriangle.cornerCoordinates (sectors 2).corner.left direction direction
      (sectors 2).corner.turn.im
    let time := LiesOnTriangle.rayBudget rates
    let sample : Point Rational := ⟨(sectors 2).base.x + time * direction.x,
      (sectors 2).base.y + time * direction.y⟩
    (0 < time ∧ LiesOnTriangle sample (view saved 2).first (view saved 2).last (view saved 2).base) ∧
      ¬ (view saved 2).Contains direction := by
  have same := vertices saved 2
  refine ⟨?_, ?_⟩
  · refine ⟨terminal_sample.1.1, ?_⟩
    have region (sample : Point Rational) :
        LiesOnTriangle sample (view saved 2).first (view saved 2).last (view saved 2).base =
          LiesOnTriangle sample (sectors 2).first (sectors 2).last (sectors 2).base :=
      (congrArg₂ (fun first last => LiesOnTriangle sample first last (view saved 2).base)
        same.2.1 same.2.2).trans
          (congrArg (fun base => LiesOnTriangle sample (sectors 2).first (sectors 2).last base) same.1)
    exact Eq.mpr (region _) terminal_sample.1.2
  · intro inside
    exact terminal_sample.2 ((contains_original saved savedOriginal 2 _).mp inside)

/-- A genuine retained field datum gives the actual pointwise reflex fan at the original physical vertex.

The three missing metric turns are materialized once. The original open
link and its reversed positive order remain visible, and both endpoint
coordinates and the signed exterior reading use the actual vertex Gram.
-/
private theorem field_reading (metric : Field) (admitted : metric.Admitted (positions 3))
    (datum : Field.Differential metric (positions 3) admitted) :
    let actual := pointwiseCorners datum.form
    datum.form = metric.formAt (positions 3) ∧
      (∀ index : Fin 3, (view actual index).base = positions 3) ∧
      (List.ofFn occurrences).reverse = (Surface.Annulus.orders 3).corners ∧
      (pointwiseEndpoint datum.positive actual).value =
        Direction.normalizedPair (⟨datum.form.matrix.b, -1⟩ : Pair Rational datum.form.determinant) ∧
      let total := Lifted.sum datum.positive.2 (fun index => (view actual index).lifted datum.positive)
        (List.ofFn (fun index : Fin 3 => index)).reverse
      total.winding = 0 ∧
        (Lifted.compose (Lifted.halfTurn datum.positive.2) total.inverse).direction =
          (pointwiseEndpoint datum.positive actual).conjugate.opposite ∧
        (Lifted.compose (Lifted.halfTurn datum.positive.2) total.inverse).winding = -1 := by
  let actual := pointwiseCorners datum.form
  exact ⟨datum.form_eq, center actual, original_word, endpoint_pair datum.positive actual rfl,
    (stored_opening datum.positive actual rfl).2, exterior_reading datum.positive actual rfl⟩

end TestPurelib.Geometry.Annulus.InnerBoundary.Pointwise
