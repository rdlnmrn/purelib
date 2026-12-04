module

import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
public import Purelib.Topology.Surface.Triangulation.Link.Path
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.List.Path
import Purelib.Data.List.Map
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Geometry.Surfaces.Triangulation.Turning.Transport
import Purelib.Geometry.Plane.Metric.Direction
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex

/-!
# Original corner readings along actual seam transport

The same retained common-parameter bank reads metric directions in each
original chart. An actual seam preserves these readings on transported
vectors; changing from the target incoming ray to its outgoing ray contributes
the target's same cached corner turn.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation (Incidence VertexLink LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

namespace CommonParameter

/-- Read the original chart's actual two-vector metric direction in its same retained common parameter. -/
@[expose] def direction (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    (left right : Point Rational) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    Direction parameter :=
  Direction.transport (common.maps.get occurrence.face)
    ((inputs occurrence.face).form.direction (realization.face occurrence.face).positive
      left right leftNonzero rightNonzero)

/-- Read a nonzero original vector relative to the same corner's retained outgoing ray. -/
@[expose] def ray (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Direction parameter :=
  let face := realization.face occurrence.face
  common.direction occurrence (face.triangle.edgeVectorAt occurrence.position) vector
    (face.triangle.edgeVectorAt_nonzero occurrence.position) nonzero

/-- Equal original corner and vector inputs give the same reading with their respective retained certificates. -/
theorem ray_congr (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (corner_eq : first = last) {left right : Point Rational} (vector_eq : left = right)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    common.ray first left leftNonzero = common.ray last right rightNonzero := by
  cases corner_eq
  cases vector_eq
  rfl

/-- Equal actual vector inputs give the same reading with their respective retained nonzero certificates. -/
theorem direction_congr (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    {first second otherFirst otherSecond : Point Rational} (first_eq : first = otherFirst)
    (second_eq : second = otherSecond) (firstNonzero : first ≠ ⟨0, 0⟩) (secondNonzero : second ≠ ⟨0, 0⟩)
    (otherFirstNonzero : otherFirst ≠ ⟨0, 0⟩) (otherSecondNonzero : otherSecond ≠ ⟨0, 0⟩) :
    common.direction occurrence first second firstNonzero secondNonzero =
      common.direction occurrence otherFirst otherSecond otherFirstNonzero otherSecondNonzero := by
  cases first_eq
  cases second_eq
  rfl

/-- Equal original face indices preserve the actual direction reading of the same supplied nonzero vectors. -/
theorem direction_same_face (common : CommonParameter realization.bank parameter) (first last : Corner owner)
    (face_eq : first.face = last.face) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    common.direction first left right leftNonzero rightNonzero =
      common.direction last left right leftNonzero rightNonzero := by
  cases first
  cases last
  cases face_eq
  rfl

/-- The original cached corner lift projects to the actual direction between its same two retained rays. -/
theorem corner_direction (common : CommonParameter realization.bank parameter) (occurrence : Corner owner) :
    (common.corner occurrence).direction = common.direction occurrence
      ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
      ((realization.face occurrence.face).triangle.rightVectorAt occurrence.position)
      ((realization.face occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position)
      ((realization.face occurrence.face).triangle.rightVectorAt_nonzero occurrence.position) :=
  congrArg (Direction.transport (common.maps.get occurrence.face))
    (((realization.face occurrence.face).direction_eq occurrence.position).trans
      ((realization.face occurrence.face).triangle.directionAt_eq (realization.face occurrence.face).positive
        occurrence.position))

/-- Successive actual common-parameter directions compose on the same original three nonzero vectors. -/
theorem direction_compose (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    (first middle last : Point Rational) (firstNonzero : first ≠ ⟨0, 0⟩) (middleNonzero : middle ≠ ⟨0, 0⟩)
    (lastNonzero : last ≠ ⟨0, 0⟩) :
    Direction.multiply common.positive (common.direction occurrence first middle firstNonzero middleNonzero)
      (common.direction occurrence middle last middleNonzero lastNonzero) =
      common.direction occurrence first last firstNonzero lastNonzero :=
  (Direction.transport_multiply (common.maps.get occurrence.face) (realization.face occurrence.face).positive.2
    common.positive _ _).symm.trans (congrArg (Direction.transport (common.maps.get occurrence.face))
      ((inputs occurrence.face).form.direction_compose (realization.face occurrence.face).positive
        first middle last firstNonzero middleNonzero lastNonzero))

/-- The same original outgoing ray reads the included initial direction in the retained common parameter. -/
theorem ray_self (common : CommonParameter realization.bank parameter) (occurrence : Corner owner) :
    common.ray occurrence ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
      ((realization.face occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position) = Direction.one := by
  change Direction.transport (common.maps.get occurrence.face)
    ((inputs occurrence.face).form.direction (realization.face occurrence.face).positive
      ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
      ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position) _ _) = Direction.one
  exact (congrArg (Direction.transport (common.maps.get occurrence.face))
    ((inputs occurrence.face).form.direction_self (realization.face occurrence.face).positive _ _)).trans
      (Direction.transport_one _)

/-- An actual isometry whose parameter map agrees with the original face bank preserves common direction readings. -/
theorem direction_isometry (common : CommonParameter realization.bank parameter) (first last : Corner owner)
    (map : Matrix2.Invertible Rational)
    (isometry : Gram.Isometry (inputs first.face).form (inputs last.face).form map)
    (parameterMap_eq : isometry.parameterMap = common.between first.face last.face)
    (left right : Point Rational) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    common.direction last (transform map.matrix left) (transform map.matrix right)
      (Point.Vector.transform_nonzero map left leftNonzero) (Point.Vector.transform_nonzero map right rightNonzero) =
      common.direction first left right leftNonzero rightNonzero := by
  have transported := congrArg (Direction.transport (common.maps.get last.face))
    (isometry.direction (realization.face first.face).positive (realization.face last.face).positive
      left right leftNonzero rightNonzero)
  rewrite [parameterMap_eq, ← Direction.transport_compose, common.between_to_common] at transported
  exact transported

end CommonParameter

namespace Seam.Bank

/-- Actual transport across one original cell acquires the target's cached corner when read at its outgoing ray. -/
theorem ray_step (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray (targetCorner (surface := surface) cell reversed).next
        (transform (bank.map cell reversed).matrix vector)
        (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero) =
      Direction.multiply common.positive
        (common.corner (targetCorner (surface := surface) cell reversed).next).direction
        (common.ray (sourceCorner (surface := surface) cell reversed) vector nonzero) := by
  let source := sourceCorner (surface := surface) cell reversed
  let target := targetCorner (surface := surface) cell reversed
  let next := target.next
  let sourceFace := realization.face source.face
  let targetFace := realization.face target.face
  have incoming : transform (bank.map cell reversed).matrix
      (sourceFace.triangle.edgeVectorAt source.position) = targetFace.triangle.rightVectorAt next.position :=
    (bank.edge_readback cell reversed).trans (targetFace.next_rightVector target.position).symm
  have transported := common.direction_isometry source next (bank.map cell reversed)
    (bank.isometry cell reversed) (bank.parameterMap_eq cell reversed)
    (sourceFace.triangle.edgeVectorAt source.position) vector
    (sourceFace.triangle.edgeVectorAt_nonzero source.position) nonzero
  have nextReading := common.direction_compose next
    (targetFace.triangle.edgeVectorAt next.position) (targetFace.triangle.rightVectorAt next.position)
    (transform (bank.map cell reversed).matrix vector)
    (targetFace.triangle.edgeVectorAt_nonzero next.position) (targetFace.triangle.rightVectorAt_nonzero next.position)
    (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero)
  have moved : common.direction next (targetFace.triangle.rightVectorAt next.position)
      (transform (bank.map cell reversed).matrix vector) (targetFace.triangle.rightVectorAt_nonzero next.position)
      (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero) = common.ray source vector nonzero := by
    exact (common.direction_congr next incoming rfl
      (Point.Vector.transform_nonzero (bank.map cell reversed) _
        (sourceFace.triangle.edgeVectorAt_nonzero source.position))
      (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero)
      (targetFace.triangle.rightVectorAt_nonzero next.position)
      (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero)).symm.trans transported
  have angle : (common.corner next).direction = common.direction next
      (targetFace.triangle.edgeVectorAt next.position) (targetFace.triangle.rightVectorAt next.position)
      (targetFace.triangle.edgeVectorAt_nonzero next.position)
      (targetFace.triangle.rightVectorAt_nonzero next.position) :=
    common.corner_direction next
  exact nextReading.symm.trans (congrArg₂ (Direction.multiply common.positive) angle.symm moved)

end Seam.Bank

namespace Seam.Word

/-- Adopt an actual original successor cell as a one-cell word on its same original face endpoints. -/
@[expose] def ofCrossing {first next : Corner owner} (crossing : Incidence.Crossing surface.incidence first next) :
    Word common first.face next.face :=
  (Word.cons crossing.cell crossing.reversed (Word.nil _)).cast
    (congrArg Corner.face crossing.source_eq) (congrArg Corner.face crossing.target_eq)

/-- A retained original successor word reads its exact bounded cell and original orientation. -/
theorem ofCrossing_crossings {first next : Corner owner} (crossing : Incidence.Crossing surface.incidence first next) :
    (ofCrossing (common := common) crossing).crossings = [(crossing.cell, crossing.reversed)] := by
  dsimp only [ofCrossing]
  rewrite (config := {transparency := .default}) [Word.cast_crossings]
  rfl

/-- Read the ordered original cells of the same retained corner path as an endpoint-indexed seam word. -/
@[expose] def ofPath : {first last : Corner owner} → Incidence.Path surface.incidence first last →
    Word common first.face last.face
  | _, _, .nil corner => .nil corner.face
  | _, _, .cons crossing tail => (ofCrossing crossing).append (ofPath tail)

/-- The seam-word view retains each actual original corner-path crossing with its same bounded cell and orientation. -/
theorem ofPath_crossings {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :
    (ofPath (common := common) path).crossings = path.crossings := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained =>
    change ((ofCrossing crossing).append (ofPath tail)).crossings = _
    rewrite [Word.crossings_append, retained]
    dsimp only [ofCrossing]
    rewrite (config := {transparency := .default}) [Word.cast_crossings]
    rfl

/-- Concatenating the same original corner paths preserves their actual typed seam words. -/
theorem ofPath_append {first middle last : Corner owner} (left : Incidence.Path surface.incidence first middle)
    (right : Incidence.Path surface.incidence middle last) :
    ofPath (common := common) (left.append right) = (ofPath left).append (ofPath right) := by
  apply Word.ext_crossings
  exact (ofPath_crossings (left.append right)).trans ((Incidence.Path.crossings_append left right).trans
    ((congrArg₂ (fun left right : List (Fin owner.internalEdges.length × Bool) => left ++ right)
      (ofPath_crossings left).symm (ofPath_crossings right).symm).trans
      (Word.crossings_append (ofPath left) (ofPath right)).symm))

end Seam.Word

namespace CommonParameter

/-- The actual closing step rotates the same original corner order without changing its signed sum. -/
theorem closedPath_sum (common : CommonParameter realization.bank parameter) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    Lifted.sum common.positive common.corner (link.closedPath closed).targets =
      Lifted.sum common.positive common.corner order.corners := by
  rewrite [link.closedPath_targets closed, Lifted.sum_append, Lifted.sum_singleton]
  have original := congrArg (Lifted.sum common.positive common.corner) link.corners_eq_first_cons_tail
  exact (Lifted.compose_comm _ _).trans original.symm

end CommonParameter

namespace Seam.Transport

/-- Retain the same cached crossing matrix at the actual original source and successor face indices. -/
@[expose] def ofCrossing (bank : Bank common) {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) : Transport bank (Word.ofCrossing crossing) :=
  (Transport.crossing bank crossing.cell crossing.reversed).cast bank
    (congrArg Corner.face crossing.source_eq) (congrArg Corner.face crossing.target_eq)

/-- Adopting a certified original successor step keeps its actual retained matrix cache. -/
theorem ofCrossing_map (bank : Bank common) {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) :
    (ofCrossing bank crossing).map = bank.map crossing.cell crossing.reversed :=
  cast_map bank _ _ _

/-- Construct transport along the actual original corner path using only retained crossing and tail products. -/
@[expose] def ofPath (bank : Bank common) : {first last : Corner owner} →
    (path : Incidence.Path surface.incidence first last) → Transport bank (Word.ofPath path)
  | _, _, .nil corner => empty bank corner.face
  | _, _, .cons crossing tail =>
      let retained := ofPath bank tail
      (ofCrossing bank crossing).append bank retained

/-- Reading one original successor crossing adds the same target corner's cached direction. -/
theorem ray_ofCrossing (bank : Bank common) {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray next (transform (ofCrossing bank crossing).map.matrix vector)
      (Point.Vector.transform_nonzero (ofCrossing bank crossing).map vector nonzero) =
      Direction.multiply common.positive (common.corner next).direction (common.ray first vector nonzero) := by
  have moved := congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector)
    (ofCrossing_map bank crossing)
  have reading := common.ray_congr crossing.target_eq.symm moved
    (Point.Vector.transform_nonzero (ofCrossing bank crossing).map vector nonzero)
    (Point.Vector.transform_nonzero (bank.map crossing.cell crossing.reversed) vector nonzero)
  have sourceReading := common.ray_congr crossing.source_eq rfl nonzero nonzero
  have targetAngle := congrArg (fun corner => (common.corner corner).direction) crossing.target_eq
  exact reading.trans ((bank.ray_step crossing.cell crossing.reversed vector nonzero).trans
    (congrArg₂ (Direction.multiply common.positive) targetAngle sourceReading))

/-- The actual original path transport reads as its same ordered target-corner sum followed by the source reading. -/
theorem ray_ofPath (bank : Bank common) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray last (transform (ofPath bank path).map.matrix vector)
      (Point.Vector.transform_nonzero (ofPath bank path).map vector nonzero) =
      Direction.multiply common.positive (Lifted.sum common.positive common.corner path.targets).direction
        (common.ray first vector nonzero) := by
  induction path generalizing vector with
  | nil corner =>
      change common.ray corner (transform (Matrix2.identity : Matrix2 Rational) vector) _ =
        Direction.multiply common.positive Direction.one (common.ray corner vector nonzero)
      exact (common.ray_congr rfl (Point.Vector.transform_identity vector) _ nonzero).trans
        (Direction.one_multiply common.positive _).symm
  | @cons source next target crossing tail retained =>
      let step := ofCrossing bank crossing
      let rest := ofPath bank tail
      have reading := retained (transform step.map.matrix vector)
        (Point.Vector.transform_nonzero step.map vector nonzero)
      have stepReading := ray_ofCrossing bank crossing vector nonzero
      change common.ray _ (transform (Matrix2.mul rest.map.matrix step.map.matrix) vector) _ = _
      have moved := Point.Vector.transform_mul rest.map.matrix step.map.matrix vector
      have initial := common.ray_congr (first := target) (last := target) rfl moved
        (Point.Vector.transform_nonzero (Matrix2.Invertible.mul rest.map step.map) vector nonzero)
        (Point.Vector.transform_nonzero rest.map (transform step.map.matrix vector)
          (Point.Vector.transform_nonzero step.map vector nonzero))
      have composed := reading.trans (congrArg
        (Direction.multiply common.positive (Lifted.sum common.positive common.corner tail.targets).direction)
        stepReading)
      exact initial.trans (composed.trans ((Direction.multiply_assoc common.positive _ _ _).symm.trans
        (congrArg (fun value => Direction.multiply common.positive value (common.ray source vector nonzero))
          (Direction.multiply_comm common.positive _ _))))

/-- The actual closed original link transport reads the projected sum of its same original incident corners. -/
theorem closedPath_direction (bank : Bank common) {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    common.ray link.first
      (transform (ofPath bank (link.closedPath closed)).map.matrix
        ((realization.face link.first.face).triangle.edgeVectorAt link.first.position))
      (Point.Vector.transform_nonzero (ofPath bank (link.closedPath closed)).map _
        ((realization.face link.first.face).triangle.edgeVectorAt_nonzero link.first.position)) =
      (Lifted.sum common.positive common.corner order.corners).direction := by
  have original := ray_ofPath bank (link.closedPath closed)
    ((realization.face link.first.face).triangle.edgeVectorAt link.first.position)
    ((realization.face link.first.face).triangle.edgeVectorAt_nonzero link.first.position)
  rewrite [common.closedPath_sum link closed, common.ray_self] at original
  exact original.trans (Direction.multiply_one common.positive _)

/-- The inverse actual closed-link matrix reads the inverse of the original cached corner sum's direction. -/
theorem closedPath_inverse_direction (bank : Bank common) {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    common.ray link.first
      (transform (ofPath bank (link.closedPath closed)).map.inverse.matrix
        ((realization.face link.first.face).triangle.edgeVectorAt link.first.position))
      (Point.Vector.transform_nonzero (ofPath bank (link.closedPath closed)).map.inverse _
        ((realization.face link.first.face).triangle.edgeVectorAt_nonzero link.first.position)) =
      (Lifted.sum common.positive common.corner order.corners).inverse.direction := by
  let retained := ofPath bank (link.closedPath closed)
  let vector := (realization.face link.first.face).triangle.edgeVectorAt link.first.position
  have nonzero := (realization.face link.first.face).triangle.edgeVectorAt_nonzero link.first.position
  have reading := ray_ofPath bank (link.closedPath closed) (transform retained.map.inverse.matrix vector)
    (Point.Vector.transform_nonzero retained.map.inverse vector nonzero)
  have recovered := common.ray_congr (first := link.first) (last := link.first) rfl
    (Point.Vector.transform_after_inverse retained.map vector)
    (Point.Vector.transform_nonzero retained.map (transform retained.map.inverse.matrix vector)
      (Point.Vector.transform_nonzero retained.map.inverse vector nonzero)) nonzero
  have initial : common.ray link.first vector nonzero = Direction.one := common.ray_self link.first
  have balance := reading.symm.trans (recovered.trans initial)
  rewrite [common.closedPath_sum link closed] at balance
  exact Direction.multiply_left_cancel common.positive
    (Lifted.sum common.positive common.corner order.corners).direction _ _
    (balance.trans (Direction.multiply_conjugate common.positive _).symm)

/-- The inverse original vertex-link holonomy projects to its actual evaluated interior defect.

The direction equality fixes the transport convention. The signed defect
still retains the complete original corner sum and its integer winding;
projected matrix equality alone does not determine that integer.
-/
theorem defect_direction (bank : Bank common) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    common.ray (surface.links vertex).first
      (transform (ofPath bank ((surface.links vertex).closedPath closed)).map.inverse.matrix
        ((realization.face (surface.links vertex).first.face).triangle.edgeVectorAt
          (surface.links vertex).first.position))
      (Point.Vector.transform_nonzero (ofPath bank ((surface.links vertex).closedPath closed)).map.inverse _
        ((realization.face (surface.links vertex).first.face).triangle.edgeVectorAt_nonzero
          (surface.links vertex).first.position)) =
      ((Expression.interiorDefect (orders := orders) vertex).evaluate common).direction := by
  have original := closedPath_inverse_direction bank (surface.links vertex) closed
  rewrite [Expression.evaluate_interiorDefect]
  exact original.trans (Direction.one_multiply common.positive _).symm

end Seam.Transport

open Purelib.Data.Vector (DependentVector)

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index =>
    Gram.Isometry (inputs index).form (chartInputs index).form (matrices index)}
  {shifts : VectorData (Point Rational) faceCount}

namespace CommonParameter

/-- Actual chart vectors have the same normalized direction in their retained inverse-chart common coordinates.

Both vectors are transformed by the supplied original face isometry.
Its genuine parameter-map reading is returned through that same inverse
map before the retained source common map is applied; no cut or path
winding is inferred from the isometry alone.
-/
theorem direction_rechart (common : CommonParameter realization.bank parameter)
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (occurrence : Corner owner) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    (common.rechart comparison).direction occurrence
        (transform (matrices occurrence.face).matrix left)
        (transform (matrices occurrence.face).matrix right)
        (Point.Vector.transform_nonzero (matrices occurrence.face) left leftNonzero)
        (Point.Vector.transform_nonzero (matrices occurrence.face) right rightNonzero) =
      common.direction occurrence left right leftNonzero rightNonzero := by
  dsimp only [direction]
  rewrite [common.rechart_map comparison occurrence.face,
    (changes.get occurrence.face).direction (realization.face occurrence.face).positive
      (comparison.realization.face occurrence.face).positive left right leftNonzero rightNonzero,
    Direction.transport_compose, Direction.transport_inverse]
  rfl

/-- The actual retained outgoing chart axis gives the same full common-coordinate ray after chart transport.

The target axis is read from its supplied face cache and identified with
the genuine image of the original axis. The normalized reading therefore
uses the same parameter, reference ray and cut convention on both sides.
-/
theorem ray_rechart (common : CommonParameter realization.bank parameter)
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (occurrence : Corner owner) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (common.rechart comparison).ray occurrence (transform (matrices occurrence.face).matrix vector)
        (Point.Vector.transform_nonzero (matrices occurrence.face) vector nonzero) =
      common.ray occurrence vector nonzero := by
  let axis := (realization.face occurrence.face).triangle.edgeVectorAt occurrence.position
  have axisNonzero := (realization.face occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position
  have original := common.direction_rechart comparison occurrence axis vector axisNonzero nonzero
  have targetAxis := comparison.face_edgeVector occurrence.face occurrence.position
  exact ((common.rechart comparison).direction_congr occurrence targetAxis rfl
    ((comparison.realization.face occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position)
    (Point.Vector.transform_nonzero (matrices occurrence.face) vector nonzero)
    (Point.Vector.transform_nonzero (matrices occurrence.face) axis axisNonzero)
    (Point.Vector.transform_nonzero (matrices occurrence.face) vector nonzero)).trans original

end CommonParameter

namespace Seam.Transport

/-- The two supplied actual word products send the same chart vector to genuinely corresponding target vectors.

Both whole matrix caches are retained. Their derived signed-word chart
conjugation cancels the original source chart inverse against the same
actual transformed input vector; no path observation is constructed.
-/
theorem rechart_vector (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Seam.Bank common) (targetBank : Seam.Bank (common.rechart comparison))
    {first last : Fin faceCount} {word : Seam.Word common first last}
    (source : Seam.Transport sourceBank word)
    (target : Seam.Transport targetBank (word.rechart comparison)) (vector : Point Rational) :
    transform target.map.matrix (transform (matrices first).matrix vector) =
      transform (matrices last).matrix (transform source.map.matrix vector) := by
  rewrite [rechart_map comparison sourceBank targetBank source target]
  dsimp only [Matrix2.Invertible.mul]
  rewrite [Point.Vector.transform_mul, Point.Vector.transform_mul, Point.Vector.transform_inverse_after]
  rfl

end Seam.Transport

namespace Seam.Word

/-- Recharting retains the same actual successor crossing and its original endpoint transports. -/
theorem rechart_ofCrossing (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first next : Corner owner} (crossing : Incidence.Crossing surface.incidence first next) :
    (ofCrossing (common := common) crossing).rechart comparison =
      ofCrossing (common := common.rechart comparison) crossing := by
  let face := (targetCorner (surface := surface) crossing.cell crossing.reversed).face
  let word : Word common (sourceCorner (surface := surface) crossing.cell crossing.reversed).face face :=
    .cons crossing.cell crossing.reversed (.nil face)
  have first_eq : (sourceCorner (surface := surface) crossing.cell crossing.reversed).face = first.face :=
    congrArg Corner.face crossing.source_eq
  have targetFace := congrArg Corner.face crossing.target_eq
  have last_eq : face = next.face := targetFace
  have body := (rechart_cons comparison crossing.cell crossing.reversed (Word.nil (common := common) face)).trans
    (congrArg (Word.cons crossing.cell crossing.reversed) (rechart_nil comparison face))
  exact (rechart_cast comparison first_eq last_eq word).trans
    (congrArg (fun retained : Word (common.rechart comparison)
      (sourceCorner (surface := surface) crossing.cell crossing.reversed).face face =>
        retained.cast first_eq last_eq) body)

/-- Recharting the same original corner path preserves every ordered successor word occurrence. -/
theorem rechart_ofPath (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :
    (ofPath (common := common) path).rechart comparison = ofPath (common := common.rechart comparison) path := by
  induction path with
  | nil corner => exact rechart_nil comparison corner.face
  | cons crossing tail retained =>
      exact (rechart_append comparison (ofCrossing crossing) (ofPath tail)).trans
        (congrArg₂ Word.append (rechart_ofCrossing comparison crossing) retained)

end Seam.Word

namespace Seam.Bank

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn.Path

variable (bank : Bank common) {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
  {first next : Corner owner} (crossing : Incidence.Crossing surface.incidence first next)

/-- The original oriented crossing's coordinate multiplier between the two supplied original face frames.

Lookup reads the same cell/orientation map from the original bank. Its
source and target faces are the genuine crossing endpoints; no chart,
frame, inverse, map product or scanner is constructed by this operation.
-/
def frameMultiplier : Pair Rational parameter :=
  Gram.Frame.mappedReexpression (frames.get first.face) (frames.get next.face)
    (bank.map crossing.cell crossing.reversed)

/-- Internal complete equation of the opaque original crossing multiplier. -/
private theorem frameMultiplier_eq : frameMultiplier bank frames crossing =
    Pair.scale (frames.get first.face).quadrance⁻¹
      ⟨(transform (frames.get next.face).map.matrix
          (transform (bank.map crossing.cell crossing.reversed).matrix (axes first.face))).x,
        (transform (frames.get next.face).map.matrix
          (transform (bank.map crossing.cell crossing.reversed).matrix (axes first.face))).y⟩ :=
  Gram.Frame.mappedReexpression_original _ _ _

/-- The multiplier retains the exact original crossing map, frame matrices, source quadrance and source axis. -/
theorem frameMultiplier_original : frameMultiplier bank frames crossing =
    Pair.scale (frames.get first.face).quadrance⁻¹
      ⟨(transform (frames.get next.face).map.matrix
          (transform (bank.map crossing.cell crossing.reversed).matrix (axes first.face))).x,
        (transform (frames.get next.face).map.matrix
          (transform (bank.map crossing.cell crossing.reversed).matrix (axes first.face))).y⟩ :=
  frameMultiplier_eq bank frames crossing

/-- The genuine original crossing isometry has precisely the factor relation of both retained common maps. -/
private theorem crossing_factor : (common.maps.get first.face).factor =
    (common.maps.get next.face).factor * (Transport.ofCrossing bank crossing).isometry.factor := by
  have actual := congrArg Pair.ParameterMap.factor
    ((congrArg (fun change => change.compose (common.maps.get next.face))
      (Transport.ofCrossing bank crossing).parameterMap_eq).trans
        (common.between_to_common first.face next.face))
  exact actual.symm

/-- The same original retained crossing acts on every actual vector through its genuine frame multiplier. -/
theorem frameMultiplier_value (vector : Point Rational) :
    (⟨(transform (frames.get next.face).map.matrix
        (transform (bank.map crossing.cell crossing.reversed).matrix vector)).x,
      (transform (frames.get next.face).map.matrix
        (transform (bank.map crossing.cell crossing.reversed).matrix vector)).y⟩ : Pair Rational parameter) =
      frameMultiplier bank frames crossing *
        ⟨(transform (frames.get first.face).map.matrix vector).x,
          (transform (frames.get first.face).map.matrix vector).y⟩ := by
  have actual := Gram.Frame.mappedReexpression_value (frames.get first.face) (frames.get next.face)
    (Transport.ofCrossing bank crossing).map (Transport.ofCrossing bank crossing).isometry
    (crossing_factor bank crossing) vector
  rewrite [Transport.ofCrossing_map] at actual
  exact actual

/-- The original positive frame quadrances give the actual crossing multiplier's nonzero squared norm. -/
theorem frameMultiplier_norm :
    (frameMultiplier bank frames crossing).re ^ 2 + parameter * (frameMultiplier bank frames crossing).im ^ 2 =
      (frames.get next.face).quadrance / (frames.get first.face).quadrance := by
  have actual := Gram.Frame.mappedReexpression_norm (frames.get first.face) (frames.get next.face)
    (Transport.ofCrossing bank crossing).map (Transport.ofCrossing bank crossing).isometry
  rewrite [Transport.ofCrossing_map] at actual
  exact actual

/-- No original oriented crossing between the two retained frames has a zero coordinate multiplier. -/
theorem frameMultiplier_nonzero : frameMultiplier bank frames crossing ≠ 0 := by
  have actual := Gram.Frame.mappedReexpression_nonzero (frames.get first.face) (frames.get next.face)
    (Transport.ofCrossing bank crossing).map (Transport.ofCrossing bank crossing).isometry
  rewrite [Transport.ofCrossing_map] at actual
  exact actual

/-- An original crossing sends its outgoing physical ray to the next original corner's incoming ray. -/
theorem crossing_incoming : transform (bank.map crossing.cell crossing.reversed).matrix
    ((realization.face first.face).triangle.edgeVectorAt first.position) =
      (realization.face next.face).triangle.rightVectorAt next.position := by
  have source := congrArg (fun corner : Corner owner =>
    (realization.face corner.face).triangle.edgeVectorAt corner.position) crossing.source_eq
  have target := congrArg (fun corner : Corner owner =>
    (realization.face corner.face).triangle.rightVectorAt corner.position) crossing.target_eq
  have actual := (bank.edge_readback crossing.cell crossing.reversed).trans
    ((realization.face (targetCorner (surface := surface) crossing.cell crossing.reversed).face).next_rightVector
      (targetCorner (surface := surface) crossing.cell crossing.reversed).position).symm
  exact (congrArg (transform (bank.map crossing.cell crossing.reversed).matrix) source.symm).trans
    (actual.trans target)

/-- The two retained mapped-segment endpoints obey the actual crossing multiplier, with their original positive lengths.

The source initial sample is the outgoing ray. Its crossing image is the
next corner's terminal incoming sample, rather than its initial sample.
Both complete original scans, their source values and independent lengths
remain operands; no meeting, closing, turn or winding premise is supplied.
-/
theorem frameMultiplier_samples (segments : common.FrameSegments axes frames) :
    let source := (common.frameSegmentAt segments first).comparison.traversal.initial
    let target := (common.frameSegmentAt segments next).comparison.traversal.terminal
    Pair.scale source.length (frameMultiplier bank frames crossing * source.direction.value) =
      Pair.scale target.length target.direction.value := by
  let source := common.frameSegmentAt segments first
  let target := common.frameSegmentAt segments next
  have firstValue : value source.edge parameter source.comparison.interval.lower =
      (⟨source.first.re, source.first.im⟩ : Pair Rational parameter) := by
    rewrite [source.interval_unit.1]
    exact (source.value_eq 0).trans (Pair.ext (by ring1) (by ring1))
  have lastValue : value target.edge parameter target.comparison.interval.upper =
      (⟨target.last.re, target.last.im⟩ : Pair Rational parameter) := by
    rewrite [target.interval_unit.2]
    exact (target.value_eq 1).trans (Pair.ext (by ring1) (by ring1))
  have firstCoordinates := congrArg (fun vector : Point Rational =>
    (⟨vector.x, vector.y⟩ : Pair Rational parameter)) source.first_original
  have lastCoordinates := congrArg (fun vector : Point Rational =>
    (⟨vector.x, vector.y⟩ : Pair Rational parameter)) target.last_original
  have actual := frameMultiplier_value bank frames crossing
    ((realization.face first.face).triangle.edgeVectorAt first.position)
  rewrite [crossing_incoming bank crossing] at actual
  unfold Realization.face at actual
  rewrite [← firstCoordinates, ← lastCoordinates] at actual
  have scalar := actual.symm
  rewrite [← firstValue, ← lastValue, source.comparison.traversal.initial.source_eq,
    target.comparison.traversal.terminal.source_eq, Pair.mul_scale] at scalar
  exact scalar

/-- Positive original sample lengths identify the actual product ray before any large chart-cache specialization. -/
private theorem multiply_directions (positive : 0 < parameter) (factor : Pair Rational parameter)
    (nonzero : factor ≠ 0) (first last : Direction parameter) (firstLength lastLength : Rational)
    (firstPositive : 0 < firstLength) (lastPositive : 0 < lastLength)
    (scaled : Pair.scale firstLength (factor * first.value) = Pair.scale lastLength last.value) :
    Direction.multiply positive (Direction.ofPair factor nonzero) first = last := by
  have actual := congrArg (Pair.scale lastLength⁻¹) scaled
  rewrite [Pair.scale_scale, Pair.scale_scale,
    Fraction.Field.inv_mul_cancel lastLength lastPositive.ne', Pair.scale_one] at actual
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive factor first.value nonzero first.nonzero
  have normalized := (Direction.ofPair_eq_iff (factor * first.value) last.value productNonzero last.nonzero).mpr
    ⟨lastLength⁻¹ * firstLength, Arithmetic.mul_pos_direct (Field.inv_pos_direct lastPositive) firstPositive,
      actual.symm⟩
  have multiplied := Direction.ofPair_mul positive factor first.value nonzero first.nonzero
  have original := congrArg (Direction.multiply positive (Direction.ofPair factor nonzero))
    (Direction.ofPair_value first).symm
  exact original.trans (multiplied.trans (normalized.trans (Direction.ofPair_value last)))

/-- The actual crossing multiplier carries the source's original outgoing direction to the next incoming direction.

Both retained positive sample lengths are kept in the coordinate law used
for normalization. This is a pointwise ray action across the original
oriented seam, not a path meeting, closing or signed-lift assertion.
-/
theorem frameMultiplier_direction (segments : common.FrameSegments axes frames) :
    Direction.multiply common.positive
      (Direction.ofPair (frameMultiplier bank frames crossing) (frameMultiplier_nonzero bank frames crossing))
      (common.frameSegmentAt segments first).comparison.traversal.initial.direction =
        (common.frameSegmentAt segments next).comparison.traversal.terminal.direction :=
  multiply_directions common.positive (frameMultiplier bank frames crossing)
    (frameMultiplier_nonzero bank frames crossing)
    (common.frameSegmentAt segments first).comparison.traversal.initial.direction
    (common.frameSegmentAt segments next).comparison.traversal.terminal.direction
    (common.frameSegmentAt segments first).comparison.traversal.initial.length
    (common.frameSegmentAt segments next).comparison.traversal.terminal.length
    (common.frameSegmentAt segments first).comparison.traversal.initial.positive
    (common.frameSegmentAt segments next).comparison.traversal.terminal.positive
    (frameMultiplier_samples bank frames crossing segments)

end Seam.Bank

namespace Seam.Transport

open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)

variable (bank : Bank common) {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))

/-- Read the actual whole-transport coordinate multiplier between its two original retained frames.

The same original transport map, endpoint frames, axes and quadrances remain
the parents. No matrix, inverse, frame, transport word or scan is constructed.
-/
def frameMultiplier {first last : Fin faceCount} {word : Word common first last} (actual : Transport bank word) :
    Pair Rational parameter :=
  Gram.Frame.mappedReexpression (frames.get first) (frames.get last) actual.map

/-- Internal full retained coordinate-multiplier equation. -/
private theorem frameMultiplier_eq {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) : frameMultiplier bank frames actual =
      Gram.Frame.mappedReexpression (frames.get first) (frames.get last) actual.map := rfl

/-- The whole-word phase retains the exact original map and both original frame owners. -/
theorem frameMultiplier_original {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) : frameMultiplier bank frames actual =
      Gram.Frame.mappedReexpression (frames.get first) (frames.get last) actual.map :=
  frameMultiplier_eq bank frames actual

/-- An original transport's own parameter map derives its exact endpoint-frame factor relation. -/
private theorem frame_factor {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) : (common.maps.get first).factor =
      (common.maps.get last).factor * actual.isometry.factor := by
  have original := congrArg Pair.ParameterMap.factor
    ((congrArg (fun change => change.compose (common.maps.get last)) actual.parameterMap_eq).trans
      (common.between_to_common first last))
  exact original.symm

/-- The retained whole-word phase reexpresses every original vector through the same actual matrix. -/
theorem frameMultiplier_value {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) (vector : Point Rational) :
    (⟨(transform (frames.get last).map.matrix (transform actual.map.matrix vector)).x,
      (transform (frames.get last).map.matrix (transform actual.map.matrix vector)).y⟩ : Pair Rational parameter) =
      frameMultiplier bank frames actual *
        ⟨(transform (frames.get first).map.matrix vector).x,
          (transform (frames.get first).map.matrix vector).y⟩ := by
  rewrite [frameMultiplier_original]
  exact Gram.Frame.mappedReexpression_value _ _ actual.map actual.isometry (frame_factor bank actual) vector

/-- The original endpoint quadrances derive the actual squared norm of the retained whole-word multiplier. -/
theorem frameMultiplier_norm {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) :
    (frameMultiplier bank frames actual).re ^ 2 + parameter * (frameMultiplier bank frames actual).im ^ 2 =
      (frames.get last).quadrance / (frames.get first).quadrance := by
  rewrite [frameMultiplier_original]
  exact Gram.Frame.mappedReexpression_norm _ _ actual.map actual.isometry

/-- Actual retained frame quadrances exclude zero for the same original whole-word phase. -/
theorem frameMultiplier_nonzero {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) : frameMultiplier bank frames actual ≠ 0 := by
  rewrite [frameMultiplier_original]
  exact Gram.Frame.mappedReexpression_nonzero _ _ actual.map actual.isometry

/-- An independently retained reversed word is the inverse of the same original transport map. -/
private theorem reversed_map {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) (backward : Transport bank word.reverse) : backward.map = actual.map.inverse :=
  backward.map_eq.trans ((word.matrix_reverse bank).trans
    (congrArg Matrix2.Invertible.inverse actual.map_eq.symm))

/-- A retained successor route multiplies the same original crossing after its original current route. -/
private theorem prefix_step_map {base : Fin faceCount} {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) (route : Word common base first.face)
    (current : Transport bank route) (successor : Transport bank (route.append (Word.ofCrossing crossing))) :
    successor.map = Matrix2.Invertible.mul (ofCrossing bank crossing).map current.map :=
  successor.map_eq.trans ((route.matrix_append bank (Word.ofCrossing crossing)).trans
    (congrArg₂ Matrix2.Invertible.mul (ofCrossing bank crossing).map_eq.symm current.map_eq.symm))

/-- Actual retained inverse prefixes telescope across one original crossing, before any ray normalization. -/
private theorem inverse_prefix_step_map {base : Fin faceCount} {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) (route : Word common base first.face)
    (current : Transport bank route) (successor : Transport bank (route.append (Word.ofCrossing crossing)))
    (currentInverse : Transport bank route.reverse)
    (successorInverse : Transport bank (route.append (Word.ofCrossing crossing)).reverse) :
    Matrix2.Invertible.mul successorInverse.map (ofCrossing bank crossing).map = currentInverse.map := by
  rewrite [reversed_map bank successor successorInverse, prefix_step_map bank crossing route current successor,
    Matrix2.Invertible.inverse_product (by decide), Matrix2.Invertible.mul_assoc,
    Matrix2.Invertible.inverse_mul (by decide), Matrix2.Invertible.mul_identity]
  exact (reversed_map bank current currentInverse).symm

/-- The same retained inverse-route phases derive the true current-to-next coordinate relation.

The genuine crossing sends the source outgoing ray to the next incoming
ray. Its multiplier is compensated by the actual inverse of that same
route; no cumulative phase word, meeting or closing conclusion is supplied.
-/
theorem frameMultiplier_step {base : Fin faceCount} {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) (route : Word common base first.face)
    (current : Transport bank route) (successor : Transport bank (route.append (Word.ofCrossing crossing)))
    (currentInverse : Transport bank route.reverse)
    (successorInverse : Transport bank (route.append (Word.ofCrossing crossing)).reverse) :
    frameMultiplier bank frames successorInverse * bank.frameMultiplier frames crossing =
      frameMultiplier bank frames currentInverse := by
  have composed := Gram.Frame.mappedReexpression_compose (frames.get first.face) (frames.get next.face)
    (frames.get base) (ofCrossing bank crossing).map successorInverse.map successorInverse.isometry
    (frame_factor bank successorInverse)
  rewrite [inverse_prefix_step_map bank crossing route current successor currentInverse successorInverse] at composed
  have original : Gram.Frame.mappedReexpression (frames.get first.face) (frames.get next.face)
      (ofCrossing bank crossing).map = bank.frameMultiplier frames crossing := by
    rewrite [ofCrossing_map]
    rfl
  rewrite [original] at composed
  exact composed.symm

/-- The inverse-route phases preserve the actual positive endpoint lengths of the original crossing samples. -/
theorem frameMultiplier_samples {base : Fin faceCount} {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) (route : Word common base first.face)
    (current : Transport bank route) (successor : Transport bank (route.append (Word.ofCrossing crossing)))
    (currentInverse : Transport bank route.reverse)
    (successorInverse : Transport bank (route.append (Word.ofCrossing crossing)).reverse)
    (segments : common.FrameSegments axes frames) :
    let source := (common.frameSegmentAt segments first).comparison.traversal.initial
    let target := (common.frameSegmentAt segments next).comparison.traversal.terminal
    Pair.scale source.length (frameMultiplier bank frames currentInverse * source.direction.value) =
      Pair.scale target.length (frameMultiplier bank frames successorInverse * target.direction.value) := by
  have original := congrArg (fun value => frameMultiplier bank frames successorInverse * value)
    (bank.frameMultiplier_samples frames crossing segments)
  rewrite [Pair.mul_scale, Pair.mul_scale, ← mul_assoc,
    frameMultiplier_step bank frames crossing route current successor currentInverse successorInverse] at original
  exact original

/-- Positive original sample lengths normalize two actual nonzero transformed rays to the same direction. -/
private theorem scaled_product_directions (positive : 0 < parameter)
    (left right : Pair Rational parameter) (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0)
    (first last : Direction parameter) (firstLength lastLength : Rational)
    (firstPositive : 0 < firstLength) (lastPositive : 0 < lastLength)
    (same : Pair.scale firstLength (left * first.value) = Pair.scale lastLength (right * last.value)) :
    Direction.multiply positive (Direction.ofPair left leftNonzero) first =
      Direction.multiply positive (Direction.ofPair right rightNonzero) last := by
  have leftProduct := Pair.mul_ne_zero_of_pos_parameter positive left first.value leftNonzero first.nonzero
  have rightProduct := Pair.mul_ne_zero_of_pos_parameter positive right last.value rightNonzero last.nonzero
  have scaled := congrArg (Pair.scale lastLength⁻¹) same
  rewrite [Pair.scale_scale, Pair.scale_scale, Fraction.Field.inv_mul_cancel lastLength lastPositive.ne',
    Pair.scale_one] at scaled
  have normalized := (Direction.ofPair_eq_iff (left * first.value) (right * last.value)
    leftProduct rightProduct).mpr
      ⟨lastLength⁻¹ * firstLength,
        Fraction.Order.Arithmetic.mul_pos_direct (Fraction.Order.Field.inv_pos_direct lastPositive) firstPositive,
        scaled.symm⟩
  have leftReading := Direction.ofPair_mul positive left first.value leftNonzero first.nonzero
  have rightReading := Direction.ofPair_mul positive right last.value rightNonzero last.nonzero
  calc
    Direction.multiply positive (Direction.ofPair left leftNonzero) first =
        Direction.multiply positive (Direction.ofPair left leftNonzero)
          (Direction.ofPair first.value first.nonzero) :=
      congrArg (Direction.multiply positive (Direction.ofPair left leftNonzero))
        (Direction.ofPair_value first).symm
    _ = Direction.ofPair (left * first.value) leftProduct := leftReading
    _ = Direction.ofPair (right * last.value) rightProduct := normalized
    _ = Direction.multiply positive (Direction.ofPair right rightNonzero)
        (Direction.ofPair last.value last.nonzero) := rightReading.symm
    _ = Direction.multiply positive (Direction.ofPair right rightNonzero) last :=
      congrArg (Direction.multiply positive (Direction.ofPair right rightNonzero))
        (Direction.ofPair_value last)

/-- Actual inverse-prefix reexpression makes the reversed current corner end at the reversed next corner's start.

Both original frame-segment comparisons and their independent positive
sample lengths remain operands. The derived equality is direction meeting;
it neither identifies polynomial tables nor asserts a closed link or turn.
-/
theorem frameMultiplier_endpoint_step {base : Fin faceCount} {first next : Corner owner}
    (crossing : Incidence.Crossing surface.incidence first next) (route : Word common base first.face)
    (current : Transport bank route) (successor : Transport bank (route.append (Word.ofCrossing crossing)))
    (currentInverse : Transport bank route.reverse)
    (successorInverse : Transport bank (route.append (Word.ofCrossing crossing)).reverse)
    (segments : common.FrameSegments axes frames) :
    Direction.multiply common.positive
      (Direction.ofPair (frameMultiplier bank frames currentInverse)
        (frameMultiplier_nonzero bank frames currentInverse))
      (common.frameSegmentAt segments first).comparison.traversal.initial.direction =
    Direction.multiply common.positive
      (Direction.ofPair (frameMultiplier bank frames successorInverse)
        (frameMultiplier_nonzero bank frames successorInverse))
      (common.frameSegmentAt segments next).comparison.traversal.terminal.direction :=
  scaled_product_directions common.positive (frameMultiplier bank frames currentInverse)
    (frameMultiplier bank frames successorInverse) (frameMultiplier_nonzero bank frames currentInverse)
    (frameMultiplier_nonzero bank frames successorInverse)
    (common.frameSegmentAt segments first).comparison.traversal.initial.direction
    (common.frameSegmentAt segments next).comparison.traversal.terminal.direction
    (common.frameSegmentAt segments first).comparison.traversal.initial.length
    (common.frameSegmentAt segments next).comparison.traversal.terminal.length
    (common.frameSegmentAt segments first).comparison.traversal.initial.positive
    (common.frameSegmentAt segments next).comparison.traversal.terminal.positive
    (frameMultiplier_samples bank frames crossing route current successor currentInverse successorInverse segments)

end Seam.Transport

end Purelib.Geometry.Surfaces.Triangulation.Turning

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

namespace Transport

/-- A dependent seam step retains its exact original word and the same completed transport. -/
abbrev Step {Alpha : Type _} (bank : Bank common) (faces : Alpha → Fin faceCount) (first last : Alpha) :=
  Σ' word : Word common (faces first) (faces last), Transport bank word

/-- Concatenate retained seam steps using the supplied exact terminal-face cache.

The original dependent path and its terminal equation remain indices.
Each actual row and tail is read once; the same terminal face is passed
through the shared recursion instead of following the path again.
-/
def chainTo {Alpha : Type _} (bank : Bank common) (faces : Alpha → Fin faceCount)
    {Included : Alpha → Prop} (terminalFace : Fin faceCount) :
    {first : Alpha} → {vertices : List Alpha} →
    (path : Purelib.Data.List.Path (Step bank faces) Included first vertices) →
    faces path.terminal = terminalFace →
      Σ' word : Word common (faces first) terminalFace, Transport bank word
  | first, _, .nil _ _, terminal_eq =>
      let word : Word common (faces first) (faces first) := .nil (faces first)
      let actual := empty bank (faces first)
      ⟨word.cast rfl terminal_eq, actual.cast bank rfl terminal_eq⟩
  | _, _, .cons actual tail, terminal_eq =>
      let retained := chainTo bank faces terminalFace tail terminal_eq
      ⟨actual.1.append retained.1, actual.2.append bank retained.2⟩
termination_by structural _ _ path _ => path

/-- Concatenation through a retained terminal cache preserves every actual signed crossing in its original row order. -/
theorem chainTo_crossings {Alpha : Type _} (bank : Bank common) (faces : Alpha → Fin faceCount)
    {Included : Alpha → Prop} (terminalFace : Fin faceCount) {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step bank faces) Included first vertices)
    (terminal_eq : faces path.terminal = terminalFace) :
    (chainTo bank faces terminalFace path terminal_eq).1.crossings =
      (path.readSteps (fun row => row.1.crossings)).flatten := by
  induction path with
  | nil first _ => exact Word.cast_crossings rfl terminal_eq (.nil (faces first))
  | cons actual tail retained =>
      dsimp only [chainTo, Purelib.Data.List.Path.terminal, Purelib.Data.List.Path.readSteps]
      exact (Word.crossings_append actual.1 (chainTo bank faces terminalFace tail terminal_eq).1).trans
        (congrArg (fun entries => actual.1.crossings ++ entries) (retained terminal_eq))

/-- Concatenate the same original seam chain after reading its terminal face once.

The terminal reading is retained outside the shared recursive step fold.
No original crossing, frame, path scanner or row transport is rebuilt.
-/
def chain {Alpha : Type _} (bank : Bank common) (faces : Alpha → Fin faceCount)
    {Included : Alpha → Prop} {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step bank faces) Included first vertices) :
    Step bank faces first path.terminal :=
  let terminalFace := faces path.terminal
  chainTo bank faces terminalFace path rfl

/-- The concatenated seam chain preserves every actual original cell and orientation in its retained row order. -/
theorem chain_crossings {Alpha : Type _} (bank : Bank common) (faces : Alpha → Fin faceCount)
    {Included : Alpha → Prop} {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step bank faces) Included first vertices) :
    (chain bank faces path).1.crossings =
      (path.readSteps (fun row => row.1.crossings)).flatten := by
  dsimp only [chain]
  exact chainTo_crossings bank faces _ path rfl

/-- The actual face of an original boundary occurrence is read from its same retained incidence corner. -/
@[expose] def boundaryFace (cell : Fin owner.boundary.length) : Fin faceCount :=
  (surface.incidence.corner (.boundary cell)).face

/-- The actual original boundary successor supplies the target face of a completed open-link step. -/
abbrev BoundaryStep (bank : Bank common) (first last : Fin owner.boundary.length) :=
  Step bank (boundaryFace (surface := surface)) first last

/-- Adopt the same actual open-link word and transport between its original consecutive boundary faces.

The first and last checked link corners identify the true incoming and
outgoing boundary occurrences. Only those endpoint indices are transported;
the supplied word and complete matrix cache remain retained.
-/
def boundaryLink (bank : Bank common) (cell : Fin owner.boundary.length)
    (word : Word common (surface.links (surface.boundaryFinish cell).val).first.face
      (surface.links (surface.boundaryFinish cell).val).last.face) (actual : Transport bank word) :
    BoundaryStep bank cell (surface.nextBoundary cell) :=
  let first := congrArg Surface.Triangulation.Corner.face (surface.boundaryFinish_first cell)
  let last := congrArg Surface.Triangulation.Corner.face (surface.boundaryFinish_last cell)
  ⟨word.cast first last, actual.cast bank first last⟩

/-- Boundary endpoint adoption preserves the same complete ordered crossing word. -/
theorem boundaryLink_crossings (bank : Bank common) (cell : Fin owner.boundary.length)
    (word : Word common (surface.links (surface.boundaryFinish cell).val).first.face
      (surface.links (surface.boundaryFinish cell).val).last.face) (actual : Transport bank word) :
    (boundaryLink bank cell word actual).1.crossings = word.crossings :=
  Word.cast_crossings _ _ word

/-- Boundary endpoint adoption returns the same actual completed transport matrix. -/
theorem boundaryLink_map (bank : Bank common) (cell : Fin owner.boundary.length)
    (word : Word common (surface.links (surface.boundaryFinish cell).val).first.face
      (surface.links (surface.boundaryFinish cell).val).last.face) (actual : Transport bank word) :
    (boundaryLink bank cell word actual).2.map = actual.map := cast_map bank _ _ actual

/-- Follow one actual stored boundary component using its supplied retained open-link rows.

The original component nodes give the ordered dependent path, including
the last-to-first step. Its terminal inclusion certificate is the genuine
return of that same original orbit, not a turn or winding assumption.
-/
def boundaryPath (bank : Bank common) (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => BoundaryStep bank cell (surface.nextBoundary cell))) :
    Purelib.Data.List.Path (BoundaryStep bank) (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut) :=
  component.orbit.path cut (fun cell =>
    let actual := rows.get cell
    let last := congrArg (boundaryFace (surface := surface)) (boundary.traversal_forward cell).symm
    ⟨actual.1.cast rfl last, actual.2.cast bank rfl last⟩)

/-- A completed boundary component retains its actual dependent path and its closed original seam word and transport. -/
abbrev BoundaryComponent (bank : Bank common) (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (cut : Fin component.orbit.length) :=
  Σ' _path : Purelib.Data.List.Path (BoundaryStep bank) (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut),
    BoundaryStep bank (component.orbit.node cut) (component.orbit.node cut)

/-- Assemble a genuinely closed original boundary-component seam word from the same retained row bank.

The actual path is built once and its original complete word and transport
are concatenated once. The closing endpoint comes from the stored orbit;
no scalar link sum, Euler value or full-turn equation is an input.
-/
def boundaryComponent (bank : Bank common) (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => BoundaryStep bank cell (surface.nextBoundary cell))) :
    BoundaryComponent bank boundary component cut :=
  let path := boundaryPath bank boundary component cut rows
  let terminalFace := boundaryFace (surface := surface) (component.orbit.node cut)
  let actual := chainTo bank (boundaryFace (surface := surface)) terminalFace path
    (congrArg (boundaryFace (surface := surface)) path.terminal_included)
  ⟨path, actual⟩

/-- The completed component retains exactly the original path assembled from its supplied row bank. -/
theorem boundaryComponent_path (bank : Bank common) (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => BoundaryStep bank cell (surface.nextBoundary cell))) :
    (boundaryComponent bank boundary component cut rows).1 = boundaryPath bank boundary component cut rows := by
  dsimp only [boundaryComponent]

/-- Every completed component crossing comes from its same retained dependent rows in actual cyclic order. -/
theorem boundaryComponent_crossings (bank : Bank common) (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => BoundaryStep bank cell (surface.nextBoundary cell))) :
    (boundaryComponent bank boundary component cut rows).2.1.crossings =
      ((boundaryComponent bank boundary component cut rows).1.readSteps (fun row => row.1.crossings)).flatten := by
  dsimp only [boundaryComponent]
  exact chainTo_crossings bank _ _ _ _

end Transport

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}

/-- Changing the outgoing-ray base within one retained face composes its actual relative directions. -/
theorem ray_compose (common : CommonParameter realization.bank parameter) (first last : Corner owner)
    (face_eq : first.face = last.face) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Direction.multiply common.positive
      (common.ray first ((realization.face last.face).triangle.edgeVectorAt last.position)
        ((realization.face last.face).triangle.edgeVectorAt_nonzero last.position))
      (common.ray last vector nonzero) = common.ray first vector nonzero := by
  have changed := common.direction_same_face last first face_eq.symm
    ((realization.face last.face).triangle.edgeVectorAt last.position) vector
    ((realization.face last.face).triangle.edgeVectorAt_nonzero last.position) nonzero
  exact (congrArg (Direction.multiply common.positive
    (common.ray first ((realization.face last.face).triangle.edgeVectorAt last.position)
      ((realization.face last.face).triangle.edgeVectorAt_nonzero last.position))) changed).trans
    (common.direction_compose first
      ((realization.face first.face).triangle.edgeVectorAt first.position)
      ((realization.face last.face).triangle.edgeVectorAt last.position) vector
      ((realization.face first.face).triangle.edgeVectorAt_nonzero first.position)
      ((realization.face last.face).triangle.edgeVectorAt_nonzero last.position) nonzero)

/-- The same retained metric and parameter map send a vector half-turn to the actual opposite normalized ray. -/
theorem ray_opposite (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (oppositeNonzero : Point.Vector.opposite vector ≠ ⟨0, 0⟩) :
    common.ray occurrence (Point.Vector.opposite vector) oppositeNonzero =
      (common.ray occurrence vector nonzero).opposite := by
  have half : common.direction occurrence vector (Point.Vector.opposite vector) nonzero oppositeNonzero =
      (Direction.one : Direction parameter).opposite :=
    (congrArg (Direction.transport (common.maps.get occurrence.face))
      ((inputs occurrence.face).form.direction_opposite (realization.face occurrence.face).positive
        vector nonzero oppositeNonzero)).trans
      ((Direction.transport_opposite _ _).trans
        (congrArg Direction.opposite (Direction.transport_one _)))
  have composed := common.direction_compose occurrence
    ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
    vector (Point.Vector.opposite vector)
    ((realization.face occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position) nonzero oppositeNonzero
  change Direction.multiply common.positive (common.ray occurrence vector nonzero)
    (common.direction occurrence vector (Point.Vector.opposite vector) nonzero oppositeNonzero) = _ at composed
  rewrite [half] at composed
  exact composed.symm.trans ((Direction.multiply_comm common.positive _ _).trans
    ((Direction.multiply_opposite_left common.positive _ _).trans
      (congrArg Direction.opposite (Direction.one_multiply common.positive _))))

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

/-- The actual developed seam path reads its same retained row crossings in exact inverse-indexed cyclic order. -/
theorem boundaryPath_crossings (bank : Bank common) (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => BoundaryStep bank cell (surface.nextBoundary cell))) :
    (boundaryPath bank boundary component cut rows).readSteps (fun row => row.1.crossings) =
      (component.orbit.nodesAfter cut).map (fun target =>
        (rows.get (boundary.traversal.backward target)).1.crossings) := by
  let steps : ∀ cell, BoundaryStep bank cell (boundary.traversal.forward cell) := fun cell =>
    let actual := rows.get cell
    let last := congrArg (boundaryFace (surface := surface)) (boundary.traversal_forward cell).symm
    ⟨actual.1.cast rfl last, actual.2.cast bank rfl last⟩
  have observed := component.orbit.path_readSteps cut steps (fun row => row.1.crossings)
  dsimp only [boundaryPath]
  exact observed.trans (Map.map_congr_left (fun target _member => by
    dsimp only [steps]
    exact Word.cast_crossings _ _ _))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}

/-- A supplied original frame reads the full same retained ray through its outgoing reference edge.

The actual common parameter, original dissection, complete frame and
nonzero vector remain supplied. Only the frame's positive quadrance is
removed by normalization; no signed lift, winding or source comparison
is asserted.
-/
theorem ray_frame_value (common : CommonParameter realization.bank parameter) (occurrence : Corner owner)
    {axis : Point Rational}
    (frame : Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face) axis)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (common.ray occurrence vector nonzero).value =
      let first := transform frame.map.matrix
        ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
      let last := transform frame.map.matrix vector
      Direction.normalizedPair
        ((⟨first.x, first.y⟩ : Purelib.Algebra.Quadratic.Pair Rational parameter).conjugate * ⟨last.x, last.y⟩) := by
  have actual := congrArg Direction.value
    (frame.direction_coordinates (realization.face occurrence.face).positive
      ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position) vector
      ((realization.face occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position) nonzero)
  exact actual

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

/-- Adopt the same bounded original path position at its exact retained seam-word prefix dimension. -/
@[expose] def pathIndex {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (index : Fin (path.crossings.length + 1)) : Fin ((ofPath (common := common) path).crossings.length + 1) :=
  Fin.cast (congrArg (fun entries => entries.length + 1) (ofPath_crossings (common := common) path).symm) index

/-- Exact original index adoption preserves the same bounded position value. -/
theorem pathIndex_value {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (index : Fin (path.crossings.length + 1)) : (pathIndex (common := common) path index).val = index.val := rfl

/-- The retained word prefix ends at the actual original corner occurrence's face.

The supplied entering word and actual path crossing remain unchanged.
Structural induction follows the original path; no copied face index,
replacement corner order or desired endpoint meeting is supplied.
-/
theorem prefixAtFrom_path_face {base : Fin faceCount} {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (entering : Word common base first.face)
    (index : Fin (path.crossings.length + 1)) :
    (prefixAtFrom (ofPath path) entering (pathIndex path index)).1 = (path.cornerAt index).face := by
  induction path generalizing base with
  | nil corner => exact Fin.cases rfl (fun empty => Fin.elim0 empty) index
  | @cons first next last crossing tail retained =>
      rcases crossing with ⟨cell, reversed, source, target⟩
      cases source
      cases target
      refine Fin.cases rfl (fun position => ?_) index
      exact retained (entering.append (.cons cell reversed (.nil _))) position

/-- The same original prefix bank reads the actual face at each bounded original path occurrence. -/
theorem prefixAt_path_face {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (index : Fin (path.crossings.length + 1)) :
    (prefixAt (ofPath (common := common) path) (pathIndex path index)).1 = (path.cornerAt index).face :=
  prefixAtFrom_path_face path (.nil first.face) index

/-- Retain a prefix at its actual original corner face through its exact erased endpoint equality.

This word is the correctness index for the same supplied transport cache.
The original prefix cell order is unchanged; consumers adopt the retained
transport rather than materializing a second prefix map or inverse.
-/
@[expose] def pathPrefixFrom {base : Fin faceCount} {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (entering : Word common base first.face)
    (index : Fin (path.crossings.length + 1)) : Word common base (path.cornerAt index).face :=
  (prefixAtFrom (ofPath path) entering (pathIndex path index)).2.cast rfl
    (prefixAtFrom_path_face path entering index)

/-- The original path-prefix view retains exactly the same original bounded prefix cell word. -/
theorem pathPrefixFrom_crossings {base : Fin faceCount} {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (entering : Word common base first.face)
    (index : Fin (path.crossings.length + 1)) :
    (pathPrefixFrom path entering index).crossings =
      (prefixAtFrom (ofPath path) entering (pathIndex path index)).2.crossings :=
  Word.cast_crossings rfl (prefixAtFrom_path_face path entering index) _

/-- Each actual adjacent prefix appends the SAME original crossing from the retained corner path.

The whole typed word equality follows from the actual prefix recursion and
original crossing cell/orientation readbacks. No map, endpoint meeting or
phase-product conclusion is supplied as a premise.
-/
theorem pathPrefixFrom_step {base : Fin faceCount} {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (entering : Word common base first.face)
    (index : Fin path.crossings.length) :
    pathPrefixFrom path entering index.succ =
      (pathPrefixFrom path entering index.castSucc).append (ofCrossing (path.crossingAt index)) := by
  apply Word.ext_crossings
  induction path generalizing base with
  | nil corner => exact Fin.elim0 index
  | @cons first next last crossing tail retained =>
      have fields := Incidence.Path.crossingAt_cons_zero_fields crossing tail
      rcases crossing with ⟨cell, reversed, source, target⟩
      cases source
      cases target
      refine Fin.cases ?_ (fun position => ?_) index
      · rewrite [pathPrefixFrom_crossings, Word.crossings_append, pathPrefixFrom_crossings,
          ofCrossing_crossings]
        have same : ((_, _) : Fin owner.internalEdges.length × Bool) = (cell, reversed) :=
          Prod.ext fields.1 fields.2
        have saved := congrArg (fun entry : Fin owner.internalEdges.length × Bool => [entry]) same
        have after := congrArg (fun entry : (face : Fin faceCount) × Word common base face =>
          entry.2.crossings) (prefixAtFrom_zero (ofPath tail) (entering.append (.cons cell reversed (.nil _))))
        exact after.trans ((Word.crossings_append entering (.cons cell reversed (.nil _))).trans
          (congrArg (fun entries => entering.crossings ++ entries) saved.symm))
      · exact retained (entering.append (.cons cell reversed (.nil _))) position

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} (bank : Bank common)

/-- Endpoint reindexing retains the complete original transport, including its inverse and isometry caches. -/
private theorem endpoint_cast_retained {first last otherFirst otherLast : Fin faceCount}
    {word : Word common first last} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (actual : Transport bank word) : HEq (actual.cast bank first_eq last_eq) actual := by
  cases first_eq
  cases last_eq
  rfl

/-- Adopt the supplied original forward prefix at its exact original corner occurrence.

The face equality changes only correctness indices. The full retained
transport is returned without appending crossings or rebuilding its map.
-/
def pathForward {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : Prefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    Transport bank (Word.pathPrefixFrom path (.nil first.face) index) :=
  (actual.get (Word.pathIndex path index)).cast bank rfl (Word.prefixAt_path_face path index)

/-- Internal complete original forward-prefix adoption equation. -/
private theorem pathForward_eq {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : Prefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    pathForward bank path actual index =
      (actual.get (Word.pathIndex path index)).cast bank rfl (Word.prefixAt_path_face path index) := rfl

/-- The original forward-prefix adopter retains its exact supplied entry and endpoint certificate. -/
theorem pathForward_original {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : Prefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    pathForward bank path actual index =
      (actual.get (Word.pathIndex path index)).cast bank rfl (Word.prefixAt_path_face path index) :=
  pathForward_eq bank path actual index

/-- The whole selected forward transport remains the same supplied original cache. -/
theorem pathForward_retained {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : Prefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    HEq (pathForward bank path actual index) (actual.get (Word.pathIndex path index)) := by
  rewrite [pathForward_original]
  exact endpoint_cast_retained bank rfl (Word.prefixAt_path_face path index) _

/-- Adopt the supplied inverse prefix at the exact reverse word of its original corner occurrence.

Only the retained endpoint and reverse-word equality certificates are
transported. No inverse, reversed word, crossing map or frame is computed.
-/
def pathInverse {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : InversePrefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    Transport bank (Word.pathPrefixFrom path (.nil first.face) index).reverse :=
  ((actual.get (Word.pathIndex path index)).cast bank (Word.prefixAt_path_face path index) rfl).castWord
    (Word.cast_reverse rfl (Word.prefixAt_path_face path index) _)

/-- Internal complete original inverse-prefix adoption equation. -/
private theorem pathInverse_eq {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : InversePrefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    pathInverse bank path actual index =
      ((actual.get (Word.pathIndex path index)).cast bank (Word.prefixAt_path_face path index) rfl).castWord
        (Word.cast_reverse rfl (Word.prefixAt_path_face path index) _) := rfl

/-- The original inverse-prefix adopter retains its exact supplied cache and both index transports. -/
theorem pathInverse_original {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : InversePrefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    pathInverse bank path actual index =
      ((actual.get (Word.pathIndex path index)).cast bank (Word.prefixAt_path_face path index) rfl).castWord
        (Word.cast_reverse rfl (Word.prefixAt_path_face path index) _) := pathInverse_eq bank path actual index

/-- The whole selected inverse transport remains the same supplied original cache. -/
theorem pathInverse_retained {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (actual : InversePrefixes bank (Word.ofPath path)) (index : Fin (path.crossings.length + 1)) :
    HEq (pathInverse bank path actual index) (actual.get (Word.pathIndex path index)) := by
  rewrite [pathInverse_original]
  exact (castWord_original _ _).trans
    (endpoint_cast_retained bank (Word.prefixAt_path_face path index) rfl _)

variable {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))

/-- Exact original word reindexing preserves the actual multiplier between the same retained frames. -/
theorem frameMultiplier_castWord {first last : Fin faceCount} {before after : Word common first last}
    (actual : Transport bank before) (same : before = after) :
    frameMultiplier bank frames (actual.castWord same) = frameMultiplier bank frames actual := by
  cases same
  exact congrArg (frameMultiplier bank frames) (eq_of_heq (castWord_original actual rfl))

/-- The same supplied inverse-prefix multipliers make adjacent reversed original corners meet.

The actual retained crossing derives the whole sample relation with both
independent positive lengths. Its actual prefix entries and original
frame-segment comparisons remain operands; no meeting or phase conclusion
is supplied as an assumption.
-/
theorem path_frame_endpoint_step {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last)
    (forward : Prefixes bank (Word.ofPath path)) (backward : InversePrefixes bank (Word.ofPath path))
    (segments : common.FrameSegments axes frames) (index : Fin path.crossings.length) :
    Direction.multiply common.positive
      (Direction.ofPair (frameMultiplier bank frames (pathInverse bank path backward index.castSucc))
        (frameMultiplier_nonzero bank frames (pathInverse bank path backward index.castSucc)))
      (common.frameSegmentAt segments (path.cornerAt index.castSucc)).comparison.traversal.initial.direction =
    Direction.multiply common.positive
      (Direction.ofPair (frameMultiplier bank frames (pathInverse bank path backward index.succ))
        (frameMultiplier_nonzero bank frames (pathInverse bank path backward index.succ)))
      (common.frameSegmentAt segments (path.cornerAt index.succ)).comparison.traversal.terminal.direction := by
  let same := Word.pathPrefixFrom_step (common := common) path (.nil first.face) index
  let next := pathForward bank path forward index.succ
  let nextInverse := pathInverse bank path backward index.succ
  have actual := frameMultiplier_endpoint_step bank frames (path.crossingAt index)
    (Word.pathPrefixFrom path (.nil first.face) index.castSucc)
    (pathForward bank path forward index.castSucc) (next.castWord same)
    (pathInverse bank path backward index.castSucc) (nextInverse.castWord (congrArg Word.reverse same)) segments
  have multiplier := frameMultiplier_castWord bank frames nextInverse (congrArg Word.reverse same)
  have phase : Direction.ofPair (frameMultiplier bank frames (nextInverse.castWord (congrArg Word.reverse same)))
      (frameMultiplier_nonzero bank frames (nextInverse.castWord (congrArg Word.reverse same))) =
      Direction.ofPair (frameMultiplier bank frames nextInverse) (frameMultiplier_nonzero bank frames nextInverse) :=
    Direction.ext (congrArg Direction.normalizedPair multiplier)
  exact actual.trans (congrArg (fun value => Direction.multiply common.positive value
    (common.frameSegmentAt segments (path.cornerAt index.succ)).comparison.traversal.terminal.direction) phase)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Incidence VertexLink)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

/-- The initial typed path prefix is the original empty word after its exact original source-face transport. -/
theorem pathPrefixFrom_zero {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :
    (pathPrefixFrom (common := common) path (.nil first.face) 0).cast rfl
      (congrArg Corner.face path.cornerAt_zero) = .nil first.face := by
  apply Word.ext_crossings
  have retained := congrArg (fun entry : (face : Fin faceCount) × Word common first.face face => entry.2.crossings)
    (prefixAtFrom_zero (ofPath path) (.nil first.face))
  exact (cast_crossings _ _ _).trans ((pathPrefixFrom_crossings path (.nil first.face) 0).trans retained)

/-- The last original path index is the actual last index of the retained original seam word. -/
theorem pathIndex_last {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :
    pathIndex (common := common) path (Fin.last path.crossings.length) =
      Fin.last (ofPath (common := common) path).crossings.length :=
  Fin.ext (congrArg List.length (ofPath_crossings (common := common) path)).symm

/-- The final typed path prefix is the SAME original whole seam word after its exact terminal-face transport. -/
theorem pathPrefixFrom_last {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :
    (pathPrefixFrom (common := common) path (.nil first.face) (Fin.last path.crossings.length)).cast rfl
      (congrArg Corner.face path.cornerAt_last) = ofPath path := by
  apply Word.ext_crossings
  let word := ofPath (common := common) path
  let index := pathIndex (common := common) path (Fin.last path.crossings.length)
  have retained := congrArg (fun entry : (face : Fin faceCount) × Word common first.face face => entry.2.crossings)
    (prefixAt_original word index)
  have after := congrArg (fun position => (prefixAt word position).2.crossings) (pathIndex_last (common := common) path)
  have final := congrArg (fun entry : (face : Fin faceCount) × Word common first.face face => entry.2.crossings)
    (prefixAt_last word)
  exact (cast_crossings _ _ _).trans
    ((pathPrefixFrom_crossings path (.nil first.face) _).trans (retained.symm.trans (after.trans final)))

/-- The original closed-link transport appends its genuine closing crossing after the original open corner cut.

The cut path lists each original corner once. Its separately closed path
adds the actual last-to-first crossing; it is not the n+1-corner image word.
The original checked successor, order and crossing orientation are retained.
-/
theorem ofPath_closedPath {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    ofPath (common := common) (link.closedPath closed) =
      (ofPath link.path).append (ofCrossing
        (Incidence.Crossing.ofSuccessor surface.incidence (link.successor_last_of_closed closed))) := by
  let closing := Incidence.Crossing.ofSuccessor surface.incidence (link.successor_last_of_closed closed)
  have original := ofPath_append (common := common) link.path (.cons closing (.nil link.first))
  have final : ofPath (common := common) (.cons closing (.nil link.first)) = ofCrossing closing :=
    Word.append_nil (ofCrossing closing)
  exact original.trans (congrArg (fun tail => (ofPath link.path).append tail) final)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Incidence VertexLink)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} (bank : Bank common)

section PathFrames

variable {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))

/-- Exact endpoint-index adoption preserves the multiplier of the same actual retained transport and frames. -/
theorem frameMultiplier_cast {first last otherFirst otherLast : Fin faceCount}
    {word : Word common first last} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (actual : Transport bank word) :
    frameMultiplier bank frames (actual.cast bank first_eq last_eq) = frameMultiplier bank frames actual := by
  cases first_eq
  cases last_eq
  rfl

/-- Adopt the SAME final inverse-prefix cache as the inverse of its original complete open path word.

Both changes are erased exact endpoint/word transports. No inverse matrix,
prefix, map, scan or transport constructor is evaluated by this view.
-/
def pathInverseWhole {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (backward : InversePrefixes bank (Word.ofPath path)) : Transport bank (Word.ofPath path).reverse :=
  ((pathInverse bank path backward (Fin.last path.crossings.length)).cast bank
    (congrArg Corner.face path.cornerAt_last) rfl).castWord
      ((Word.cast_reverse rfl (congrArg Corner.face path.cornerAt_last) _).trans
        (congrArg Word.reverse (Word.pathPrefixFrom_last path)))

/-- Internal complete endpoint/word factory equation for the original whole inverse-prefix view. -/
private theorem pathInverseWhole_eq {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (backward : InversePrefixes bank (Word.ofPath path)) : pathInverseWhole bank path backward =
    ((pathInverse bank path backward (Fin.last path.crossings.length)).cast bank
      (congrArg Corner.face path.cornerAt_last) rfl).castWord
        ((Word.cast_reverse rfl (congrArg Corner.face path.cornerAt_last) _).trans
          (congrArg Word.reverse (Word.pathPrefixFrom_last path))) := rfl

/-- The original whole inverse-prefix view exposes its full exact cache-adoption equation. -/
theorem pathInverseWhole_original {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (backward : InversePrefixes bank (Word.ofPath path)) : pathInverseWhole bank path backward =
    ((pathInverse bank path backward (Fin.last path.crossings.length)).cast bank
      (congrArg Corner.face path.cornerAt_last) rfl).castWord
        ((Word.cast_reverse rfl (congrArg Corner.face path.cornerAt_last) _).trans
          (congrArg Word.reverse (Word.pathPrefixFrom_last path))) := pathInverseWhole_eq bank path backward

/-- Whole inverse adoption retains the complete actual selected original inverse-prefix entry. -/
theorem pathInverseWhole_retained {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (backward : InversePrefixes bank (Word.ofPath path)) :
    HEq (pathInverseWhole bank path backward)
      (backward.get (Word.pathIndex path (Fin.last path.crossings.length))) := by
  rewrite [pathInverseWhole_original]
  exact (castWord_original _ _).trans ((endpoint_cast_retained bank _ _ _).trans
    (pathInverse_retained bank path backward _))

/-- The final actual prefix multiplier reads the SAME retained whole inverse without any new inverse operation. -/
theorem pathInverseWhole_multiplier {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (backward : InversePrefixes bank (Word.ofPath path)) :
    frameMultiplier bank frames (pathInverseWhole bank path backward) =
      frameMultiplier bank frames (pathInverse bank path backward (Fin.last path.crossings.length)) := by
  rewrite [pathInverseWhole_original]
  exact (frameMultiplier_castWord bank frames _ _).trans (frameMultiplier_cast bank frames _ _ _)

/-- The original empty inverse prefix has the genuine unit frame multiplier, derived from its actual map. -/
theorem pathInverse_zero_multiplier {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (backward : InversePrefixes bank (Word.ofPath path)) :
    frameMultiplier bank frames (pathInverse bank path backward 0) = 1 := by
  let original := pathInverse bank path backward 0
  let same := congrArg Corner.face path.cornerAt_zero
  let endpoint := original.cast bank same rfl
  let word := (Word.cast_reverse (common := common) rfl same
    (Word.pathPrefixFrom path (.nil first.face) 0)).trans
      (congrArg Word.reverse (Word.pathPrefixFrom_zero (common := common) path))
  let actual := endpoint.castWord word
  have matrix : actual.map = Matrix2.Invertible.identity (by decide) := actual.map_eq
  have normalized : frameMultiplier bank frames actual = 1 :=
    (frameMultiplier_original bank frames actual).trans
      ((congrArg (Gram.Frame.mappedReexpression (frames.get first.face) (frames.get first.face)) matrix).trans
        (Gram.Frame.mappedReexpression_identity (frames.get first.face)))
  exact (frameMultiplier_cast bank frames same rfl original).symm.trans
    ((frameMultiplier_castWord bank frames endpoint word).symm.trans normalized)

/-- The SAME actual retained reversed transport reads the inverse coordinate multiplier of its original forward map. -/
theorem frameMultiplier_inverse {first last : Fin faceCount} {word : Word common first last}
    (actual : Transport bank word) (backward : Transport bank word.reverse) :
    frameMultiplier bank frames backward * frameMultiplier bank frames actual = 1 := by
  rewrite [frameMultiplier_original, frameMultiplier_original]
  exact Gram.Frame.mappedReexpression_inverse (frames.get first) (frames.get last) actual.map backward.map
    (reversed_map bank actual backward) backward.isometry (frame_factor bank backward)

end PathFrames

section ClosedLink

variable
  {vertex : Fin vertexCount} {order : LinkOrder owner}
  (link : VertexLink surface.incidence vertex order) (closed : order.closed = true)

/-- Adopt the SAME original closed-link transport at the cut path plus its actual closing crossing. -/
def closedLinkAtCut (actual : Transport bank (Word.ofPath (link.closedPath closed))) :
    Transport bank ((Word.ofPath link.path).append (Word.ofCrossing
      (Incidence.Crossing.ofSuccessor surface.incidence (link.successor_last_of_closed closed)))) :=
  actual.castWord (Word.ofPath_closedPath link closed)

/-- Internal full original closed-transport cut-adoption equation. -/
private theorem closedLinkAtCut_eq (actual : Transport bank (Word.ofPath (link.closedPath closed))) :
    closedLinkAtCut bank link closed actual = actual.castWord (Word.ofPath_closedPath link closed) := rfl

/-- The closed-transport cut view retains its complete original cache and exact original word equality. -/
theorem closedLinkAtCut_original (actual : Transport bank (Word.ofPath (link.closedPath closed))) :
    closedLinkAtCut bank link closed actual = actual.castWord (Word.ofPath_closedPath link closed) :=
  closedLinkAtCut_eq bank link closed actual

/-- The original closed transport, matrix, isometry and parameter-map witnesses are all adopted literally. -/
theorem closedLinkAtCut_retained (actual : Transport bank (Word.ofPath (link.closedPath closed))) :
    HEq (closedLinkAtCut bank link closed actual) actual := by
  rewrite [closedLinkAtCut_original]
  exact castWord_original actual _

/-- Adopt the SAME original inverse closed-link transport at the reverse of its actual cut-and-closing word. -/
def closedLinkInverseAtCut (actual : Transport bank (Word.ofPath (link.closedPath closed)).reverse) :
    Transport bank ((Word.ofPath link.path).append (Word.ofCrossing
      (Incidence.Crossing.ofSuccessor surface.incidence (link.successor_last_of_closed closed)))).reverse :=
  actual.castWord (congrArg Word.reverse (Word.ofPath_closedPath link closed))

/-- Internal full original inverse closed-transport cut-adoption equation. -/
private theorem closedLinkInverseAtCut_eq
    (actual : Transport bank (Word.ofPath (link.closedPath closed)).reverse) :
    closedLinkInverseAtCut bank link closed actual =
      actual.castWord (congrArg Word.reverse (Word.ofPath_closedPath link closed)) := rfl

/-- The original inverse cut view preserves its complete supplied cache and exact reverse-word provenance. -/
theorem closedLinkInverseAtCut_original
    (actual : Transport bank (Word.ofPath (link.closedPath closed)).reverse) :
    closedLinkInverseAtCut bank link closed actual =
      actual.castWord (congrArg Word.reverse (Word.ofPath_closedPath link closed)) :=
  closedLinkInverseAtCut_eq bank link closed actual

/-- The retained original inverse is adopted unchanged, without recomputing an inverse or reversing a runtime word. -/
theorem closedLinkInverseAtCut_retained
    (actual : Transport bank (Word.ofPath (link.closedPath closed)).reverse) :
    HEq (closedLinkInverseAtCut bank link closed actual) actual := by
  rewrite [closedLinkInverseAtCut_original]
  exact castWord_original actual _

variable {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))

/-- The cut presentation reads the SAME actual original holonomy multiplier at its retained frames. -/
theorem closedLinkAtCut_multiplier (actual : Transport bank (Word.ofPath (link.closedPath closed))) :
    frameMultiplier bank frames (closedLinkAtCut bank link closed actual) = frameMultiplier bank frames actual := by
  rewrite [closedLinkAtCut_original]
  exact frameMultiplier_castWord bank frames actual _

/-- The inverse cut presentation reads the SAME original retained inverse holonomy multiplier. -/
theorem closedLinkInverseAtCut_multiplier
    (actual : Transport bank (Word.ofPath (link.closedPath closed)).reverse) :
    frameMultiplier bank frames (closedLinkInverseAtCut bank link closed actual) =
      frameMultiplier bank frames actual := by
  rewrite [closedLinkInverseAtCut_original]
  exact frameMultiplier_castWord bank frames actual _

end ClosedLink

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

end
