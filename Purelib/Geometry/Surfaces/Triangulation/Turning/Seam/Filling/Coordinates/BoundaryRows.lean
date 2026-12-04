module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates.BoundaryCache
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Tactic.Ring
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

namespace BoundaryCache

variable {vertex : Fin vertexCount} {openLink : (orders vertex).closed = false}

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List (Path)
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)

/-- Read the actual incoming tangent preceding the same open link's original first corner. -/
def incomingVector (_cached : BoundaryCache bank vertex openLink) : Point Rational :=
  (realization.face (surface.links vertex).first.face).triangle.edgeVectorAt
    (Corner.previousPosition (surface.links vertex).first.position)

/-- The original positive face makes that same incoming tangent nonzero. -/
theorem incoming_nonzero (cached : BoundaryCache bank vertex openLink) : cached.incomingVector ≠ ⟨0, 0⟩ :=
  (realization.face (surface.links vertex).first.face).triangle.edgeVectorAt_nonzero
    (Corner.previousPosition (surface.links vertex).first.position)

/-- Read the actual outgoing tangent in its same retained face-reference coordinates. -/
def outgoingRay (_cached : BoundaryCache bank vertex openLink) : Direction parameter :=
  common.ray (Seam.referenceCorner (surface.links vertex).last.face)
    ((realization.face (surface.links vertex).last.face).triangle.edgeVectorAt
      (surface.links vertex).last.position)
    ((realization.face (surface.links vertex).last.face).triangle.edgeVectorAt_nonzero
      (surface.links vertex).last.position)

/-- Construct the missing boundary corner paths at the actual opposite outgoing tangent ray. -/
def physical (cached : BoundaryCache bank vertex openLink) : Based cached cached.outgoingRay.opposite :=
  let base := cached.outgoingRay.opposite
  cached.based base

namespace Based

variable {cached : BoundaryCache bank vertex openLink} {base : Direction parameter}

/-- Rebasing multiplies the same original corner terminal direction by its actual requested base. -/
theorem corners_terminal (value : Based cached base) :
    value.corners.terminal = Direction.multiply common.positive base cached.corners.terminal :=
  value.corners.terminal_eq.trans
    (congrArg (Direction.multiply common.positive base)
      (cached.corners.terminal_eq.trans (Direction.one_multiply common.positive _)).symm)

/-- The physical corner scan starts at the actual transported incoming tangent in its retained target face.

The complete corner-word geometry identifies the terminal ray of the
positive scan. Its original reversal therefore starts at this transported
incoming tangent; the full scanned turn remains independently retained.
-/
theorem corners_terminal_incoming (value : Based cached cached.outgoingRay.opposite) :
    value.corners.terminal = common.ray (Seam.referenceCorner (surface.links vertex).last.face)
      (transform cached.transport.map.matrix cached.incomingVector)
      (transform_nonzero cached.transport.map cached.incomingVector cached.incoming_nonzero) := by
  let first := (surface.links vertex).first
  let last := (surface.links vertex).last
  let reference : Corner owner := Seam.referenceCorner last.face
  let right := (realization.face first.face).triangle.rightVectorAt first.position
  have rightNonzero : right ≠ ⟨0, 0⟩ :=
    (realization.face first.face).triangle.rightVectorAt_nonzero first.position
  have right_eq : right = Point.Vector.opposite cached.incomingVector := by
    have actual := (realization.face first.face).next_rightVector (Corner.previousPosition first.position)
    rewrite [Corner.next_previous_position] at actual
    exact actual
  have moved := (congrArg (transform cached.transport.map.matrix) right_eq).trans
    (Point.Vector.transform_opposite cached.transport.map.matrix cached.incomingVector)
  have movedNonzero := transform_nonzero cached.transport.map right rightNonzero
  have oppositeNonzero : Point.Vector.opposite
      (transform cached.transport.map.matrix cached.incomingVector) ≠ ⟨0, 0⟩ := by
    intro zero
    exact movedNonzero (moved.trans zero)
  have reading := (common.ray_congr (first := reference) (last := reference) rfl moved
    movedNonzero oppositeNonzero).trans
    (common.ray_opposite reference (transform cached.transport.map.matrix cached.incomingVector)
      (transform_nonzero cached.transport.map cached.incomingVector cached.incoming_nonzero) oppositeNonzero)
  have composed := common.ray_compose reference last rfl
    (transform cached.transport.map.matrix right) movedNonzero
  have terminal := value.corners_terminal.trans
    (congrArg (Direction.multiply common.positive cached.outgoingRay.opposite) cached.corners_terminal_ray)
  exact terminal.trans ((Direction.multiply_opposite_left common.positive _ _).trans
    ((congrArg Direction.opposite composed).trans
      ((congrArg Direction.opposite reading).trans (Direction.opposite_opposite _))))

/-- The physical face half-period ends at the same original outgoing tangent ray. -/
theorem half_terminal_outgoing (value : Based cached cached.outgoingRay.opposite) :
    value.half.terminal = cached.outgoingRay :=
  value.half_terminal.trans (Direction.opposite_opposite _)

/-- Join the same independently scanned seam coordinates to their actual physical corner refinement.

Both endpoint equalities follow from the retained face geometry and actual
open-link transport. The supplied coordinate refinement and physical
corner caches remain unchanged; only their joined point word is built.
-/
@[expose] def join (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    Σ' vertices : List Canonical,
      CoordinateRealization.Refinement common.positive
        (common.ray (Seam.referenceCorner (surface.links vertex).first.face)
          cached.incomingVector cached.incoming_nonzero) cached.outgoingRay vertices :=
  let right := value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing
  let points := actual.1 ++ value.points
  ⟨points, CoordinateRealization.Refinement.appendOfPoints actual.2 right points rfl⟩

/-- Transport an original physical refinement position through its actual endpoint-ray cast. -/
def castPosition (value : Based cached cached.outgoingRay.opposite)
    (index : value.refinement.Position) :
    (value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing).Position :=
  CoordinateRealization.Refinement.castPosition
    value.corners_terminal_incoming value.half_terminal_outgoing value.refinement index

/-- The endpoint-ray cast preserves the selected original polynomial edge. -/
theorem castPosition_edge (value : Based cached cached.outgoingRay.opposite)
    (index : value.refinement.Position) :
    (value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing).edgeIndex
      (castPosition value index) = value.refinement.edgeIndex index :=
  CoordinateRealization.Refinement.castPosition_edge
    value.corners_terminal_incoming value.half_terminal_outgoing value.refinement index

/-- The endpoint-ray cast retains the selected original comparison cache. -/
theorem castPosition_comparison (value : Based cached cached.outgoingRay.opposite)
    (index : value.refinement.Position) :
    HEq ((value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing).comparison
      (castPosition value index)) (value.refinement.comparison index) :=
  CoordinateRealization.Refinement.castPosition_comparison
    value.corners_terminal_incoming value.half_terminal_outgoing value.refinement index

/-- The endpoint-ray cast preserves the selected occurrence's traversal orientation. -/
theorem castPosition_orientation (value : Based cached cached.outgoingRay.opposite)
    (index : value.refinement.Position) :
    (value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing).orientation
      (castPosition value index) = value.refinement.orientation index :=
  CoordinateRealization.Refinement.castPosition_orientation
    value.corners_terminal_incoming value.half_terminal_outgoing value.refinement index

/-- The endpoint-ray cast preserves the complete original occurrence order. -/
theorem castPosition_order (value : Based cached cached.outgoingRay.opposite) :
    (value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing).positions =
      value.refinement.positions.map (castPosition value) :=
  CoordinateRealization.Refinement.castPosition_order
    value.corners_terminal_incoming value.half_terminal_outgoing value.refinement

/-- Embed a seam occurrence in the actual left side of the joined row. -/
def joinSeamPosition (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : actual.2.Position) : (value.join actual).2.Position :=
  Sum.inl index

/-- Embed an original physical refinement position in the actual right side of the joined row. -/
def joinPosition (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : value.refinement.Position) : (value.join actual).2.Position :=
  Sum.inr (value.castPosition index)

/-- The joined right occurrence reads the same original indexed polynomial edge. -/
theorem joinPosition_edge (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : value.refinement.Position) :
    (value.join actual).2.edgeIndex (value.joinPosition actual index) = value.refinement.edgeIndex index :=
  value.castPosition_edge index

/-- The joined right occurrence retains the same original cached comparison. -/
theorem joinPosition_comparison (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : value.refinement.Position) :
    HEq ((value.join actual).2.comparison (value.joinPosition actual index))
      (value.refinement.comparison index) :=
  value.castPosition_comparison index

/-- The joined right occurrence retains its original signed traversal orientation. -/
theorem joinPosition_orientation (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : value.refinement.Position) :
    (value.join actual).2.orientation (value.joinPosition actual index) = value.refinement.orientation index :=
  value.castPosition_orientation index

/-- Mapping consecutive position transports preserves their order. -/
private theorem map_positions {Alpha Beta Gamma : Type} (f : Alpha → Beta) (g : Beta → Gamma)
    (items : List Alpha) : (items.map f).map g = items.map (fun item => g (f item)) := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

/-- The actual joined inventory lists its seam positions before the original physical positions. -/
theorem joinPosition_order (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    (value.join actual).2.positions =
      actual.2.positions.map (value.joinSeamPosition actual) ++
        value.refinement.positions.map (value.joinPosition actual) := by
  let right := value.refinement.cast value.corners_terminal_incoming value.half_terminal_outgoing
  let inject : right.Position → Sum actual.2.Position right.Position := Sum.inr
  have mapped := congrArg (List.map inject) value.castPosition_order
  have ordered := mapped.trans (map_positions value.castPosition inject value.refinement.positions)
  exact congrArg (fun tail => actual.2.positions.map Sum.inl ++ tail) ordered

/-- The joined physical boundary row retains its complete seam turn and genuine local boundary contribution. -/
theorem join_turn (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    (value.join actual).2.turn =
      Lifted.compose actual.2.turn ((Expression.boundaryTurning (orders := orders) vertex).evaluate common) := by
  dsimp only [join]
  exact (CoordinateRealization.Refinement.appendOfPoints_turn _ _ _ _).trans
    (congrArg (Lifted.compose actual.2.turn)
      ((CoordinateRealization.Refinement.turn_cast value.corners_terminal_incoming
        value.half_terminal_outgoing value.refinement).trans value.refinement_turn))

/-- The joined physical boundary row retains both genuine endpoint branches and all independent scanner cuts. -/
theorem join_branch (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    Lifted.compose (Lifted.positiveTurn common.positive
      (common.ray (Seam.referenceCorner (surface.links vertex).first.face)
        cached.incomingVector cached.incoming_nonzero)) (value.join actual).2.turn =
      Lifted.compose (Lifted.positiveTurn common.positive cached.outgoingRay)
        (Lifted.integerTurns common.positive (value.join actual).2.crossings) :=
  (value.join actual).2.branch_eq

end Based

/-- The actual incoming boundary tangent is read from the same retained first corner's predecessor edge. -/
theorem incoming_boundary (cell : Fin owner.boundary.length)
    (cached : BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property) :
    cached.incomingVector =
      (realization.face (surface.incidence.corner (.boundary cell)).face).triangle.edgeVectorAt
        (surface.incidence.corner (.boundary cell)).position := by
  have first := surface.boundaryFinish_first cell
  have retained := congrArg (fun corner : Corner owner =>
    (realization.face corner.face).triangle.edgeVectorAt (Corner.previousPosition corner.position)) first
  exact retained.trans (congrArg
    ((realization.face (surface.incidence.corner (.boundary cell)).face).triangle.edgeVectorAt)
    (Corner.previous_next_position (surface.incidence.corner (.boundary cell)).position))

/-- The incoming boundary row starts in the same actual chart-reference ray as its original boundary tangent. -/
theorem incoming_boundary_ray (cell : Fin owner.boundary.length)
    (cached : BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property) :
    common.ray (Seam.referenceCorner (surface.links (surface.boundaryFinish cell).val).first.face)
        cached.incomingVector cached.incoming_nonzero =
      common.ray (Seam.referenceCorner (surface.incidence.corner (.boundary cell)).face)
        ((realization.face (surface.incidence.corner (.boundary cell)).face).triangle.edgeVectorAt
          (surface.incidence.corner (.boundary cell)).position)
        ((realization.face (surface.incidence.corner (.boundary cell)).face).triangle.edgeVectorAt_nonzero
          (surface.incidence.corner (.boundary cell)).position) :=
  common.ray_congr (congrArg (fun corner : Corner owner => Seam.referenceCorner (owner := owner) corner.face)
    (surface.boundaryFinish_first cell)) (cached.incoming_boundary cell) cached.incoming_nonzero _

/-- The same boundary row ends in the actual outgoing ray of its retained successor boundary occurrence. -/
theorem outgoing_boundary_ray (cell : Fin owner.boundary.length)
    (cached : BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property) :
    cached.outgoingRay =
      common.ray (Seam.referenceCorner (surface.incidence.corner (.boundary (surface.nextBoundary cell))).face)
        ((realization.face
          (surface.incidence.corner (.boundary (surface.nextBoundary cell))).face).triangle.edgeVectorAt
          (surface.incidence.corner (.boundary (surface.nextBoundary cell))).position)
        ((realization.face
          (surface.incidence.corner (.boundary (surface.nextBoundary cell))).face).triangle.edgeVectorAt_nonzero
          (surface.incidence.corner (.boundary (surface.nextBoundary cell))).position) :=
  common.ray_congr (congrArg (fun corner : Corner owner => Seam.referenceCorner (owner := owner) corner.face)
    (surface.boundaryFinish_last cell))
    (congrArg (fun corner : Corner owner =>
      (realization.face corner.face).triangle.edgeVectorAt corner.position) (surface.boundaryFinish_last cell)) _ _

/-- Read the actual boundary tangent in its same original face-reference coordinates. -/
def boundaryRay (common : CommonParameter realization.bank parameter) (cell : Fin owner.boundary.length) :
    Direction parameter :=
  let corner := surface.incidence.corner (.boundary cell)
  common.ray (Seam.referenceCorner corner.face)
    ((realization.face corner.face).triangle.edgeVectorAt corner.position)
    ((realization.face corner.face).triangle.edgeVectorAt_nonzero corner.position)

/-- Adopt the actual physical seam-and-corner row at its same supplied boundary-ray cache.

The original checked successor supplies both boundary indices. True face
and tangent readbacks identify the endpoints; all original coordinate and
corner scans remain supplied, including their full signed winding.
-/
def boundaryRow (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell) (cell : Fin owner.boundary.length)
    (cached : BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property)
    (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    CoordinateRealization.Refinement.Step (positive := common.positive) (fun cell => rays cell)
      cell (surface.nextBoundary cell) :=
  let original := value.join actual
  let first := (cached.incoming_boundary_ray cell).trans (rays_eq cell).symm
  let last := (cached.outgoing_boundary_ray cell).trans (rays_eq (surface.nextBoundary cell)).symm
  ⟨original.1, original.2.cast first last⟩

section BoundaryRowPositions

variable (rays : VectorData (Direction parameter) owner.boundary.length)
  (rays_eq : ∀ cell, rays cell = boundaryRay common cell) (cell : Fin owner.boundary.length)
  (cached : BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property)
  (value : Based cached cached.outgoingRay.opposite)
  (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)

/-- Transport a joined occurrence through the boundary row's original endpoint-ray equalities. -/
def boundaryRowJoinPosition (index : (value.join actual).2.Position) :
    (boundaryRow rays rays_eq cell cached value actual).2.Position :=
  CoordinateRealization.Refinement.castPosition ((cached.incoming_boundary_ray cell).trans (rays_eq cell).symm)
    ((cached.outgoing_boundary_ray cell).trans (rays_eq (surface.nextBoundary cell)).symm)
    (value.join actual).2 index

/-- Select the original physical occurrence in the actual adopted boundary row. -/
def boundaryRowPosition (index : value.refinement.Position) :
    (boundaryRow rays rays_eq cell cached value actual).2.Position :=
  boundaryRowJoinPosition rays rays_eq cell cached value actual (value.joinPosition actual index)

/-- The adopted physical occurrence reads its original indexed edge. -/
theorem boundaryRowPosition_edge (index : value.refinement.Position) :
    (boundaryRow rays rays_eq cell cached value actual).2.edgeIndex
      (boundaryRowPosition rays rays_eq cell cached value actual index) = value.refinement.edgeIndex index :=
  (CoordinateRealization.Refinement.castPosition_edge _ _ _ _).trans (value.joinPosition_edge actual index)

/-- The adopted physical occurrence retains its original comparison cache. -/
theorem boundaryRowPosition_comparison (index : value.refinement.Position) :
    HEq ((boundaryRow rays rays_eq cell cached value actual).2.comparison
      (boundaryRowPosition rays rays_eq cell cached value actual index)) (value.refinement.comparison index) :=
  HEq.trans (CoordinateRealization.Refinement.castPosition_comparison _ _ _ _)
    (value.joinPosition_comparison actual index)

/-- The adopted physical occurrence retains its original signed orientation. -/
theorem boundaryRowPosition_orientation (index : value.refinement.Position) :
    (boundaryRow rays rays_eq cell cached value actual).2.orientation
      (boundaryRowPosition rays rays_eq cell cached value actual index) = value.refinement.orientation index :=
  (CoordinateRealization.Refinement.castPosition_orientation _ _ _ _).trans
    (value.joinPosition_orientation actual index)

/-- The adopted row keeps seam positions followed by the original physical inventory. -/
theorem boundaryRowPosition_order :
    (boundaryRow rays rays_eq cell cached value actual).2.positions =
      actual.2.positions.map (fun index => boundaryRowJoinPosition rays rays_eq cell cached value actual
        (value.joinSeamPosition actual index)) ++
      value.refinement.positions.map (boundaryRowPosition rays rays_eq cell cached value actual) := by
  have ordered := CoordinateRealization.Refinement.castPosition_order
    ((cached.incoming_boundary_ray cell).trans (rays_eq cell).symm)
    ((cached.outgoing_boundary_ray cell).trans (rays_eq (surface.nextBoundary cell)).symm) (value.join actual).2
  rw [value.joinPosition_order actual] at ordered
  rw [Purelib.Data.List.Map.map_append] at ordered
  exact ordered.trans (congrArg₂ List.append
    (Based.map_positions _ _ _) (Based.map_positions _ _ _))

end BoundaryRowPositions

/-- The actual boundary-row adoption retains its complete seam turn and the same geometric boundary contribution. -/
theorem boundaryRow_turn (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell) (cell : Fin owner.boundary.length)
    (cached : BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property)
    (value : Based cached cached.outgoingRay.opposite)
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    (boundaryRow rays rays_eq cell cached value actual).2.turn =
      Lifted.compose actual.2.turn
        ((Expression.boundaryTurning (orders := orders) (surface.boundaryFinish cell).val).evaluate common) := by
  dsimp only [boundaryRow]
  exact (CoordinateRealization.Refinement.turn_cast _ _ (value.join actual).2).trans (value.join_turn actual)

/-- The native boundary-ray reader retains its actual original face-reference corner and outgoing tangent. -/
private theorem boundaryRay_original_proof (common : CommonParameter realization.bank parameter)
    (cell : Fin owner.boundary.length) :
    boundaryRay common cell =
      let corner := surface.incidence.corner (.boundary cell)
      common.ray (Seam.referenceCorner corner.face)
        ((realization.face corner.face).triangle.edgeVectorAt corner.position)
        ((realization.face corner.face).triangle.edgeVectorAt_nonzero corner.position) := rfl

/-- Read the complete original native boundary-ray input without unfolding or reconstructing its retained owners. -/
theorem boundaryRay_original (common : CommonParameter realization.bank parameter)
    (cell : Fin owner.boundary.length) :
    boundaryRay common cell =
      let corner := surface.incidence.corner (.boundary cell)
      common.ray (Seam.referenceCorner corner.face)
        ((realization.face corner.face).triangle.edgeVectorAt corner.position)
        ((realization.face corner.face).triangle.edgeVectorAt_nonzero corner.position) :=
  boundaryRay_original_proof common cell

end BoundaryCache

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end
