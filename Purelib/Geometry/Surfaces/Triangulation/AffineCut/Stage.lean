module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep.Geometry
public import Purelib.Data.List.OfFn.Basic
public import Purelib.Topology.Surface.Triangulation.Subdivision

/-! # Rooted stages of an actual spatial plane-cut subdivision

Each accepted stage retains the same initial geometry, its actual
subdivision path, the original parents and materialized corner weights,
and the side of every processed plane on each final triangle.
-/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Data.List.OfFn.Basic (getElem_ofFn length_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing Incidence Subdivision)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)

variable {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}

set_option genInjectivity false in
/-- The current triangulation, gluing, incidence and vertex positions of a plane-cut stage. -/
public structure StageMesh where
  /-- The current number of bounded vertex positions. -/
  vertexCount : Nat
  /-- The current number of oriented triangles. -/
  faceCount : Nat
  /-- The actual current ordered triangulation. -/
  owner : Stokes.Triangulation vertexCount faceCount
  /-- The actual current gluing and its checked incidence. -/
  gluing : Gluing owner
  /-- The current gluing satisfies the original incidence requirements. -/
  incidence : Incidence gluing
  /-- The exact position of each current vertex. -/
  point : Fin vertexCount → Vector3 Rational

set_option genInjectivity false in
/-- An actual closed-side refinement of its fixed original spatial triangulation. -/
public structure Stage (original : Stokes.Triangulation vertices faces)
    (originalPoints : Fin vertices → Vector3 Rational) where
  /-- The current triangulation, gluing, incidence and vertex positions. -/
  mesh : StageMesh
  /-- The actual initial face of each current triangle. -/
  parent : Fin mesh.faceCount → Fin faces
  /-- Each marked current corner has its original convex weights materialized once. -/
  coordinates : DependentVector (fun child : Fin mesh.faceCount => DependentVector (fun slot : Fin 3 =>
    Coordinates (faceCorners original originalPoints (parent child)) (faceCorners mesh.owner mesh.point child slot)))
  /-- The complete chronological path of original incidence subdivisions. -/
  path : Subdivision original mesh.owner
  /-- The number of original boundary occurrences is preserved. -/
  boundary_eq : mesh.owner.boundary.length = original.boundary.length
  /-- Already processed exact planes, most recent first. -/
  planes : List (Plane3 Rational)
  /-- Every current triangle retains a weak side in every preceding exact plane. -/
  sides : ∀ plane, plane ∈ planes → ∀ child, OnSide plane (faceCorners mesh.owner mesh.point child)

namespace Stage

/-- The current number of bounded vertex positions. -/
public abbrev vertexCount (stage : Stage original originalPoints) : Nat := stage.mesh.vertexCount

/-- The current number of oriented triangles. -/
public abbrev faceCount (stage : Stage original originalPoints) : Nat := stage.mesh.faceCount

/-- The actual current ordered triangulation. -/
public abbrev owner (stage : Stage original originalPoints) :
    Stokes.Triangulation stage.vertexCount stage.faceCount :=
  stage.mesh.owner

/-- The actual current gluing and its checked incidence. -/
public abbrev gluing (stage : Stage original originalPoints) : Gluing stage.owner :=
  stage.mesh.gluing

/-- The current gluing satisfies the original incidence requirements. -/
public abbrev incidence (stage : Stage original originalPoints) : Incidence stage.gluing :=
  stage.mesh.incidence

/-- The exact position of each current vertex. -/
public abbrev point (stage : Stage original originalPoints) : Fin stage.vertexCount → Vector3 Rational :=
  stage.mesh.point

/-- Start at the exact original incidence, positions, and corner selector weights. -/
public def start {gluing : Gluing original} (incidence : Incidence gluing)
    (points : Fin vertices → Vector3 Rational) : Stage original points where
  mesh := {
    vertexCount := vertices
    faceCount := faces
    owner := original
    gluing := gluing
    incidence := incidence
    point := points }
  parent := id
  coordinates := DependentVector.ofFn (fun child => DependentVector.ofFn (fun slot =>
    Coordinates.atCorner (faceCorners original points child) slot))
  path := .retain
  boundary_eq := rfl
  planes := []
  sides := fun _ absent => nomatch absent

/-- The starting stage retains exactly the original ordered face count. -/
public theorem start_faceCount {gluing : Gluing original} (incidence : Incidence gluing)
    (points : Fin vertices → Vector3 Rational) : (start incidence points).faceCount = faces := (rfl)

/-- The original starting triangulation has processed no cutting planes. -/
public theorem start_planes {gluing : Gluing original} (incidence : Incidence gluing)
    (points : Fin vertices → Vector3 Rational) : (start incidence points).planes = [] := (rfl)

/-- The starting stage uses exactly the nondegeneracy of its fixed original geometry. -/
public theorem start_regular {gluing : Gluing original} (incidence : Incidence gluing)
    (points : Fin vertices → Vector3 Rational) (regular : RegularFaces original points) :
    RegularFaces (start incidence points).owner (start incidence points).point := regular

/-- Independent Euler counting is preserved along the same accumulated original subdivision path. -/
public theorem euler_eq (stage : Stage original originalPoints) :
    stage.owner.eulerCharacteristic = original.eulerCharacteristic := stage.path.euler_eq

set_option genInjectivity false in
/-- One submitted plane cut with its exact original edge requests, endpoint, and complete inspection. -/
public structure Step (stage : Stage original originalPoints) (plane : Plane3 Rational) where
  /-- The actual roots on the previous retained triangulation's paired edges. -/
  bank : EdgeBank stage.owner stage.point plane
  /-- The new actual closed incidence and point bank of the selected plane cut. -/
  run : Schedule.Whole stage.incidence stage.point bank.sample
  /-- Both finite geometric tests on that original cut endpoint. -/
  inspection : Inspection run plane

/-- Process one requested plane on the actual current endpoint. -/
public def cut (stage : Stage original originalPoints) (plane : Plane3 Rational) : Step stage plane :=
  let next := AffineCut.cut stage.incidence stage.point plane
  ⟨next.1, next.2, AffineCut.inspect next.2 plane⟩

/-- The actual next plane cut of a regular closed stage has an accepted coordinate and side inspection. -/
public theorem cut_accepted (stage : Stage original originalPoints) (plane : Plane3 Rational)
    (closed : stage.owner.boundary.length = 0) (regular : RegularFaces stage.owner stage.point) :
    ∃ ready, (stage.cut plane).inspection.outcome = .accepted ready :=
  inspect_cut_accepted stage.incidence stage.point plane closed regular

/-- Closed-side evidence follows each of the same three exact corner positions. -/
private theorem sideOfPositions {plane : Plane3 Rational} {cached original : Fin 3 → Vector3 Rational}
    (reading : ∀ slot, cached slot = original slot) (side : OnSide plane original) : OnSide plane cached :=
  side.elim (fun above => .inl fun slot => (reading slot).symm ▸ above slot)
    (fun below => .inr fun slot => (reading slot).symm ▸ below slot)

section Advance

variable (stage : Stage original originalPoints)
  {request : Fin stage.owner.internalEdges.length → Option (Vector3 Rational)}
  (run : Schedule.Whole stage.incidence stage.point request)
  (rows : (child : Fin run.triangulation.2.1) → (slot : Fin 3) →
    Coordinates (faceCorners stage.owner stage.point (run.faceParent child))
      (faceCorners run.triangulation.2.2 run.point child slot))

/-- Retain a scheduled endpoint with checked immediate-parent coordinates.

Materialize the exact scheduled positions and original parents once at
acceptance. Original convex coordinates, the actual path, and every previously
admitted global side are retained along that same endpoint.
-/
@[expose] public def advanceCoordinates : Stage original originalPoints := by
  let positions := (List.ofFn run.point).toArray
  let ancestry := fun child => stage.parent (run.faceParent child)
  let parents := (List.ofFn ancestry).toArray
  have vertexBound (vertex : Fin run.triangulation.1) : vertex.val < positions.size := by
    change vertex.val < (List.ofFn run.point).length
    rw [length_ofFn]
    exact vertex.isLt
  have childBound (child : Fin run.triangulation.2.1) : child.val < parents.size := by
    change child.val < (List.ofFn ancestry).length
    rw [length_ofFn]
    exact child.isLt
  let point := fun vertex => positions[vertex.val]'(vertexBound vertex)
  let parent := fun child => parents[child.val]'(childBound child)
  have corner (child : Fin run.triangulation.2.1) (slot : Fin 3) :
      faceCorners run.triangulation.2.2 point child slot = faceCorners run.triangulation.2.2 run.point child slot :=
    getElem_ofFn run.point _ _
  exact {
    mesh := {
      vertexCount := run.triangulation.1
      faceCount := run.triangulation.2.1
      owner := run.triangulation.2.2
      gluing := run.targetGluing
      incidence := run.incidence
      point := point }
    parent := parent
    coordinates := DependentVector.ofFn (fun child =>
      let source := stage.coordinates.get (run.faceParent child)
      have parentRead : parent child = ancestry child := getElem_ofFn ancestry child _
      DependentVector.ofFn (fun slot => parentRead.symm ▸ (corner child slot).symm ▸
        (Coordinates.compose source.get (rows child slot)).materialize))
    path := stage.path.append run.path
    boundary_eq := run.boundary_count.trans stage.boundary_eq
    planes := stage.planes
    sides := fun plane member child => by
      have side := (stage.sides plane member (run.faceParent child)).refines (rows child)
      exact side.elim (fun above => .inl fun slot => (corner child slot).symm ▸ above slot)
        (fun below => .inr fun slot => (corner child slot).symm ▸ below slot) }

/-- A cached original parent is the original ancestor of the actual immediate parent. -/
public theorem advance_parent (child : Fin (stage.advanceCoordinates run rows).faceCount) :
    (stage.advanceCoordinates run rows).parent child = stage.parent (run.faceParent child) :=
  getElem_ofFn _ child _

/-- Each retained position is read from the exact scheduled endpoint of this cut. -/
public theorem advance_point (vertex : Fin (stage.advanceCoordinates run rows).vertexCount) :
    (stage.advanceCoordinates run rows).point vertex = run.point vertex :=
  getElem_ofFn _ vertex _

/-- An accepted corner reads the position of its exact scheduled occurrence. -/
public theorem advance_corner (child : Fin (stage.advanceCoordinates run rows).faceCount) (slot : Fin 3) :
    faceCorners (stage.advanceCoordinates run rows).owner (stage.advanceCoordinates run rows).point child slot =
      faceCorners run.triangulation.2.2 run.point child slot :=
  stage.advance_point run rows _

/-- A weak side checked on the actual scheduled endpoint transfers to its materialized corner positions. -/
public theorem advance_onside {plane : Plane3 Rational} (child : Fin (stage.advanceCoordinates run rows).faceCount)
    (side : OnSide plane (faceCorners run.triangulation.2.2 run.point child)) :
    OnSide plane
      (faceCorners (stage.advanceCoordinates run rows).owner (stage.advanceCoordinates run rows).point child) :=
  sideOfPositions (stage.advance_corner run rows child) side

end Advance

namespace Step

variable {stage : Stage original originalPoints} {plane : Plane3 Rational}

/-- Advance an accepted whole cut and retain its newly checked global plane. -/
public def accept (step : Step stage plane) (ready : step.inspection.Accepted) : Stage original originalPoints :=
  { stage.advanceCoordinates step.run ready.coordinatesAt with
    planes := plane :: stage.planes
    sides := fun previous member child => stage.advance_onside step.run ready.coordinatesAt child
      (ready.priorSides stage.planes stage.sides previous member child) }

/-- Read the actual immediate source parent of a child in the accepted endpoint. -/
public def acceptParent (step : Step stage plane) (ready : step.inspection.Accepted)
    (child : Fin (step.accept ready).faceCount) : Fin stage.faceCount :=
  step.run.faceParent child

/-- Read the checked inward weights of a child corner in its actual immediate parent. -/
public def acceptCoordinate (step : Step stage plane) (ready : step.inspection.Accepted)
    (child : Fin (step.accept ready).faceCount) (slot : Fin 3) :
    Coordinates (faceCorners stage.owner stage.point (step.acceptParent ready child))
      (faceCorners (step.accept ready).owner (step.accept ready).point child slot) :=
  (stage.advance_corner step.run ready.coordinatesAt child slot).symm ▸ ready.coordinatesAt child slot

/-- The accepted original ancestry is the previous ancestry at the exact immediate parent. -/
public theorem accept_parent (step : Step stage plane) (ready : step.inspection.Accepted)
    (child : Fin (step.accept ready).faceCount) :
    (step.accept ready).parent child = stage.parent (step.acceptParent ready child) :=
  stage.advance_parent step.run ready.coordinatesAt child

/-- One accepted transition adds exactly its own new plane to the front of the retained history. -/
public theorem accept_planes (step : Step stage plane) (ready : step.inspection.Accepted) :
    (step.accept ready).planes = plane :: stage.planes := (rfl)

end Step

/-- The endpoint of the real cut remains regular for all further cuts of the same initial geometry. -/
public theorem accept_cut_regular (stage : Stage original originalPoints) (plane : Plane3 Rational)
    (regular : RegularFaces stage.owner stage.point) (ready : (stage.cut plane).inspection.Accepted) :
    RegularFaces ((stage.cut plane).accept ready).owner ((stage.cut plane).accept ready).point := by
  intro child
  let step := stage.cut plane
  let result := stage.advanceCoordinates step.run ready.coordinatesAt
  let actual : Fin result.faceCount := child
  let cached := faceCorners result.owner result.point actual
  let original := faceCorners step.run.triangulation.2.2 step.run.point actual
  have positions (slot : Fin 3) : cached slot = original slot :=
    stage.advance_corner step.run ready.coordinatesAt actual slot
  change Nondegenerate (cached 0) (cached 1) (cached 2)
  rw [positions 0, positions 1, positions 2]
  exact (cut_geometry stage.incidence stage.point plane regular).1 child

end Stage
end Purelib.Geometry.Surfaces.Triangulation.AffineCut
