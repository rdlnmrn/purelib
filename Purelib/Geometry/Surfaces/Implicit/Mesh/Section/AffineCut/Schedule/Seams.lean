module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Schedule
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole.Chord
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Tactic.Ring

/-! # Exact face seam occurrences after the complete original-pair plane schedule -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (segmentPoint_finish)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation
open EdgeSplit.Interior.Schedule.Whole (ChordEdge ChordLookup checkChord)
open AffineFaceCut (EdgeCrossing edgeEndpoints level oldPosition segmentPoint)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {plane : Plane3 Rational} {bank : PlaneEdgeBank mesh plane}
  {face : Fin prepared.flat.faceCount}

/-- The actual appended label of a specific original incidence crossing, with its physical point. -/
public abbrev InsertedCrossing (run : bank.Run) (crossing : EdgeCrossing mesh plane) :=
  { vertex : Fin run.triangulation.1 //
    run.inserted crossing.pair = some vertex ∧ run.point vertex = crossing.point }

/-- Locate a specific original crossing in the final schedule, retaining its original pair and exact position. -/
public def locateCrossing (bank : PlaneEdgeBank mesh plane) (run : bank.Run) (crossing : EdgeCrossing mesh plane) :
    InsertedCrossing run crossing := run.locateInserted crossing.pair crossing.point (bank.sample_eq crossing)

set_option genInjectivity false in
/-- Final positions and the exact paired occurrence of a transverse original face chord. -/
public structure TransverseSeam (run : bank.Run) (cut : AffineFaceCut mesh face plane) where
  /-- The original entry crossing's appended target vertex. -/
  first : InsertedCrossing run (cut.edgeCrossing false)
  /-- The original exit crossing's appended target vertex. -/
  last : InsertedCrossing run (cut.edgeCrossing true)
  /-- The exact final lookup using the two original crossing placements. -/
  seam : ChordLookup run face first.val last.val

/-- Check the fully retained original transverse chord against the final actual edge bank. -/
public def checkTransverse (bank : PlaneEdgeBank mesh plane) (run : bank.Run) (cut : AffineFaceCut mesh face plane) :
    TransverseSeam run cut :=
  let first := bank.locateCrossing run (cut.edgeCrossing false)
  let last := bank.locateCrossing run (cut.edgeCrossing true)
  ⟨first, last, checkChord run face first.val last.val⟩

/-- The two final labels read the original precise transverse chord endpoints. -/
public theorem TransverseSeam.points {run : bank.Run} {cut : AffineFaceCut mesh face plane}
    (saved : TransverseSeam run cut) :
    run.point saved.first.val = cut.endpoint false ∧ run.point saved.last.val = cut.endpoint true :=
  ⟨saved.first.property.2.trans (cut.edgeCrossing_point false),
    saved.last.property.2.trans (cut.edgeCrossing_point true)⟩

/-- A verified final edge traces the whole original transverse chord in its own directed clock. -/
public theorem TransverseSeam.trace {run : bank.Run} {cut : AffineFaceCut mesh face plane}
    (saved : TransverseSeam run cut) (edge : ChordEdge run face saved.first.val saved.last.val) (time : Rational) :
    let slot := (Slot.interior edge.pair edge.side : Slot run.triangulation.2.2).edge
    segmentPoint (run.point slot.start) (run.point slot.finish) time = cut.point time := by
  dsimp only
  rw [edge.endpoint_points.1, edge.endpoint_points.2, saved.points.1, saved.points.2]
  exact (cut.point_segment time).symm

set_option genInjectivity false in
/-- Final positions and the exact paired occurrence of an original vertex chord. -/
public structure VertexSeam (run : bank.Run) {vertex : Fin 3} (cut : AffineVertexChord mesh face plane vertex) where
  /-- The particular original opposite-edge crossing's appended target vertex. -/
  last : InsertedCrossing run cut.edgeCrossing
  /-- The final directed edge lookup starts at the exact retained original vertex. -/
  seam : ChordLookup run face (run.oldVertex (⟨face, vertex⟩ : Corner mesh.owner).vertex) last.val

/-- Check the final chord using the actual old vertex and the precise original opposite-edge insertion. -/
public def checkVertex (bank : PlaneEdgeBank mesh plane) (run : bank.Run) {vertex : Fin 3}
    (cut : AffineVertexChord mesh face plane vertex) : VertexSeam run cut :=
  let first := run.oldVertex (⟨face, vertex⟩ : Corner mesh.owner).vertex
  let last := bank.locateCrossing run cut.edgeCrossing
  ⟨last, checkChord run face first last.val⟩

/-- The final labels of a vertex chord read its exact old and appended points. -/
public theorem VertexSeam.points {run : bank.Run} {vertex : Fin 3} {cut : AffineVertexChord mesh face plane vertex}
    (saved : VertexSeam run cut) :
    run.point (run.oldVertex (⟨face, vertex⟩ : Corner mesh.owner).vertex) = cut.point 0 ∧
      run.point saved.last.val = cut.point 1 :=
  ⟨(run.oldVertex_point _).trans cut.point_start.symm,
    saved.last.property.2.trans cut.edgeCrossing_point⟩

/-- The verified last edge traces the full cut from the old vertex to the exact new endpoint. -/
public theorem VertexSeam.trace {run : bank.Run} {vertex : Fin 3} {cut : AffineVertexChord mesh face plane vertex}
    (saved : VertexSeam run cut)
    (edge : ChordEdge run face (run.oldVertex (⟨face, vertex⟩ : Corner mesh.owner).vertex) saved.last.val)
    (time : Rational) :
    let slot := (Slot.interior edge.pair edge.side : Slot run.triangulation.2.2).edge
    segmentPoint (run.point slot.start) (run.point slot.finish) time = cut.point time := by
  let original := fun slot => oldPosition prepared proposal (⟨face, slot⟩ : Corner mesh.owner).vertex
  let last := segmentPoint (original (Corner.nextPosition vertex)) (original (Corner.previousPosition vertex))
    cut.cut.clock
  have terminal : cut.point 1 = last := (cut.point_segment 1).trans (segmentPoint_finish _ _)
  dsimp only
  rw [edge.endpoint_points.1, edge.endpoint_points.2, saved.points.1, saved.points.2, cut.point_start, terminal]
  exact (cut.point_segment time).symm

set_option genInjectivity false in
/-- A plane-coincident original edge keeps both original directed sides and the same original endpoint labels. -/
public structure ExistingSeam (run : bank.Run) (cut : AffineExistingEdge mesh face plane) where
  /-- The actual final paired edge retained from the original plane-coincident cell. -/
  pair : Fin run.triangulation.2.2.internalEdges.length
  /-- Both original directed occurrences stay the same final pair. -/
  sides : ∀ side, run.oldSlot (.interior cut.pair side) = .interior pair side
  /-- Both original endpoint labels survive under the actual old-vertex embedding. -/
  endpoints : ∀ side, (Slot.interior pair side : Slot run.triangulation.2.2).edge =
    ((Slot.interior cut.pair side : Slot mesh.owner).edge).map run.oldVertex

/-- A plane-coincident original edge requests no new vertex on that pair. -/
private theorem existing_unasked (bank : PlaneEdgeBank mesh plane) (cut : AffineExistingEdge mesh face plane) :
    bank.sample cut.pair = none := by
  let initial := (Slot.interior cut.pair false : Slot mesh.owner).edge
  let chosen := (Slot.interior cut.pair cut.side : Slot mesh.owner).edge
  let vertex := oldPosition prepared proposal
  have zero : level plane (vertex chosen.start) = 0 ∧ level plane (vertex chosen.finish) = 0 := cut.endpoints_zero
  apply (bank.get cut.pair).sample_none_of_equal
  change level plane (vertex initial.start) = level plane (vertex initial.finish)
  cases side : cut.side
  · have actual : chosen = initial := by unfold chosen initial; rw [side]
    rw [actual] at zero
    exact zero.1.trans zero.2.symm
  · have actual : chosen = initial.reverse := by
      unfold chosen initial
      rw [side]
      exact Slot.opposite_edge cut.pair false
    rw [actual] at zero
    exact zero.2.trans zero.1.symm

/-- Recover a plane-coincident original edge directly through the schedule's intact-pair embedding. -/
public def checkExisting (bank : PlaneEdgeBank mesh plane) (run : bank.Run) (cut : AffineExistingEdge mesh face plane) :
    ExistingSeam run cut :=
  let placed := run.intactPair cut.pair (existing_unasked bank cut)
  ⟨placed.val, placed.property.1, placed.property.2⟩

/-- Both final sides of a plane-coincident edge retain their distinct original incident faces. -/
public theorem ExistingSeam.face_read {run : bank.Run} {cut : AffineExistingEdge mesh face plane}
    (saved : ExistingSeam run cut) (side : Bool) :
    run.faceParent (run.incidence.corner (.interior saved.pair side)).face =
      (mesh.manifold.incidence.corner (.interior cut.pair side)).face := by
  rw [← saved.sides side]
  exact run.oldSlot_parent (.interior cut.pair side)

/-- The two actual final positions of a plane-coincident edge still lie exactly on the plane. -/
public theorem ExistingSeam.endpoints_zero {run : bank.Run} {cut : AffineExistingEdge mesh face plane}
    (saved : ExistingSeam run cut) :
    let edge := (Slot.interior saved.pair cut.side : Slot run.triangulation.2.2).edge
    level plane (run.point edge.start) = 0 ∧ level plane (run.point edge.finish) = 0 := by
  let current := (Slot.interior saved.pair cut.side : Slot run.triangulation.2.2).edge
  let original := (Slot.interior cut.pair cut.side : Slot mesh.owner).edge
  change level plane (run.point current.start) = 0 ∧ level plane (run.point current.finish) = 0
  rw [show current = original.map run.oldVertex from saved.endpoints cut.side]
  change level plane (run.point (run.oldVertex original.start)) = 0 ∧
    level plane (run.point (run.oldVertex original.finish)) = 0
  rw [run.oldVertex_point original.start, run.oldVertex_point original.finish]
  exact cut.endpoints_zero

/-- The final edge placement corresponding to the specific original triangle cut. -/
@[expose] public def FaceSeam (run : bank.Run) : PlaneFaceCut mesh face plane → Type
  | .noTransverse _ _ => PUnit
  | .point _ _ _ _ _ => PUnit
  | .all _ => PUnit
  | .transverse cut => TransverseSeam run cut
  | .vertexChord _ cut => VertexSeam run cut
  | .existingEdge cut => ExistingSeam run cut

/-- Check all placed edge cases for the supplied original face cut. -/
public def checkFaceSeam (bank : PlaneEdgeBank mesh plane) (run : bank.Run) :
    (cut : PlaneFaceCut mesh face plane) → FaceSeam run cut
  | .noTransverse _ _ => PUnit.unit
  | .point _ _ _ _ _ => PUnit.unit
  | .all _ => PUnit.unit
  | .transverse cut => checkTransverse bank run cut
  | .vertexChord _ cut => checkVertex bank run cut
  | .existingEdge cut => checkExisting bank run cut

/-- The original ordered face cuts and their checked final edge placements. -/
public abbrev FaceSeams (run : bank.Run) :=
  DependentVector (fun face : Fin prepared.flat.faceCount => (cut : PlaneFaceCut mesh face plane) × FaceSeam run cut)

/-- Materialize the checked final placement of every original face cut in original occurrence order. -/
public def checkFaceSeams (bank : PlaneEdgeBank mesh plane) (run : bank.Run) : FaceSeams run :=
  DependentVector.ofFn fun face =>
    let cut := checkPlaneFace mesh face plane
    ⟨cut, checkFaceSeam bank run cut⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank
