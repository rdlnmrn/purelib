module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Seam
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Vertex
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Fin
import Purelib.Tactic.Ring

/-! # Draw an exact original vertex cut in the checked affine section mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation
open AffineFaceCut (EdgeCrossing level oldPosition segmentPoint)
open EdgeSplit.Interior.Arc (OppositeSplit splitOpposite pairedCorner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- The cutting plane contains an actual entire original paired edge of the affine section. -/
public structure AffineExistingEdge (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) where
  /-- The exact three original affine readings give this original edge. -/
  cut : AffineCut.Vertex.Edge (prepared.affineFaceLevels face plane)
  /-- The selected original paired cell has both ends in the cut. -/
  pair : Fin mesh.owner.internalEdges.length
  /-- Its incidence direction within the original face. -/
  side : Bool
  /-- The cell is opposite the sole original off-plane vertex. -/
  along : mesh.manifold.incidence.corner (.interior pair side) = ⟨face, Corner.nextPosition cut.offPlane⟩

set_option genInjectivity false in
/-- The exact plane chord joining an original mesh corner to the inside of its opposite edge.

The retained split starts at the actual original triangulation. Its radial
cell joins the old vertex to the one new crossing, and the split also
subdivides the original neighboring face along the same paired edge.
-/
public structure AffineVertexChord (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) (vertex : Fin 3) where
  /-- The original vertex is on the plane and its opposite edge crosses strictly. -/
  cut : AffineCut.Vertex.Chord (prepared.affineFaceLevels face plane) vertex
  /-- The actual whole-mesh split and the resulting radial cell. -/
  split : OppositeSplit (⟨face, vertex⟩ : Corner mesh.owner) mesh.manifold.incidence

set_option genInjectivity false in
/-- All checked affine plane incidences with an original closed section face. -/
public inductive PlaneFaceCut (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) where
  /-- The strict transverse checker found nonzero levels and no mixed-sign apex. -/
  | noTransverse (nonzero : ∀ slot, prepared.affineFaceLevels face plane slot ≠ 0)
      (missing : ∀ slot reverse, ¬ AffineCut.Fits (prepared.affineFaceLevels face plane) slot reverse)
  /-- The cut crosses two distinct original edges strictly. -/
  | transverse (saved : AffineFaceCut mesh face plane)
  /-- Only the specified original vertex lies on the plane. -/
  | point (vertex : Fin 3) (zero : prepared.affineFaceLevels face plane vertex = 0) (reverse : Bool)
      (first : 0 < AffineCut.oriented reverse (prepared.affineFaceLevels face plane (Corner.nextPosition vertex)))
      (last : 0 < AffineCut.oriented reverse (prepared.affineFaceLevels face plane (Corner.previousPosition vertex)))
  /-- An original paired edge already contains the whole cut. -/
  | existingEdge (saved : AffineExistingEdge mesh face plane)
  /-- The original vertex and one opposite-edge crossing form the cut. -/
  | vertexChord (vertex : Fin 3) (saved : AffineVertexChord mesh face plane vertex)
  /-- The entire original face lies on the plane. -/
  | all (zero : ∀ slot, prepared.affineFaceLevels face plane slot = 0)

/-- Compute the precise face cut and preserve the actual original paired incidence in every edge case. -/
public def checkPlaneFace (mesh : SectionMesh proposal) (face : Fin prepared.flat.faceCount)
    (plane : Plane3 Rational) : PlaneFaceCut mesh face plane :=
  match checkAffineFaceCut mesh face plane with
  | .noTransverse nonzero missing => .noTransverse nonzero missing
  | .transverse saved => .transverse saved
  | .vertex vertex zero =>
    match AffineCut.Vertex.check (prepared.affineFaceLevels face plane) vertex zero with
    | .all every => .all every
    | .edge cut =>
      let picked := pairedCorner mesh.manifold.incidence mesh.closed ⟨face, Corner.nextPosition cut.offPlane⟩
      .existingEdge ⟨cut, picked.val.1, picked.val.2, picked.property⟩
    | .point savedZero reverse first last => .point vertex savedZero reverse first last
    | .chord cut => .vertexChord vertex ⟨cut, splitOpposite mesh.manifold.incidence mesh.closed ⟨face, vertex⟩⟩

variable {mesh : SectionMesh proposal} {face other : Fin prepared.flat.faceCount} {plane : Plane3 Rational}
  {vertex : Fin 3}

/-- The actual original corner position has the same affine plane level as its original face reading. -/
private theorem corner_level (position : Fin 3) :
    level plane (oldPosition prepared proposal (⟨face, position⟩ : Corner mesh.owner).vertex) =
      prepared.affineFaceLevels face plane position :=
  congrArg (level plane) (mesh.corner_position prepared.ambient.proposal.positions ⟨face, position⟩)

/-- Both ends of the retained existing side have exact plane level zero. -/
public theorem AffineExistingEdge.endpoints_zero (saved : AffineExistingEdge mesh face plane) :
    let edge := (Slot.interior saved.pair saved.side : Slot mesh.owner).edge
    level plane (oldPosition prepared proposal edge.start) = 0 ∧
      level plane (oldPosition prepared proposal edge.finish) = 0 := by
  let corner : Corner mesh.owner := ⟨face, Corner.nextPosition saved.cut.offPlane⟩
  let edge := (Slot.interior saved.pair saved.side : Slot mesh.owner).edge
  have original : edge = corner.edge :=
    (mesh.manifold.incidence.corner_edge _).symm.trans (congrArg Corner.edge saved.along)
  change level plane (oldPosition prepared proposal edge.start) = 0 ∧
    level plane (oldPosition prepared proposal edge.finish) = 0
  rw [original]
  constructor
  · exact (corner_level _).trans (saved.cut.otherZero _ (Corner.next_position_ne saved.cut.offPlane))
  · apply (corner_level _).trans
    change prepared.affineFaceLevels face plane (Corner.nextPosition (Corner.nextPosition saved.cut.offPlane)) = 0
    rw [Corner.next_next_position]
    exact saved.cut.otherZero _ (Corner.previous_position_ne saved.cut.offPlane).1

/-- The existing edge is precisely the cut within the original affine triangle. -/
public theorem AffineExistingEdge.zero_iff (saved : AffineExistingEdge mesh face plane) (weights : Fin 3 → Rational)
    (total : sumFin weights = 1) :
    level plane (prepared.linearPosition face weights) = 0 ↔ weights saved.cut.offPlane = 0 := by
  change plane.normal.dot (prepared.linearPosition face weights) + plane.constant = 0 ↔ _
  rw [prepared.affineFaceLevels_read face plane weights total]
  exact saved.cut.zero_iff weights

/-- When both other vertices are strictly on one side, the cut consists of the old vertex alone. -/
public theorem planeFace_point_zero_iff (zero : prepared.affineFaceLevels face plane vertex = 0) (reverse : Bool)
    (first : 0 < AffineCut.oriented reverse (prepared.affineFaceLevels face plane (Corner.nextPosition vertex)))
    (last : 0 < AffineCut.oriented reverse (prepared.affineFaceLevels face plane (Corner.previousPosition vertex)))
    (weights : Fin 3 → Rational) (convex : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    level plane (prepared.linearPosition face weights) = 0 ↔
      weights (Corner.nextPosition vertex) = 0 ∧ weights (Corner.previousPosition vertex) = 0 := by
  change plane.normal.dot (prepared.linearPosition face weights) + plane.constant = 0 ↔ _
  rw [prepared.affineFaceLevels_read face plane weights total]
  exact AffineCut.Vertex.point_zero_iff zero reverse first last weights convex

/-- If all three original readings vanish, every point of the affine face is in the cut. -/
public theorem planeFace_all_zero (zero : ∀ slot, prepared.affineFaceLevels face plane slot = 0)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    level plane (prepared.linearPosition face weights) = 0 :=
  (prepared.affineFaceLevels_read face plane weights total).trans (AffineCut.Vertex.all_zero zero weights)

namespace AffineVertexChord

/-- Evaluate the exact original chord from the retained vertex at zero to the opposite edge at one. -/
@[expose] public def point (saved : AffineVertexChord mesh face plane vertex) (time : Rational) : Vector3 Rational :=
  prepared.linearPosition face (saved.cut.weights time)

/-- Each unit chord point is an exact zero of the original plane. -/
public theorem point_zero (saved : AffineVertexChord mesh face plane vertex) (time : Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) : level plane (saved.point time) = 0 :=
  (prepared.affineFaceLevels_read face plane (saved.cut.weights time) (saved.cut.weights_convex time unit).2).trans
    (saved.cut.weights_zero time)

/-- The geometric chord covers every actual rational point of the affine triangle cut. -/
public def locate (saved : AffineVertexChord mesh face plane vertex) (weights : Fin 3 → Rational)
    (convex : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1)
    (planeZero : level plane (prepared.linearPosition face weights) = 0) :
    {time : Rational // (0 ≤ time ∧ time ≤ 1) ∧ saved.point time = prepared.linearPosition face weights} := by
  have zero := (prepared.affineFaceLevels_read face plane weights total).symm.trans planeZero
  let found := saved.cut.locate weights convex total zero
  refine ⟨found.val, found.property.1, ?_⟩
  unfold point
  rw [prepared.linearPosition_coordinates, prepared.linearPosition_coordinates]
  let read (coordinate : Vector3 Rational → Rational) : Rational :=
    sumFin (fun slot => weights slot * coordinate
      ((prepared.flat.source face slot).position prepared.ambient.proposal.positions))
  have same (coordinate : Vector3 Rational → Rational) :
      sumFin (fun slot => saved.cut.weights found.val slot * coordinate
        ((prepared.flat.source face slot).position prepared.ambient.proposal.positions)) = read coordinate :=
    sumFin_congr (fun slot => congrArg
      (fun weight => weight * coordinate
        ((prepared.flat.source face slot).position prepared.ambient.proposal.positions))
      (found.property.2 slot))
  exact Vector3.ext (same Vector3.t) (same Vector3.r) (same Vector3.s)

/-- The affine position is the geometric segment from the old vertex to the exact opposite-edge crossing. -/
public theorem point_segment (saved : AffineVertexChord mesh face plane vertex) (time : Rational) :
    let original := fun slot => oldPosition prepared proposal (⟨face, slot⟩ : Corner mesh.owner).vertex
    saved.point time = segmentPoint (original vertex)
      (segmentPoint (original (Corner.nextPosition vertex)) (original (Corner.previousPosition vertex))
        saved.cut.clock) time := by
  let original := fun slot => oldPosition prepared proposal (⟨face, slot⟩ : Corner mesh.owner).vertex
  have reads (slot : Fin 3) : original slot =
      (prepared.flat.source face slot).position prepared.ambient.proposal.positions :=
    mesh.corner_position prepared.ambient.proposal.positions ⟨face, slot⟩
  have display := saved.cut.weights_read time
  have scalar (read : Vector3 Rational → Rational) :
      sumFin (fun slot => saved.cut.weights time slot * read
        ((prepared.flat.source face slot).position prepared.ambient.proposal.positions)) =
        (1 - time) * read (original vertex) + time * ((1 - saved.cut.clock) *
          read (original (Corner.nextPosition vertex)) + saved.cut.clock *
          read (original (Corner.previousPosition vertex))) := by
    rw [AffineCut.sum_cyclic _ vertex, display.1, display.2.1, display.2.2,
      reads vertex, reads (Corner.nextPosition vertex), reads (Corner.previousPosition vertex)]
    ring1
  unfold point
  rw [prepared.linearPosition_coordinates]
  unfold segmentPoint
  exact Vector3.ext (scalar Vector3.t) (scalar Vector3.r) (scalar Vector3.s)

/-- The original end of the chord reads the unchanged mesh vertex. -/
public theorem point_start (saved : AffineVertexChord mesh face plane vertex) :
    saved.point 0 = oldPosition prepared proposal (⟨face, vertex⟩ : Corner mesh.owner).vertex := by
  rw [saved.point_segment]
  exact AffineCut.segmentPoint_start _ _

/-- At one the chord reads the crossing of its actual original opposite paired cell. -/
public theorem point_finish (saved : AffineVertexChord mesh face plane vertex) :
    let edge := (Slot.interior saved.split.selected saved.split.side : Slot mesh.owner).edge
    saved.point 1 = segmentPoint (oldPosition prepared proposal edge.start)
      (oldPosition prepared proposal edge.finish) saved.cut.clock := by
  let edge := (Slot.interior saved.split.selected saved.split.side : Slot mesh.owner).edge
  let corner := (⟨face, vertex⟩ : Corner mesh.owner).next
  have original : edge = corner.edge :=
    (mesh.manifold.incidence.corner_edge _).symm.trans (congrArg Corner.edge saved.split.along)
  change saved.point 1 = segmentPoint (oldPosition prepared proposal edge.start)
    (oldPosition prepared proposal edge.finish) saved.cut.clock
  rw [original, saved.point_segment]
  have last : corner.next = (⟨face, Corner.previousPosition vertex⟩ : Corner mesh.owner) :=
    Corner.ext rfl (Corner.next_next_position vertex)
  change _ = segmentPoint (oldPosition prepared proposal corner.vertex)
    (oldPosition prepared proposal corner.next.vertex) saved.cut.clock
  rw [last]
  exact AffineCut.segmentPoint_finish _ _

/-- The actual selected original pair has distinct plane values in its retained direction. -/
private theorem edge_values_ne (saved : AffineVertexChord mesh face plane vertex) :
    let edge := (Slot.interior saved.split.selected saved.split.side : Slot mesh.owner).edge
    level plane (oldPosition prepared proposal edge.start) ≠
      level plane (oldPosition prepared proposal edge.finish) := by
  let edge := (Slot.interior saved.split.selected saved.split.side : Slot mesh.owner).edge
  let corner := (⟨face, vertex⟩ : Corner mesh.owner).next
  have original : edge = corner.edge :=
    (mesh.manifold.incidence.corner_edge _).symm.trans (congrArg Corner.edge saved.split.along)
  change level plane (oldPosition prepared proposal edge.start) ≠
    level plane (oldPosition prepared proposal edge.finish)
  rw [original]
  change level plane (oldPosition prepared proposal (⟨face, Corner.nextPosition vertex⟩ : Corner mesh.owner).vertex) ≠
    level plane (oldPosition prepared proposal
      (⟨face, Corner.nextPosition (Corner.nextPosition vertex)⟩ : Corner mesh.owner).vertex)
  rw [corner_level (Corner.nextPosition vertex), corner_level (Corner.nextPosition (Corner.nextPosition vertex)),
    Corner.next_next_position]
  intro equal
  exact (saved.cut.first.trans saved.cut.last).ne (congrArg (AffineCut.oriented saved.cut.reverse) equal)

/-- Retain the physical crossing on the same actual original paired edge selected by the split. -/
public def edgeCrossing (saved : AffineVertexChord mesh face plane vertex) : EdgeCrossing mesh plane :=
  ⟨saved.split.selected, saved.split.side, saved.cut.clock, saved.cut.clock_inside, edge_values_ne saved,
    (congrArg (level plane) saved.point_finish).symm.trans (saved.point_zero 1 ⟨by decide +kernel, le_rfl⟩)⟩

/-- The crossing witness retains the exact original paired cell that is subdivided. -/
public theorem edgeCrossing_pair (saved : AffineVertexChord mesh face plane vertex) :
    saved.edgeCrossing.pair = saved.split.selected := (rfl)

/-- The crossing witness gives the same endpoint as the affine cut of the original face. -/
public theorem edgeCrossing_point (saved : AffineVertexChord mesh face plane vertex) :
    saved.edgeCrossing.point = saved.point 1 := saved.point_finish.symm

/-- A neighboring transverse face crossing the same original pair meets at the same exact point. -/
public theorem point_eq_transverse (saved : AffineVertexChord mesh face plane vertex)
    (neighbor : AffineFaceCut mesh other plane) (exit : Bool)
    (same : saved.split.selected = neighbor.endpointPair exit) :
    saved.point 1 = neighbor.endpoint exit :=
  saved.edgeCrossing_point.symm.trans
    ((saved.edgeCrossing.point_eq_of_pair (neighbor.edgeCrossing exit)
      (saved.edgeCrossing_pair.trans (same.trans (neighbor.edgeCrossing_pair exit).symm))).trans
      (neighbor.edgeCrossing_point exit))

/-- The subdivided mesh keeps the old positions and appends exactly the computed crossing. -/
public def vertexPosition (saved : AffineVertexChord mesh face plane vertex) :
    Fin (proposal.vertexCount + 1) → Vector3 Rational :=
  Purelib.Data.Fin.lastCases (saved.point 1) (oldPosition prepared proposal)

/-- Every unchanged mesh vertex retains its exact original affine position. -/
public theorem vertexPosition_old (saved : AffineVertexChord mesh face plane vertex)
    (old : Fin proposal.vertexCount) :
    saved.vertexPosition (Insertion.oldVertex old) = oldPosition prepared proposal old := by
  unfold vertexPosition Insertion.oldVertex
  exact Purelib.Data.Fin.lastCases_castSucc _ _ _

/-- The new actual radial edge runs from the exact crossing back to the original vertex. -/
public theorem seam_positions (saved : AffineVertexChord mesh face plane vertex) :
    let edge := saved.split.target.internalEdges.get saved.split.seam
    saved.vertexPosition edge.start = saved.point 1 ∧ saved.vertexPosition edge.finish = saved.point 0 := by
  let edge := saved.split.target.internalEdges.get saved.split.seam
  have endpoints := saved.split.endpoints
  change edge = _ at endpoints
  change saved.vertexPosition edge.start = saved.point 1 ∧ saved.vertexPosition edge.finish = saved.point 0
  rw [endpoints]
  constructor
  · unfold vertexPosition Insertion.newVertex
    exact Purelib.Data.Fin.lastCases_last _ _
  · exact (saved.vertexPosition_old _).trans saved.point_start.symm

/-- The actual generated vertex-to-side chord insertion preserves the original whole-mesh Euler count. -/
public theorem euler_eq (saved : AffineVertexChord mesh face plane vertex) :
    saved.split.target.eulerCharacteristic = mesh.euler := saved.split.euler_eq.trans mesh.euler_eq_owner.symm

end AffineVertexChord
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
