module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Schedule.Seams

/-! # Every scheduled original plane cut through an original vertex has its final chord -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation
open EdgeSplit.Interior.Schedule (Whole)
open EdgeSplit.Interior.Schedule.Whole (ChordEdge ChordFits)
open AffineFaceCut (level oldPosition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {plane : Plane3 Rational} {face : Fin prepared.flat.faceCount} {vertex : Fin 3}

/-- The two original sides meeting the on-plane vertex have no strict interior sample. -/
private theorem vertexChord_only (bank : PlaneEdgeBank mesh plane) (cut : AffineVertexChord mesh face plane vertex)
    (other : Fin mesh.owner.internalEdges.length) (different : other ≠ cut.split.selected) (side : Bool)
    (inside : (mesh.manifold.incidence.corner (.interior other side)).face =
      (mesh.manifold.incidence.corner (.interior cut.split.selected cut.split.side)).face) :
    bank.sample other = none := by
  let checked := mesh.manifold.incidence
  let slot : Slot mesh.owner := .interior other side
  let outgoing := checked.corner slot
  let onPlane : Corner mesh.owner := ⟨face, vertex⟩
  have activeFace : outgoing.face = face := inside.trans (congrArg Corner.face cut.split.along)
  have vertexLevel : level plane (oldPosition prepared proposal onPlane.vertex) = 0 :=
    (congrArg (level plane) (mesh.corner_position prepared.ambient.proposal.positions onPlane)).trans cut.cut.zero
  have points := (checked.corner_edge slot).symm
  refine (bank.get other).sample_none_of_endpoint side ?_
  change level plane (oldPosition prepared proposal slot.edge.start) = 0 ∨
    level plane (oldPosition prepared proposal slot.edge.finish) = 0
  rw [points]
  rcases Corner.cyclic_positions vertex outgoing.position with first | crossed | last
  · have original : outgoing = onPlane := Corner.ext activeFace first
    apply Or.inl
    change level plane (oldPosition prepared proposal outgoing.vertex) = 0
    rw [original]
    exact vertexLevel
  · have original : outgoing = onPlane.next := Corner.ext activeFace crossed
    have same := congrArg checked.slot (original.trans cut.split.along.symm)
    change checked.slot (checked.corner slot) =
      checked.slot (checked.corner (.interior cut.split.selected cut.split.side)) at same
    rw [checked.slot_corner, checked.slot_corner] at same
    exact (different (Slot.interior.inj same).1).elim
  · have nextPosition : outgoing.next.position = onPlane.position :=
      (congrArg Corner.nextPosition last).trans (Corner.next_previous_position vertex)
    have original : outgoing.next = onPlane := Corner.ext (left := outgoing.next) (right := onPlane)
      activeFace nextPosition
    apply Or.inr
    change level plane (oldPosition prepared proposal outgoing.next.vertex) = 0
    rw [original]
    exact vertexLevel

/-- Its opposite-edge request is exactly the cut's original intersection. -/
private theorem vertexChord_requested (bank : PlaneEdgeBank mesh plane)
    (cut : AffineVertexChord mesh face plane vertex) : bank.sample cut.split.selected = some (cut.point 1) := by
  have retained := bank.sample_eq cut.edgeCrossing
  rw [cut.edgeCrossing_pair, cut.edgeCrossing_point] at retained
  exact retained

/-- Build the actual final edge of an original vertex chord in the normal whole plane schedule.

This uses the first visit to the sole original opposite-edge request.
Unrelated earlier visits keep the original triangle whole, and later visits
keep the actual radial edge and its same two original face descendants.
-/
public def vertexChordEdge (bank : PlaneEdgeBank mesh plane) (cut : AffineVertexChord mesh face plane vertex) :
    let run := bank.run
    let placed := bank.checkVertex run cut
    ChordEdge run face (run.oldVertex (⟨face, vertex⟩ : Corner mesh.owner).vertex) placed.last.val := by
  let run := bank.run
  let placed := bank.checkVertex run cut
  let checked := mesh.manifold.incidence
  let onPlane : Corner mesh.owner := ⟨face, vertex⟩
  let saved := Whole.vertexChord checked (oldPosition prepared proposal) bank.sample cut.split.selected cut.split.side
    (cut.point 1) (vertexChord_requested bank cut) (vertexChord_only bank cut)
  let forward : Slot run.triangulation.2.2 := .interior saved.val false
  let backward : Slot run.triangulation.2.2 := .interior saved.val true
  have turn : backward.edge = forward.edge.reverse := Slot.opposite_edge saved.val false
  have appended : run.inserted cut.split.selected = some forward.edge.start := saved.property.1
  have located : run.inserted cut.split.selected = some placed.last.val :=
    (congrArg run.inserted cut.edgeCrossing_pair).symm.trans placed.last.property.1
  have sameAppend : forward.edge.start = placed.last.val := Option.some.inj (appended.symm.trans located)
  have opposite : (checked.corner (.interior cut.split.selected cut.split.side)).previous = onPlane :=
    (congrArg Corner.previous cut.split.along).trans (Corner.previous_next onPlane)
  have originalEnd : forward.edge.finish = run.oldVertex onPlane.vertex := by
    have same := saved.property.2.2.1
    change forward.edge.finish =
      run.oldVertex (checked.corner (.interior cut.split.selected cut.split.side)).previous.vertex at same
    rw [opposite] at same
    exact same
  have ofFace := congrArg Corner.face cut.split.along
  refine ⟨saved.val, true, ?_⟩
  change backward.edge.start = run.oldVertex onPlane.vertex ∧ backward.edge.finish = placed.last.val ∧ _
  rw [turn]
  exact ⟨originalEnd, sameAppend, (saved.property.2.2.2 true).trans ofFace,
    (saved.property.2.2.2 false).trans ofFace⟩

/-- The exact finite lookup of an actual original vertex cut always finds a final edge. -/
public theorem checkVertex_found (bank : PlaneEdgeBank mesh plane) (cut : AffineVertexChord mesh face plane vertex) :
    let placed := bank.checkVertex bank.run cut
    ∃ edge, placed.seam = .found edge := by
  let placed := bank.checkVertex bank.run cut
  let actual := bank.vertexChordEdge cut
  cases reading : placed.seam with
  | found edge => exact ⟨edge, reading⟩
  | missing different => exact (different actual.pair actual.side actual.fits).elim

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank
