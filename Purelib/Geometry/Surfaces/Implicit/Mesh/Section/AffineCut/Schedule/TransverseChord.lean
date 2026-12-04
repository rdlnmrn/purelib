module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Schedule.Seams

/-! # Every scheduled strict transverse plane cut has its final chord -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation
open EdgeSplit.Interior.Schedule (Whole)
open EdgeSplit.Interior.Schedule.Whole (ChordEdge)
open AffineFaceCut (level oldPosition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {plane : Plane3 Rational} {face : Fin prepared.flat.faceCount}

/-- An original third side has same-sign endpoint readings and therefore no strict interior request. -/
private theorem transverse_only (bank : PlaneEdgeBank mesh plane) (cut : AffineFaceCut mesh face plane) :
    cut.arc.OtherEdgesUnrequested bank.sample := by
  intro other fromEntry fromExit side incident
  let checked := mesh.manifold.incidence
  let slot : Slot mesh.owner := .interior other side
  let outgoing := checked.corner slot
  let apex := cut.crossing.apex
  have activeFace : outgoing.face = face := incident.trans (congrArg Corner.face cut.entry)
  rcases Corner.cyclic_positions apex outgoing.position with atApex | next | previous
  · have first : outgoing = (⟨face, apex⟩ : Corner mesh.owner) := Corner.ext activeFace atApex
    have matched := congrArg checked.slot (first.trans cut.entry.symm)
    change checked.slot (checked.corner slot) =
      checked.slot (checked.corner (.interior cut.arc.entry cut.arc.entrySide)) at matched
    rw [checked.slot_corner, checked.slot_corner] at matched
    exact (fromEntry (Slot.interior.inj matched).1).elim
  · let start : Corner mesh.owner := ⟨face, Corner.nextPosition apex⟩
    let finish : Corner mesh.owner := ⟨face, Corner.previousPosition apex⟩
    have first : outgoing = start := Corner.ext activeFace next
    have lastPosition : outgoing.next.position = finish.position :=
      (congrArg Corner.nextPosition next).trans (Corner.next_next_position apex)
    have last : outgoing.next = finish := Corner.ext (left := outgoing.next) (right := finish)
      activeFace lastPosition
    have directed : slot.edge = outgoing.edge := (checked.corner_edge slot).symm
    have reading (index : Fin 3) :
        level plane (oldPosition prepared proposal (⟨face, index⟩ : Corner mesh.owner).vertex) =
          prepared.affineFaceLevels face plane index :=
      congrArg (level plane) (mesh.corner_position prepared.ambient.proposal.positions ⟨face, index⟩)
    apply (bank.get other).sample_none_of_same_sign side cut.crossing.reverse
    · change 0 < AffineCut.oriented cut.crossing.reverse (level plane (oldPosition prepared proposal slot.edge.start))
      rw [directed]
      change 0 < AffineCut.oriented cut.crossing.reverse (level plane (oldPosition prepared proposal outgoing.vertex))
      rw [first, reading (Corner.nextPosition apex)]
      exact cut.crossing.fits.2.1
    · change 0 < AffineCut.oriented cut.crossing.reverse (level plane (oldPosition prepared proposal slot.edge.finish))
      rw [directed]
      change 0 < AffineCut.oriented cut.crossing.reverse
        (level plane (oldPosition prepared proposal outgoing.next.vertex))
      rw [last, reading (Corner.previousPosition apex)]
      exact cut.crossing.fits.2.2
  · have last : outgoing = (⟨face, Corner.previousPosition apex⟩ : Corner mesh.owner) :=
      Corner.ext activeFace previous
    have matched := congrArg checked.slot (last.trans cut.exit.symm)
    change checked.slot (checked.corner slot) =
      checked.slot (checked.corner (.interior cut.arc.exit cut.arc.exitSide)) at matched
    rw [checked.slot_corner, checked.slot_corner] at matched
    exact (fromExit (Slot.interior.inj matched).1).elim

/-- The retained original transverse endpoints are exactly the two scheduled samples. -/
private theorem transverse_requested (bank : PlaneEdgeBank mesh plane) (cut : AffineFaceCut mesh face plane)
    (exit : Bool) : bank.sample (cut.endpointPair exit) = some (cut.endpoint exit) := by
  have retained := bank.sample_eq (cut.edgeCrossing exit)
  rw [cut.edgeCrossing_pair, cut.edgeCrossing_point] at retained
  exact retained

/-- Construct the final transverse chord in the normal whole plane schedule.

The two original requests supply the endpoints. The final edge comes from
the second actual split in the request order and its preserved incidence.
-/
public def transverseChordEdge (bank : PlaneEdgeBank mesh plane) (cut : AffineFaceCut mesh face plane) :
    let run := bank.run
    let placed := bank.checkTransverse run cut
    ChordEdge run face placed.first.val placed.last.val := by
  let run := bank.run
  let placed := bank.checkTransverse run cut
  let checked := mesh.manifold.incidence
  let saved := Whole.edgeChord checked (oldPosition prepared proposal) bank.sample cut.arc
    (cut.endpoint false) (cut.endpoint true) (transverse_requested bank cut false)
    (transverse_requested bank cut true) (transverse_only bank cut)
  let actual : Slot run.triangulation.2.2 := .interior saved.val.1 saved.val.2
  have first : run.inserted cut.arc.entry = some placed.first.val :=
    (congrArg run.inserted (cut.edgeCrossing_pair false)).symm.trans placed.first.property.1
  have last : run.inserted cut.arc.exit = some placed.last.val :=
    (congrArg run.inserted (cut.edgeCrossing_pair true)).symm.trans placed.last.property.1
  have entryRead : run.inserted cut.arc.entry = some actual.edge.start := saved.property.1
  have exitRead : run.inserted cut.arc.exit = some actual.edge.finish := saved.property.2.1
  have originalFace := congrArg Corner.face cut.entry
  exact ⟨saved.val.1, saved.val.2, Option.some.inj (entryRead.symm.trans first),
    Option.some.inj (exitRead.symm.trans last), (saved.property.2.2 saved.val.2).trans originalFace,
    (saved.property.2.2 (!saved.val.2)).trans originalFace⟩

/-- Every actual strict transverse original cut is found by the exact scheduled endpoint lookup. -/
public theorem checkTransverse_found (bank : PlaneEdgeBank mesh plane) (cut : AffineFaceCut mesh face plane) :
    let placed := bank.checkTransverse bank.run cut
    ∃ edge, placed.seam = .found edge := by
  let placed := bank.checkTransverse bank.run cut
  let actual := bank.transverseChordEdge cut
  cases reading : placed.seam with
  | found edge => exact ⟨edge, reading⟩
  | missing different => exact (different actual.pair actual.side actual.fits).elim

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank
