module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.FilteredIncidence

/-! Ordinary-import checks of original filtered incidence and area readback. -/

namespace TestPurelib.Geometry.SphereSectorFilteredIncidence

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- A cut triangle with an endpoint on the unit box. -/
private def triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

/-- The same triangle with the original vertex order reversed. -/
private def reversedTriangle : CoordinateTriangle := ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩

/-- A bounded optional list lookup returns the same indexed occurrence. -/
private theorem listGetElem_at {α : Type} :
    ∀ (values : List α) (index : Nat) (bound : index < values.length),
      values[index]? = some (values[index]'bound)
  | [], _, bound => False.elim (Nat.not_lt_zero _ bound)
  | _ :: _, 0, _ => rfl
  | _ :: tail, index + 1, bound => listGetElem_at tail index (Nat.lt_of_succ_lt_succ bound)

/-- The leaf at original index two is selected. -/
private theorem selected2 : selectedIndex (filteredIncidence Box.unit triangle).selected.val 2 = true := by
  obtain ⟨bound, contained⟩ := unitBox_skewTriangle_leaf2_contained
  exact ((filteredIncidence Box.unit triangle).selectedIndex_contained ⟨2, bound⟩).mpr contained

/-- The leaf at original index three is not selected. -/
private theorem notSelected3 : selectedIndex (filteredIncidence Box.unit triangle).selected.val 3 = false := by
  obtain ⟨bound, outside⟩ := unitBox_skewTriangle_leaf3_notContained
  cases selected : selectedIndex (filteredIncidence Box.unit triangle).selected.val 3 with
  | false => rfl
  | true =>
      exact (outside (((filteredIncidence Box.unit triangle).selectedIndex_contained ⟨3, bound⟩).mp selected)).elim

/-- The leaf at original index six is selected. -/
private theorem selected6 : selectedIndex (filteredIncidence Box.unit triangle).selected.val 6 = true := by
  obtain ⟨bound, contained⟩ := unitBox_skewTriangle_leaf6_contained
  exact ((filteredIncidence Box.unit triangle).selectedIndex_contained ⟨6, bound⟩).mpr contained

/-- The reversed cut's leaf at original index zero is not selected. -/
private theorem reverseNotSelected0 :
    selectedIndex (filteredIncidence Box.unit reversedTriangle).selected.val 0 = false := by
  obtain ⟨bound, outside⟩ := unitBox_reverseSkewTriangle_leaf0_notContained
  cases selected : selectedIndex (filteredIncidence Box.unit reversedTriangle).selected.val 0 with
  | false => rfl
  | true =>
      exact (outside
        (((filteredIncidence Box.unit reversedTriangle).selectedIndex_contained ⟨0, bound⟩).mp selected)).elim

/-- The reversed cut's leaf at original index three is selected. -/
private theorem reverseSelected3 :
    selectedIndex (filteredIncidence Box.unit reversedTriangle).selected.val 3 = true := by
  obtain ⟨bound, contained⟩ := unitBox_reverseSkewTriangle_leaf3_contained
  exact ((filteredIncidence Box.unit reversedTriangle).selectedIndex_contained ⟨3, bound⟩).mpr contained

/-- The actual original seam bank has the kernel-checked source count. -/
example : (filteredIncidence Box.unit triangle).incidence.indexedSeams.1.length = 6 := by
  rw [filteredIncidence_incidence]
  exact unitBox_skewTriangle_seamCount

/-- The original bank's reverse-only seam position retains both face and side indices. -/
example :
    ((filteredIncidence Box.unit triangle).incidence.indexedSeams.1[2]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (3, 1, 2, 2) := by
  rw [filteredIncidence_incidence]
  exact unitBox_skewTriangle_seam2

/-- The original bank's both-selected seam retains both face and side indices. -/
example :
    ((filteredIncidence Box.unit triangle).incidence.indexedSeams.1[3]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (6, 1, 2, 0) := by
  rw [filteredIncidence_incidence]
  exact unitBox_skewTriangle_seam3

/-- The original selected loop retains its face and cyclic side indices. -/
example :
    ((filteredIncidence Box.unit triangle).incidence.indexedSeams.2[0]?).map
      (fun loop => (loop.side.val.source.val, loop.side.val.first.val)) = some (2, 1) := by
  rw [filteredIncidence_incidence]
  exact unitBox_skewTriangle_loop0

/-- The reversed cut's forward-only seam retains its original face and side indices. -/
example :
    ((filteredIncidence Box.unit reversedTriangle).incidence.indexedSeams.1[4]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (3, 1, 0, 2) := by
  rw [filteredIncidence_incidence]
  exact unitBox_reverseSkewTriangle_seam4

/-- The cached selection retains the five original indices used by these bank entries. -/
example : selectedIndex (filteredIncidence Box.unit triangle).selected.val 2 = true ∧
    selectedIndex (filteredIncidence Box.unit triangle).selected.val 3 = false ∧
    selectedIndex (filteredIncidence Box.unit triangle).selected.val 6 = true ∧
    selectedIndex (filteredIncidence Box.unit reversedTriangle).selected.val 0 = false ∧
    selectedIndex (filteredIncidence Box.unit reversedTriangle).selected.val 3 = true :=
  ⟨selected2, notSelected3, selected6, reverseNotSelected0, reverseSelected3⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.originalIncidenceWork in
/-- Original seam two is classified reverse-only using its retained selection. -/
private theorem originalSeam2_reverseOnly :
    ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[2]?).map
      (seamDisposition (filteredIncidence Box.unit triangle).selected.val) = some .reverseOnly := by
  have bound : 2 < (boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1.length := by
    have count : (boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1.length = 6 :=
      unitBox_skewTriangle_seamCount
    rw [count]
    decide
  have tags : ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[2]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (3, 1, 2, 2) :=
    unitBox_skewTriangle_seam2
  rw [listGetElem_at ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1) 2 bound] at tags ⊢
  have values := Option.some.inj tags
  have forward := congrArg (fun item : Nat × Nat × Nat × Nat => item.1) values
  have reverse := congrArg (fun item : Nat × Nat × Nat × Nat => item.2.2.1) values
  change ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[2]'bound).forwardSide.val.source.val
      = 3 at forward
  change ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[2]'bound).reverseSide.val.source.val
      = 2 at reverse
  change some (seamDisposition (filteredIncidence Box.unit triangle).selected.val _) = _
  congr 1
  unfold seamDisposition
  rw [forward, reverse, notSelected3, selected2]
  rfl

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.originalIncidenceWork in
/-- Original seam three is classified as selected on both sides. -/
private theorem originalSeam3_both :
    ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[3]?).map
      (seamDisposition (filteredIncidence Box.unit triangle).selected.val) = some .both := by
  have bound : 3 < (boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1.length := by
    have count : (boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1.length = 6 :=
      unitBox_skewTriangle_seamCount
    rw [count]
    decide
  have tags : ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[3]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (6, 1, 2, 0) :=
    unitBox_skewTriangle_seam3
  rw [listGetElem_at ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1) 3 bound] at tags ⊢
  have values := Option.some.inj tags
  have forward := congrArg (fun item : Nat × Nat × Nat × Nat => item.1) values
  have reverse := congrArg (fun item : Nat × Nat × Nat × Nat => item.2.2.1) values
  change ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[3]'bound).forwardSide.val.source.val
      = 6 at forward
  change ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.1[3]'bound).reverseSide.val.source.val
      = 2 at reverse
  change some (seamDisposition (filteredIncidence Box.unit triangle).selected.val _) = _
  congr 1
  unfold seamDisposition
  rw [forward, reverse, selected6, selected2]
  rfl

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.originalIncidenceWork in
/-- The first original loop's face is selected in the cached occurrence list. -/
private theorem originalLoop0_selected :
    ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.2[0]?).map
      (fun loop => selectedIndex (filteredIncidence Box.unit triangle).selected.val loop.side.val.source.val) =
      some true := by
  have bound : 0 < (boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.2.length :=
    unitBox_skewTriangle_loopBound
  have tags : ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.2[0]?).map
      (fun loop => (loop.side.val.source.val, loop.side.val.first.val)) = some (2, 1) := unitBox_skewTriangle_loop0
  rw [listGetElem_at ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.2) 0 bound] at tags ⊢
  have values := Option.some.inj tags
  have source := congrArg Prod.fst values
  change ((boxLineSequence Box.unit triangle).originalIncidenceWork.indexedSeams.2[0]'bound).side.val.source.val =
    2 at source
  change some (selectedIndex (filteredIncidence Box.unit triangle).selected.val _) = _
  rw [source, selected2]

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.originalIncidenceWork in
/-- Reversed original seam four is classified forward-only. -/
private theorem reverseSeam4_forwardOnly :
    ((boxLineSequence Box.unit reversedTriangle).originalIncidenceWork.indexedSeams.1[4]?).map
      (seamDisposition (filteredIncidence Box.unit reversedTriangle).selected.val) = some .forwardOnly := by
  have bound : 4 < (boxLineSequence Box.unit reversedTriangle).originalIncidenceWork.indexedSeams.1.length :=
    unitBox_reverseSkewTriangle_seamBound
  have tags : ((boxLineSequence Box.unit reversedTriangle).originalIncidenceWork.indexedSeams.1[4]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (3, 1, 0, 2) :=
    unitBox_reverseSkewTriangle_seam4
  rw [listGetElem_at ((boxLineSequence Box.unit reversedTriangle).originalIncidenceWork.indexedSeams.1)
    4 bound] at tags ⊢
  have values := Option.some.inj tags
  have forward := congrArg (fun item : Nat × Nat × Nat × Nat => item.1) values
  have reverse := congrArg (fun item : Nat × Nat × Nat × Nat => item.2.2.1) values
  let pair := (boxLineSequence Box.unit reversedTriangle).originalIncidenceWork.indexedSeams.1[4]'bound
  change pair.forwardSide.val.source.val = 3 at forward
  change pair.reverseSide.val.source.val = 0 at reverse
  change some (seamDisposition (filteredIncidence Box.unit reversedTriangle).selected.val _) = _
  congr 1
  unfold seamDisposition
  rw [forward, reverse, reverseSelected3, reverseNotSelected0]
  rfl

/-- The actual filter identifies original indices without collapsing equal faces. -/
example (index : Nat) :
    selectedIndex (retainedOccurrences Box.unit triangle) index = true ↔
      ∃ face, (face, index) ∈ retainedOccurrences Box.unit triangle :=
  selectedIndex_spec _ _

/-- Every actual seam and loop occurrence is returned in the original bank order. -/
example :
    let work := filteredIncidence Box.unit triangle
    work.classifiedSeams.map Prod.fst = work.incidence.indexedSeams.1.zipIdx ∧
      work.classifiedLoops.map Prod.fst = work.incidence.indexedSeams.2.zipIdx :=
  ⟨FilteredIncidence.classifiedSeams_readback _, FilteredIncidence.classifiedLoops_readback _⟩

/-- The cached selected leaves feed the actual clipped-area consumer. -/
example :
    cellArea Box.unit triangle =
      CoordinateFan.areaSum ((filteredIncidence Box.unit triangle).selected.val.map Prod.fst) :=
  (filteredIncidence Box.unit triangle).cellArea_eq ⟨by decide, by decide⟩

/-- A duplicate face retains two distinct original indices and three cyclic slots each. -/
example : (selectedSides [(triangle, 4), (triangle, 9)]).map (fun side => (side.1.2, side.2.val)) =
    [(4, 0), (4, 1), (4, 2), (9, 0), (9, 1), (9, 2)] := by decide +kernel

/-- An enumerated side recovers its original leaf position, cyclic slot and endpoints. -/
example (face : CoordinateTriangle) (index : Nat) (slot : Fin 3)
    (member : ((face, index), slot) ∈ selectedSides (retainedOccurrences Box.unit triangle)) :
    let faceMember := (selectedSides_mem _ _ _).mp member
    let side := retainedOccurrenceSide Box.unit triangle face index faceMember slot
    side.val.source.val = index ∧ side.val.first = slot ∧
      sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val = coordinateSide face slot := by
  let faceMember := (selectedSides_mem _ _ _).mp member
  exact ⟨(retainedOccurrenceSide_indices Box.unit triangle face index faceMember slot).1,
    (retainedOccurrenceSide_indices Box.unit triangle face index faceMember slot).2,
    retainedOccurrenceSide_coordinates Box.unit triangle face index faceMember slot⟩

/-- Index tests distinguish selected repeated faces at two positions from a missing position. -/
example : selectedIndex [(triangle, 4), (triangle, 9)] 4 = true ∧
    selectedIndex [(triangle, 4), (triangle, 9)] 9 = true ∧
    selectedIndex [(triangle, 4), (triangle, 9)] 5 = false := by decide +kernel

/-- A selected original leaf index is tied to that exact face occurrence. -/
example (index : Fin (boxLineSequence Box.unit triangle).leaves.length) :
    selectedIndex (filteredIncidence Box.unit triangle).selected.val index.val = true ↔
      ((boxLineSequence Box.unit triangle).leaves[index.val]'index.isLt, index.val) ∈
        (filteredIncidence Box.unit triangle).selected.val :=
  (filteredIncidence Box.unit triangle).selectedIndex_original index

/-- A collapsed leaf is retained separately at distinct original positions. -/
private def collapsed : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- All three zero-length sides survive for each occurrence of the collapsed leaf. -/
example : (selectedSides [(collapsed, 2), (collapsed, 7)]).map
    (fun side => (side.1.2, side.2.val)) = [(2, 0), (2, 1), (2, 2), (7, 0), (7, 1), (7, 2)] := by
  decide +kernel

/-- A cyclic side of the collapsed leaf reads its two identical endpoints. -/
example : selectedSideCoordinates ((collapsed, 2), 0) = (⟨0, 0⟩, ⟨0, 0⟩) := rfl

end TestPurelib.Geometry.SphereSectorFilteredIncidence
