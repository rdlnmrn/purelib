module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
-- Reduce the complete decision readiness predicate in its impossible branches.
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
public import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Tactic.QuotientFreeOmega
-- Read the original edge position from the retained list split.

/-! # The selected recovery crossing

The crossing below belongs to the actual selected attempt. It is independent
of the side chosen by the nonzero crossing count.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Traverse the same ordered edge pairs while retaining each earlier cyclic slot.

Each group uses the original suffix search and retains its original ordering;
the slot distinguishes equal candidate values produced from coincident corners.
-/
@[expose] def edgeCandidatesWithSideFrom (faces before : List CoordinateTriangle) :
    (remaining : List CoordinateTriangle) → faces = before ++ remaining →
      List (Fin 3 × EdgeCandidate faces)
  | [], _ => []
  | face :: rest, split =>
      let cycle : CyclicFace face face.first face.second face.third := .inl (by cases face; rfl)
      let firstLeft : EdgeLocation face.first face.second faces :=
        ⟨before, face, rest, split, face.third, cycle⟩
      let secondLeft : EdgeLocation face.second face.third faces :=
        ⟨before, face, rest, split, face.first, cycle.rotate⟩
      let thirdLeft : EdgeLocation face.third face.first faces :=
        ⟨before, face, rest, split, face.second, cycle.rotate.rotate⟩
      let firstPairs := firstLeft.pairsAfter [] rest (by rfl)
      let secondPairs := secondLeft.pairsAfter [] rest (by rfl)
      let thirdPairs := thirdLeft.pairsAfter [] rest (by rfl)
      let nextSplit : faces = (before ++ [face]) ++ rest := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      let later := edgeCandidatesWithSideFrom faces (before ++ [face]) rest nextSplit
      firstPairs.map (fun pair => (0, ⟨face.second, face.first, pair⟩)) ++
        secondPairs.map (fun pair => (1, ⟨face.third, face.second, pair⟩)) ++
        thirdPairs.map (fun pair => (2, ⟨face.first, face.third, pair⟩)) ++ later

/-- Erasing cyclic slots reproduces the original ordered edge traversal. -/
theorem edgeCandidatesWithSideFrom_erase (faces before : List CoordinateTriangle)
    (remaining : List CoordinateTriangle) (split : faces = before ++ remaining) :
    (edgeCandidatesWithSideFrom faces before remaining split).map Prod.snd =
      edgeCandidatesFrom faces before remaining split := by
  induction remaining generalizing before with
  | nil => rfl
  | cons face rest ih =>
      simp only [edgeCandidatesWithSideFrom, edgeCandidatesFrom,
        Purelib.Data.List.Map.map_append, Purelib.Data.List.Map.map_map, Function.comp_def,
        ih, -eq_self, -iff_self]
      rfl

private theorem EdgeLocation.indexedSideAt_coordinates {faces : List CoordinateTriangle}
    {first last : Canonical} (edge : EdgeLocation first last faces) (slot : Fin 3) :
    sourceCoordinates faces (indexedSideAt edge.faceIndex slot).val = coordinateSide edge.face slot := by
  have bound : edge.before.length + 0 < (edge.before ++ edge.face :: edge.after).length := by
    simp only [List.length_append, List.length_cons, Nat.add_zero, -eq_self, -iff_self]
    omega0
  have read := Purelib.Data.List.Append.getElem_append_right edge.before
    (edge.face :: edge.after) 0 (Nat.zero_lt_succ _) bound
  have face : faces[edge.faceIndex.val]'edge.faceIndex.isLt = edge.face :=
    (getElem_congr edge.split_eq (rfl : edge.faceIndex.val = edge.before.length)
      edge.faceIndex.isLt).trans (read.trans (by rfl))
  have coordinates := (indexedSideAt edge.faceIndex slot).coordinates
  change sourceCoordinates faces (indexedSideAt edge.faceIndex slot).val =
    coordinateSide (faces[edge.faceIndex.val]'edge.faceIndex.isLt) slot at coordinates
  exact coordinates.trans (congrArg (fun value => coordinateSide value slot) face)

private theorem edgeCandidatesWithSide_group {faces : List CoordinateTriangle} {first last : Canonical}
    (edge : EdgeLocation last first faces) (slot : Fin 3)
    (coordinates : coordinateSide edge.face slot = (last, first))
    (item : Fin 3 × EdgeCandidate faces)
    (member : item ∈ (edge.pairsAfter [] edge.after rfl).map
      (fun pair => (slot, (⟨first, last, pair⟩ : EdgeCandidate faces)))) :
    ∃ side : IndexedSide faces, side.val.source = item.2.pair.left.faceIndex ∧
      side.val.first = item.1 ∧ sourceCoordinates faces side.val = (item.2.last, item.2.first) := by
  obtain ⟨pair, pairMember, same⟩ := Map.mem_map.mp member
  cases same
  have leftEq := edge.pairsAfter_left [] edge.after rfl pair pairMember
  refine ⟨indexedSideAt pair.left.faceIndex slot, rfl, rfl, ?_⟩
  rw [leftEq]
  exact (edge.indexedSideAt_coordinates slot).trans coordinates

/-- Each tracked candidate's tag names its actual earlier cyclic side.

The source is the candidate's retained face occurrence and the coordinates
are read in the reverse direction used by the original ordered pair. Equal
coordinates do not collapse different tags or face positions.
-/
theorem edgeCandidatesWithSideFrom_side {faces before remaining : List CoordinateTriangle}
    (split : faces = before ++ remaining) (item : Fin 3 × EdgeCandidate faces)
    (member : item ∈ edgeCandidatesWithSideFrom faces before remaining split) :
    ∃ side : IndexedSide faces, side.val.source = item.2.pair.left.faceIndex ∧
      side.val.first = item.1 ∧ sourceCoordinates faces side.val = (item.2.last, item.2.first) := by
  induction remaining generalizing before with
  | nil =>
      change item ∈ [] at member
      cases member
  | cons face rest ih =>
      let cycle : CyclicFace face face.first face.second face.third := .inl (by cases face; rfl)
      let a : EdgeLocation face.first face.second faces := ⟨before, face, rest, split, face.third, cycle⟩
      let b : EdgeLocation face.second face.third faces := ⟨before, face, rest, split, face.first, cycle.rotate⟩
      let c : EdgeLocation face.third face.first faces := ⟨before, face, rest, split, face.second, cycle.rotate.rotate⟩
      let nextSplit : faces = (before ++ [face]) ++ rest := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      simp only [edgeCandidatesWithSideFrom] at member
      rcases Membership.mem_append.mp member with abc | later
      · rcases Membership.mem_append.mp abc with ab | cMember
        · rcases Membership.mem_append.mp ab with aMember | bMember
          · exact edgeCandidatesWithSide_group a 0 rfl item aMember
          · exact edgeCandidatesWithSide_group b 1 rfl item bMember
        · exact edgeCandidatesWithSide_group c 2 rfl item cMember
      · exact ih nextSplit later

/-- Retain the earlier cyclic slot for each entry of the original candidate bank. -/
@[expose] def edgeCandidatesWithSide (faces : List CoordinateTriangle) :
    List (Fin 3 × EdgeCandidate faces) :=
  edgeCandidatesWithSideFrom faces [] faces rfl

/-- Forgetting retained slots recovers the exact original candidate bank. -/
theorem edgeCandidatesWithSide_erase (faces : List CoordinateTriangle) :
    (edgeCandidatesWithSide faces).map Prod.snd = edgeCandidates faces :=
  edgeCandidatesWithSideFrom_erase faces [] faces rfl

/-- Project the original recovery bank to its actual ordered edge pairs. -/
theorem recoveryCandidates_edges (faces : List CoordinateTriangle) (first last : Canonical) :
    (recoveryCandidates faces first last).map
      (fun candidate => (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces)) =
        edgeCandidates faces := by
  unfold recoveryCandidates
  rw [Purelib.Data.List.Map.map_map]
  change (edgeCandidates faces).map id = edgeCandidates faces
  exact Purelib.Data.List.Map.map_id _

/-- Read the selected attempt at its original annotated edge-bank position.

The bounded index is the length of the actual skipped prefix. Its pair equals
the selected candidate's own pair, without re-preparing any recovery checks.
-/
theorem RecoverySelection.tracked_position {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    ∃ index : Fin (edgeCandidatesWithSide faces).length,
      index.val = selection.before.length ∧
        ((edgeCandidatesWithSide faces)[index.val]'index.isLt).2 =
          (⟨selection.selected.candidate.first, selection.selected.candidate.last,
            selection.selected.candidate.pair⟩ : EdgeCandidate faces) := by
  let tracked := edgeCandidatesWithSide faces
  let original := recoveryCandidates faces first last
  let previous := selection.before.map RecoveryAttempt.candidate
  let toEdge := fun candidate : RecoveryCandidate faces first last =>
    (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces)
  have previousLength : previous.length = selection.before.length :=
    Purelib.Data.List.Map.length_map _ _
  have originalBound : selection.before.length < original.length := by
    have bound : selection.before.length < (previous ++ selection.selected.candidate :: selection.after).length := by
      rw [List.length_append, previousLength]
      simp only [List.length_cons, -eq_self, -iff_self]
      omega0
    exact Eq.mpr (congrArg (fun length : Nat => selection.before.length < length)
      (congrArg List.length selection.split_eq)) bound
  have originalMapLength : (original.map toEdge).length = original.length :=
    Purelib.Data.List.Map.length_map _ _
  have trackedMapLength : (tracked.map Prod.snd).length = tracked.length :=
    Purelib.Data.List.Map.length_map _ _
  have originalLength : original.length = (edgeCandidates faces).length :=
    originalMapLength.symm.trans (congrArg List.length (recoveryCandidates_edges faces first last))
  have trackedLength : tracked.length = (edgeCandidates faces).length :=
    trackedMapLength.symm.trans (congrArg List.length (edgeCandidatesWithSide_erase faces))
  have trackedBound : selection.before.length < tracked.length :=
    trackedLength.symm ▸ (originalLength ▸ originalBound)
  let index : Fin tracked.length := ⟨selection.before.length, trackedBound⟩
  refine ⟨index, rfl, ?_⟩
  have trackedMappedBound : index.val < (tracked.map Prod.snd).length := trackedMapLength.symm ▸ index.isLt
  have originalMappedBound : index.val < (original.map toEdge).length :=
    originalMapLength.symm ▸ originalBound
  have trackedRead := Purelib.Data.List.Map.getElem_map Prod.snd tracked index.val index.isLt trackedMappedBound
  have originalMapRead := Purelib.Data.List.Map.getElem_map toEdge original index.val originalBound originalMappedBound
  have trackedEq := getElem_congr (edgeCandidatesWithSide_erase faces)
    (rfl : index.val = index.val) trackedMappedBound
  have originalEq := getElem_congr (recoveryCandidates_edges faces first last)
    (rfl : index.val = index.val) originalMappedBound
  have splitBound : previous.length + 0 <
      (previous ++ selection.selected.candidate :: selection.after).length := by
    rw [List.length_append]
    simp only [List.length_cons, Nat.add_zero, -eq_self, -iff_self]
    omega0
  have splitRead := Purelib.Data.List.Append.getElem_append_right previous
    (selection.selected.candidate :: selection.after) 0 (Nat.zero_lt_succ _) splitBound
  have sameIndex : selection.before.length = previous.length + 0 := by
    rw [Nat.add_zero, previousLength]
  have originalRead := getElem_congr selection.split_eq sameIndex originalBound
  exact trackedRead.symm.trans (trackedEq.trans (originalEq.symm.trans
    (originalMapRead.trans (congrArg toEdge (originalRead.trans (splitRead.trans (by rfl)))))))

/-- A ready complete decision retains the strict crossing of its own old edge. -/
theorem RecoveryCandidate.ProgressCheck.Complete.strictCrossing
    {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete)
    (ready : complete.Ready) :
    StrictEdgeCrossing first last candidate.first candidate.last := by
  cases complete with
  | initialIncomplete _ => exact ready.elim
  | recovered oldReady _ => exact candidate.checked.strictCrossing oldReady
  | crossed _ _ _ => exact ready.elim
  | clear oldReady _ => exact candidate.checked.strictCrossing oldReady

/-- The selected attempt in an ordered recovery search crosses the actual target. -/
theorem RecoverySelection.strictCrossing
    {faces : List CoordinateTriangle} {first last : Canonical}
    {candidates : List (RecoveryCandidate faces first last)}
    (selection : RecoverySelection candidates) :
    StrictEdgeCrossing first last selection.selected.candidate.first selection.selected.candidate.last :=
  selection.selected.complete.strictCrossing selection.ready

/-- A directed edge is determined by its actual original face position.

The retained list split fixes the face and surrounding occurrences, and the
cyclic presentation fixes its opposite coordinate. Equal face values at other
positions remain distinct.
-/
theorem EdgeLocation.eq_of_faceIndex {faces : List CoordinateTriangle} {first last : Canonical}
    (left right : EdgeLocation first last faces) (same : left.faceIndex = right.faceIndex) : left = right := by
  cases left with
  | mk before face after split opposite cycle =>
    cases right with
    | mk otherBefore otherFace otherAfter otherSplit otherOpposite otherCycle =>
      have lengths : before.length = otherBefore.length := congrArg Fin.val same
      have lists := split.symm.trans otherSplit
      have prefixes := congrArg (fun values => values.take before.length) lists
      rw [Append.take_length_append, lengths, Append.take_length_append] at prefixes
      cases prefixes
      have tails := List.append_cancel_left lists
      have facesSame := (List.cons.inj tails).1
      have afterSame := (List.cons.inj tails).2
      cases facesSame
      cases afterSame
      have oppositeSame := cycle.opposite_unique otherCycle
      cases oppositeSame
      rfl

/-- Ordered opposite-edge pairs are determined by both original face positions.

Endpoint coordinates remain fixed. The two bounded positions identify the
original list splits and the cyclic presentations identify both opposites.
-/
theorem EdgePair.eq_of_faceIndices {faces : List CoordinateTriangle} {first last : Canonical}
    (left right : EdgePair first last faces) (earlier : left.left.faceIndex = right.left.faceIndex)
    (later : left.rightFaceIndex = right.rightFaceIndex) : left = right := by
  have firstSame := left.left.eq_of_faceIndex right.left earlier
  cases left with
  | mk leftA leftB =>
    cases right with
    | mk rightA rightB =>
      cases firstSame
      have laterValues := congrArg Fin.val later
      have localValues : leftB.faceIndex.val = rightB.faceIndex.val := by
        change leftA.before.length + (leftB.before.length + 1) =
          leftA.before.length + (rightB.before.length + 1) at laterValues
        change leftB.before.length = rightB.before.length
        omega0
      have localSame := Fin.ext localValues
      have secondSame := leftB.eq_of_faceIndex rightB localSame
      cases secondSame
      rfl

/-- Ordered edge candidates are equal when their endpoints and face positions agree.

The two positions retain the original ordered occurrences, so repeated faces
or equal coordinates at different positions do not identify candidates.
-/
theorem EdgeCandidate.eq_of_positions {faces : List CoordinateTriangle} (left right : EdgeCandidate faces)
    (firstSame : left.first = right.first) (lastSame : left.last = right.last)
    (earlier : left.pair.left.faceIndex = right.pair.left.faceIndex)
    (later : left.pair.rightFaceIndex = right.pair.rightFaceIndex) : left = right := by
  rcases left with ⟨first, last, pair⟩
  rcases right with ⟨otherFirst, otherLast, otherPair⟩
  cases firstSame
  cases lastSame
  have pairSame := pair.eq_of_faceIndices otherPair earlier later
  cases pairSame
  rfl

/-- Decide equality of ordered edge candidates from endpoints and face positions.

The finite comparison keeps both original list positions and produces either
the exact dependent pair equality or a proof excluding it.
-/
@[expose] def EdgeCandidate.eqDecision {faces : List CoordinateTriangle}
    (left right : EdgeCandidate faces) :
    Decidable (left = right) := by
  if firstSame : left.first = right.first then
    if lastSame : left.last = right.last then
      if earlier : left.pair.left.faceIndex = right.pair.left.faceIndex then
        if later : left.pair.rightFaceIndex = right.pair.rightFaceIndex then
          exact .isTrue (left.eq_of_positions right firstSame lastSame earlier later)
        else
          exact .isFalse (fun equal => later (congrArg (fun value : EdgeCandidate faces =>
            value.pair.rightFaceIndex) equal))
      else
        exact .isFalse (fun equal => earlier (congrArg (fun value : EdgeCandidate faces =>
          value.pair.left.faceIndex) equal))
    else
      exact .isFalse (fun equal => lastSame (congrArg EdgeCandidate.last equal))
  else
    exact .isFalse (fun equal => firstSame (congrArg EdgeCandidate.first equal))

/-- Find an exact candidate in the original ordered seam bank.

Success returns the bounded original seam index and exact pair equality.
Absence excludes the candidate at every retained position; it does not assert
that recovery is impossible or that a different candidate is unavailable.
-/
@[expose] def findSeamCandidate {faces : List CoordinateTriangle} (candidate : EdgeCandidate faces) :
    (seams : List (IndexedSeamPair faces)) →
      {index : Fin seams.length // (seams[index.val]'index.isLt).candidate = candidate} ⊕
      {_unit : Unit // ∀ index : Fin seams.length, (seams[index.val]'index.isLt).candidate ≠ candidate}
  | [] => .inr ⟨(), by intro index; exact Fin.elim0 index⟩
  | seam :: rest =>
      match seam.candidate.eqDecision candidate with
      | .isTrue same => .inl ⟨⟨0, Nat.zero_lt_succ _⟩, same⟩
      | .isFalse different =>
        match findSeamCandidate candidate rest with
        | .inl ⟨index, same⟩ => .inl ⟨index.succ, same⟩
        | .inr ⟨_, absent⟩ => .inr ⟨(), by
          intro index
          refine Fin.cases ?_ (fun later => ?_) index
          · exact different
          · exact absent later⟩

/-- Compare the selected original recovery pair with the retained seam bank.

The selected candidate and its cached attempt remain unchanged. A returned
index identifies the exact retained pair; absence is a finite certificate
for this selected pair alone and says nothing about other attempts.
-/
@[expose] def LineSequence.OriginalIncidenceWork.selectedSeamPairSearch
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    let candidate : EdgeCandidate work.leaves :=
      ⟨selection.selected.candidate.first, selection.selected.candidate.last, selection.selected.candidate.pair⟩
    {index : Fin retained.indexedSeams.1.length //
      (retained.indexedSeams.1[index.val]'index.isLt).candidate = candidate} ⊕
    {_unit : Unit // ∀ index : Fin retained.indexedSeams.1.length,
      (retained.indexedSeams.1[index.val]'index.isLt).candidate ≠ candidate} :=
  findSeamCandidate ⟨selection.selected.candidate.first, selection.selected.candidate.last,
    selection.selected.candidate.pair⟩ retained.indexedSeams.1

/-- A directed edge location has a cyclic side at its retained face position.

The existential retains an actual indexed side and its directed coordinates.
Coincident coordinates can admit several sides; no unique slot is asserted.
-/
theorem EdgeLocation.has_indexedSide {faces : List CoordinateTriangle} {first last : Canonical}
    (edge : EdgeLocation first last faces) :
    ∃ side : IndexedSide faces, side.val.source = edge.faceIndex ∧
      sourceCoordinates faces side.val = (first, last) := by
  rcases edge.cycle with same | same | same
  · refine ⟨indexedSideAt edge.faceIndex 0, rfl, ?_⟩
    have coordinates := edge.indexedSideAt_coordinates 0
    rw [same] at coordinates
    exact coordinates
  · refine ⟨indexedSideAt edge.faceIndex 2, rfl, ?_⟩
    have coordinates := edge.indexedSideAt_coordinates 2
    rw [same] at coordinates
    exact coordinates
  · refine ⟨indexedSideAt edge.faceIndex 1, rfl, ?_⟩
    have coordinates := edge.indexedSideAt_coordinates 1
    rw [same] at coordinates
    exact coordinates

/-- Classify a crossing cyclic side at the selected pair's earlier face.

The side has the selected reverse coordinates and original face index. It is
classified against the retained original boundary, seam, and loop banks; when
coordinates repeat, it need not be the erased cyclic slot of the search.
-/
theorem LineSequence.OriginalIncidenceWork.selected_reverse_cover
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ side : IndexedSide work.leaves,
      side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
      sourceCoordinates work.leaves side.val =
        (selection.selected.candidate.last, selection.selected.candidate.first) ∧
      StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
        (sourceCoordinates work.leaves side.val).2 ∧
      ((∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
        (∃ index : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[index.val]'index.isLt
          side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ index : Fin retained.indexedSeams.2.length,
          side = (retained.indexedSeams.2[index.val]'index.isLt).side) := by
  obtain ⟨side, position, coordinates⟩ := selection.selected.candidate.pair.left.has_indexedSide
  refine ⟨side, position, coordinates, ?_, retained.cover_indexed side⟩
  rw [coordinates]
  obtain ⟨crossing, strict⟩ := selection.strictCrossing
  exact ⟨crossing.reverseSecond, crossing.reverseSecond_strict strict⟩

/-- Classify the actual cyclic slot traversed by the selected recovery attempt.

The index is the actual attempted prefix length, and the indexed side uses
the slot retained at that exact occurrence of the edge traversal. Its crossing
is the selected candidate's own, even if equal coordinates occur elsewhere.
The classification does not assert that the other face is its seam partner.
-/
theorem LineSequence.OriginalIncidenceWork.selected_tracked_cover
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ index : Fin (edgeCandidatesWithSide work.leaves).length,
      let item := (edgeCandidatesWithSide work.leaves)[index.val]'index.isLt
      index.val = selection.before.length ∧
      item.2 = (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate work.leaves) ∧
      ∃ side : IndexedSide work.leaves,
        side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
        side.val.first = item.1 ∧
        sourceCoordinates work.leaves side.val =
          (selection.selected.candidate.last, selection.selected.candidate.first) ∧
        StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
          (sourceCoordinates work.leaves side.val).2 ∧
        ((∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
          (∃ seamIndex : Fin retained.indexedSeams.1.length,
            let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
            side = seam.reverseSide ∨ side = seam.forwardSide) ∨
          ∃ loopIndex : Fin retained.indexedSeams.2.length,
            side = (retained.indexedSeams.2[loopIndex.val]'loopIndex.isLt).side) := by
  obtain ⟨index, position, same⟩ := selection.tracked_position
  let item := (edgeCandidatesWithSide work.leaves)[index.val]'index.isLt
  have member : item ∈ edgeCandidatesWithSideFrom work.leaves [] work.leaves rfl :=
    List.getElem_mem index.isLt
  obtain ⟨side, source, slot, coordinates⟩ := edgeCandidatesWithSideFrom_side (faces := work.leaves) (before := [])
    (remaining := work.leaves) rfl item member
  rw [same] at source coordinates
  refine ⟨index, position, same, side, source, slot, coordinates, ?_, retained.cover_indexed side⟩
  rw [coordinates]
  obtain ⟨crossing, strict⟩ := selection.strictCrossing
  exact ⟨crossing.reverseSecond, crossing.reverseSecond_strict strict⟩

/-- Classify an original indexed side by seam membership or certified seam absence.

Boundary and collapsed-loop alternatives exclude every occurrence in the
retained seam bank by the original incidence separation laws. The result
preserves the supplied side even when other coordinates coincide.
-/
theorem LineSequence.OriginalIncidenceWork.side_seam_or_absent
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves) :
    (∃ index : Fin retained.indexedSeams.1.length,
      let seam := retained.indexedSeams.1[index.val]'index.isLt
      side = seam.reverseSide ∨ side = seam.forwardSide) ∨
    ∀ index : Fin retained.indexedSeams.1.length,
      let seam := retained.indexedSeams.1[index.val]'index.isLt
      side ≠ seam.reverseSide ∧ side ≠ seam.forwardSide := by
  cases retained.cover_indexed side with
  | inl boundary =>
    obtain ⟨original, member⟩ := boundary
    right
    intro index
    let seam := retained.indexedSeams.1[index.val]'index.isLt
    have seamMember : seam ∈ retained.indexedSeams.1 := List.getElem_mem index.isLt
    constructor
    · intro same
      exact retained.boundarySides_separate original side member (.inl ⟨seam, seamMember, .inl same⟩)
    · intro same
      exact retained.boundarySides_separate original side member (.inl ⟨seam, seamMember, .inr same⟩)
  | inr internal =>
    cases internal with
    | inl seam => exact Or.inl seam
    | inr looped =>
      obtain ⟨index, same⟩ := looped
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      have loopMember : loop ∈ retained.indexedSeams.2 := List.getElem_mem index.isLt
      right
      intro seamIndex
      let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
      have seamMember : seam ∈ retained.indexedSeams.1 := List.getElem_mem seamIndex.isLt
      constructor
      · intro reverse
        have distinct := retained.pairLoop_separate seam seamMember true loop loopMember
        exact distinct (reverse.symm.trans same)
      · intro forward
        have distinct := retained.pairLoop_separate seam seamMember false loop loopMember
        exact distinct (forward.symm.trans same)

/-- The selected traversal side has an original seam or a certified seam obstruction.

The side is the selected occurrence at the actual attempted prefix position.
The absent alternative excludes both slots of every retained original seam;
the seam alternative does not assert that its partner is the selected pair.
-/
theorem LineSequence.OriginalIncidenceWork.selected_tracked_seam_or_absent
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ index : Fin (edgeCandidatesWithSide work.leaves).length,
      let item := (edgeCandidatesWithSide work.leaves)[index.val]'index.isLt
      index.val = selection.before.length ∧
      item.2 = (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate work.leaves) ∧
      ∃ side : IndexedSide work.leaves,
        side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
        side.val.first = item.1 ∧
        sourceCoordinates work.leaves side.val =
          (selection.selected.candidate.last, selection.selected.candidate.first) ∧
        StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
          (sourceCoordinates work.leaves side.val).2 ∧
        ((∃ seamIndex : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
          side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∀ seamIndex : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
          side ≠ seam.reverseSide ∧ side ≠ seam.forwardSide) := by
  obtain ⟨index, position, same, side, source, slot, coordinates, crossing, _⟩ :=
    retained.selected_tracked_cover selection
  exact ⟨index, position, same, side, source, slot, coordinates, crossing,
    retained.side_seam_or_absent side⟩

/-- Decide equality of original cyclic side occurrences by their two indices. -/
@[expose] def IndexedSide.eqDecision {faces : List CoordinateTriangle}
    (left right : IndexedSide faces) :
    Decidable (left = right) := by
  if face : left.val.source = right.val.source then
    if slot : left.val.first = right.val.first then
      exact .isTrue (Subtype.ext (indexedSide_eq_of_indices left right face slot))
    else
      exact .isFalse (fun same => slot (congrArg (fun side : IndexedSide faces => side.val.first) same))
  else
    exact .isFalse (fun same => face (congrArg (fun side : IndexedSide faces => side.val.source) same))

/-- Search the retained seams for both an exact pair and an exact side occurrence.

The negative result excludes every retained position for these supplied values.
Equal coordinate readings at distinct cyclic slots do not make a match.
-/
@[expose] def findSeamOccurrence {faces : List CoordinateTriangle} (candidate : EdgeCandidate faces)
    (side : IndexedSide faces) : (seams : List (IndexedSeamPair faces)) →
      {index : Fin seams.length //
        let seam := seams[index.val]'index.isLt
        seam.candidate = candidate ∧ (side = seam.reverseSide ∨ side = seam.forwardSide)} ⊕
      {_unit : Unit // ∀ index : Fin seams.length,
        let seam := seams[index.val]'index.isLt
        ¬ (seam.candidate = candidate ∧ (side = seam.reverseSide ∨ side = seam.forwardSide))}
  | [] => .inr ⟨(), by intro index; exact Fin.elim0 index⟩
  | seam :: rest =>
      letI := seam.candidate.eqDecision candidate
      letI := side.eqDecision seam.reverseSide
      letI := side.eqDecision seam.forwardSide
      if found : seam.candidate = candidate ∧ (side = seam.reverseSide ∨ side = seam.forwardSide) then
        .inl ⟨⟨0, Nat.zero_lt_succ _⟩, found⟩
      else
        match findSeamOccurrence candidate side rest with
        | .inl ⟨index, same⟩ => .inl ⟨index.succ, same⟩
        | .inr ⟨_, absent⟩ => .inr ⟨(), by
          intro index
          refine Fin.cases ?_ (fun later => ?_) index
          · exact found
          · exact absent later⟩

/-- Classify the actual selected traversal side against its exact retained seam pair.

The attempt position, cyclic slot, crossing and candidate pair all belong to
this selection. The negative branch excludes a simultaneous pair-and-side
match at every original seam position; it asserts no global recovery failure.
-/
theorem LineSequence.OriginalIncidenceWork.selected_tracked_pair_or_obstruction
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ index : Fin (edgeCandidatesWithSide work.leaves).length,
      let item := (edgeCandidatesWithSide work.leaves)[index.val]'index.isLt
      index.val = selection.before.length ∧
      item.2 = (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate work.leaves) ∧
      ∃ side : IndexedSide work.leaves,
        side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
        side.val.first = item.1 ∧
        sourceCoordinates work.leaves side.val =
          (selection.selected.candidate.last, selection.selected.candidate.first) ∧
        StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
          (sourceCoordinates work.leaves side.val).2 ∧
        ((∃ seamIndex : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
          seam.candidate = item.2 ∧ (side = seam.reverseSide ∨ side = seam.forwardSide)) ∨
        ∀ seamIndex : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
          ¬ (seam.candidate = item.2 ∧ (side = seam.reverseSide ∨ side = seam.forwardSide))) := by
  obtain ⟨index, position, same, side, source, slot, coordinates, crossing, _⟩ :=
    retained.selected_tracked_cover selection
  refine ⟨index, position, same, side, source, slot, coordinates, crossing, ?_⟩
  cases findSeamOccurrence ((edgeCandidatesWithSide work.leaves)[index.val]'index.isLt).2 side
      retained.indexedSeams.1 with
  | inl found => exact Or.inl ⟨found.val, found.property⟩
  | inr absent => exact Or.inr absent.property

/-- The actual attempted prefix selects a bounded position in the tracked edge traversal. -/
@[expose] def RecoverySelection.trackedIndex {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    Fin (edgeCandidatesWithSide faces).length :=
  ⟨selection.before.length, by
    obtain ⟨index, position, _⟩ := selection.tracked_position
    rw [← position]
    exact index.isLt⟩

/-- The tracked position reads the exact selected candidate's original pair. -/
theorem RecoverySelection.trackedIndex_candidate {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    ((edgeCandidatesWithSide faces)[selection.trackedIndex.val]'selection.trackedIndex.isLt).2 =
      (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate faces) := by
  obtain ⟨index, position, same⟩ := selection.tracked_position
  have indexEq : index = selection.trackedIndex := Fin.ext position
  cases indexEq
  exact same

/-- The original side traversed by the selected attempt at its actual cyclic slot. -/
@[expose] def RecoverySelection.trackedSide {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) : IndexedSide faces :=
  let item := (edgeCandidatesWithSide faces)[selection.trackedIndex.val]'selection.trackedIndex.isLt
  indexedSideAt item.2.pair.left.faceIndex item.1

/-- The tracked side has the selected face, slot, directed endpoints and strict crossing. -/
theorem RecoverySelection.trackedSide_spec {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    let item := (edgeCandidatesWithSide faces)[selection.trackedIndex.val]'selection.trackedIndex.isLt
    selection.trackedSide.val.source = selection.selected.candidate.pair.left.faceIndex ∧
    selection.trackedSide.val.first = item.1 ∧
    sourceCoordinates faces selection.trackedSide.val =
      (selection.selected.candidate.last, selection.selected.candidate.first) ∧
    StrictEdgeCrossing first last (sourceCoordinates faces selection.trackedSide.val).1
      (sourceCoordinates faces selection.trackedSide.val).2 := by
  let item := (edgeCandidatesWithSide faces)[selection.trackedIndex.val]'selection.trackedIndex.isLt
  have member : item ∈ edgeCandidatesWithSideFrom faces [] faces rfl :=
    List.getElem_mem selection.trackedIndex.isLt
  obtain ⟨side, source, slot, coordinates⟩ :=
    edgeCandidatesWithSideFrom_side (faces := faces) (before := []) (remaining := faces) rfl item member
  have sideEq : side = selection.trackedSide :=
    Subtype.ext (indexedSide_eq_of_indices side selection.trackedSide source slot)
  have same := selection.trackedIndex_candidate
  rw [same] at source coordinates
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sideEq]
    exact source
  · rw [← sideEq]
    exact slot
  · rw [← sideEq]
    exact coordinates
  · rw [← sideEq, coordinates]
    obtain ⟨crossing, strict⟩ := selection.strictCrossing
    exact ⟨crossing.reverseSecond, crossing.reverseSecond_strict strict⟩

/-- Compare a selected attempt's exact pair and tracked cyclic side with retained seams. -/
@[expose] def LineSequence.OriginalIncidenceWork.selectedSeamOccurrenceSearch
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :=
  findSeamOccurrence ⟨selection.selected.candidate.first, selection.selected.candidate.last,
    selection.selected.candidate.pair⟩ selection.trackedSide retained.indexedSeams.1

/-- The extra occurrence result attached to an original recovery search outcome.

A found result compares the selected pair and its actual tracked side; an
exhausted result needs no seam comparison and retains the original exhaustion.
-/
@[expose] def RecoverySelectionResult.OccurrenceStatus
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) : RecoverySelectionResult (recoveryCandidates work.leaves first last) → Type
  | .found selection =>
      {index : Fin retained.indexedSeams.1.length //
        let seam := retained.indexedSeams.1[index.val]'index.isLt
        seam.candidate = ⟨selection.selected.candidate.first, selection.selected.candidate.last,
          selection.selected.candidate.pair⟩ ∧
          (selection.trackedSide = seam.reverseSide ∨ selection.trackedSide = seam.forwardSide)} ⊕
      {_unit : Unit // ∀ index : Fin retained.indexedSeams.1.length,
        let seam := retained.indexedSeams.1[index.val]'index.isLt
        ¬ (seam.candidate = ⟨selection.selected.candidate.first, selection.selected.candidate.last,
          selection.selected.candidate.pair⟩ ∧
          (selection.trackedSide = seam.reverseSide ∨ selection.trackedSide = seam.forwardSide))}
  | .exhausted .. => Unit

/-- Run the original recovery search once and attach its selected occurrence comparison.

The first projection retains the complete original found or exhausted result,
including its ordered attempts and cached checks. Only a found result performs
the finite comparison with the original seam bank.
-/
@[expose] def LineSequence.OriginalIncidenceWork.selectRecoveryTracked
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) :
    Σ result : RecoverySelectionResult (recoveryCandidates work.leaves first last),
      result.OccurrenceStatus retained first last :=
  let result := selectRecovery (recoveryCandidates work.leaves first last)
  ⟨result, match result with
    | .found selection => retained.selectedSeamOccurrenceSearch selection
    | .exhausted .. => ()⟩

/-- Forgetting the occurrence comparison returns the very same original search result. -/
theorem LineSequence.OriginalIncidenceWork.selectRecoveryTracked_result
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) :
    (retained.selectRecoveryTracked first last).1 = selectRecovery (recoveryCandidates work.leaves first last) :=
  (rfl)

end Purelib.Geometry.Triangles.BoxRefinement
