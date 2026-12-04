module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.RetainedArea
public import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Incidence of the selected original cut leaves

The selected faces and the seam and loop banks all retain their original
positions. Classification uses the indexed filtered list itself, so equal
faces at distinct positions are never identified.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Test whether the original position occurs in the indexed selected list. -/
@[expose] def selectedIndex (selected : List (CoordinateTriangle × Nat)) (index : Nat) : Bool :=
  selected.any fun entry => decide (entry.2 = index)

/-- Every selected face occurrence contributes its three original cyclic side slots.

The stored face and original index are unchanged, including repeated or
degenerate faces. Each group is in cyclic slot order.
-/
@[expose] def selectedSides (selected : List (CoordinateTriangle × Nat)) :
    List ((CoordinateTriangle × Nat) × Fin 3) :=
  selected.flatMap fun entry => List.ofFn fun side => (entry, side)

/-- A cyclic slot occurs in the selected-side list exactly when its face occurrence is selected. -/
theorem selectedSides_mem (selected : List (CoordinateTriangle × Nat))
    (entry : CoordinateTriangle × Nat) (slot : Fin 3) :
    (entry, slot) ∈ selectedSides selected ↔ entry ∈ selected := by
  constructor
  · intro member
    obtain ⟨source, sourceMember, sideMember⟩ := Purelib.Data.List.Flatten.mem_flatMap.mp member
    obtain ⟨_, equal⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp sideMember
    have same : source = entry := congrArg Prod.fst equal
    cases same
    exact sourceMember
  · intro member
    apply Purelib.Data.List.Flatten.mem_flatMap.mpr
    exact ⟨entry, member, Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨slot, rfl⟩⟩

/-- Read the directed endpoints of a selected cyclic side from its retained face. -/
@[expose] def selectedSideCoordinates (side : (CoordinateTriangle × Nat) × Fin 3) :=
  coordinateSide side.1.1 side.2

private theorem bool_or_true (first second : Bool) :
    (first || second) = true ↔ first = true ∨ second = true := by
  cases first <;> cases second
  · constructor
    · intro impossible; nomatch impossible
    · intro impossible
      cases impossible with
      | inl equal => nomatch equal
      | inr equal => nomatch equal
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

/-- An index test succeeds exactly when an entry with that original index is selected. -/
theorem selectedIndex_spec (selected : List (CoordinateTriangle × Nat)) (index : Nat) :
    selectedIndex selected index = true ↔ ∃ face, (face, index) ∈ selected := by
  induction selected with
  | nil =>
      constructor
      · intro impossible; nomatch impossible
      · rintro ⟨_, impossible⟩; nomatch impossible
  | cons entry rest ih =>
      change (decide (entry.2 = index) || selectedIndex rest index) = true ↔ _
      constructor
      · intro found
        cases (bool_or_true _ _).mp found with
        | inl same =>
            have eq : entry.2 = index := of_decide_eq_true same
            cases entry with
            | mk face number =>
              cases eq
              exact ⟨face, List.Mem.head rest⟩
        | inr later =>
            obtain ⟨face, member⟩ := ih.mp later
            exact ⟨face, List.Mem.tail entry member⟩
      · rintro ⟨face, member⟩
        apply (bool_or_true _ _).mpr
        cases member with
        | head => exact Or.inl (decide_eq_true rfl)
        | tail _ member => exact Or.inr (ih.mpr ⟨face, member⟩)

private theorem zipIdx_source {α : Type} (values : List α) (start : Nat) (value : α) (index : Nat)
    (member : (value, index) ∈ values.zipIdx start) :
    ∃ offset : Nat, index = start + offset ∧
      ∃ bound : offset < values.length, values[offset]'bound = value := by
  induction values generalizing start with
  | nil => cases member
  | cons head tail ih =>
      change (value, index) ∈ (head, start) :: tail.zipIdx (start + 1) at member
      cases member with
      | head => exact ⟨0, rfl, Nat.zero_lt_succ _, rfl⟩
      | tail _ later =>
          obtain ⟨offset, position, bound, reading⟩ := ih (start + 1) later
          refine ⟨offset + 1, ?_, Nat.succ_lt_succ bound, ?_⟩
          · exact position.trans (by rw [Nat.add_assoc, Nat.add_comm 1 offset])
          · exact reading

private theorem zipIdx_at {α : Type} (values : List α) (start index : Nat)
    (bound : index < values.length) : (values[index]'bound, start + index) ∈ values.zipIdx start := by
  induction values generalizing start index with
  | nil => cases bound
  | cons head tail ih =>
      cases index with
      | zero => exact List.Mem.head _
      | succ index =>
          apply List.Mem.tail
          have member := ih (start + 1) index (Nat.lt_of_succ_lt_succ bound)
          rw [Nat.add_assoc, Nat.add_comm 1 index] at member
          exact member

/-- The selected occurrence test reads actual vertexwise box containment at its retained index. -/
theorem selectedIndex_containedOccurrences (box : Box) (leaves : List CoordinateTriangle)
    (index : Fin leaves.length) :
    selectedIndex (containedOccurrences box leaves) index.val = true ↔
      VertexwiseContained box (leaves.get index) := by
  constructor
  · intro selected
    obtain ⟨face, member⟩ := (selectedIndex_spec _ _).mp selected
    have facts := Purelib.Data.List.Filter.mem_filter.mp member
    obtain ⟨position, indexRead, bound, faceRead⟩ := zipIdx_source leaves 0 face index.val facts.1
    rw [Nat.zero_add] at indexRead
    have located : leaves.get index = face := (getElem_congr rfl indexRead index.isLt).trans faceRead
    rw [located]
    exact of_decide_eq_true facts.2
  · intro contained
    apply (selectedIndex_spec _ _).mpr
    refine ⟨leaves.get index, Purelib.Data.List.Filter.mem_filter.mpr ⟨?_, decide_eq_true contained⟩⟩
    have member := zipIdx_at leaves 0 index.val index.isLt
    rw [Nat.zero_add] at member
    exact member

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
private theorem retainedOccurrence_source (box : Box) (original face : CoordinateTriangle) (index : Nat)
    (member : (face, index) ∈ retainedOccurrences box original) :
    ∃ bound : index < (boxLineSequence box original).leaves.length,
      (boxLineSequence box original).leaves[index]'bound = face := by
  have source := (Purelib.Data.List.Filter.mem_filter.mp member).1
  obtain ⟨offset, position, bound, reading⟩ :=
    zipIdx_source (boxLineSequence box original).leaves 0 face index source
  rw [Nat.zero_add] at position
  cases position
  exact ⟨bound, reading⟩

/-- A selected occurrence retains a valid position in the original leaf list. -/
theorem retainedOccurrence_bound (box : Box) (original face : CoordinateTriangle) (index : Nat)
    (member : (face, index) ∈ retainedOccurrences box original) :
    index < (boxLineSequence box original).leaves.length :=
  (retainedOccurrence_source box original face index member).elim (fun bound _ => bound)

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- A selected occurrence reads exactly the face at its original indexed leaf. -/
theorem retainedOccurrence_face (box : Box) (original face : CoordinateTriangle) (index : Nat)
    (member : (face, index) ∈ retainedOccurrences box original) :
    (boxLineSequence box original).leaves[index]'(retainedOccurrence_bound box original face index member) = face :=
  (retainedOccurrence_source box original face index member).elim (fun _ reading => reading)

/-- The original indexed side of a selected leaf at its cyclic slot. -/
def retainedOccurrenceSide (box : Box) (original face : CoordinateTriangle) (index : Nat)
    (member : (face, index) ∈ retainedOccurrences box original) (slot : Fin 3) :
    IndexedSide (boxLineSequence box original).leaves :=
  indexedSideAt ⟨index, retainedOccurrence_bound box original face index member⟩ slot

/-- The selected side retains its original face and cyclic slot indices. -/
theorem retainedOccurrenceSide_indices (box : Box) (original face : CoordinateTriangle) (index : Nat)
    (member : (face, index) ∈ retainedOccurrences box original) (slot : Fin 3) :
    (retainedOccurrenceSide box original face index member slot).val.source.val = index ∧
      (retainedOccurrenceSide box original face index member slot).val.first = slot :=
  ⟨rfl, rfl⟩

/-- The selected original indexed side reads the retained face's directed endpoints. -/
theorem retainedOccurrenceSide_coordinates (box : Box) (original face : CoordinateTriangle) (index : Nat)
    (member : (face, index) ∈ retainedOccurrences box original) (slot : Fin 3) :
    sourceCoordinates (boxLineSequence box original).leaves
      (retainedOccurrenceSide box original face index member slot).val = coordinateSide face slot := by
  rw [(retainedOccurrenceSide box original face index member slot).coordinates]
  exact congrArg (fun value => coordinateSide value slot) (retainedOccurrence_face box original face index member)

/-- The survival status of the two ordered occurrences of an original seam. -/
inductive SeamDisposition where
  /-- Both original face occurrences survive. -/
  | both
  /-- Only the forward face occurrence survives. -/
  | forwardOnly
  /-- Only the reverse face occurrence survives. -/
  | reverseOnly
  /-- Neither original face occurrence survives. -/
  | neither
  deriving DecidableEq, Repr

/-- Classify a retained seam using the original indexed selected occurrences. -/
@[expose] def seamDisposition (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) : SeamDisposition :=
  if selectedIndex selected seam.forwardSide.val.source.val then
    if selectedIndex selected seam.reverseSide.val.source.val then .both else .forwardOnly
  else
    if selectedIndex selected seam.reverseSide.val.source.val then .reverseOnly else .neither

/-- Each disposition certifies the selection tests of both original seam positions. -/
theorem seamDisposition_spec (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    match seamDisposition selected seam with
    | .both => selectedIndex selected seam.forwardSide.val.source.val = true ∧
        selectedIndex selected seam.reverseSide.val.source.val = true
    | .forwardOnly => selectedIndex selected seam.forwardSide.val.source.val = true ∧
        selectedIndex selected seam.reverseSide.val.source.val = false
    | .reverseOnly => selectedIndex selected seam.forwardSide.val.source.val = false ∧
        selectedIndex selected seam.reverseSide.val.source.val = true
    | .neither => selectedIndex selected seam.forwardSide.val.source.val = false ∧
        selectedIndex selected seam.reverseSide.val.source.val = false := by
  unfold seamDisposition
  cases selectedIndex selected seam.forwardSide.val.source.val <;>
    cases selectedIndex selected seam.reverseSide.val.source.val <;>
    exact ⟨rfl, rfl⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
set_option genInjectivity false in
/-- The selected occurrences and original incidence work used by one classification.

The cached selection and the original work are shared by every side, seam and
loop reading; neither occurrence order nor the original seam objects are changed.
-/
structure FilteredIncidence (box : Box) (original : CoordinateTriangle) where
  /-- The exact filtered original face occurrences. -/
  selected : {entries : List (CoordinateTriangle × Nat) // entries = retainedOccurrences box original}
  /-- The original cut sequence's retained incidence work. -/
  incidence : (boxLineSequence box original).OriginalIncidenceWork
  /-- The original pair and loop bank is computed once from that incidence work. -/
  indexed : {bank : List (IndexedSeamPair (boxLineSequence box original).leaves) ×
      List (IndexedLoop (boxLineSequence box original).leaves) // bank = incidence.indexedSeams}

constructive_injectivity FilteredIncidence

/-- Build the selection and original incidence work from the same four-cut sequence. -/
def filteredIncidence (box : Box) (original : CoordinateTriangle) : FilteredIncidence box original :=
  let sequence := boxLineSequence box original
  let selected := retainedOccurrences box original
  let incidence := sequence.originalIncidenceWork
  ⟨⟨selected, rfl⟩, incidence, ⟨incidence.indexedSeams, rfl⟩⟩

/-- The constructed incidence is the original box sequence's retained work. -/
theorem filteredIncidence_incidence (box : Box) (original : CoordinateTriangle) :
    (filteredIncidence box original).incidence = (boxLineSequence box original).originalIncidenceWork := (rfl)

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- A selection test at an original leaf index identifies that exact indexed face occurrence. -/
theorem FilteredIncidence.selectedIndex_original {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin (boxLineSequence box original).leaves.length) :
    selectedIndex work.selected.val index.val = true ↔
      ((boxLineSequence box original).leaves[index.val]'index.isLt, index.val) ∈ work.selected.val := by
  constructor
  · intro selected
    obtain ⟨face, member⟩ := (selectedIndex_spec _ _).mp selected
    rw [work.selected.property] at member ⊢
    have reading := retainedOccurrence_face box original face index.val member
    exact (congrArg (fun item => (item, index.val) ∈ retainedOccurrences box original) reading).mpr member
  · intro member
    exact (selectedIndex_spec _ _).mpr ⟨_, member⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The cached selection at an original leaf is exactly its vertexwise box containment. -/
theorem FilteredIncidence.selectedIndex_contained {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin (boxLineSequence box original).leaves.length) :
    selectedIndex work.selected.val index.val = true ↔
      VertexwiseContained box ((boxLineSequence box original).leaves[index.val]'index.isLt) := by
  constructor
  · intro selected
    have member := (work.selectedIndex_original index).mp selected
    rw [work.selected.property] at member
    exact of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp member).2
  · intro contained
    apply (work.selectedIndex_original index).mpr
    rw [work.selected.property]
    change (_, _) ∈ ((boxLineSequence box original).leaves.zipIdx).filter _
    apply Purelib.Data.List.Filter.mem_filter.mpr
    have member := zipIdx_at (boxLineSequence box original).leaves 0 index.val index.isLt
    rw [Nat.zero_add] at member
    exact ⟨member, decide_eq_true contained⟩

/-- Each original seam retains its bank position and selection disposition.

The seam itself retains the pair, both cyclic slots and endpoint readings.
-/
def FilteredIncidence.classifiedSeams {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    List ((IndexedSeamPair (boxLineSequence box original).leaves × Nat) × SeamDisposition) :=
  work.indexed.val.1.zipIdx.map
    fun entry => (entry, seamDisposition work.selected.val entry.1)

/-- Each original loop retains its bank position and selection reading. -/
def FilteredIncidence.classifiedLoops {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    List ((IndexedLoop (boxLineSequence box original).leaves × Nat) × Bool) :=
  work.indexed.val.2.zipIdx.map
    fun entry => (entry, selectedIndex work.selected.val entry.1.side.val.source.val)

/-- Each enumerated seam's disposition is computed from its own original pair and cached selection. -/
theorem FilteredIncidence.classifiedSeams_entry {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (entry : (IndexedSeamPair (boxLineSequence box original).leaves × Nat) × SeamDisposition)
    (member : entry ∈ work.classifiedSeams) :
    entry.2 = seamDisposition work.selected.val entry.1.1 := by
  obtain ⟨source, _, equal⟩ := Purelib.Data.List.Map.mem_map.mp member
  cases equal
  rfl

/-- Each enumerated loop's selection reading uses that original loop's face index. -/
theorem FilteredIncidence.classifiedLoops_entry {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (entry : (IndexedLoop (boxLineSequence box original).leaves × Nat) × Bool)
    (member : entry ∈ work.classifiedLoops) :
    entry.2 = selectedIndex work.selected.val entry.1.1.side.val.source.val := by
  obtain ⟨source, _, equal⟩ := Purelib.Data.List.Map.mem_map.mp member
  cases equal
  rfl

/-- The seam enumeration reads back the entire original indexed bank in order. -/
theorem FilteredIncidence.classifiedSeams_readback {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    work.classifiedSeams.map Prod.fst = work.incidence.indexedSeams.1.zipIdx := by
  unfold FilteredIncidence.classifiedSeams
  calc
    _ = work.indexed.val.1.zipIdx := by
      induction work.indexed.val.1.zipIdx with
      | nil => rfl
      | cons entry rest ih => exact congrArg (List.cons entry) ih
    _ = work.incidence.indexedSeams.1.zipIdx :=
      congrArg (fun bank => bank.1.zipIdx) work.indexed.property

/-- The loop enumeration reads back the entire original indexed bank in order. -/
theorem FilteredIncidence.classifiedLoops_readback {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    work.classifiedLoops.map Prod.fst = work.incidence.indexedSeams.2.zipIdx := by
  unfold FilteredIncidence.classifiedLoops
  calc
    _ = work.indexed.val.2.zipIdx := by
      induction work.indexed.val.2.zipIdx with
      | nil => rfl
      | cons entry rest ih => exact congrArg (List.cons entry) ih
    _ = work.incidence.indexedSeams.2.zipIdx :=
      congrArg (fun bank => bank.2.zipIdx) work.indexed.property

/-- The cached selected faces are the exact ordered area consumer. -/
theorem FilteredIncidence.cellArea_eq {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    cellArea box original = CoordinateFan.areaSum (work.selected.val.map Prod.fst) := by
  rw [work.selected.property]
  exact cellArea_eq_retainedFaces box proper original

/-- The selected occurrence list projects to the exact area consumer's ordered faces. -/
theorem selected_area (box : Box) (proper : box.Proper) (original : CoordinateTriangle) :
    cellArea box original =
      CoordinateFan.areaSum ((retainedOccurrences box original).map Prod.fst) :=
  cellArea_eq_retainedFaces box proper original

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
