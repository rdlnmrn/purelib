module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.FilteredIncidence
public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.Permutation
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Tactic.Ring

/-! # Selected original boundary occurrences

Selection acts on the original face and corner indices, before reading edge
coordinates. In particular it does not identify coincident occurrences.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Polygon
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Data.List

/-- The original leaf index retained at one selected-list position.

The bound follows from the original indexed cut leaves, not from coordinate
equality or a newly computed selection.
-/
def FilteredIncidence.selectedFaceIndex {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin work.selected.val.length) :
    Fin (boxLineSequence box original).leaves.length := by
  let entry := work.selected.val[index.val]'index.isLt
  have member : entry ∈ retainedOccurrences box original := by
    rw [← work.selected.property]
    exact List.getElem_mem index.isLt
  exact ⟨entry.2, retainedOccurrence_bound box original entry.1 entry.2 member⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The selected index reads the same face occurrence retained at that position. -/
theorem FilteredIncidence.selectedFaceIndex_readback {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin work.selected.val.length) :
    (boxLineSequence box original).leaves[(work.selectedFaceIndex index).val]'
      (work.selectedFaceIndex index).isLt = (work.selected.val[index.val]'index.isLt).1 := by
  have member : (work.selected.val[index.val]'index.isLt) ∈ retainedOccurrences box original :=
    (congrArg (fun entries => (work.selected.val[index.val]'index.isLt) ∈ entries)
      work.selected.property).mp (List.getElem_mem index.isLt)
  exact retainedOccurrence_face box original _ _ member

private theorem zipIdx_lower {α : Type} (values : List α) (start : Nat)
    (entry : α × Nat) (member : entry ∈ values.zipIdx start) : start ≤ entry.2 := by
  induction values generalizing start with
  | nil => cases member
  | cons head tail ih =>
      change entry ∈ (head, start) :: tail.zipIdx (start + 1) at member
      cases member with
      | head => exact Nat.le_refl start
      | tail _ member => exact Nat.le_trans (Nat.le_succ start) (ih (start + 1) member)

private theorem zipIdx_nodup {α : Type} (values : List α) (start : Nat) :
    (values.zipIdx start).Nodup := by
  induction values generalizing start with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
      change ((head, start) :: tail.zipIdx (start + 1)).Nodup
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (start + 1)⟩
      intro entry member equal
      have bound := zipIdx_lower tail (start + 1) entry member
      have same := congrArg Prod.snd equal
      rw [← same] at bound
      exact Nat.not_succ_le_self start bound

/-- The selected occurrence list distinguishes all of its original entries. -/
theorem FilteredIncidence.selected_nodup {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : work.selected.val.Nodup := by
  rw [work.selected.property]
  exact Nodup.filter _ (zipIdx_nodup _ 0)

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Different selected-list positions have different original leaf indices. -/
theorem FilteredIncidence.selectedFaceIndex_injective {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : Function.Injective work.selectedFaceIndex := by
  intro first last same
  have indexSame : (work.selected.val[first.val]'first.isLt).2 =
      (work.selected.val[last.val]'last.isLt).2 := congrArg Fin.val same
  have faceSame := (work.selectedFaceIndex_readback first).symm.trans
    ((congrArg (fun index : Fin (boxLineSequence box original).leaves.length =>
      (boxLineSequence box original).leaves[index.val]'index.isLt) same).trans
      (work.selectedFaceIndex_readback last))
  have entries : work.selected.val[first.val]'first.isLt = work.selected.val[last.val]'last.isLt :=
    Prod.ext faceSame indexSame
  apply Fin.ext
  exact Nodup.getElem_index_injective work.selected_nodup first.isLt last.isLt entries

/-- Test the original face index of an indexed side against the retained selection. -/
@[expose] def selectedSide {faces : List CoordinateTriangle}
    (selected : List (CoordinateTriangle × Nat)) (side : IndexedSide faces) : Bool :=
  selectedIndex selected side.val.source.val

/-- The selected original face-side slots in face and cyclic-slot order. -/
def FilteredIncidence.faceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  (IncidenceBoundary.faceSides (boxLineSequence box original).leaves).filter (selectedSide work.selected.val)

/-- Read the selected sides from the exact original face and corner occurrences. -/
theorem FilteredIncidence.faceSides_eq {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    work.faceSides =
      (IncidenceBoundary.faceSides (boxLineSequence box original).leaves).filter
        (selectedSide work.selected.val) := (rfl)

/-- The selected side bank contains no repeated original face and corner occurrence.

Selection filters the exhaustive original occurrence bank; coincident
coordinates do not identify distinct indexed sides. -/
theorem FilteredIncidence.faceSides_nodup {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : work.faceSides.Nodup := by
  unfold FilteredIncidence.faceSides
  exact Nodup.filter _ (IncidenceBoundary.faceSides_nodup _)

/-- An original side belongs to the selected side bank exactly when its face is selected.

Membership retains the side's original face and cyclic corner slots. The
underlying original face-side bank is exhaustive, including degenerate sides.
-/
theorem FilteredIncidence.mem_faceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves) :
    side ∈ work.faceSides ↔ selectedSide work.selected.val side = true := by
  constructor
  · intro member
    exact (Filter.mem_filter.mp member).2
  · intro selected
    exact Filter.mem_filter.mpr ⟨faceSides_complete side, selected⟩

/-- The selected original incidence bank, retaining its boundary, seam and loop order. -/
def FilteredIncidence.incidenceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  (incidenceBank work.incidence).filter (selectedSide work.selected.val)

/-- Every selected-list position has a successful original-index test. -/
theorem FilteredIncidence.selectedFaceIndex_selected {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin work.selected.val.length) :
    selectedIndex work.selected.val (work.selectedFaceIndex index).val = true := by
  apply (selectedIndex_spec _ _).mpr
  exact ⟨(work.selected.val[index.val]'index.isLt).1, List.getElem_mem index.isLt⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Every selected original leaf index comes from a unique selected-list position. -/
theorem FilteredIncidence.selectedFaceIndex_complete {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (face : Fin (boxLineSequence box original).leaves.length)
    (selected : selectedIndex work.selected.val face.val = true) :
    ∃ index, work.selectedFaceIndex index = face := by
  have member := (work.selectedIndex_original face).mp selected
  have enumerated : ((boxLineSequence box original).leaves[face.val]'face.isLt, face.val) ∈
      (List.ofFn fun index : Fin work.selected.val.length =>
        work.selected.val[index.val]'index.isLt) := by
    rw [OfFn.Basic.ofFn_getElem]
    exact member
  obtain ⟨index, equal⟩ := OfFn.Basic.mem_ofFn.mp enumerated
  refine ⟨index, Fin.ext ?_⟩
  exact congrArg Prod.snd equal

/-- The three original side slots for each selected-list position, in selected order. -/
@[expose] def FilteredIncidence.enumeratedSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  (List.ofFn fun index : Fin work.selected.val.length => index).flatMap fun index =>
    List.ofFn fun corner : Fin 3 => faceSide (work.selectedFaceIndex index) corner

private theorem enumeratedSides_nodup {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : work.enumeratedSides.Nodup := by
  unfold FilteredIncidence.enumeratedSides
  apply Nodup.flatMap
  · apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last equal
    exact equal
  · intro index _
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last equal
    exact congrArg (fun side : IndexedSide (boxLineSequence box original).leaves => side.val.first) equal
  · intro first _ last _ different side inFirst inLast
    obtain ⟨firstCorner, firstRead⟩ := OfFn.Basic.mem_ofFn.mp inFirst
    obtain ⟨lastCorner, lastRead⟩ := OfFn.Basic.mem_ofFn.mp inLast
    have sourceSame := congrArg (fun item : IndexedSide (boxLineSequence box original).leaves =>
      item.val.source) (firstRead.trans lastRead.symm)
    exact different (work.selectedFaceIndex_injective sourceSame)

/-- Enumerating selected positions gives exactly the selected original side occurrences.

The permutation is constructed from unique original leaf and cyclic-slot
indices; it does not identify coincident faces or endpoints.
-/
theorem FilteredIncidence.enumeratedSides_perm_faceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List.Perm work.enumeratedSides work.faceSides := by
  apply Permutation.of_nodup_mem_iff (enumeratedSides_nodup work) work.faceSides_nodup
  intro side
  constructor
  · intro member
    obtain ⟨index, _, sideMember⟩ := Flatten.mem_flatMap.mp member
    obtain ⟨corner, equal⟩ := OfFn.Basic.mem_ofFn.mp sideMember
    apply Filter.mem_filter.mpr
    refine ⟨faceSides_complete side, ?_⟩
    change selectedIndex work.selected.val side.val.source.val = true
    rw [← equal]
    exact work.selectedFaceIndex_selected index
  · intro member
    have selected := (Filter.mem_filter.mp member).2
    change selectedIndex work.selected.val side.val.source.val = true at selected
    obtain ⟨index, equal⟩ := work.selectedFaceIndex_complete side.val.source selected
    apply Flatten.mem_flatMap.mpr
    refine ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, ?_⟩
    apply OfFn.Basic.mem_ofFn.mpr
    refine ⟨side.val.first, ?_⟩
    apply Subtype.ext
    exact indexedSide_eq_of_indices _ _ equal rfl

private theorem filter_perm {α : Type} (predicate : α → Bool) {left right : List α}
    (permutation : List.Perm left right) : List.Perm (left.filter predicate) (right.filter predicate) := by
  induction permutation with
  | nil => exact .nil
  | cons head tail ih =>
      rw [Filter.filter_cons, Filter.filter_cons]
      cases predicate head with
      | false =>
          rw [ite_eq_right (by intro impossible; nomatch impossible),
            ite_eq_right (by intro impossible; nomatch impossible)]
          exact ih
      | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact .cons head ih
  | swap first second tail =>
      rw [Filter.filter_cons, Filter.filter_cons]
      cases hfirst : predicate first <;> cases hsecond : predicate second <;>
        rw [Filter.filter_cons, Filter.filter_cons, hfirst, hsecond] <;>
        first | exact Permutation.refl _ | exact .swap _ _ _
  | trans first second ihFirst ihSecond => exact .trans ihFirst ihSecond

/-- Filtering the proved original incidence permutation preserves each selected slot.

The sides are still indexed by their original leaf and corner positions; no
coordinate equality is used to match occurrences.
-/
theorem FilteredIncidence.faceSides_perm_incidenceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List.Perm work.faceSides work.incidenceSides :=
  filter_perm (selectedSide work.selected.val) (faceSides_perm_incidenceBank work.incidence)

/-- The selected descendants of the three original triangle boundary sides. -/
def FilteredIncidence.boundarySides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  (boundaryBank work.incidence).filter (selectedSide work.selected.val)

/-- A selected boundary side is exactly an original boundary occurrence whose face is selected. -/
theorem FilteredIncidence.mem_boundarySides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves) :
    side ∈ work.boundarySides ↔
      side ∈ boundaryBank work.incidence ∧ selectedSide work.selected.val side = true :=
  Filter.mem_filter

/-- The selected original seam and loop side occurrences, in their original bank order. -/
def FilteredIncidence.internalSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  (IndexedSeamPair.sideBank work.indexed.val.1 work.indexed.val.2).filter (selectedSide work.selected.val)

/-- The filtered incidence bank retains its original boundary and internal blocks.

Both blocks use the same selected face positions and the internal block reads
the retained cached seam and loop bank.
-/
theorem FilteredIncidence.incidenceSides_eq {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    work.incidenceSides = work.boundarySides ++ work.internalSides := by
  unfold FilteredIncidence.incidenceSides FilteredIncidence.boundarySides
    FilteredIncidence.internalSides
  rw [incidenceBank_eq, Filter.filter_append, work.indexed.property]

/-- Select the original directed sides of one seam according to its two face indices.

The both-selected case retains the reverse occurrence before the forward
occurrence, matching the original seam bank; a one-sided seam retains its
actual surviving direction.
-/
@[expose] def selectedSeamSides (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) : List (IndexedSide faces) :=
  match seamDisposition selected seam with
  | .both => [seam.reverseSide, seam.forwardSide]
  | .forwardOnly => [seam.forwardSide]
  | .reverseOnly => [seam.reverseSide]
  | .neither => []

/-- Seam classification selects exactly the corresponding original side occurrences. -/
theorem selectedSeamSides_eq_filter (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    selectedSeamSides selected seam =
      [seam.reverseSide, seam.forwardSide].filter (selectedSide selected) := by
  unfold selectedSeamSides seamDisposition selectedSide
  rw [Filter.filter_cons, Filter.filter_cons]
  cases forward : selectedIndex selected seam.forwardSide.val.source.val <;>
    cases reverse : selectedIndex selected seam.reverseSide.val.source.val <;>
    (repeat' first | rw [ite_eq_left rfl] | rw [ite_eq_right (by intro impossible; nomatch impossible)]) <;>
    rw [List.filter_nil]

/-- The selected seam occurrences, in the original pair-bank order. -/
@[expose] def FilteredIncidence.seamSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  work.indexed.val.1.flatMap (selectedSeamSides work.selected.val)

/-- The selected loop occurrences, in the original loop-bank order. -/
@[expose] def FilteredIncidence.loopSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  (work.indexed.val.2.map (fun loop => loop.side)).filter (selectedSide work.selected.val)

private theorem filter_pairBank {faces : List CoordinateTriangle}
    (selected : List (CoordinateTriangle × Nat)) (pairs : List (IndexedSeamPair faces)) :
    (pairs.flatMap (fun pair => [pair.reverseSide, pair.forwardSide])).filter (selectedSide selected) =
      pairs.flatMap (selectedSeamSides selected) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      change ([pair.reverseSide, pair.forwardSide] ++
        rest.flatMap (fun pair => [pair.reverseSide, pair.forwardSide])).filter _ =
        selectedSeamSides selected pair ++ rest.flatMap (selectedSeamSides selected)
      rw [Filter.filter_append, ← selectedSeamSides_eq_filter, ih]

/-- The retained internal bank partitions into selected original seam and loop occurrences.

The pair and loop blocks retain their original order; the seam block retains
both sides of a selected pair and the direction of a one-sided pair.
-/
theorem FilteredIncidence.internalSides_eq {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    work.internalSides = work.seamSides ++ work.loopSides := by
  unfold FilteredIncidence.internalSides FilteredIncidence.seamSides FilteredIncidence.loopSides
  rw [IndexedSeamPair.sideBank_eq, Filter.filter_append, filter_pairBank]

/-- A both-selected original seam contributes zero with its original corner labels. -/
theorem selectedSeamSides_both_zero (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (both : seamDisposition selected seam = .both) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((selectedSeamSides selected seam).map (edge cornerIndex)) = 0 := by
  rw [selectedSeamSides, both]
  change CoordinateBoundary.edgeSum _ [edge cornerIndex seam.reverseSide, edge cornerIndex seam.forwardSide] = 0
  have reversed := congrArg Stokes.OrientedEdge.reverse (cornerIndex_seam_edges seam)
  rw [Stokes.OrientedEdge.reverse_reverse] at reversed
  rw [← reversed]
  exact CoordinateBoundary.paired_zero _ [edge cornerIndex seam.reverseSide]

/-- An original loop side contributes zero under the original corner labels. -/
theorem selectedLoop_zero {faces : List CoordinateTriangle} (loop : IndexedLoop faces) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      [edge cornerIndex loop.side] = 0 := by
  apply CoordinateBoundary.loops_zero
  intro item member
  cases member with
  | head => exact loop_coordinates cornerIndex _ cornerIndex_coordinates loop
  | tail _ impossible => cases impossible

/-- The surviving unpaired side of an original seam, if exactly one face is selected. -/
@[expose] def exposedSeamSides (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) : List (IndexedSide faces) :=
  match seamDisposition selected seam with
  | .forwardOnly => [seam.forwardSide]
  | .reverseOnly => [seam.reverseSide]
  | .both | .neither => []

/-- Remove only both-selected pairs from the selected original seam bank. -/
@[expose] def FilteredIncidence.exposedSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  work.indexed.val.1.flatMap (exposedSeamSides work.selected.val)

/-- Each exposed occurrence belongs to its actual retained seam and selected face.

The seam is read from the original indexed pair bank. The surviving side is
one of its two original occurrences, its face selection test is true, and
the opposite original occurrence's face selection test is false. Coordinate
equality is not used to identify occurrences.
-/
theorem FilteredIncidence.exposedSide_selected {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides) :
    selectedSide work.selected.val side = true ∧
      ∃ seam ∈ work.indexed.val.1,
        (side = seam.forwardSide ∧ selectedSide work.selected.val seam.reverseSide = false) ∨
        (side = seam.reverseSide ∧ selectedSide work.selected.val seam.forwardSide = false) := by
  obtain ⟨seam, seamMember, sideMember⟩ := Flatten.mem_flatMap.mp member
  have selected : selectedSide work.selected.val side = true ∧
      ((side = seam.forwardSide ∧ selectedSide work.selected.val seam.reverseSide = false) ∨
        (side = seam.reverseSide ∧ selectedSide work.selected.val seam.forwardSide = false)) := by
    unfold exposedSeamSides seamDisposition at sideMember
    cases forward : selectedIndex work.selected.val seam.forwardSide.val.source.val with
    | false =>
      cases reverse : selectedIndex work.selected.val seam.reverseSide.val.source.val with
      | false =>
        rw [forward, reverse] at sideMember
        change side ∈ [] at sideMember
        cases sideMember
      | true =>
        rw [forward, reverse] at sideMember
        change side ∈ [seam.reverseSide] at sideMember
        cases sideMember with
        | head => exact ⟨reverse, Or.inr ⟨rfl, forward⟩⟩
        | tail _ impossible => cases impossible
    | true =>
      cases reverse : selectedIndex work.selected.val seam.reverseSide.val.source.val with
      | false =>
        rw [forward, reverse] at sideMember
        change side ∈ [seam.forwardSide] at sideMember
        cases sideMember with
        | head => exact ⟨forward, Or.inl ⟨rfl, reverse⟩⟩
        | tail _ impossible => cases impossible
      | true =>
        rw [forward, reverse] at sideMember
        change side ∈ [] at sideMember
        cases sideMember
  exact ⟨selected.1, seam, seamMember, selected.2⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Both original endpoints of an exposed occurrence lie in the selected box.

The original face selected by the exposed occurrence is vertexwise contained;
the original cyclic slot reads its actual two endpoints in that same face.
-/
theorem FilteredIncidence.exposedSide_endpoints_inside {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides) :
    box.Contains (sourceCoordinates (boxLineSequence box original).leaves side.val).1 ∧
      box.Contains (sourceCoordinates (boxLineSequence box original).leaves side.val).2 := by
  have selected := (work.exposedSide_selected side member).1
  have contained := (work.selectedIndex_contained side.val.source).mp selected
  rw [side.coordinates]
  revert contained
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first
  · intro contained
    exact ⟨contained.1, contained.2.1⟩
  · intro contained
    exact ⟨contained.2.1, contained.2.2⟩
  · intro contained
    exact ⟨contained.2.2, contained.1⟩

/-- Each selected seam has the same area contribution as its exposed side, if any. -/
theorem selectedSeamSides_area (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((selectedSeamSides selected seam).map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((exposedSeamSides selected seam).map (edge cornerIndex)) := by
  cases disposition : seamDisposition selected seam with
  | both =>
      rw [exposedSeamSides, disposition]
      exact selectedSeamSides_both_zero selected seam disposition
  | forwardOnly => rw [selectedSeamSides, exposedSeamSides, disposition]
  | reverseOnly => rw [selectedSeamSides, exposedSeamSides, disposition]
  | neither => rw [selectedSeamSides, exposedSeamSides, disposition]

private theorem seamBank_area {faces : List CoordinateTriangle}
    (selected : List (CoordinateTriangle × Nat)) (pairs : List (IndexedSeamPair faces)) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((pairs.flatMap (selectedSeamSides selected)).map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((pairs.flatMap (exposedSeamSides selected)).map (edge cornerIndex)) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      change CoordinateBoundary.edgeSum _ ((selectedSeamSides selected pair ++
        rest.flatMap (selectedSeamSides selected)).map (edge cornerIndex)) =
        CoordinateBoundary.edgeSum _ ((exposedSeamSides selected pair ++
        rest.flatMap (exposedSeamSides selected)).map (edge cornerIndex))
      rw [Map.map_append, Map.map_append, CoordinateBoundary.edgeSum_append,
        CoordinateBoundary.edgeSum_append, selectedSeamSides_area, ih]

/-- Both-selected seams cancel while one-selected seams retain their original direction. -/
theorem FilteredIncidence.seamSides_area {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.seamSides.map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.exposedSides.map (edge cornerIndex)) :=
  seamBank_area work.selected.val work.indexed.val.1

/-- The selected original loop occurrences contribute zero. -/
theorem FilteredIncidence.loopSides_zero {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.loopSides.map (edge cornerIndex)) = 0 := by
  apply CoordinateBoundary.loops_zero
  intro item member
  obtain ⟨side, sideMember, equal⟩ := Map.mem_map.mp member
  have source := (Filter.mem_filter.mp sideMember).1
  obtain ⟨loop, _, same⟩ := Map.mem_map.mp source
  cases same
  cases equal
  exact loop_coordinates cornerIndex _ cornerIndex_coordinates loop

private theorem map_flatMap {α β γ : Type} (values : List α) (fiber : α → List β) (read : β → γ) :
    (values.flatMap fiber).map read = values.flatMap (fun item => (fiber item).map read) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      change (fiber head ++ tail.flatMap fiber).map read =
        (fiber head).map read ++ tail.flatMap (fun item => (fiber item).map read)
      rw [Map.map_append, ih]

/-- The selected face occurrences use the original corner labels. -/
def FilteredIncidence.indexedSelectedFace {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin work.selected.val.length) :=
  indexedFace cornerIndex (work.selectedFaceIndex index)

/-- The enumerated selected side slots read exactly the selected indexed triangle edges. -/
theorem FilteredIncidence.enumeratedSides_edges {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    (work.enumeratedSides.map (edge cornerIndex)) =
      Stokes.triangleEdgeOccurrences work.indexedSelectedFace := by
  have indexed : (List.ofFn fun index : Fin work.selected.val.length => index).flatMap
      (fun index => (work.indexedSelectedFace index).boundary) =
      Stokes.triangleEdgeOccurrences work.indexedSelectedFace := by
    unfold Stokes.triangleEdgeOccurrences
    rw [← Flatten.flatMap_map Stokes.OrientedTriangle.boundary work.indexedSelectedFace,
      OfFn.Basic.map_ofFn]
    rfl
  unfold FilteredIncidence.enumeratedSides
  rw [← indexed, map_flatMap]
  apply Flatten.flatMap_congr_direct
  intro index _
  rw [OfFn.Basic.map_ofFn]
  rfl

/-- The retained selected-face area is the edge fold of the selected original side slots.

Each selected-list position is mapped to its original leaf and corner labels.
The occurrence permutation follows from the unique original indices.
-/
theorem FilteredIncidence.selectedArea_eq_faceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateFan.areaSum (work.selected.val.map Prod.fst) =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
        (work.faceSides.map (edge cornerIndex)) := by
  let selectedFaces := work.selected.val.map Prod.fst
  have lengthEqual : selectedFaces.length = work.selected.val.length := Map.length_map _ _
  let indexed := fun index : Fin selectedFaces.length =>
    work.indexedSelectedFace (Fin.cast lengthEqual index)
  have cornerRead (index : Fin selectedFaces.length) (corner : Fin 3) :
      CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
        (cornerIndex (work.selectedFaceIndex (Fin.cast lengthEqual index)) corner) =
      coordinateCorner (selectedFaces[index.val]'index.isLt) corner := by
    rw [cornerIndex_coordinates, work.selectedFaceIndex_readback]
    have reading := Map.getElem_map Prod.fst work.selected.val index.val
      (Fin.cast lengthEqual index).isLt index.isLt
    exact congrArg (fun face => coordinateCorner face corner) reading.symm
  have area := CoordinateBoundary.areaSum_eq_edges selectedFaces
    (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)) indexed
    (fun index => cornerRead index 0) (fun index => cornerRead index 1)
    (fun index => cornerRead index 2)
  have edges : Stokes.triangleEdgeOccurrences indexed =
      work.enumeratedSides.map (edge cornerIndex) := by
    rw [work.enumeratedSides_edges]
    unfold Stokes.triangleEdgeOccurrences indexed
    rw [OfFn.Basic.ofFn_cast lengthEqual]
  rw [edges] at area
  exact area.trans (CoordinateBoundary.edgeSum_reordering _
    (Stokes.EdgeReordering.ofPermutation
      (Permutation.map (edge cornerIndex) work.enumeratedSides_perm_faceSides)))

/-- The selected original face-side fold is the boundary plus exposed-seam fold.

The reordering uses original face and corner indices. Both-selected seam
pairs cancel, while selected loop occurrences contribute zero.
-/
theorem FilteredIncidence.faceSides_area {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.faceSides.map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      ((work.boundarySides ++ work.exposedSides).map (edge cornerIndex)) := by
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.faceSides_perm_incidenceSides)
  rw [CoordinateBoundary.edgeSum_reordering _ reorder, work.incidenceSides_eq,
    work.internalSides_eq, Map.map_append, Map.map_append, Map.map_append,
    CoordinateBoundary.edgeSum_append, CoordinateBoundary.edgeSum_append,
    CoordinateBoundary.edgeSum_append, work.seamSides_area, work.loopSides_zero]
  ring1

/-- The original clipped cell area is the fold of its surviving original boundary and seam sides.

The proper box supplies the original leaf classification. The result uses
the retained selection and incidence banks, preserving one-sided seams; it
does not assert that the surviving sides form a geometric boundary chain.
-/
theorem FilteredIncidence.cellArea_eq_boundary {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    cellArea box original =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
        ((work.boundarySides ++ work.exposedSides).map (edge cornerIndex)) :=
  (work.cellArea_eq proper).trans (work.selectedArea_eq_faceSides.trans work.faceSides_area)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
