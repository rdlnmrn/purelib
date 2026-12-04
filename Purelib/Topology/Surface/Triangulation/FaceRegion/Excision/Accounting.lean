module

public import Purelib.Topology.Surface.Triangulation.FaceRegion
import Purelib.Topology.Surface.Triangulation.Euler.Cells
import Purelib.Data.List.Append
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.QuotientFreeOmega

/-! # Exact Euler accounting for two original face regions and their shared boundary -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal

open Purelib.Data.List
open scoped Purelib.Data.List.Membership
open Purelib.Topology.Polygon.Stokes (Triangulation)

variable {vertices faces firstVertices firstFaces lastVertices lastFaces : Nat}
  {owner : Triangulation vertices faces}
  {first : RegionProposal owner firstVertices firstFaces}
  {last : RegionProposal owner lastVertices lastFaces}

/-- Equal membership on two duplicate-free finite lists gives equal lengths. -/
private theorem length_of_same_members {Item : Type} {left right : List Item}
    (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (same : ∀ item, item ∈ left ↔ item ∈ right) : left.length = right.length :=
  Nat.le_antisymm (Nodup.nodup_length_le_of_mem leftUnique rightUnique (fun x => (same x).mp))
    (Nodup.nodup_length_le_of_mem rightUnique leftUnique (fun x => (same x).mpr))

/-- Count two finite index banks by their exact union and their exact overlap. -/
private theorem length_of_overlap {Item : Type} [DecidableEq Item]
    {first last union meeting : List Item}
    (firstUnique : first.Nodup) (lastUnique : last.Nodup) (unionUnique : union.Nodup) (meetingUnique : meeting.Nodup)
    (cover : ∀ x, x ∈ union ↔ x ∈ first ∨ x ∈ last)
    (shared : ∀ x, x ∈ meeting ↔ x ∈ first ∧ x ∈ last) :
    first.length + last.length = union.length + meeting.length := by
  let seen (value : Item) : Bool := decide (value ∈ first)
  let common := last.filter seen
  let fresh := last.filter (fun value => !seen value)
  have yes (value : Item) : seen value = true ↔ value ∈ first := ⟨of_decide_eq_true, decide_eq_true⟩
  have no (value : Item) : (!seen value) = true ↔ value ∉ first := by
    constructor
    · intro missing present
      rw [(yes value).mpr present] at missing
      cases missing
    · intro missing
      cases checked : seen value
      · rfl
      · exact (missing ((yes value).mp checked)).elim
  have together : (first ++ fresh).Nodup := by
    apply Nodup.nodup_append firstUnique (Filter.pairwise_filter _ lastUnique)
    intro value inside other outside same
    have exterior : value ∈ fresh := same.symm ▸ outside
    have rejected := (Filter.mem_filter (predicate := fun x => !seen x)).mp exterior
    exact (no value).mp rejected.2 inside
  have joined : (first ++ fresh).length = union.length := by
    apply length_of_same_members together unionUnique
    intro value
    constructor
    · intro member
      rcases Membership.mem_append.mp member with left | right
      · exact (cover value).mpr (.inl left)
      · exact (cover value).mpr (.inr (Filter.mem_filter.mp right).1)
    · intro member
      rcases (cover value).mp member with left | right
      · exact Membership.mem_append.mpr (.inl left)
      · by_cases found : value ∈ first
        · exact Membership.mem_append.mpr (.inl found)
        · exact Membership.mem_append.mpr (.inr (Filter.mem_filter.mpr ⟨right, (no value).mpr found⟩))
  have commonLength : common.length = meeting.length := by
    apply length_of_same_members (Filter.pairwise_filter _ lastUnique) meetingUnique
    intro value
    constructor
    · intro member
      have parts := Filter.mem_filter.mp member
      exact (shared value).mpr ⟨(yes value).mp parts.2, parts.1⟩
    · intro member
      have parts := (shared value).mp member
      exact Filter.mem_filter.mpr ⟨parts.2, (yes value).mpr parts.1⟩
  have splitCount := Filter.filter_bool_add_complement_length last seen
  change common.length + fresh.length = last.length at splitCount
  rw [Append.length_append] at joined
  omega0

/-- An original label occurs in one compact naming bank. -/
@[expose] public def Named {localCount globalCount : Nat} (labels : Fin localCount → Fin globalCount)
    (index : Fin globalCount) : Prop :=
  ∃ position, labels position = index

/-- Original label membership is decided by its finite compact naming bank. -/
public instance {localCount globalCount : Nat} (labels : Fin localCount → Fin globalCount) (index : Fin globalCount) :
    Decidable (Named labels index) :=
  Purelib.Data.Fin.existsDecidable localCount _

/-- Two complementary verified face regions count every original face exactly once. -/
public theorem facePartition_count {member : Fin faces → Prop} [DecidablePred member]
    (left : first.Accepted member) (right : last.Accepted (fun face => ¬ member face)) :
    firstFaces + lastFaces = faces := by
  let a := List.ofFn first.face
  let b := List.ofFn last.face
  let all := List.ofFn (fun face : Fin faces => face)
  have union (index : Fin faces) : index ∈ all ↔ index ∈ a ∨ index ∈ b := by
    constructor
    · intro _
      if selected : member index then
        exact .inl (OfFn.Basic.mem_ofFn.mpr (left.covers index selected))
      else exact .inr (OfFn.Basic.mem_ofFn.mpr (right.covers index selected))
    · intro _
      exact OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  have disjoint (index : Fin faces) : index ∈ ([] : List (Fin faces)) ↔ index ∈ a ∧ index ∈ b := by
    constructor
    · intro impossible; nomatch impossible
    · rintro ⟨one, other⟩
      obtain ⟨l, hl⟩ := OfFn.Basic.mem_ofFn.mp one
      obtain ⟨r, hr⟩ := OfFn.Basic.mem_ofFn.mp other
      exact ((hr ▸ right.inside r) (hl ▸ left.inside l)).elim
  have counted := length_of_overlap (OfFn.Nodup.nodup_ofFn_of_injective left.facesUnique)
    (OfFn.Nodup.nodup_ofFn_of_injective right.facesUnique)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)) List.nodup_nil union disjoint
  rw [OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn] at counted
  exact counted.trans (Nat.add_zero _)

/-- Overlap of the original vertex banks contributes exactly the shared seam vertices. -/
public theorem vertexPartition_count {member : Fin faces → Prop} {seamCount : Nat}
    (left : first.Accepted member) (right : last.Accepted (fun face => ¬ member face))
    (seam : Fin seamCount → Fin vertices) (unique : Function.Injective seam)
    (covered : ∀ original, Named first.vertex original ∨ Named last.vertex original)
    (shared : ∀ original, Named seam original ↔ Named first.vertex original ∧ Named last.vertex original) :
    firstVertices + lastVertices = vertices + seamCount := by
  let a := List.ofFn first.vertex
  let b := List.ofFn last.vertex
  let all := List.ofFn (fun vertex : Fin vertices => vertex)
  let join := List.ofFn seam
  have union (index : Fin vertices) : index ∈ all ↔ index ∈ a ∨ index ∈ b :=
    ⟨fun _ => (covered index).elim (fun l => .inl (OfFn.Basic.mem_ofFn.mpr l))
        (fun r => .inr (OfFn.Basic.mem_ofFn.mpr r)),
      fun _ => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩⟩
  have exactly (index : Fin vertices) : index ∈ join ↔ index ∈ a ∧ index ∈ b :=
    ⟨fun hit => let pair := (shared index).mp (OfFn.Basic.mem_ofFn.mp hit)
      ⟨OfFn.Basic.mem_ofFn.mpr pair.1, OfFn.Basic.mem_ofFn.mpr pair.2⟩,
      fun pair => OfFn.Basic.mem_ofFn.mpr ((shared index).mpr
        ⟨OfFn.Basic.mem_ofFn.mp pair.1, OfFn.Basic.mem_ofFn.mp pair.2⟩)⟩
  have counted := length_of_overlap (OfFn.Nodup.nodup_ofFn_of_injective left.verticesUnique)
    (OfFn.Nodup.nodup_ofFn_of_injective right.verticesUnique)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
    (OfFn.Nodup.nodup_ofFn_of_injective unique) union exactly
  rw [OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn] at counted
  exact counted

/-- Two verified complementary regions add to the closed whole along a simple shared perimeter.

The original face partition counts every face once. Vertex overlap is
exactly the shared vertex bank, and the two seam boundary banks each
have the same count as that vertex bank. The retained incidence gives
the remaining edge counts.
-/
public theorem euler_add {member : Fin faces → Prop} [DecidablePred member] {seamCount : Nat}
    (left : first.Accepted member) (right : last.Accepted (fun face => ¬ member face))
    (closed : owner.boundary.length = 0) (seam : Fin seamCount → Fin vertices) (unique : Function.Injective seam)
    (covered : ∀ original, Named first.vertex original ∨ Named last.vertex original)
    (shared : ∀ original, Named seam original ↔ Named first.vertex original ∧ Named last.vertex original)
    (firstBoundary : left.triangulation.boundary.length = seamCount)
    (lastBoundary : right.triangulation.boundary.length = seamCount) :
    owner.eulerCharacteristic = left.triangulation.eulerCharacteristic + right.triangulation.eulerCharacteristic := by
  have f := facePartition_count left right
  have v := vertexPartition_count left right seam unique covered shared
  have ownerCells := owner.cell_count
  have firstCells := left.triangulation.cell_count
  have lastCells := right.triangulation.cell_count
  unfold Triangulation.eulerCharacteristic
  omega0

end Purelib.Topology.Surface.Triangulation.RegionProposal
