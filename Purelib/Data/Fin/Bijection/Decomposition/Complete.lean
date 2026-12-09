module

public import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation

/-! The original finite bijection decomposes into stored first-return
orbits. A single finite candidate spine is scanned from its tail; an already
covered label reuses the retained components, and an uncovered label supplies
one new orbit. The concatenated label cache covers the original carrier
without repetitions.
-/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.List

variable {count : Nat}

/-- Stored first-return components and their same duplicate-free complete original label cache.

Each component retains its original starting label and actual return orbit.
The concatenated cache contains every original finite label exactly once,
so distinct component occurrences cannot share an original label.
-/
@[expose] def CompleteDecomposition (matching : Bijection count count) : Type :=
  (components : List ((base : Fin count) × matching.Orbit base)) ×
    {labels : List (Fin count) // labels = components.flatMap (fun component => component.2.labels) ∧
      labels.Nodup ∧ ∀ label : Fin count, label ∈ labels}

namespace CompleteDecomposition

/-- An incomplete component bank retains its actual concatenation and absence of duplicate original labels. -/
private def Partial (matching : Bijection count count) : Type :=
  (components : List ((base : Fin count) × matching.Orbit base)) ×
    {labels : List (Fin count) // labels = components.flatMap (fun component => component.2.labels) ∧ labels.Nodup}

/-- Prepend the first-return orbit of an uncovered original label to the same retained partial component bank. -/
private def prepend (matching : Bijection count count) (original : Partial matching) (base : Fin count)
    (fresh : base ∉ original.2.val) : Partial matching := by
  let orbit := Orbit.ofPermutation matching base
  refine ⟨⟨base, orbit⟩ :: original.1, orbit.labels ++ original.2.val, ?_, ?_⟩
  · exact congrArg (fun remaining => orbit.labels ++ remaining) original.2.property.1
  · apply Nodup.nodup_append orbit.labels_nodup original.2.property.2
    intro first firstMember last lastMember equal
    have inOriginal : first ∈ original.2.val := equal.symm ▸ lastMember
    rcases Flatten.mem_flatMap.mp (original.2.property.1 ▸ inOriginal) with
      ⟨component, componentMember, retained⟩
    have baseMember := orbit.base_mem_of_common component.2 firstMember retained
    exact fresh (original.2.property.1.symm ▸
      Flatten.mem_flatMap.mpr ⟨component, componentMember, baseMember⟩)

/-- Decide coverage by the stored list's Boolean scan and direct equality of original bounded labels. -/
private abbrev coverage (label : Fin count) (labels : List (Fin count)) : Decidable (label ∈ labels) :=
  @Membership.decidableMem (Fin count)
    (@instBEqOfDecidableEq (Fin count) (instDecidableEqFin count))
    (@instLawfulBEq (Fin count) (instDecidableEqFin count)) label labels

/-- Follow one original candidate spine, retaining each new orbit once and reusing already covered components. -/
private def build (matching : Bijection count count) : List (Fin count) → Partial matching
  | [] => ⟨[], [], rfl, .nil⟩
  | base :: remaining =>
      let original := build matching remaining
      letI := coverage base original.2.val
      if covered : base ∈ original.2.val then original
      else prepend matching original base covered

/-- Every original candidate label belongs to the same computed partial component bank. -/
private theorem build_contains (matching : Bijection count count) (candidates : List (Fin count))
    (label : Fin count) (member : label ∈ candidates) : label ∈ (build matching candidates).2.val := by
  induction candidates with
  | nil => nomatch member
  | cons base remaining ih =>
      let _ := coverage base (build matching remaining).2.val
      change label ∈ (if covered : base ∈ (build matching remaining).2.val then build matching remaining
        else prepend matching (build matching remaining) base covered).2.val
      by_cases covered : base ∈ (build matching remaining).2.val
      · rewrite [dite_eq_left covered]
        cases member with
        | head => exact covered
        | tail _ retained => exact ih retained
      · rewrite [dite_eq_right covered]
        change label ∈ (Orbit.ofPermutation matching base).labels ++ (build matching remaining).2.val
        cases member with
        | head => exact Membership.mem_append.mpr (Or.inl (Orbit.ofPermutation matching label).base_mem)
        | tail _ retained => exact Membership.mem_append.mpr (Or.inr (ih retained))

/-- Construct the complete disjoint first-return decomposition from the same original finite bijection alone. -/
def ofBijection (matching : Bijection count count) : matching.CompleteDecomposition :=
  let candidates := List.ofFn (fun label : Fin count => label)
  let original := build matching candidates
  ⟨original.1, original.2.val, original.2.property.1, original.2.property.2,
    fun label => build_contains matching candidates label (OfFn.Basic.mem_ofFn.mpr ⟨label, rfl⟩)⟩

variable {matching : Bijection count count}

/-- Read the same stored original component packets without scanning labels or following the bijection again. -/
@[expose] def components (decomposition : matching.CompleteDecomposition) :
    List ((base : Fin count) × matching.Orbit base) := decomposition.1

/-- Read the same stored concatenation of original component labels without flattening it again. -/
@[expose] def labels (decomposition : matching.CompleteDecomposition) : List (Fin count) := decomposition.2.val

/-- The retained complete label cache is the ordered concatenation of its same original component packets. -/
theorem labels_eq (decomposition : matching.CompleteDecomposition) :
    decomposition.labels = decomposition.components.flatMap (fun component => component.2.labels) :=
  decomposition.2.property.1

/-- Every original label occurs at most once across the same retained component occurrences. -/
theorem labels_nodup (decomposition : matching.CompleteDecomposition) : decomposition.labels.Nodup :=
  decomposition.2.property.2.1

/-- Every original finite label belongs to the same retained complete component cache. -/
theorem contains (decomposition : matching.CompleteDecomposition) (label : Fin count) :
    label ∈ decomposition.labels := decomposition.2.property.2.2 label

/-- The cached complete original labels permute to the original bounded carrier in its native order. -/
theorem labels_permutation (decomposition : matching.CompleteDecomposition) :
    List.Perm decomposition.labels (List.ofFn (fun label : Fin count => label)) :=
  Permutation.of_nodup_mem_iff decomposition.labels_nodup
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
    (fun label => ⟨fun _ => OfFn.Basic.mem_ofFn.mpr ⟨label, rfl⟩, fun _ => decomposition.contains label⟩)

/-- The same cached complete label word has exactly the original carrier size. -/
theorem labels_length (decomposition : matching.CompleteDecomposition) : decomposition.labels.length = count :=
  (Permutation.length_eq decomposition.labels_permutation).trans OfFn.Basic.length_ofFn

/-- Equal lengths of the actual stored orbit packets determine their complete component-count balance. -/
theorem components_length_mul (decomposition : matching.CompleteDecomposition) (length : Nat)
    (uniform : ∀ component ∈ decomposition.components, component.2.labels.length = length) :
    decomposition.components.length * length = count := by
  have packets : ∀ (components : List ((base : Fin count) × matching.Orbit base)),
      (∀ component ∈ components, component.2.labels.length = length) →
      (components.flatMap (fun component => component.2.labels)).length = components.length * length := by
    intro components
    induction components with
    | nil => intro _; exact (Nat.zero_mul length).symm
    | cons head tail ih =>
        intro sizes
        have headSize := sizes head (List.Mem.head tail)
        have tailSize := ih (fun component member => sizes component (List.Mem.tail head member))
        rewrite [Flatten.flatMap_cons, Append.length_append, headSize, tailSize, List.length_cons, Nat.succ_mul]
        exact Nat.add_comm _ _
  exact (packets decomposition.components uniform).symm.trans
    ((congrArg List.length decomposition.labels_eq).symm.trans decomposition.labels_length)

/-- Every original label has an actual retained component and membership in that component's stored orbit. -/
theorem component_contains (decomposition : matching.CompleteDecomposition) (label : Fin count) :
    ∃ component ∈ decomposition.components, label ∈ component.2.labels :=
  Flatten.mem_flatMap.mp (decomposition.labels_eq ▸ decomposition.contains label)

/-- Every label in an original retained component belongs to the same complete cached concatenation. -/
theorem component_mem (decomposition : matching.CompleteDecomposition)
    (component : (base : Fin count) × matching.Orbit base) (retained : component ∈ decomposition.components)
    {label : Fin count} (member : label ∈ component.2.labels) : label ∈ decomposition.labels :=
  decomposition.labels_eq.symm ▸ Flatten.mem_flatMap.mpr ⟨component, retained, member⟩

/-- A nonempty original carrier has at least one retained return component. -/
theorem components_ne_nil (decomposition : matching.CompleteDecomposition) (positive : 0 < count) :
    decomposition.components ≠ [] := by
  intro empty
  have member := decomposition.contains ⟨0, positive⟩
  have labels := decomposition.labels_eq
  rewrite [empty] at labels
  exact List.not_mem_nil (labels ▸ member)

/-- Read the first retained original component without following a return map or scanning its label cache. -/
def first (decomposition : matching.CompleteDecomposition) (positive : 0 < count) :
    (base : Fin count) × matching.Orbit base :=
  decomposition.components.head (decomposition.components_ne_nil positive)

/-- The read first component is an actual member of the same retained component list. -/
theorem first_mem (decomposition : matching.CompleteDecomposition) (positive : 0 < count) :
    decomposition.first positive ∈ decomposition.components := by
  rcases decomposition with ⟨components, cache⟩
  cases components with
  | nil => exact (components_ne_nil ⟨[], cache⟩ positive rfl).elim
  | cons head tail => exact List.mem_cons_self

/-- A single-cycle bijection has exactly its same first retained component in every complete decomposition.

The first orbit contains every original label. A second retained component
would share its base with that orbit and repeat a label in the original
duplicate-free concatenation. No component scan or orbit reconstruction
is used to identify the saved singleton list.
-/
theorem components_eq_singleton (decomposition : matching.CompleteDecomposition) (positive : 0 < count)
    (cycle : IsSingleCycle matching) : decomposition.components = [decomposition.first positive] := by
  cases stored : decomposition.components with
  | nil => exact (decomposition.components_ne_nil positive stored).elim
  | cons head tail =>
      cases tail with
      | nil =>
          have retained := decomposition.first_mem positive
          rewrite [stored] at retained
          exact congrArg List.singleton (Membership.mem_singleton.mp retained).symm
      | cons next remaining =>
          have distinct := (congrArg (fun labels : List (Fin count) => labels.Nodup)
            decomposition.labels_eq).mp decomposition.labels_nodup
          rewrite [stored] at distinct
          change (head.2.labels ++ (next.2.labels ++ remaining.flatMap (fun component => component.2.labels))).Nodup
            at distinct
          have parts := Permutation.nodup_append_parts distinct
          have firstLabel := head.2.contains_of_singleCycle cycle next.1
          have nextLabel : next.1 ∈ next.2.labels ++ remaining.flatMap (fun component => component.2.labels) :=
            Membership.mem_append.mpr (.inl next.2.base_mem)
          exact (parts.2.2 next.1 firstLabel next.1 nextLabel rfl).elim

/-- Every complete decomposition of a nonempty single cycle stores exactly one original component. -/
theorem components_length_singleCycle (decomposition : matching.CompleteDecomposition) (positive : 0 < count)
    (cycle : IsSingleCycle matching) : decomposition.components.length = 1 := by
  rewrite [decomposition.components_eq_singleton positive cycle]
  rfl

end CompleteDecomposition

end Purelib.Data.Fin.Bijection
