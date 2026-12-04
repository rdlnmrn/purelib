module

public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation

/-! # Restrict an original triangulation by its actual face occurrences -/

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Data.List
open Purelib.Topology.Polygon

variable {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces} {gluing : Gluing owner}
  (checked : Incidence gluing) (member : Fin faces → Prop)

/-- An original oriented slot is exposed if its selected face has no selected mate. -/
@[expose] public def Exposed (slot : Slot owner) : Prop :=
  member (checked.corner slot).face ∧
    match slot with
    | .boundary _ => True
    | .interior pair reversed => ¬ member (checked.corner (.interior pair (!reversed))).face

/-- The exposed-slot decision reads only the actual original occurrences. -/
public instance [DecidablePred member] (slot : Slot owner) : Decidable (checked.Exposed member slot) := by
  unfold Exposed
  cases slot <;> infer_instance

variable [DecidablePred member]

/-- Read every exposed original slot once in its original bank order. -/
public def selectedBoundary : List (Slot owner) :=
  (List.ofFn (Slot.ofCode owner)).filter (fun slot => decide (checked.Exposed member slot))

/-- Keep the exact original paired index when both incident faces are selected. -/
public def selectedPairs : List (Fin owner.internalEdges.length) :=
  (List.ofFn (fun index : Fin owner.internalEdges.length => index)).filter
    (fun index => decide (member (checked.corner (.interior index false)).face ∧
      member (checked.corner (.interior index true)).face))

/-- Expand both actual orientations of each retained original paired index. -/
@[expose] public def selectedPairSlots : List (Slot owner) :=
  (checked.selectedPairs member).flatMap (fun index => [.interior index false, .interior index true])

/-- The retained original face-side word omits exactly the unselected faces. -/
public def selectedSlots : List (Slot owner) :=
  checked.faceOccurrences.filter (fun slot => decide (member (checked.corner slot).face))

/-- Boundary membership is exactly exposure of the same actual original slot. -/
public theorem mem_selectedBoundary (slot : Slot owner) :
    slot ∈ checked.selectedBoundary member ↔ checked.Exposed member slot := by
  constructor
  · intro occurrence
    exact of_decide_eq_true (Filter.mem_filter.mp occurrence).2
  · intro exposed
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨slot.code, slot.ofCode_code⟩,
      decide_eq_true exposed⟩

/-- Internal-pair membership retains the two actual selected original incident faces. -/
public theorem mem_selectedPairs (pair : Fin owner.internalEdges.length) :
    pair ∈ checked.selectedPairs member ↔ member (checked.corner (.interior pair false)).face ∧
      member (checked.corner (.interior pair true)).face := by
  constructor
  · intro occurrence
    exact of_decide_eq_true (Filter.mem_filter.mp occurrence).2
  · intro kept
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨pair, rfl⟩, decide_eq_true kept⟩

/-- Each slot of a displayed original pair has that same index and one original orientation. -/
private theorem slot_of_pair {index : Fin owner.internalEdges.length} {slot : Slot owner}
    (present : slot ∈ ([.interior index false, .interior index true] : List (Slot owner))) :
    ∃ reversed, slot = .interior index reversed := by
  rcases Membership.mem_cons.mp present with first | last
  · exact ⟨false, first⟩
  · exact ⟨true, Membership.mem_singleton.mp last⟩

/-- The only slots in the paired part are the two original orientations of retained original pairs. -/
public theorem mem_selectedPairSlots (slot : Slot owner) :
    slot ∈ checked.selectedPairSlots member ↔
      match slot with
      | .boundary _ => False
      | .interior pair _ => pair ∈ checked.selectedPairs member := by
  constructor
  · intro occurrence
    obtain ⟨pair, kept, found⟩ := Flatten.mem_flatMap.mp occurrence
    obtain ⟨reversed, same⟩ := slot_of_pair found
    cases same
    exact kept
  · intro paired
    cases slot with
    | boundary _ => exact paired.elim
    | interior pair reversed =>
      refine Flatten.mem_flatMap.mpr ⟨pair, paired, ?_⟩
      cases reversed
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)

/-- Face-word membership records the exact selected face of the original slot. -/
public theorem mem_selectedSlots (slot : Slot owner) :
    slot ∈ checked.selectedSlots member ↔ member (checked.corner slot).face := by
  constructor
  · intro occurrence
    exact of_decide_eq_true (Filter.mem_filter.mp occurrence).2
  · intro selected
    have read := (congrArg checked.slot (Corner.ofCode_code (checked.corner slot))).trans
      (checked.slot_corner slot)
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨(checked.corner slot).code, read⟩,
      decide_eq_true selected⟩

/-- The original occurrence enumeration has distinct bounded slot names. -/
private theorem allSlots_unique : (List.ofFn (Slot.ofCode owner)).Nodup :=
  OfFn.Nodup.nodup_ofFn_of_injective (fun first last same =>
    (Slot.code_ofCode owner first).symm.trans ((congrArg Slot.code same).trans (Slot.code_ofCode owner last)))

/-- The selected face word has no repeated original slots. -/
public theorem selectedSlots_unique : (checked.selectedSlots member).Nodup :=
  Filter.pairwise_filter _ (Permutation.nodup (Permutation.symm checked.occurrence_permutation)
    ((Slot.occurrences_eq owner) ▸ allSlots_unique))

/-- The exposed boundary list keeps unique original slots. -/
public theorem selectedBoundary_unique : (checked.selectedBoundary member).Nodup :=
  Filter.pairwise_filter _ allSlots_unique

/-- The two slots of every retained original pair are separate; distinct pairs remain disjoint. -/
public theorem selectedPairSlots_unique : (checked.selectedPairSlots member).Nodup := by
  apply Nodup.flatMap _ (Filter.pairwise_filter _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)))
  · intro pair _
    apply List.pairwise_cons.mpr
    refine ⟨?_, Nodup.nodup_singleton _⟩
    intro slot inside conflict
    cases Membership.mem_singleton.mp inside
    exact Bool.false_ne_true (Slot.interior.inj conflict).2
  · intro first _ last _ distinct slot firstMember lastMember
    obtain ⟨front, firstSlot⟩ := slot_of_pair firstMember
    obtain ⟨back, lastSlot⟩ := slot_of_pair lastMember
    exact distinct (Slot.interior.inj (firstSlot.symm.trans lastSlot)).1

/-- An exposed slot and a retained internal slot cannot be the same original occurrence. -/
private theorem boundary_disjoint (slot : Slot owner) (boundary : slot ∈ checked.selectedBoundary member) :
    slot ∉ checked.selectedPairSlots member := by
  intro paired
  have exposed := (checked.mem_selectedBoundary member slot).mp boundary
  have internal := (checked.mem_selectedPairSlots member slot).mp paired
  cases slot with
  | boundary _ => exact internal
  | interior pair reversed =>
    have both := (checked.mem_selectedPairs member pair).mp internal
    cases reversed
    · exact exposed.2 both.2
    · exact exposed.2 both.1

/-- Every selected original side occurs once in the exposed boundary or its same retained original pair.

The permutation is on original bounded slots before any projection to endpoints. It therefore
keeps the intended paired incidence even when two different cells have the same endpoints.
-/
public theorem selected_occurrence_permutation :
    List.Perm (checked.selectedSlots member)
      (checked.selectedBoundary member ++ checked.selectedPairSlots member) := by
  have disjoint := Nodup.nodup_append (checked.selectedBoundary_unique member) (checked.selectedPairSlots_unique member)
    (fun slot boundary other paired same => boundary_disjoint checked member slot boundary (same.symm ▸ paired))
  apply Permutation.of_nodup_mem_iff (checked.selectedSlots_unique member) disjoint
  intro slot
  have boundary := checked.mem_selectedBoundary member slot
  have intra := checked.mem_selectedPairSlots member slot
  apply (checked.mem_selectedSlots member slot).trans
  apply Iff.trans ?_ Membership.mem_append.symm
  cases slot with
  | boundary index =>
    exact ⟨fun kept => .inl (boundary.mpr ⟨kept, True.intro⟩),
      fun present => present.elim (fun hit => (boundary.mp hit).1) (fun hit => (intra.mp hit).elim)⟩
  | interior pair reversed =>
    constructor
    · intro kept
      if other : member (checked.corner (.interior pair (!reversed))).face then
        apply Or.inr
        apply intra.mpr
        apply (checked.mem_selectedPairs member pair).mpr
        cases reversed
        · exact ⟨kept, other⟩
        · exact ⟨other, kept⟩
      else
        exact .inl (boundary.mpr ⟨kept, other⟩)
    · intro present
      rcases present with exposed | internal
      · exact (boundary.mp exposed).1
      · have both := (checked.mem_selectedPairs member pair).mp (intra.mp internal)
        cases reversed
        · exact both.1
        · exact both.2

end Purelib.Topology.Surface.Triangulation.Incidence
