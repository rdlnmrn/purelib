module

import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Measure.Content.NullEvent
import Purelib.Measure.Content.Singularity
import Purelib.Measure.SignedContent.Basic
import Purelib.Measure.SignedContent.Hahn.Basic
public import Purelib.Measure.SignedContent.Hahn.Singularity
import Purelib.Measure.Weighted.Basic
import Purelib.Measure.Weighted.Event
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Measure.Content.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction
import Mathlib.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite Hahn--Jordan decomposition and uniqueness

A displayed Jordan decomposition reconstructs a signed content from two
nonnegative finite contents separated by an executable event.  Any two such
decompositions agree on every executable event.  A Hahn certificate turns
the atomwise positive and negative parts into the canonical decomposition.

The Hahn certificate is essential when a signed table repeats one payload
with conflicting signs: in that case no item-level Boolean separator need
exist even though atomwise positive and negative weights are computable.
-/

public section

namespace Purelib.Measure

namespace SignedContent

set_option genInjectivity false in
/-- Retain mutually singular positive contents whose measurement difference is the exact signed content.

The eventwise decomposition identity and an explicit separating event refer to the same original signed content and the
two retained parts. -/
structure JordanDecomposition {α : Type} (content : SignedContent α) where
  /-- The exact retained nonnegative content forming the positive part. -/ positive : Content α
  /-- The exact retained nonnegative content forming the negative part. -/ negative : Content α
  /-- Every original signed event measurement equals the positive measurement minus the negative measurement. -/
    measure_eq : ∀ event : α → Bool,
    content.measure event = positive.measure event - negative.measure event
  /-- An explicit separator certifies mutual singularity of the two retained parts. -/
    positive_mutuallySingular_negative :
    Content.MutuallySingular positive negative

constructive_injectivity JordanDecomposition

/-- Construct the signed content's positive and negative parts as a Jordan decomposition using its retained Hahn
separator. -/
@[expose] def HahnCertificate.jordanDecomposition {α : Type}
    {content : SignedContent α} (certificate : HahnCertificate content) :
    JordanDecomposition content where
  positive := content.positiveContent
  negative := content.negativeContent
  measure_eq := content.measure_eq_positive_sub_negative
  positive_mutuallySingular_negative :=
    certificate.positiveContent_mutuallySingular_negativeContent

namespace JordanDecomposition

/-- Selection by an event intersection implies selection by its left event on every retained atom. -/
private theorem intersection_implies_left {α : Type}
    (atoms : List (Weighted α)) (event separator : α → Bool) :
    EventImpliesOn atoms (intersectionEvent event separator) event := by
  intro atom member selected
  cases eventSelected : event atom.item
  · simp only [-eq_self, -iff_self, intersectionEvent, eventSelected, Bool.false_and] at selected
    exact Bool.noConfusion selected
  · exact rfl

open Purelib.Data.Rat in
/-- Any two Jordan decompositions of the same signed content have equal positive measurements for every event. -/
theorem positive_measure_eq {α : Type} {content : SignedContent α}
    (first second : JordanDecomposition content) (event : α → Bool) :
    first.positive.measure event = second.positive.measure event := by
  apply Fraction.Order.Basic.Compatibility.le_antisymm
  · let separator := first.positive_mutuallySingular_negative.separator
    let selectedEvent := intersectionEvent event separator
    have positiveFull : first.positive.measure event =
        first.positive.measure selectedEvent :=
      first.positive.measure_eq_intersection_of_complement_eq_zero
        event separator
        first.positive_mutuallySingular_negative.left_outside_zero
    have negativeSelectedZero : first.negative.measure selectedEvent = 0 :=
      first.negative.measure_intersection_eq_zero_of_right event separator
        first.positive_mutuallySingular_negative.right_inside_zero
    have firstPositiveSigned : first.positive.measure event =
        content.measure selectedEvent := by
      rw [positiveFull, first.measure_eq selectedEvent, negativeSelectedZero]
      ring1
    have signedLeSecondSelected : content.measure selectedEvent ≤
        second.positive.measure selectedEvent := by
      rw [second.measure_eq selectedEvent]
      exact Fraction.Order.Arithmetic.sub_le_iff_le_add_direct.mpr (by
      have translated := Fraction.Order.Arithmetic.add_le_add_right_direct
        (second.negative.measure_nonneg selectedEvent) (second.positive.measure selectedEvent)
      calc
        (second.positive.measure selectedEvent) = 0 + (second.positive.measure selectedEvent) := (Fraction.zero_add
          _).symm
        _ ≤ _ + (second.positive.measure selectedEvent) := translated
        _ = (second.positive.measure selectedEvent) + _ := Fraction.add_comm _ _)
    have secondSelectedLe : second.positive.measure selectedEvent ≤
        second.positive.measure event :=
      eventWeight_mono
        (intersection_implies_left second.positive.atoms event separator)
    rw [firstPositiveSigned]
    exact signedLeSecondSelected.trans secondSelectedLe
  · let separator := second.positive_mutuallySingular_negative.separator
    let selectedEvent := intersectionEvent event separator
    have positiveFull : second.positive.measure event =
        second.positive.measure selectedEvent :=
      second.positive.measure_eq_intersection_of_complement_eq_zero
        event separator
        second.positive_mutuallySingular_negative.left_outside_zero
    have negativeSelectedZero : second.negative.measure selectedEvent = 0 :=
      second.negative.measure_intersection_eq_zero_of_right event separator
        second.positive_mutuallySingular_negative.right_inside_zero
    have secondPositiveSigned : second.positive.measure event =
        content.measure selectedEvent := by
      rw [positiveFull, second.measure_eq selectedEvent, negativeSelectedZero]
      ring1
    have signedLeFirstSelected : content.measure selectedEvent ≤
        first.positive.measure selectedEvent := by
      rw [first.measure_eq selectedEvent]
      exact Fraction.Order.Arithmetic.sub_le_iff_le_add_direct.mpr (by
      have translated := Fraction.Order.Arithmetic.add_le_add_right_direct
        (first.negative.measure_nonneg selectedEvent) (first.positive.measure selectedEvent)
      calc
        (first.positive.measure selectedEvent) = 0 + (first.positive.measure selectedEvent) := (Fraction.zero_add
          _).symm
        _ ≤ _ + (first.positive.measure selectedEvent) := translated
        _ = (first.positive.measure selectedEvent) + _ := Fraction.add_comm _ _)
    have firstSelectedLe : first.positive.measure selectedEvent ≤
        first.positive.measure event :=
      eventWeight_mono
        (intersection_implies_left first.positive.atoms event separator)
    rw [secondPositiveSigned]
    exact signedLeFirstSelected.trans firstSelectedLe

/-- Any two Jordan decompositions of the same signed content have equal negative measurements for every event. -/
theorem negative_measure_eq {α : Type} {content : SignedContent α}
    (first second : JordanDecomposition content) (event : α → Bool) :
    first.negative.measure event = second.negative.measure event := by
  have positiveEqual := first.positive_measure_eq second event
  calc
    first.negative.measure event =
        first.positive.measure event - content.measure event := by
      rw [first.measure_eq event]
      ring1
    _ = second.positive.measure event - content.measure event := by
      rw [positiveEqual]
    _ = second.negative.measure event := by
      rw [second.measure_eq event]
      ring1

/-- Every Jordan positive part agrees eventwise with the original signed content's positive part when a Hahn certificate
is supplied. -/
theorem positive_measure_eq_canonical {α : Type}
    {content : SignedContent α} (decomposition : JordanDecomposition content)
    (certificate : HahnCertificate content) (event : α → Bool) :
    decomposition.positive.measure event =
      content.positiveContent.measure event :=
  decomposition.positive_measure_eq certificate.jordanDecomposition event

/-- Every Jordan negative part agrees eventwise with the original signed content's negative part when a Hahn certificate
is supplied. -/
theorem negative_measure_eq_canonical {α : Type}
    {content : SignedContent α} (decomposition : JordanDecomposition content)
    (certificate : HahnCertificate content) (event : α → Bool) :
    decomposition.negative.measure event =
      content.negativeContent.measure event :=
  decomposition.negative_measure_eq certificate.jordanDecomposition event

end JordanDecomposition

section Consolidation

open Purelib.Data.Rat

/-- Merge one signed occurrence into an already-consolidated list by summing weights on matching payloads. -/
@[expose] def addConsolidatedAtom {α : Type} [DecidableEq α]
    (entry : SignedWeighted α) : List (SignedWeighted α) → List (SignedWeighted α)
  | [] => [entry]
  | atom :: remaining =>
      if entry.item = atom.item then
        ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
      else
        atom :: addConsolidatedAtom entry remaining

/-- Consolidate repeated payloads in a signed occurrence list by summing all weights at each payload. -/
@[expose] def consolidateAtoms {α : Type} [DecidableEq α] :
    List (SignedWeighted α) → List (SignedWeighted α)
  | [] => []
  | atom :: remaining => addConsolidatedAtom atom (consolidateAtoms remaining)

/-- Return the consolidated signed content with at most one occurrence per payload. -/
@[expose] def consolidatedContent {α : Type} [DecidableEq α]
    (content : SignedContent α) : SignedContent α :=
  ⟨consolidateAtoms content.atoms⟩

/-- Look up the consolidated weight assigned to a payload, returning zero if absent. -/
@[expose] def lookupAtomWeight {α : Type} [DecidableEq α] (target : α) :
    List (SignedWeighted α) → Fraction.Rational
  | [] => 0
  | atom :: remaining =>
      if atom.item = target then atom.weight else lookupAtomWeight target remaining

private def HasItem {α : Type} (target : α) : List (SignedWeighted α) → Prop
  | [] => False
  | atom :: remaining => atom.item = target ∨ HasItem target remaining

private def DistinctItems {α : Type} : List (SignedWeighted α) → Prop
  | [] => True
  | atom :: remaining => ¬ HasItem atom.item remaining ∧ DistinctItems remaining

private theorem hasItem_of_mem {α : Type} {atom : SignedWeighted α} :
    ∀ {atoms : List (SignedWeighted α)}, atom ∈ atoms → HasItem atom.item atoms
  | [], h => nomatch h
  | head :: tail, h => by
      cases h with
      | head => exact Or.inl rfl
      | tail _ hTail => exact Or.inr (hasItem_of_mem hTail)

private theorem signedEventWeight_addConsolidatedAtom {α : Type} [DecidableEq α]
    (entry : SignedWeighted α) (atoms : List (SignedWeighted α)) (event : α → Bool) :
    signedEventWeight (addConsolidatedAtom entry atoms) event =
      (if event entry.item then entry.weight else 0) + signedEventWeight atoms event := by
  induction atoms with
  | nil =>
      change (if event entry.item then entry.weight else 0) + 0 =
        (if event entry.item then entry.weight else 0) + 0
      rfl
  | cons atom remaining ih =>
      by_cases hEq : entry.item = atom.item
      · change signedEventWeight
            (if entry.item = atom.item then
              ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
            else
              atom :: addConsolidatedAtom entry remaining) event =
          (if event entry.item then entry.weight else 0) +
            ((if event atom.item then atom.weight else 0) + signedEventWeight remaining event)
        rw [ite_eq_left hEq, hEq]
        change (if event atom.item then atom.weight + entry.weight else 0) +
            signedEventWeight remaining event =
          (if event atom.item then entry.weight else 0) +
            ((if event atom.item then atom.weight else 0) + signedEventWeight remaining event)
        cases hEv : event atom.item
        · change 0 + signedEventWeight remaining event =
            0 + (0 + signedEventWeight remaining event)
          ring1
        · change (atom.weight + entry.weight) + signedEventWeight remaining event =
            entry.weight + (atom.weight + signedEventWeight remaining event)
          ring1
      · change signedEventWeight
            (if entry.item = atom.item then
              ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
            else
              atom :: addConsolidatedAtom entry remaining) event =
          (if event entry.item then entry.weight else 0) +
            ((if event atom.item then atom.weight else 0) + signedEventWeight remaining event)
        rw [ite_eq_right hEq]
        change (if event atom.item then atom.weight else 0) +
            signedEventWeight (addConsolidatedAtom entry remaining) event =
          (if event entry.item then entry.weight else 0) +
            ((if event atom.item then atom.weight else 0) + signedEventWeight remaining event)
        rw [ih]
        ring1

/-- Consolidating repeated payloads preserves signed event weights for every Boolean event. -/
theorem signedEventWeight_consolidateAtoms {α : Type} [DecidableEq α]
    (atoms : List (SignedWeighted α)) (event : α → Bool) :
    signedEventWeight (consolidateAtoms atoms) event = signedEventWeight atoms event := by
  induction atoms with
  | nil => rfl
  | cons atom remaining ih =>
      change signedEventWeight (addConsolidatedAtom atom (consolidateAtoms remaining)) event =
        (if event atom.item then atom.weight else 0) + signedEventWeight remaining event
      rw [signedEventWeight_addConsolidatedAtom, ih]

/-- Consolidating repeated payloads preserves every signed content event measurement. -/
theorem consolidatedContent_measure_eq {α : Type} [DecidableEq α]
    (content : SignedContent α) (event : α → Bool) :
    (consolidatedContent content).measure event = content.measure event :=
  signedEventWeight_consolidateAtoms content.atoms event

private theorem hasItem_addConsolidatedAtom_mp {α : Type} [DecidableEq α]
    (entry : SignedWeighted α) (target : α) :
    ∀ atoms : List (SignedWeighted α),
      HasItem target (addConsolidatedAtom entry atoms) →
      entry.item = target ∨ HasItem target atoms
  | [], h => by
      cases h with
      | inl hEq => exact Or.inl hEq
      | inr hFalse => exact False.elim hFalse
  | atom :: remaining, h => by
      by_cases hEq : entry.item = atom.item
      · change HasItem target
            (if entry.item = atom.item then
              ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
            else
              atom :: addConsolidatedAtom entry remaining) at h
        rw [ite_eq_left hEq] at h
        cases h with
        | inl hHead => exact Or.inr (Or.inl hHead)
        | inr hTail => exact Or.inr (Or.inr hTail)
      · change HasItem target
            (if entry.item = atom.item then
              ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
            else
              atom :: addConsolidatedAtom entry remaining) at h
        rw [ite_eq_right hEq] at h
        cases h with
        | inl hHead => exact Or.inr (Or.inl hHead)
        | inr hTail =>
            cases hasItem_addConsolidatedAtom_mp entry target remaining hTail with
            | inl hEntry => exact Or.inl hEntry
            | inr hRem => exact Or.inr (Or.inr hRem)

private theorem distinctItems_addConsolidatedAtom {α : Type} [DecidableEq α]
    (entry : SignedWeighted α) :
    ∀ atoms : List (SignedWeighted α),
      DistinctItems atoms → DistinctItems (addConsolidatedAtom entry atoms)
  | [], _ => ⟨fun h => h, trivial⟩
  | atom :: remaining, ⟨hNotIn, hRest⟩ => by
      by_cases hEq : entry.item = atom.item
      · change DistinctItems
            (if entry.item = atom.item then
              ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
            else
              atom :: addConsolidatedAtom entry remaining)
        rw [ite_eq_left hEq]
        exact ⟨hNotIn, hRest⟩
      · change DistinctItems
            (if entry.item = atom.item then
              ⟨atom.item, atom.weight + entry.weight⟩ :: remaining
            else
              atom :: addConsolidatedAtom entry remaining)
        rw [ite_eq_right hEq]
        refine ⟨?_, distinctItems_addConsolidatedAtom entry remaining hRest⟩
        intro hHas
        cases hasItem_addConsolidatedAtom_mp entry atom.item remaining hHas with
        | inl hEntry => exact hEq hEntry
        | inr hRem => exact hNotIn hRem

private theorem distinctItems_consolidateAtoms {α : Type} [DecidableEq α] :
    ∀ atoms : List (SignedWeighted α), DistinctItems (consolidateAtoms atoms)
  | [] => trivial
  | atom :: remaining =>
      distinctItems_addConsolidatedAtom atom (consolidateAtoms remaining)
        (distinctItems_consolidateAtoms remaining)

private theorem lookupAtomWeight_eq_of_mem {α : Type} [DecidableEq α]
    {atom : SignedWeighted α} :
    ∀ {atoms : List (SignedWeighted α)},
      DistinctItems atoms → atom ∈ atoms → lookupAtomWeight atom.item atoms = atom.weight
  | [], _, hMem => nomatch hMem
  | head :: tail, ⟨hNotIn, hRest⟩, hMem => by
      cases hMem with
      | head =>
          change (if atom.item = atom.item then atom.weight else lookupAtomWeight atom.item tail) =
            atom.weight
          rw [ite_eq_left rfl]
      | tail _ hTail =>
          have hNe : head.item ≠ atom.item := fun hEq =>
            hNotIn (hEq ▸ hasItem_of_mem hTail)
          change (if head.item = atom.item then head.weight else lookupAtomWeight atom.item tail) =
            atom.weight
          rw [ite_eq_right hNe]
          exact lookupAtomWeight_eq_of_mem hRest hTail

/-- Construct a canonical Hahn sign-separation certificate on the consolidated signed content. -/
@[expose] def consolidatedHahnCertificate {α : Type} [DecidableEq α]
    (content : SignedContent α) : HahnCertificate (consolidatedContent content) where
  positiveEvent item := decide (0 ≤ lookupAtomWeight item (consolidateAtoms content.atoms))
  selected_nonnegative atom hMem hTrue := by
    have hNonneg : 0 ≤ lookupAtomWeight atom.item (consolidateAtoms content.atoms) :=
      of_decide_eq_true hTrue
    rw [lookupAtomWeight_eq_of_mem (distinctItems_consolidateAtoms content.atoms) hMem] at hNonneg
    exact hNonneg
  unselected_nonpositive atom hMem hFalse := by
    have hNotNonneg : ¬ (0 ≤ lookupAtomWeight atom.item (consolidateAtoms content.atoms)) :=
      of_decide_eq_false hFalse
    rw [lookupAtomWeight_eq_of_mem (distinctItems_consolidateAtoms content.atoms) hMem] at hNotNonneg
    exact (Fraction.Order.Basic.le_total 0 atom.weight).resolve_left hNotNonneg

/-- Construct a Jordan decomposition for any finite signed content over a decidable-equality carrier.

Repeated payloads with conflicting signs are first consolidated by summing weights at each payload, then separated
by the resulting canonical Hahn certificate and transported back along eventwise measurement equality. -/
@[expose] def jordanDecompositionOfDecidableEq {α : Type} [DecidableEq α]
    (content : SignedContent α) : JordanDecomposition content :=
  let decomp := (consolidatedHahnCertificate content).jordanDecomposition
  { positive := decomp.positive
    negative := decomp.negative
    measure_eq := fun event =>
      (consolidatedContent_measure_eq content event).symm.trans (decomp.measure_eq event)
    positive_mutuallySingular_negative := decomp.positive_mutuallySingular_negative }

end Consolidation

end SignedContent

end Purelib.Measure
