module
import Purelib.Data.List.Membership
import Purelib.Measure.Distribution.Basic
public import Purelib.Measure.Distribution.Partition.Cellwise
import Purelib.Measure.Distribution.Partition.Positive
public import Purelib.Measure.Distribution.Partition.Refinement
import Purelib.Measure.Event.Family
import Purelib.Measure.Weighted.Basic
import Purelib.Data.Rat.Fraction

section
public section

/-!
# Cellwise lifting along finite partition refinements

Every positive partition refinement automatically lifts coarse-cellwise
observables to the finer partition: each fine cell lies inside a unique coarse
cell on the retained atoms, so selecting the observable's value at the first
selected atom yields an explicit fine-cellwise representation.
-/

namespace Purelib.Measure

namespace PositivePartitionRefinement

open Purelib.Data Purelib.Data.Rat

private theorem unionEvents_eq_true_of_mem {α : Type} :
    ∀ (events : List (α → Bool)) (event : α → Bool),
      event ∈ events → ∀ item, event item = true →
        unionEvents events item = true
  | [], _, member, _, _ => by cases member
  | head :: remaining, event, member, item, selected => by
      rcases List.Membership.mem_cons.mp member with rfl | tail
      · change (event item || unionEvents remaining item) = true
        rw [selected]
        rfl
      · have tailTrue := unionEvents_eq_true_of_mem remaining event tail item selected
        change (head item || unionEvents remaining item) = true
        rw [tailTrue]
        cases head item <;> rfl

private theorem exists_mem_of_unionEvents_eq_true {α : Type} :
    ∀ (events : List (α → Bool)) (item : α),
      unionEvents events item = true →
        ∃ event, event ∈ events ∧ event item = true
  | [], _, selected => Bool.noConfusion selected
  | head :: remaining, item, selected => by
      cases hHead : head item with
      | true => exact ⟨head, List.mem_cons_self, hHead⟩
      | false =>
          have hTail : unionEvents remaining item = true := by
            change (head item || unionEvents remaining item) = true at selected
            rw [hHead] at selected
            exact selected
          rcases exists_mem_of_unionEvents_eq_true remaining item hTail with
            ⟨event, member, eventTrue⟩
          exact ⟨event, List.mem_cons_of_mem head member, eventTrue⟩

private theorem eq_of_mutuallyDisjointOn_of_both_true {α : Type}
    {atoms : List (Weighted α)} :
    ∀ {events : List (α → Bool)},
      MutuallyDisjointOn atoms events →
      ∀ {first second : α → Bool},
        first ∈ events → second ∈ events →
        ∀ {atom : Weighted α}, atom ∈ atoms →
          first atom.item = true → second atom.item = true →
          first = second
  | [], _, _, _, hFirst, _, _, _, _, _ => by cases hFirst
  | head :: remaining, disjoint, first, second, hFirst, hSecond, atom, hAtom,
      hFirstTrue, hSecondTrue => by
      rcases List.Membership.mem_cons.mp hFirst with rfl | tailFirst <;>
        rcases List.Membership.mem_cons.mp hSecond with rfl | tailSecond
      · rfl
      · have hUnion := unionEvents_eq_true_of_mem remaining second tailSecond
          atom.item hSecondTrue
        exact (disjoint.1 atom hAtom ⟨hFirstTrue, hUnion⟩).elim
      · have hUnion := unionEvents_eq_true_of_mem remaining first tailFirst
          atom.item hFirstTrue
        exact (disjoint.1 atom hAtom ⟨hSecondTrue, hUnion⟩).elim
      · exact eq_of_mutuallyDisjointOn_of_both_true disjoint.2
          tailFirst tailSecond hAtom hFirstTrue hSecondTrue

private def firstSelectedValue {α : Type}
    (atoms : List (Weighted α)) (event : α → Bool)
    (value : α → Fraction.Rational) : Fraction.Rational :=
  match atoms with
  | [] => 0
  | atom :: remaining =>
      match event atom.item with
      | true => value atom.item
      | false => firstSelectedValue remaining event value

private theorem firstSelectedValue_eq_of_const {α : Type}
    (event : α → Bool) (value : α → Fraction.Rational)
    (constant : Fraction.Rational) :
    ∀ (atoms : List (Weighted α)),
      (∀ atom, atom ∈ atoms → event atom.item = true →
        value atom.item = constant) →
      (∃ atom, atom ∈ atoms ∧ event atom.item = true) →
      firstSelectedValue atoms event value = constant
  | [], _, ⟨_, member, _⟩ => by cases member
  | atom :: remaining, hConst, hExists => by
      unfold firstSelectedValue
      cases hSel : event atom.item with
      | true => exact hConst atom List.mem_cons_self hSel
      | false =>
          apply firstSelectedValue_eq_of_const event value constant remaining
          · intro candidate member selected
            exact hConst candidate (List.mem_cons_of_mem atom member) selected
          · rcases hExists with ⟨candidate, member, selected⟩
            rcases List.Membership.mem_cons.mp member with rfl | tail
            · rw [hSel] at selected
              exact Bool.noConfusion selected
            · exact ⟨candidate, tail, selected⟩

/-- Require every coarse-cellwise observable to admit a cellwise representation on the exact finer partition.

The property is indexed by the retained refinement and preserves the original observable and shared distribution. -/
@[expose]
def LiftsCellwiseObservables {α : Type}
    {distribution : Distribution α}
    {fine coarse : PositiveEventPartition distribution}
    (_refinement : PositivePartitionRefinement fine coarse) : Prop :=
  ∀ {value : α → Fraction.Rational},
    coarse.IsCellwiseObservable value → fine.IsCellwiseObservable value

/-- Lift an explicit coarse-cellwise representation to the finer partition along the retained refinement.

Each fine cell's value is read from the first distribution atom selected by that cell; refinement agreement and
partition disjointness ensure all selected atoms share one coarse cell and therefore one value. -/
def liftCellwiseObservable {α : Type}
    {distribution : Distribution α}
    {fine coarse : PositiveEventPartition distribution}
    (refinement : PositivePartitionRefinement fine coarse)
    {value : α → Fraction.Rational}
    (represented : coarse.CellwiseObservable value) :
    fine.CellwiseObservable value where
  cellValue fineEvent := firstSelectedValue distribution.atoms fineEvent value
  agrees fineEvent fineMember atom₀ atom₀Member atom₀Selected := by
    rcases exists_mem_of_unionEvents_eq_true coarse.events atom₀.item
        (coarse.covers atom₀ atom₀Member) with
      ⟨coarseEvent, coarseMember, coarseSelected₀⟩
    have cellsUnion₀ :
        unionEvents (refinement.cellsFor coarseEvent) atom₀.item = true := by
      rw [refinement.agrees_on_atoms coarseEvent coarseMember atom₀ atom₀Member]
      exact coarseSelected₀
    rcases exists_mem_of_unionEvents_eq_true (refinement.cellsFor coarseEvent)
        atom₀.item cellsUnion₀ with
      ⟨matchedFine, matchedInCells, matchedSelected₀⟩
    have matchedInFine : matchedFine ∈ fine.events :=
      refinement.cells_mem coarseEvent coarseMember matchedFine matchedInCells
    have sameFine : matchedFine = fineEvent :=
      eq_of_mutuallyDisjointOn_of_both_true fine.disjoint matchedInFine
        fineMember atom₀Member matchedSelected₀ atom₀Selected
    have fineInCells : fineEvent ∈ refinement.cellsFor coarseEvent := by
      rw [← sameFine]
      exact matchedInCells
    have constantOnFine :
        ∀ atom, atom ∈ distribution.atoms → fineEvent atom.item = true →
          value atom.item = represented.cellValue coarseEvent := by
      intro atom atomMember atomSelected
      have cellsUnion :
          unionEvents (refinement.cellsFor coarseEvent) atom.item = true :=
        unionEvents_eq_true_of_mem (refinement.cellsFor coarseEvent) fineEvent
          fineInCells atom.item atomSelected
      have coarseSelected : coarseEvent atom.item = true := by
        rw [← refinement.agrees_on_atoms coarseEvent coarseMember atom atomMember]
        exact cellsUnion
      exact represented.agrees coarseEvent coarseMember atom atomMember coarseSelected
    have firstEq :
        firstSelectedValue distribution.atoms fineEvent value =
          represented.cellValue coarseEvent :=
      firstSelectedValue_eq_of_const fineEvent value
        (represented.cellValue coarseEvent) distribution.atoms constantOnFine
        ⟨atom₀, atom₀Member, atom₀Selected⟩
    exact (constantOnFine atom₀ atom₀Member atom₀Selected).trans firstEq.symm

/-- Every positive partition refinement lifts all coarse-cellwise observables to its finer partition. -/
theorem liftsCellwiseObservables {α : Type}
    {distribution : Distribution α}
    {fine coarse : PositiveEventPartition distribution}
    (refinement : PositivePartitionRefinement fine coarse) :
    refinement.LiftsCellwiseObservables :=
  fun ⟨represented⟩ => ⟨refinement.liftCellwiseObservable represented⟩

end PositivePartitionRefinement

end Purelib.Measure

end
