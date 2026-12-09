module

public import Purelib.Measure.Filtration.Basic
public import Purelib.Measure.Distribution.EquivalentDensity
public import Purelib.Measure.Distribution.Partition.Cellwise

/-! Transport the original partition cells and refinements along a positive change of density. -/

public section

namespace Purelib.Measure.Distribution.EquivalentDensity

open Purelib.Data.Rat.Fraction

variable {α : Type} {D : Distribution α} (E : EquivalentDensity D)

/-- Reweighting the same payloads preserves disjointness of the displayed event list. -/
theorem disjoint : ∀ {events : List (α → Bool)}, MutuallyDisjointOn D.atoms events →
    MutuallyDisjointOn E.law.atoms events
  | [], _ => trivial
  | _ :: _, h => by
    refine ⟨?_, disjoint h.2⟩
    intro b mem overlap
    obtain ⟨a, orig, item, _⟩ := E.original mem
    rw [← item] at overlap
    exact h.1 a orig overlap

/-- Reuse the original partition's ordered events, including coverage of zero-weight occurrences. -/
@[expose] def partition (P : PositiveEventPartition D) : PositiveEventPartition E.law where
  events := P.events
  disjoint := E.disjoint P.disjoint
  covers b mem := by
    obtain ⟨a, orig, item, _⟩ := E.original mem
    exact item ▸ P.covers a orig
  positive e cell := (E.probability_pos_iff e).2 (P.positive e cell)

/-- Carry the same displayed lists of children and their original parent relations to the new law. -/
@[expose] def refinement {P Q : PositiveEventPartition D} (r : PositivePartitionRefinement Q P) :
    PositivePartitionRefinement (E.partition Q) (E.partition P) where
  cellsFor := r.cellsFor
  cells_mem := r.cells_mem
  cells_disjoint e mem := E.disjoint (r.cells_disjoint e mem)
  agrees_on_atoms e mem b kept := by
    obtain ⟨a, orig, item, _⟩ := E.original kept
    exact item ▸ r.agrees_on_atoms e mem a orig

/-- Transport every date of a finite filtration, retaining all parent and child events in their original order. -/
@[expose] def filtration : {P : PositiveEventPartition D} → Filtration D P → Filtration E.law (E.partition P)
  | _, .base P => .base (E.partition P)
  | _, .extend F Q r => .extend (filtration F) (E.partition Q) (E.refinement r)

/-- An adapted observable retains its original quote at every transported cell. -/
@[expose] def cellwise {P : PositiveEventPartition D} {f : α → Rational} (H : P.CellwiseObservable f) :
    (E.partition P).CellwiseObservable f where
  cellValue := H.cellValue
  agrees e mem b kept selected := by
    obtain ⟨a, orig, item, _⟩ := E.original kept
    rw [← item] at selected ⊢
    exact H.agrees e mem a orig selected

end Purelib.Measure.Distribution.EquivalentDensity
