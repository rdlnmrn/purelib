module

public import Purelib.Measure.Distribution.Indexed
public import Purelib.Measure.Distribution.Consolidation
import Purelib.Measure.Weighted.Payload
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
public import Purelib.Data.Fin.Minimum

/-! Distinct finite payload coordinates for a distribution and readback of observables at every positive atom. -/

public section

namespace Purelib.Measure.Distribution

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.GameTheory
open Purelib.Data.List

variable {α : Type}

set_option genInjectivity false in
/-- Distinct finite payloads and their masses, retaining exact expectation agreement with the original law. -/
structure IndexedSupport (D : Distribution α) where
  /-- Size of the finite payload list. -/ size : Nat
  /-- Distinct payload labels. -/ label : Fin size → α
  /-- Each retained label occurs at a unique index. -/ unique : Function.Injective label
  /-- Probability masses in label order. -/ masses : SimplexVector size
  /-- Every original observable is integrated by this same table. -/
  expectation : ∀ f, D.expectation f = sumFin (fun i => masses.weight i * f (label i))

private theorem distinct_labels (xs : List (Weighted α)) (distinct : NoRepeatedPayloads xs) :
    (xs.map Weighted.item).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    apply List.Pairwise.cons _ (ih distinct.2)
    intro y mem eq
    obtain ⟨a, ha, rfl⟩ := Map.mem_map.mp mem
    exact payloadAbsent_ne_of_mem _ distinct.1 ha eq

/-- Consolidate equal original payloads once and index the resulting rational mass table. -/
def indexedSupport [DecidableEq α] (D : Distribution α) : IndexedSupport D := by
  let E := D.consolidate
  refine ⟨E.atoms.length, fun i => (E.indexedAtom i).item, ?_, E.simplex, fun f =>
    (D.consolidate_evaluationEquivalent.expectation_eq f).symm.trans (E.indexed_expectation f)⟩
  have nd := distinct_labels E.atoms D.consolidate_noRepeatedPayloads
  intro i j eq
  have read (a : Fin E.atoms.length) :=
    Map.getElem_map Weighted.item E.atoms a.val a.isLt (Nat.lt_of_lt_of_eq a.isLt (Map.length_map _ _).symm)
  exact Fin.ext (Nodup.getElem_index_injective nd _ _ ((read i).trans (eq.trans (read j).symm)))

namespace IndexedSupport

variable {D : Distribution α} (I : IndexedSupport D)

/-- Integrating an observable on the law equals its mean at the displayed support labels. -/
theorem expectation_mean (f : α → Rational) : D.expectation f = I.masses.mean (fun i => f (I.label i)) :=
  (I.expectation f).trans (sumFin_congr fun i => Purelib.Data.Rat.Fraction.mul_comm (I.masses.weight i) _)

variable [DecidableEq α]

private def find (a : α) := Data.Fin.Minimum.first (fun i => I.label i = a)

/-- Extend a finite potential to the ambient payload type by finite lookup and a zero default. -/
def extend (f : Fin I.size → Rational) (a : α) : Rational :=
  match I.find a with
  | .found i _ _ => f i
  | .absent _ => 0

/-- The extended potential reads the original value at every retained label. -/
theorem extend_label (f : Fin I.size → Rational) (i : Fin I.size) : I.extend f (I.label i) = f i := by
  unfold extend
  cases I.find (I.label i) with
  | found j label _ => exact congrArg f (I.unique label)
  | absent excludes => exact (excludes i rfl).elim

/-- Extending a table from the support preserves its probability-weighted mean. -/
theorem expectation_extend (f : Fin I.size → Rational) : D.expectation (I.extend f) = I.masses.mean f :=
  (I.expectation_mean _).trans (I.masses.mean_congr (I.extend_label f))

/-- Every payload of positive singleton probability has an index in the consolidated table. -/
theorem covers_positive {a : α} (positive : 0 < D.atomMass a) : ∃ i, I.label i = a := by
  cases I.find a with
  | found i h _ => exact ⟨i, h⟩
  | absent no =>
    have absent (i : Fin I.size) : indicator (atomEvent a) (I.label i) = 0 := by
      change (match decide (I.label i = a) with | true => (1 : Rational) | false => 0) = _
      rw [decide_eq_false (no i)]
    have zero : D.atomMass a = 0 := (D.expectation_indicator (atomEvent a)).symm.trans
      ((I.expectation _).trans ((sumFin_congr fun i => (congrArg (I.masses.weight i * ·) (absent i)).trans
        (Purelib.Data.Rat.Fraction.Field.mul_zero_direct _)).trans sumFin_zero))
    exact (positive.ne' zero).elim

end IndexedSupport

end Purelib.Measure.Distribution
