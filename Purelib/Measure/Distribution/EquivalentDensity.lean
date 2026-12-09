module

public import Purelib.Measure.Distribution.Density
import Purelib.Measure.Weighted.PositiveOccurrence
import Purelib.Measure.Weighted.AlmostEverywhere
import Purelib.Data.List.Membership

/-! Strictly positive changes of density on the original ordered finite distribution. -/

public section

namespace Purelib.Measure.Distribution

open Purelib.Data.Rat.Fraction

variable {α : Type} {D : Distribution α}

set_option genInjectivity false in
/-- A probability law obtained by multiplying each original occurrence by a positive density on its support. -/
structure EquivalentDensity (D : Distribution α) where
  /-- The new probability law. -/ law : Distribution α
  /-- The common multiplier of all original occurrences of the same payload. -/ density : α → Rational
  /-- Multipliers are nonnegative on every input. -/ nonnegative : ∀ x, 0 ≤ density x
  /-- Every originally possible occurrence retains strictly positive density. -/
  positive : ∀ a ∈ D.atoms, 0 < a.weight → 0 < density a.item
  /-- The new list retains all original occurrences in order with their certified reweighted masses. -/
  atoms_eq : law.atoms = densityAtoms density nonnegative D.atoms

namespace EquivalentDensity

private theorem unitAtoms : ∀ xs : List (Weighted α),
    densityAtoms (fun _ => 1) (fun _ => by decide) xs = xs
  | [] => rfl
  | ⟨x, w, nn⟩ :: xs => by
    simp only [-eq_self, -iff_self, densityAtoms, Field.mul_one_direct, unitAtoms xs]
    rfl

/-- Keep the supplied distribution itself, with unit density even at zero-mass occurrences. -/
def unit (D : Distribution α) : EquivalentDensity D :=
  ⟨D, fun _ => 1, fun _ => by decide, fun _ _ _ => by decide, (unitAtoms D.atoms).symm⟩

/-- Reweight the original occurrences by a normalized density strictly positive on its positive support. -/
@[expose] def ofNormalized (D : Distribution α) (r : α → Rational) (nn : ∀ x, 0 ≤ r x)
    (pos : ∀ a ∈ D.atoms, 0 < a.weight → 0 < r a.item) (one : D.expectation r = 1) : EquivalentDensity D :=
  ⟨D.reweight r nn one, r, nn, pos, rfl⟩

variable (E : EquivalentDensity D)

private def scaled (a : Weighted α) : Weighted α :=
  ⟨a.item, a.weight * E.density a.item, Order.Arithmetic.mul_nonneg_direct a.nonnegative (E.nonnegative _)⟩

private theorem scaled_mem {a : Weighted α} : ∀ {xs : List (Weighted α)}, a ∈ xs →
    E.scaled a ∈ densityAtoms E.density E.nonnegative xs
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ m => .tail _ (scaled_mem m)

private theorem original_mem : ∀ {xs : List (Weighted α)} {b : Weighted α},
    b ∈ densityAtoms E.density E.nonnegative xs → ∃ a ∈ xs, E.scaled a = b
  | [], _, m => by cases m
  | a :: _, b, m => by
    rcases Data.List.Membership.mem_cons.mp m with h | t
    · exact ⟨a, .head _, h.symm⟩
    · obtain ⟨w, mem, eq⟩ := original_mem t
      exact ⟨w, .tail _ mem, eq⟩

/-- Each new occurrence retains the payload and the exact scaled weight of an original occurrence. -/
theorem original {b : Weighted α} (m : b ∈ E.law.atoms) :
    ∃ a ∈ D.atoms, a.item = b.item ∧ a.weight * E.density a.item = b.weight := by
  rw [E.atoms_eq] at m
  obtain ⟨a, mem, eq⟩ := E.original_mem m
  exact ⟨a, mem, congrArg (fun z : Weighted α => z.item) (a₁ := E.scaled a) eq,
    congrArg (fun z : Weighted α => z.weight) (a₁ := E.scaled a) eq⟩

/-- A positive change of density preserves and reflects positivity of every Boolean event. -/
theorem probability_pos_iff (e : α → Bool) : 0 < E.law.probability e ↔ 0 < D.probability e := by
  constructor
  · intro pos
    let b := positiveOccurrence e E.law.atoms pos
    obtain ⟨a, mem, item, weight⟩ := E.original b.property.1
    have possible : 0 < a.weight := by
      by_cases h : 0 < a.weight
      · exact h
      · have zero := le_antisymm (le_of_not_gt h) a.nonnegative
        rw [zero, Field.zero_mul_direct] at weight
        exact (lt_irrefl _ (b.property.2.2.trans_eq weight.symm)).elim
    exact possible.trans_le (atom_weight_le_eventWeight_of_mem mem ((congrArg e item).trans b.property.2.1))
  · intro pos
    let a := positiveOccurrence e D.atoms pos
    have m := E.scaled_mem a.property.1
    rw [← E.atoms_eq] at m
    exact (Order.Arithmetic.mul_pos_direct a.property.2.2 (E.positive a.val a.property.1 a.property.2.2)).trans_le
      (atom_weight_le_eventWeight_of_mem (candidate := E.scaled a.val) m a.property.2.1)

/-- Integration under the new law is the original integral with the displayed density factor. -/
theorem expectation (f : α → Rational) : E.law.expectation f = D.expectation (fun x => E.density x * f x) := by
  change expectationWeight E.law.atoms f = _
  rw [E.atoms_eq]
  exact expectationWeight_densityAtoms D.atoms E.density f E.nonnegative

end EquivalentDensity

end Purelib.Measure.Distribution
