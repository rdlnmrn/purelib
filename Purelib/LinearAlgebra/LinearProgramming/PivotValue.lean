module

public import Purelib.LinearAlgebra.LinearProgramming.PhaseTwo
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Objective descent and constancy of the basic point at degenerate Bland pivots. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming.Dictionary

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n r : Nat} {p : Program r n} (D : Dictionary p m)

/-- The key of a dictionary lists its basic columns in increasing order. -/
@[expose] def key : Basis m n := D.tableau.basisSet D.canonical

/-- Exchanging one basic label inserts its replacement and preserves every other original basic label. -/
theorem key_exchange (N : Dictionary p m) (e : Fin n) (l : Fin m)
    (labels : ∀ i, N.tableau.basis i = if i = l then e else D.tableau.basis i) (j : Fin n) :
    j ∈ N.key.val ↔ j = e ∨ (j ∈ D.key.val ∧ j ≠ D.tableau.basis l) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (N.tableau.mem_basisSet N.canonical _).mp h
    rw [labels] at hi
    by_cases same : i = l
    · rw [ite_eq_left same] at hi
      exact .inl hi.symm
    · rw [ite_eq_right same] at hi
      exact .inr ⟨(D.tableau.mem_basisSet D.canonical _).mpr ⟨i, hi⟩,
        fun eq => same (D.canonical.injective (hi.trans eq))⟩
  · intro h
    apply (N.tableau.mem_basisSet N.canonical _).mpr
    rcases h with equal | ⟨present, different⟩
    · exact ⟨l, (labels l).trans ((ite_eq_left rfl).trans equal.symm)⟩
    · obtain ⟨i, hi⟩ := (D.tableau.mem_basisSet D.canonical _).mp present
      have other : i ≠ l := fun same => different (hi.symm.trans (congrArg D.tableau.basis same))
      exact ⟨i, (labels i).trans ((ite_eq_right other).trans hi)⟩

/-- Two dictionaries representing the same program have the same objective on the same basis. -/
theorem objective_of_key {E : Dictionary p m} (same : D.key = E.key) :
    D.tableau.objective = E.tableau.objective := by
  have equations := (E.represents.equations _).mpr (E.canonical.read_scatter E.tableau.rhs)
  have costZero (i : Fin m) : D.tableau.reducedCost (E.tableau.basis i) = 0 := by
    have mem := (E.tableau.mem_basisSet E.canonical _).mpr ⟨i, rfl⟩
    change E.tableau.basis i ∈ E.key.val at mem
    rw [← same] at mem
    obtain ⟨k, hk⟩ := (D.tableau.mem_basisSet D.canonical _).mp mem
    rw [← hk]
    exact D.canonical.cost k
  have zero : dot D.tableau.reducedCost E.tableau.basicSolution = 0 :=
    (E.tableau.dot_scatter _ _).trans ((sumFin_congr fun i =>
      (congrArg (fun v => v * E.tableau.rhs i) (costZero i)).trans
        (Purelib.Data.Rat.Fraction.Field.zero_mul_direct _)).trans sumFin_zero)
  have value := D.represents.primal_identity E.tableau.basicSolution equations
  rw [zero, add_zero] at value
  exact value.symm.trans (E.tableau.basicSolution_value E.represents E.canonical)

variable {e : Fin n} {l : Fin m} (rule : D.tableau.BlandPivot e l)

private theorem advance_objective : (D.advance rule).tableau.objective =
    D.tableau.objective + D.tableau.reducedCost e * D.tableau.ratio e l := by
  change _ + (_ / _) * _ = _ + _ * (_ / _)
  rw [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
  ring1

/-- A Bland pivot cannot increase the objective. -/
theorem advance_le : (D.advance rule).tableau.objective ≤ D.tableau.objective := by
  rw [D.advance_objective rule]
  have ratio := Order.Field.div_nonneg_direct (D.feasible l) rule.positive.le
  have bound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct rule.negative.le ratio
  rw [Purelib.Data.Rat.Fraction.Field.zero_mul_direct] at bound
  exact (Order.Arithmetic.add_le_add_direct (le_refl D.tableau.objective) bound).trans_eq (add_zero _)

/-- Equal objectives across a pivot force the leaving basic variable to have value zero. -/
theorem rhs_zero_of_equal (same : (D.advance rule).tableau.objective = D.tableau.objective) :
    D.tableau.rhs l = 0 := by
  apply le_antisymm _ (D.feasible l)
  apply le_of_not_gt
  intro positive
  have drop := Order.Arithmetic.mul_neg_of_neg_of_pos_direct rule.negative
    (Order.Field.div_pos_direct positive rule.positive)
  have strict := Order.Arithmetic.add_lt_add_left_direct drop D.tableau.objective
  rw [add_zero] at strict
  exact strict.ne ((D.advance_objective rule).symm.trans same)

/-- A pivot with equal objectives keeps every coordinate of the original primal point. -/
theorem point_of_equal (same : (D.advance rule).tableau.objective = D.tableau.objective) (j : Fin n) :
    (D.advance rule).tableau.basicSolution j = D.tableau.basicSolution j := by
  have zero := D.rhs_zero_of_equal rule same
  apply sumFin_congr
  intro i
  change (if j = (if i = l then e else D.tableau.basis i) then
    Pivot.apply (fun k => D.tableau.matrix k e) l D.tableau.rhs i else 0) = _
  unfold Pivot.apply
  by_cases atLeave : i = l
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl, zero, Field.zero_div_direct]
    exact (ite_self _).trans (ite_self _).symm
  · rw [ite_eq_right atLeave, ite_eq_right atLeave, zero, Field.zero_div_direct,
      Purelib.Data.Rat.Fraction.Field.mul_zero_direct, Purelib.Algebra.Ring.Normalization.sub_zero]

end Purelib.LinearAlgebra.LinearProgramming.Dictionary
