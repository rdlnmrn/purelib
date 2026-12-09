module

public import Purelib.LinearAlgebra.LinearProgramming.Basis
public import Purelib.LinearAlgebra.LinearProgramming.Pivot
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.Ring.Normalization
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Simplex dictionaries, row pivots, basic primal readback, and ratio-test feasibility. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

set_option genInjectivity false in
/-- A rational dictionary with its ordered basic columns and the multipliers of the original equations.
The original row count can exceed the current row count after a redundant Phase-I equation is removed. -/
structure Tableau (m n : Nat) (originalRows : Nat := m) where
  /-- Column basic in each row. -/ basis : Fin m → Fin n
  /-- Current equation coefficients. -/ matrix : Fin m → Fin n → Rational
  /-- Current basic values. -/ rhs : Fin m → Rational
  /-- Remaining cost of each variable. -/ reducedCost : Fin n → Rational
  /-- Objective at the current basic solution. -/ objective : Rational
  /-- Objective multipliers in the original equations. -/ dualMultiplier : Fin originalRows → Rational
  /-- Original equation multipliers for every current row. -/ rowMultiplier : Fin m → Fin originalRows → Rational

namespace Tableau

variable {m n r : Nat} (T : Tableau m n r)

/-- The basic variables have nonnegative values. -/
@[expose] def Feasible : Prop := ∀ i, 0 ≤ T.rhs i

/-- The row basis gives an identity submatrix with zero reduced costs in those columns. -/
structure Canonical : Prop where
  /-- Each basic column is the unit column of its own row. -/
  column : ∀ i j, T.matrix i (T.basis j) = if i = j then 1 else 0
  /-- Every basic variable has zero remaining cost. -/
  cost : ∀ j, T.reducedCost (T.basis j) = 0

/-- Read the current dictionary in the original program.
Equation equivalence also retains the reverse implication after eliminating redundant equations. -/
structure Represents (p : Program r n) : Prop where
  /-- The current and original equations have the same solutions. -/
  equations : ∀ x, (∀ i, dot (p.matrix i) x = p.rhs i) ↔ (∀ i, dot (T.matrix i) x = T.rhs i)
  /-- Each current coefficient is a certified combination of original rows. -/
  matrix : ∀ i j, T.matrix i j = dot (T.rowMultiplier i) (fun k => p.matrix k j)
  /-- The same multipliers recover the current right-hand side. -/
  rhs : ∀ i, T.rhs i = dot (T.rowMultiplier i) p.rhs
  /-- The primal and original dual costs differ by the displayed reduced cost. -/
  reduced : ∀ j, T.reducedCost j = p.cost j - dot T.dualMultiplier (fun k => p.matrix k j)
  /-- The displayed objective is the original dual objective. -/
  objective : T.objective = dot T.dualMultiplier p.rhs

/-- Exchange the leaving row's basic column for the entering variable.
The same elementary row pivot updates every original-row multiplier, while its objective
multiple updates the dual certificate without recomputing an inverse. -/
@[expose] def pivot (leave : Fin m) (enter : Fin n) (_nz : T.matrix leave enter ≠ 0) :
    Tableau m n r :=
  let col := fun i => T.matrix i enter
  let factor := T.reducedCost enter / col leave
  { basis := fun i => if i = leave then enter else T.basis i
    matrix := fun i j => Pivot.apply col leave (fun k => T.matrix k j) i
    rhs := Pivot.apply col leave T.rhs
    reducedCost := fun j => T.reducedCost j - factor * T.matrix leave j
    objective := T.objective + factor * T.rhs leave
    dualMultiplier := fun k => T.dualMultiplier k + factor * T.rowMultiplier leave k
    rowMultiplier := fun i j => Pivot.apply col leave (fun k => T.rowMultiplier k j) i }

private theorem pivot_equations (p : Program r n) (represented : T.Represents p)
    (l : Fin m) (e : Fin n) (nz : T.matrix l e ≠ 0) (x : Fin n → Rational) :
    (∀ i, dot (p.matrix i) x = p.rhs i) ↔
      (∀ i, dot ((T.pivot l e nz).matrix i) x = (T.pivot l e nz).rhs i) := by
  let c := fun i => T.matrix i e
  let lhs := fun i => dot (T.matrix i) x
  have row (i : Fin m) : dot ((T.pivot l e nz).matrix i) x = Pivot.apply c l lhs i :=
    Pivot.linearCombination T.matrix c l i x
  constructor
  · intro h i
    have equal := (represented.equations x).mp h
    rw [row]
    change Pivot.apply c l lhs i = Pivot.apply c l T.rhs i
    unfold Pivot.apply
    rw [show lhs l = _ from equal l, show lhs i = _ from equal i]
  · intro h
    apply (represented.equations x).mpr
    have same (i : Fin m) : Pivot.apply c l lhs i = Pivot.apply c l T.rhs i :=
      (row i).symm.trans (h i)
    intro i
    calc
      lhs i = Pivot.undo c l (Pivot.apply c l lhs) i := (Pivot.undo_apply c l nz lhs i).symm
      _ = Pivot.undo c l (Pivot.apply c l T.rhs) i := by
        unfold Pivot.undo
        rw [same l, same i]
      _ = T.rhs i := Pivot.undo_apply c l nz T.rhs i

/-- Two distinct basic rows cannot carry the same column since their unit columns differ. -/
theorem Canonical.injective {T : Tableau m n r} (h : T.Canonical) : Function.Injective T.basis := by
  intro i j equal
  by_cases same : i = j
  · exact same
  · have one := h.column i i
    have zero := h.column i j
    rw [ite_eq_left rfl] at one
    rw [ite_eq_right same] at zero
    rw [equal] at one
    exact False.elim ((by decide +kernel : (1 : Rational) ≠ 0) (one.symm.trans zero))

/-- The increasing list of basic columns, independent of the order of the tableau rows. -/
def basisSet (h : T.Canonical) : Basis m n := Basis.ofRows T.basis h.injective

/-- The canonical key contains exactly the basic columns. -/
theorem mem_basisSet (h : T.Canonical) (j : Fin n) :
    j ∈ (T.basisSet h).val ↔ ∃ i, T.basis i = j := Basis.mem_ofRows _ _ _

/-- Exchanging a nonzero pivot preserves the unit columns and their zero reduced costs. -/
theorem Canonical.pivot {T : Tableau m n r} (h : T.Canonical)
    (l : Fin m) (e : Fin n) (nz : T.matrix l e ≠ 0) : (T.pivot l e nz).Canonical := by
  constructor
  · intro i j
    by_cases leaving : j = l
    · subst j
      rw [show (T.pivot l e nz).basis l = e from ite_eq_left rfl]
      exact Pivot.unit_column (fun k => T.matrix k e) l nz i
    · rw [show (T.pivot l e nz).basis j = T.basis j from ite_eq_right leaving]
      change Pivot.apply (fun k => T.matrix k e) l (fun k => T.matrix k (T.basis j)) i = _
      have z := h.column l j
      rw [ite_eq_right (Ne.symm leaving)] at z
      by_cases row : i = l
      · subst i
        rw [Pivot.apply, ite_eq_left rfl, z, ite_eq_right (Ne.symm leaving)]
        exact Field.zero_div_direct _
      · rw [Pivot.apply, ite_eq_right row, z, Field.zero_div_direct,
          Field.mul_zero_direct, Purelib.Algebra.Ring.Normalization.sub_zero, h.column]
  · intro j
    by_cases leaving : j = l
    · subst j
      change T.reducedCost (if l = l then e else T.basis l) - _ * T.matrix l (if l = l then e else T.basis l) = 0
      rw [ite_eq_left rfl, Field.div_mul_cancel_of_ne _ _ nz]
      exact sub_self _
    · change T.reducedCost (if j = l then e else T.basis j) - _ * T.matrix l (if j = l then e else T.basis j) = 0
      rw [ite_eq_right leaving, h.cost, h.column, ite_eq_right (Ne.symm leaving),
        Field.mul_zero_direct, Purelib.Algebra.Ring.Normalization.sub_zero]

/-- A pivot retains the original equation multipliers and both dual identities. -/
theorem Represents.pivot {T : Tableau m n r} {p : Program r n} (h : T.Represents p)
    (l : Fin m) (e : Fin n) (nz : T.matrix l e ≠ 0) : (T.pivot l e nz).Represents p := by
  let c := fun i => T.matrix i e
  let w := T.reducedCost e / c l
  constructor
  · exact T.pivot_equations p h l e nz
  · intro i j
    change Pivot.apply c l (fun k => T.matrix k j) i =
      dot (fun k => Pivot.apply c l (fun t => T.rowMultiplier t k) i) (fun k => p.matrix k j)
    rw [Pivot.linearCombination T.rowMultiplier c l i _]
    exact Pivot.apply_congr c l (fun k => h.matrix k j) i
  · intro i
    change Pivot.apply c l T.rhs i = dot (fun k => Pivot.apply c l (fun t => T.rowMultiplier t k) i) p.rhs
    rw [Pivot.linearCombination T.rowMultiplier c l i _]
    exact Pivot.apply_congr c l h.rhs i
  · intro j
    change T.reducedCost j - w * T.matrix l j =
      p.cost j - dot (fun k => T.dualMultiplier k + w * T.rowMultiplier l k) _
    rw [dot_add_scaled, h.reduced j, h.matrix l j]
    ring1
  · change T.objective + w * T.rhs l = dot (fun k => T.dualMultiplier k + w * T.rowMultiplier l k) _
    rw [dot_add_scaled, h.objective, h.rhs]

/-- On any original solution the cost equals the current objective plus its reduced-cost pairing. -/
theorem Represents.primal_identity {T : Tableau m n r} {p : Program r n} (h : T.Represents p)
    (x : Fin n → Rational) (eqs : ∀ i, dot (p.matrix i) x = p.rhs i) :
    dot p.cost x = T.objective + dot T.reducedCost x := by
  have split : dot T.reducedCost x =
      dot (fun j => p.cost j - dot T.dualMultiplier (fun i => p.matrix i j)) x :=
    Purelib.Algebra.FiniteSum.Fin.sumFin_congr fun j => congrArg (fun v => v * x j) (h.reduced j)
  have paired : dot T.dualMultiplier (fun i => dot (p.matrix i) x) = dot T.dualMultiplier p.rhs :=
    Purelib.Algebra.FiniteSum.Fin.sumFin_congr fun i => congrArg (fun v => T.dualMultiplier i * v) (eqs i)
  rw [split, dot_sub, dot_transpose, paired, h.objective]
  ring1

/-- Place one supplied value in each basic column, summing the row contributions at that column. -/
@[expose] def scatter (v : Fin m → Rational) (j : Fin n) : Rational :=
  sumFin (fun i => if j = T.basis i then v i else 0)

/-- The primal vector read from the dictionary sets each nonbasic coordinate to zero. -/
@[expose] def basicSolution : Fin n → Rational := T.scatter T.rhs

/-- Scattered values can be read back at the original basic column of each row. -/
theorem Canonical.scatter_basic {T : Tableau m n r} (h : T.Canonical) (v : Fin m → Rational) (i : Fin m) :
    T.scatter v (T.basis i) = v i := by
  apply Eq.trans _ (sumFin_ite_eq i v)
  apply sumFin_congr
  intro k
  by_cases same : k = i
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (fun eq => same (h.injective eq.symm)), ite_eq_right same]

/-- A coordinate outside the basis receives zero from every scattered family. -/
theorem scatter_nonbasic (h : T.Canonical) (v : Fin m → Rational) {j : Fin n}
    (outside : j ∉ (T.basisSet h).val) : T.scatter v j = 0 := by
  apply Eq.trans _ (sumFin_zero (n := m))
  apply sumFin_congr
  intro i
  exact ite_eq_right (fun equal => outside ((T.mem_basisSet h j).mpr ⟨i, equal.symm⟩))

/-- Pairing against scattered row data sums the coefficient of each row's actual basic variable. -/
theorem dot_scatter (v : Fin m → Rational) (cost : Fin n → Rational) :
    dot cost (T.scatter v) = sumFin (fun i => cost (T.basis i) * v i) := by
  calc
    _ = sumFin (fun j => sumFin (fun i => if j = T.basis i then cost j * v i else 0)) := by
      apply sumFin_congr
      intro j
      change cost j * sumFin _ = _
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro i
      by_cases equal : j = T.basis i
      · rw [ite_eq_left equal, ite_eq_left equal]
      · rw [ite_eq_right equal, ite_eq_right equal, Field.mul_zero_direct]
    _ = _ := (sumFin_swap _).trans (sumFin_congr fun i => sumFin_ite_eq (T.basis i) _)

/-- On the basic columns the dictionary matrix reads the scattered values row by row. -/
theorem Canonical.read_scatter {T : Tableau m n r} (h : T.Canonical) (v : Fin m → Rational) (i : Fin m) :
    dot (T.matrix i) (T.scatter v) = v i := by
  rw [T.dot_scatter]
  calc
    _ = sumFin (fun j => if j = i then v j else 0) := by
      apply sumFin_congr
      intro j
      rw [h.column]
      by_cases same : i = j
      · subst j
        rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · rw [ite_eq_right same, ite_eq_right (Ne.symm same), Field.zero_mul_direct]
    _ = _ := sumFin_ite_eq i v

/-- A feasible dictionary yields a feasible solution of the original equations. -/
theorem basicSolution_feasible {p : Program r n} (represented : T.Represents p) (canonical : T.Canonical)
    (feasible : T.Feasible) : p.Feasible T.basicSolution := by
  constructor
  · intro j
    apply Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative
    intro i
    by_cases same : j = T.basis i
    · rw [ite_eq_left same]; exact feasible i
    · rw [ite_eq_right same]
  · exact (represented.equations _).mpr (canonical.read_scatter _)

/-- The basic feasible solution attains the dictionary objective. -/
theorem basicSolution_value {p : Program r n} (represented : T.Represents p)
    (canonical : T.Canonical) : dot p.cost T.basicSolution = T.objective := by
  have eqs := (represented.equations T.basicSolution).mpr (canonical.read_scatter _)
  rw [represented.primal_identity _ eqs, basicSolution, T.dot_scatter]
  have z : sumFin (fun i => T.reducedCost (T.basis i) * T.rhs i) = 0 := by
    calc
      _ = sumFin (fun _ : Fin m => (0 : Rational)) :=
        sumFin_congr fun i => (congrArg (fun a => a * T.rhs i) (canonical.cost i)).trans
          (Field.zero_mul_direct _)
      _ = _ := sumFin_zero
  rw [z, add_zero]

/-- With nonnegative reduced costs the retained multipliers satisfy the original dual inequalities. -/
theorem Represents.dualFeasible {T : Tableau m n r} {p : Program r n} (h : T.Represents p)
    (costs : ∀ j, 0 ≤ T.reducedCost j) : p.DualFeasible T.dualMultiplier := by
  intro j
  have bound := costs j
  rw [h.reduced] at bound
  exact Order.Arithmetic.le_of_sub_nonneg_direct bound

/-- A positive pivot of minimum eligible ratio leaves all new basic coordinates nonnegative.
This includes a tied or zero ratio. -/
theorem Feasible.pivot {T : Tableau m n r} (feasible : T.Feasible) (e : Fin n) (l : Fin m)
    (pos : 0 < T.matrix l e)
    (minimum : ∀ i, 0 < T.matrix i e → T.rhs l / T.matrix l e ≤ T.rhs i / T.matrix i e) :
    (T.pivot l e pos.ne').Feasible := by
  let ratio := T.rhs l / T.matrix l e
  have nonneg : 0 ≤ ratio := Order.Field.div_nonneg_direct (feasible l) pos.le
  intro i
  change 0 ≤ if i = l then ratio else T.rhs i - T.matrix i e * ratio
  by_cases same : i = l
  · rw [ite_eq_left same]; exact nonneg
  · rw [ite_eq_right same]
    apply Order.Arithmetic.sub_nonneg_direct
    by_cases eligible : 0 < T.matrix i e
    · rw [Purelib.Data.Rat.Fraction.mul_comm]
      exact (Order.Field.le_div_iff_pos eligible).mp (minimum i eligible)
    · have bound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (le_of_not_gt eligible) nonneg
      rw [Field.zero_mul_direct] at bound
      exact bound.trans (feasible i)

end Tableau

end Purelib.LinearAlgebra.LinearProgramming
