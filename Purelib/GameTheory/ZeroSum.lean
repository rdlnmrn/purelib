module

public import Purelib.GameTheory.Basic
import Purelib.GameTheory.PayoffShift
import Purelib.LinearAlgebra.LinearProgramming.BlockPairing
import Purelib.LinearAlgebra.LinearProgramming.Duality
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Exact von Neumann minimax for finite rational games by normalization of a covering program and its dual. -/

public section

namespace Purelib.GameTheory

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

variable {m n : Nat}

set_option genInjectivity false in
/-- Strategies and a rational game value with guarantees against every original pure action. -/
structure MinimaxSolution (A : Fin m → Fin n → Rational) where
  /-- The maximizing row strategy. -/
  row : SimplexVector m
  /-- The minimizing column strategy. -/
  column : SimplexVector n
  /-- The expected payoff at the saddle point. -/
  value : Rational
  /-- Every pure column pays at least this value against the row strategy. -/
  lower : ∀ j, value ≤ colPayoff A row j
  /-- Every pure row pays at most this value against the column strategy. -/
  upper : ∀ i, rowPayoff A column i ≤ value

namespace MinimaxSolution

variable {A : Fin m → Fin n → Rational} (sol : MinimaxSolution A)

/-- The two pure-action guarantees extend to every mixed strategy. -/
theorem saddle (p : SimplexVector m) (q : SimplexVector n) :
    bilinearPayoff A p sol.column ≤ sol.value ∧ sol.value ≤ bilinearPayoff A sol.row q :=
  ⟨p.mean_le sol.upper, (q.le_mean sol.lower).trans_eq (bilinear_columns A sol.row q).symm⟩

/-- The two returned strategies attain the displayed value together. -/
theorem expected : bilinearPayoff A sol.row sol.column = sol.value :=
  le_antisymm (sol.saddle sol.row sol.column).1 (sol.saddle sol.row sol.column).2

/-- Any two minimax solutions for the same matrix have the same value. -/
theorem value_eq (other : MinimaxSolution A) : sol.value = other.value := by
  have bound (s t : MinimaxSolution A) : s.value ≤ t.value :=
    ((s.saddle s.row t.column).2).trans (t.saddle s.row t.column).1
  exact le_antisymm (bound sol other) (bound other sol)

/-- The row strategy from one minimax solution and the column strategy from another attain the same value. -/
@[expose] def cross (other : MinimaxSolution A) : MinimaxSolution A :=
  { row := sol.row, column := other.column, value := sol.value, lower := sol.lower
    upper := fun i => (other.upper i).trans_eq (sol.value_eq other).symm }

/-- The same pair of strategies is a Nash equilibrium with opposite player payoffs. -/
theorem toNashEquilibrium : NashEquilibrium A (fun i j => -A i j) sol.row sol.column := by
  constructor
  · exact fun i => (sol.upper i).trans_eq sol.expected.symm
  · intro j
    exact (sol.row.mean_neg (fun i => A i j)).trans_le
      ((Order.Arithmetic.neg_le_neg_direct (sol.lower j)).trans_eq
        ((congrArg Neg.neg sol.expected.symm).trans (bilinear_neg A sol.row sol.column).symm))

/-- A Nash equilibrium of a zero-sum game yields a minimax solution at its expected payoff. -/
def ofNashEquilibrium {p : SimplexVector m} {q : SimplexVector n}
    (eq : NashEquilibrium A (fun i j => -A i j) p q) : MinimaxSolution A :=
  { row := p, column := q, value := bilinearPayoff A p q
    upper := eq.row
    lower := fun j => by
      have bound := eq.column j
      rw [bilinear_neg] at bound
      have colNeg : colPayoff (fun i k => -A i k) p j = -colPayoff A p j := p.mean_neg (fun i => A i j)
      rw [colNeg] at bound
      have flipped := Order.Arithmetic.neg_le_neg_direct bound
      rw [neg_neg, neg_neg] at flipped
      exact flipped }

/-- Swapping players negates and transposes the payoff matrix while negating the game value. -/
def transpose : MinimaxSolution (fun j i => -A i j) :=
  { row := sol.column, column := sol.row, value := -sol.value
    lower := fun i =>
      (Order.Arithmetic.neg_le_neg_direct (sol.upper i)).trans_eq (sol.column.mean_neg (A i)).symm
    upper := fun j =>
      (sol.row.mean_neg (fun i => A i j)).trans_le (Order.Arithmetic.neg_le_neg_direct (sol.lower j)) }

/-- Transposing a zero-sum minimax solution negates its game value. -/
theorem transpose_value : sol.transpose.value = -sol.value := (rfl)

/-- Nonnegative scaling and constant shifting of payoffs apply the same affine map to the minimax value. -/
def affine {α : Rational} (hα : 0 ≤ α) (c : Rational) : MinimaxSolution (fun i j => α * A i j + c) :=
  { row := sol.row, column := sol.column, value := α * sol.value + c
    lower := fun j => by
      have h := Order.Arithmetic.add_le_add_right_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (sol.lower j) hα) c
      exact h.trans_eq ((congrArg (· + c) (sol.row.mean_scale α (fun i => A i j)).symm).trans
        (sol.row.mean_shift (fun i => α * A i j) c).symm)
    upper := fun i => by
      have h := Order.Arithmetic.add_le_add_right_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (sol.upper i) hα) c
      exact ((sol.column.mean_shift (fun j => α * A i j) c).trans
        (congrArg (· + c) (sol.column.mean_scale α (A i)))).trans_le h }

/-- An affine payoff transformation applies the same affine map to the minimax game value. -/
theorem affine_value {α : Rational} (hα : 0 ≤ α) (c : Rational) :
    (sol.affine hα c).value = α * sol.value + c := (rfl)

/-- Entrywise dominance of zero-sum payoff matrices implies the same inequality on their game values. -/
theorem value_mono {B : Fin m → Fin n → Rational} (h : ∀ i j, A i j ≤ B i j)
    (solB : MinimaxSolution B) : sol.value ≤ solB.value :=
  (sol.saddle sol.row solB.column).2.trans
    ((bilinear_mono h sol.row solB.column).trans (solB.saddle sol.row solB.column).1)

end MinimaxSolution

/-- A strategy pair forms a zero-sum Nash equilibrium precisely when it is a minimax saddle point. -/
theorem minimax_iff_nash (A : Fin m → Fin n → Rational) (p : SimplexVector m) (q : SimplexVector n) :
    (∃ v, (∀ i, rowPayoff A q i ≤ v) ∧ (∀ j, v ≤ colPayoff A p j)) ↔
      NashEquilibrium A (fun i j => -A i j) p q := by
  constructor
  · rintro ⟨v, upper, lower⟩
    exact (⟨p, q, v, lower, upper⟩ : MinimaxSolution A).toNashEquilibrium
  · intro eq
    let sol := MinimaxSolution.ofNashEquilibrium eq
    exact ⟨sol.value, sol.upper, sol.lower⟩

namespace ZeroSum

private def program (G : Fin m → Fin n → Rational) : Program n (m + n) :=
  { matrix := fun j => Data.Fin.addCases (fun i => G i j) (fun k => if k = j then -1 else 0)
    rhs := fun _ => 1
    cost := Data.Fin.addCases (fun _ => 1) (fun _ => 0) }

private def rowWeights (x : Fin (m + n) → Rational) (i : Fin m) : Rational := x (Fin.castAdd n i)

private theorem neg_coordinate (v : Fin n → Rational) (j : Fin n) :
    dot (fun k => if k = j then -1 else 0) v = -v j := by
  calc
    _ = sumFin (fun k => if k = j then -v k else 0) := by
      apply sumFin_congr
      intro k
      change (if k = j then -1 else 0) * v k = _
      by_cases same : k = j
      · rw [ite_eq_left same, ite_eq_left same]; ring1
      · rw [ite_eq_right same, ite_eq_right same, Fraction.Field.zero_mul_direct]
    _ = _ := sumFin_ite_eq j _

private theorem row_value (G : Fin m → Fin n → Rational) (x : Fin (m + n) → Rational) (j : Fin n) :
    dot ((program G).matrix j) x = dot (fun i => G i j) (rowWeights x) - x (Fin.natAdd m j) := by
  change dot (Data.Fin.addCases _ _) x = _
  rw [dot_blocks_left, neg_coordinate]
  rfl

private theorem objective (G : Fin m → Fin n → Rational) (x : Fin (m + n) → Rational) :
    dot (program G).cost x = sumFin (rowWeights x) := by
  change dot (Data.Fin.addCases _ _) x = _
  rw [dot_blocks_left]
  have z : dot (fun _ : Fin n => (0 : Rational)) (fun k => x (Fin.natAdd m k)) = 0 :=
    (sumFin_congr fun k => Fraction.Field.zero_mul_direct _).trans sumFin_zero
  rw [z, add_zero]
  exact sumFin_congr fun i => Fraction.one_mul _

private theorem covering (G : Fin m → Fin n → Rational) {x : Fin (m + n) → Rational}
    (feasible : (program G).Feasible x) (j : Fin n) :
    1 ≤ dot (fun i => G i j) (rowWeights x) := by
  have eq := (row_value G x j).symm.trans (feasible.2 j)
  have larger : 1 ≤ 1 + x (Fin.natAdd m j) := by
    have le := Order.Arithmetic.add_le_add_direct (le_refl (1 : Rational)) (feasible.1 (Fin.natAdd m j))
    rw [add_zero] at le
    exact le
  apply larger.trans_eq
  calc
    _ = (dot (fun i => G i j) (rowWeights x) - x (Fin.natAdd m j)) + x (Fin.natAdd m j) :=
      congrArg (fun t => t + x (Fin.natAdd m j)) eq.symm
    _ = _ := by ring1

private def feasiblePoint (G : Fin m → Fin n → Rational) (hm : 0 < m) (lower : ∀ i j, 1 ≤ G i j) :
    (program G).PrimalSolution :=
  let mass := fun _ : Fin m => (1 : Rational)
  let total := fun j => dot (fun i => G i j) mass
  let surplus := fun j => total j - 1
  let x := Data.Fin.addCases mass surplus
  have enough (j : Fin n) : 1 ≤ total j := by
    have term (i : Fin m) : 1 ≤ G i j * mass i :=
      (lower i j).trans_eq (_root_.mul_one _).symm
    exact (term ⟨0, hm⟩).trans (Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum _
      (fun i => (by decide +kernel : (0 : Rational) ≤ 1).trans (term i)) ⟨0, hm⟩)
  ⟨x, (fun k => by
    rcases Data.Fin.addCases_split k with ⟨i, hi⟩ | ⟨j, hj⟩
    · subst k
      exact (by decide +kernel : (0 : Rational) ≤ 1).trans_eq (Data.Fin.addCases_left mass surplus i).symm
    · subst k
      exact (Order.Arithmetic.sub_nonneg_direct (enough j)).trans_eq (Data.Fin.addCases_right mass surplus j).symm),
    fun j => by
      rw [row_value]
      have col : dot (fun i => G i j) (rowWeights x) = total j := sumFin_congr fun i =>
        congrArg (fun t => G i j * t) (Data.Fin.addCases_left mass surplus i)
      rw [col, show x (Fin.natAdd m j) = surplus j from Data.Fin.addCases_right _ _ j]
      change total j - (total j - 1) = 1
      ring1⟩

private theorem cost_nonnegative (G : Fin m → Fin n → Rational) {x : Fin (m + n) → Rational}
    (nonnegative : ∀ k, 0 ≤ x k) : 0 ≤ dot (program G).cost x :=
  (Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ (fun i => nonnegative (Fin.castAdd n i))).trans_eq
    (objective G x).symm

private theorem total_positive (G : Fin m → Fin n → Rational) (hn : 0 < n) {x : Fin (m + n) → Rational}
    (feasible : (program G).Feasible x) : 0 < sumFin (rowWeights x) := by
  apply lt_of_not_ge
  intro le
  have zero (i : Fin m) : rowWeights x i = 0 := le_antisymm
    ((Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum _ (fun k => feasible.1 (Fin.castAdd n k)) i).trans le)
    (feasible.1 _)
  let j : Fin n := ⟨0, hn⟩
  have col : dot (fun i => G i j) (rowWeights x) = 0 := dot_zero_of_right _ zero
  exact (by decide +kernel : ¬ (1 : Rational) ≤ 0) ((covering G feasible j).trans_eq col)

private theorem packing (G : Fin m → Fin n → Rational) {y : Fin n → Rational}
    (dual : (program G).DualFeasible y) (i : Fin m) : dot (G i) y ≤ 1 := by
  have bound := dual (Fin.castAdd n i)
  have eq : dot y (fun k => (program G).matrix k (Fin.castAdd n i)) = dot (G i) y :=
    sumFin_congr fun k => (congrArg (fun t => y k * t)
      (Data.Fin.addCases_left (fun t => G t k) (fun j => if j = k then -1 else 0) i)).trans
        (Fraction.mul_comm _ _)
  exact eq.symm.trans_le (bound.trans_eq (Data.Fin.addCases_left (fun _ => 1) (fun _ => 0) i))

private theorem dual_nonnegative (G : Fin m → Fin n → Rational) {y : Fin n → Rational}
    (dual : (program G).DualFeasible y) (j : Fin n) : 0 ≤ y j := by
  have eq : dot y (fun k => (program G).matrix k (Fin.natAdd m j)) = -y j := by
    apply Eq.trans _ (neg_coordinate y j)
    apply sumFin_congr
    intro k
    change y k * Data.Fin.addCases _ _ (Fin.natAdd m j) = (if k = j then -1 else 0) * y k
    rw [Data.Fin.addCases_right, Fraction.mul_comm]
    by_cases same : j = k
    · subst k; rfl
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
  have bound := (eq.symm.trans_le (dual (Fin.natAdd m j))).trans_eq (Data.Fin.addCases_right
    (fun _ : Fin m => (1 : Rational)) (fun _ : Fin n => 0) j)
  have pos := Order.Arithmetic.neg_le_neg_direct bound
  rw [show -(0 : Rational) = 0 by decide +kernel, neg_neg] at pos
  exact pos

private def fromOptimum {A : Fin m → Fin n → Rational} (M : PayoffMinimum A)
    (opt : (program M.shifted).OptimalPair) : MinimaxSolution A :=
  let x := opt.primal
  let y := opt.dual
  let G := M.shifted
  let xs := rowWeights x.point
  let total := sumFin xs
  have positive : 0 < total := total_positive G (Nat.lt_of_le_of_lt (Nat.zero_le _) M.column.isLt) x.feasible
  have ys : sumFin y.point = total :=
    (sumFin_congr fun j => (_root_.mul_one (y.point j)).symm).trans
      (opt.matched.symm.trans (objective G x.point))
  let row := SimplexVector.normalize xs (fun i => x.feasible.1 (Fin.castAdd n i)) positive
  let col := SimplexVector.normalize y.point (dual_nonnegative G y.feasible) (positive.trans_eq ys.symm)
  have one : (1 : Rational) * total⁻¹ = total⁻¹ := Purelib.Data.Rat.Fraction.one_mul _
  have offset : total⁻¹ - M.offset + M.offset = total⁻¹ := by ring1
  { row, column := col, value := total⁻¹ - M.offset
    lower := fun j => by
      have h := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (covering G x.feasible j)
        (Order.Field.inv_pos_direct positive).le
      have normalized : colPayoff G row j = dot (fun i => G i j) xs * total⁻¹ :=
        SimplexVector.mean_normalize _ _ _ _
      have shifted : colPayoff G row j = colPayoff A row j + M.offset := row.mean_shift _ _
      exact Order.Arithmetic.le_of_add_le_add_right_direct (offset.trans_le
        (one.symm.trans_le (h.trans_eq (normalized.symm.trans shifted))))
    upper := fun i => by
      have h := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (packing G y.feasible i)
        (Order.Field.inv_pos_direct positive).le
      have normalized : rowPayoff G col i = dot (G i) y.point * total⁻¹ :=
        (SimplexVector.mean_normalize _ _ _ _).trans (congrArg (fun a => dot (G i) y.point * a⁻¹) ys)
      have shifted : rowPayoff G col i = rowPayoff A col i + M.offset := col.mean_shift _ _
      exact Order.Arithmetic.le_of_add_le_add_right_direct
        ((shifted.symm.trans normalized).trans_le (h.trans_eq (one.trans offset.symm))) }

end ZeroSum

/-- Compute optimal mixed strategies and the exact minimax value for a nonempty rational matrix game. -/
def von_neumann_minimax (A : Fin m → Fin n → Rational) (hm : 0 < m) (hn : 0 < n) : MinimaxSolution A :=
  let M := PayoffMinimum.find A hm hn
  let p := ZeroSum.program M.shifted
  have zeroDual : p.DualFeasible (fun _ => 0) := by
    intro j
    let unit := SimplexVector.pure j
    have cost := (ZeroSum.cost_nonnegative M.shifted unit.nonneg).trans_eq (dot_unit_right p.cost j)
    exact ((dot_comm _ _).trans (dot_zero_of_right _ (fun _ => rfl))).trans_le cost
  ZeroSum.fromOptimum M (p.solveFeasible ⟨ZeroSum.feasiblePoint M.shifted hm M.one_le⟩ ⟨⟨_, zeroDual⟩⟩)

end Purelib.GameTheory

end
