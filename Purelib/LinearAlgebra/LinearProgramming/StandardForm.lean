module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Exact rational objectives, primal and dual feasibility, and weak duality in standard form. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_right_direct)
open Purelib.Algebra.FiniteSum.Fin

/-- The pairing of two rational coordinate families of the same finite length. -/
@[expose] def dot {n : Nat} (a b : Fin n → Rational) : Rational :=
  sumFin fun j => a j * b j

/-- Interchanging the two rational coordinate families preserves their pairing. -/
theorem dot_comm {n : Nat} (a b : Fin n → Rational) : dot a b = dot b a :=
  sumFin_congr fun i => Purelib.Data.Rat.Fraction.mul_comm (a i) (b i)

/-- Pairing with a coordinatewise zero family vanishes. -/
theorem dot_zero_of_right {n : Nat} (a : Fin n → Rational) {x : Fin n → Rational} (zero : ∀ i, x i = 0) :
    dot a x = 0 :=
  (sumFin_congr fun i => (congrArg (a i * ·) (zero i)).trans
    (Purelib.Data.Rat.Fraction.Field.mul_zero_direct _)).trans sumFin_zero

/-- A unit row selects exactly the coordinate with its label. -/
theorem dot_unit_left {m : Nat} (i : Fin m) (v : Fin m → Rational) :
    dot (fun k => if k = i then 1 else 0) v = v i := by
  apply Eq.trans _ (sumFin_ite_eq i v)
  apply sumFin_congr
  intro k
  change (if k = i then 1 else 0) * v k = if k = i then v k else 0
  by_cases same : k = i
  · rw [ite_eq_left same, ite_eq_left same, one_mul]
  · rw [ite_eq_right same, ite_eq_right same, Purelib.Data.Rat.Fraction.Field.zero_mul_direct]

/-- Pairing a row against a unit column selects its coefficient at that column. -/
theorem dot_unit_right {m : Nat} (v : Fin m → Rational) (i : Fin m) :
    dot v (fun k => if k = i then 1 else 0) = v i :=
  (dot_comm _ _).trans (dot_unit_left i v)

/-- Pairing preserves a coordinatewise bound in the presence of nonnegative weights. -/
theorem dot_le {n : Nat} {a b x : Fin n → Rational} (bound : ∀ j, a j ≤ b j)
    (positive : ∀ j, 0 ≤ x j) : dot a x ≤ dot b x :=
  Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    (fun j => mul_le_mul_of_nonneg_right_direct (bound j) (positive j))

/-- Pairing a translated and scaled row distributes the same operation over its two pairings. -/
theorem dot_add_scaled {n : Nat} (u v x : Fin n → Rational) (c : Rational) :
    dot (fun j => u j + c * v j) x = dot u x + c * dot v x := by
  unfold dot
  calc
    _ = sumFin (fun j => u j * x j + c * (v j * x j)) := sumFin_congr (fun j => by ring1)
    _ = _ := by rw [sumFin_add, sumFin_mul_left]

/-- Subtraction in the first argument distributes over the pairing. -/
theorem dot_sub {n : Nat} (u v x : Fin n → Rational) :
    dot (fun j => u j - v j) x = dot u x - dot v x := by
  unfold dot
  exact (sumFin_congr (fun j => show (u j - v j) * x j = u j * x j - v j * x j by ring1)).trans
    (sumFin_sub _ _)

/-- Transposing a finite rational matrix moves its action to the other side of the pairing. -/
theorem dot_transpose {m n : Nat} (A : Fin m → Fin n → Rational)
    (y : Fin m → Rational) (x : Fin n → Rational) :
    dot (fun j => dot y (fun i => A i j)) x = dot y (fun i => dot (A i) x) := by
  unfold dot
  calc
    _ = sumFin (fun j => sumFin (fun i => y i * A i j * x j)) :=
      sumFin_congr fun j => (sumFin_mul_right _ _).symm
    _ = sumFin (fun i => sumFin (fun j => y i * A i j * x j)) := sumFin_swap _
    _ = _ := by
      apply sumFin_congr
      intro i
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun j => Purelib.Data.Rat.Fraction.mul_assoc _ _ _)

set_option genInjectivity false in
/-- Minimize the displayed linear cost subject to the displayed equations and nonnegative variables. -/
structure Program (m n : Nat) where
  /-- One rational coefficient for each equation and variable. -/ matrix : Fin m → Fin n → Rational
  /-- The prescribed right-hand side of each equation. -/ rhs : Fin m → Rational
  /-- The objective coefficient for each variable. -/ cost : Fin n → Rational

namespace Program

variable {m n : Nat} (p : Program m n)

/-- The candidate has nonnegative coordinates and solves every original equation. -/
@[expose] def Feasible (x : Fin n → Rational) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, dot (p.matrix i) x = p.rhs i

/-- The row multipliers give a lower bound on every original objective coefficient. -/
@[expose] def DualFeasible (y : Fin m → Rational) : Prop :=
  ∀ j, dot y (fun i => p.matrix i j) ≤ p.cost j

/-- Any row combination evaluates to the same combination of right-hand sides at a solution of the equations. -/
theorem pair_equations {x : Fin n → Rational} (equations : ∀ i, dot (p.matrix i) x = p.rhs i)
    (y : Fin m → Rational) : dot (fun j => dot y (fun i => p.matrix i j)) x = dot y p.rhs :=
  (dot_transpose p.matrix y x).trans (sumFin_congr fun i => congrArg (y i * ·) (equations i))

/-- The objective gap equals the pairing with the reduced costs whenever the primal equations hold.

The identity applies to arbitrary signed coordinates and arbitrary row multipliers. -/
theorem objectiveGap {x : Fin n → Rational} (equations : ∀ i, dot (p.matrix i) x = p.rhs i)
    (y : Fin m → Rational) :
    dot p.cost x - dot y p.rhs = dot (fun j => p.cost j - dot y (fun i => p.matrix i j)) x := by
  rw [dot_sub, p.pair_equations equations]

/-- Every feasible dual objective bounds every feasible primal objective from below. -/
theorem weakDuality {x : Fin n → Rational} {y : Fin m → Rational}
    (hx : p.Feasible x) (hy : p.DualFeasible y) : dot y p.rhs ≤ dot p.cost x :=
  (p.pair_equations hx.2 y).symm.trans_le (dot_le hy hx.1)

/-- Equal primal and dual values certify a minimum against every original feasible candidate. -/
theorem optimal_of_equal {x : Fin n → Rational} {y : Fin m → Rational}
    (hy : p.DualFeasible y) (same : dot p.cost x = dot y p.rhs)
    {other : Fin n → Rational} (ho : p.Feasible other) : dot p.cost x ≤ dot p.cost other := by
  rw [same]
  exact p.weakDuality ho hy

/-- Equal primal and dual values certify a dual maximum against every original dual-feasible multiplier. -/
theorem dual_optimal_of_equal {x : Fin n → Rational} {y : Fin m → Rational}
    (hx : p.Feasible x) (same : dot p.cost x = dot y p.rhs)
    {other : Fin m → Rational} (ho : p.DualFeasible other) : dot other p.rhs ≤ dot y p.rhs := by
  rw [← same]
  exact p.weakDuality hx ho

end Program

end Purelib.LinearAlgebra.LinearProgramming
