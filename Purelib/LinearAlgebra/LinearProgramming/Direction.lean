module

public import Purelib.LinearAlgebra.LinearProgramming.Tableau
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.Ring.Normalization
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Fundamental simplex directions and their effects in the original program. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n r : Nat}

/-- Adding two coordinate families adds their pairings with a fixed cost. -/
theorem dot_add_right (c x y : Fin n → Rational) :
    dot c (fun j => x j + y j) = dot c x + dot c y :=
  (sumFin_congr fun j => show c j * (x j + y j) = c j * x j + c j * y j by ring1).trans (sumFin_add _ _)

namespace Tableau

variable (T : Tableau m n r)

/-- Raise the entering variable by one unit and offset its column in the basic coordinates. -/
@[expose] def direction (e : Fin n) (j : Fin n) : Rational :=
  (if j = e then 1 else 0) - T.scatter (fun i => T.matrix i e) j

private theorem dot_direction (e : Fin n) (cost : Fin n → Rational) :
    dot cost (T.direction e) = cost e - sumFin (fun i => cost (T.basis i) * T.matrix i e) := by
  calc
    _ = sumFin (fun j => (if j = e then cost j else 0) - cost j * T.scatter (fun i => T.matrix i e) j) := by
      apply sumFin_congr
      intro j
      unfold direction
      by_cases same : j = e
      · rw [ite_eq_left same, ite_eq_left same]; ring1
      · rw [ite_eq_right same, ite_eq_right same]; ring1
    _ = _ := by
      rw [sumFin_sub, sumFin_ite_eq]
      exact congrArg (fun a => cost e - a) (T.dot_scatter _ _)

/-- Moving in a fundamental direction preserves each dictionary row. -/
theorem Canonical.direction_kernel {T : Tableau m n r} (canonical : T.Canonical) (e : Fin n) (i : Fin m) :
    dot (T.matrix i) (T.direction e) = 0 := by
  have read := canonical.read_scatter (fun k => T.matrix k e) i
  rw [T.dot_scatter] at read
  rw [T.dot_direction, read, sub_self]

/-- A fundamental direction also preserves each original equation. -/
theorem Represents.direction_kernel {T : Tableau m n r} {p : Program r n} (represented : T.Represents p)
    (canonical : T.Canonical) (e : Fin n) (i : Fin r) : dot (p.matrix i) (T.direction e) = 0 := by
  have base := (represented.equations T.basicSolution).mpr (canonical.read_scatter T.rhs)
  have moved := (represented.equations (fun j => T.basicSolution j + T.direction e j)).mpr (by
    intro k
    rw [dot_add_right, canonical.direction_kernel, add_zero]
    exact canonical.read_scatter _ _)
  have eq := moved i
  rw [dot_add_right, base i] at eq
  calc
    _ = (p.rhs i + dot (p.matrix i) (T.direction e)) - p.rhs i := by ring1
    _ = 0 := by rw [eq, sub_self]

/-- Pairing the objective with an original null direction gives the same value in reduced costs. -/
theorem Represents.kernel_cost {T : Tableau m n r} {p : Program r n} (represented : T.Represents p)
    (d : Fin n → Rational) (kernel : ∀ i, dot (p.matrix i) d = 0) : dot T.reducedCost d = dot p.cost d := by
  calc
    _ = dot (fun j => p.cost j - dot T.dualMultiplier (fun i => p.matrix i j)) d :=
      sumFin_congr fun j => congrArg (fun v => v * d j) (represented.reduced j)
    _ = _ := by
      rw [dot_sub, dot_transpose]
      have zero : dot T.dualMultiplier (fun i => dot (p.matrix i) d) = 0 :=
        (sumFin_congr fun i => (congrArg (fun v => T.dualMultiplier i * v) (kernel i)).trans
          (Purelib.Data.Rat.Fraction.Field.mul_zero_direct _)).trans sumFin_zero
      rw [zero, Purelib.Algebra.Ring.Normalization.sub_zero]

/-- The reduced cost is the exact original cost change per unit increase of the entering variable. -/
theorem Represents.direction_cost {T : Tableau m n r} {p : Program r n} (represented : T.Represents p)
    (canonical : T.Canonical) (e : Fin n) : dot p.cost (T.direction e) = T.reducedCost e := by
  rw [← represented.kernel_cost _ (represented.direction_kernel canonical e), T.dot_direction]
  have zero : sumFin (fun i => T.reducedCost (T.basis i) * T.matrix i e) = 0 :=
    (sumFin_congr fun i => (congrArg (fun v => v * T.matrix i e) (canonical.cost i)).trans
      (Purelib.Data.Rat.Fraction.Field.zero_mul_direct _)).trans sumFin_zero
  rw [zero, Purelib.Algebra.Ring.Normalization.sub_zero]

/-- If no row limits an entering variable, its fundamental direction is coordinatewise nonnegative. -/
theorem direction_nonnegative (e : Fin n) (column : ∀ i, T.matrix i e ≤ 0) (j : Fin n) :
    0 ≤ T.direction e j := by
  apply Order.Arithmetic.sub_nonneg_direct
  have nonpos : T.scatter (fun i => T.matrix i e) j ≤ 0 := by
    apply le_trans (b := sumFin (fun _ : Fin m => (0 : Rational))) _ sumFin_zero.le
    apply Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    intro i
    by_cases same : j = T.basis i
    · rw [ite_eq_left same]; exact column i
    · rw [ite_eq_right same]
  apply nonpos.trans
  by_cases same : j = e
  · rw [ite_eq_left same]; exact zero_le_one
  · rw [ite_eq_right same]

end Tableau

end Purelib.LinearAlgebra.LinearProgramming
