module

public import Purelib.LinearAlgebra.LinearProgramming.Lexicographic
public import Purelib.LinearAlgebra.LinearProgramming.PhaseTwo
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Feasible simplex dictionaries with symbolic right-hand sides and reversibility of lexicographic pivots. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n : Nat}

/-- The pivoted former unit column induces precisely the inverse of the original elementary row operation. -/
theorem Pivot.apply_former_unit (c b : Fin m → Rational) (l : Fin m) (nz : c l ≠ 0)
    (column : ∀ i, b i = Pivot.apply c l (fun j => if j = l then 1 else 0) i)
    (w : Fin m → Rational) (i : Fin m) : Pivot.apply b l w i = Pivot.undo c l w i := by
  have head : b l = 1 / c l := by rw [column, Pivot.apply, ite_eq_left rfl, ite_eq_left rfl]
  have unit : c l * (1 / c l) = 1 :=
    (Purelib.Data.Rat.Fraction.mul_comm _ _).trans (Field.div_mul_cancel_of_ne _ _ nz)
  have bnz : 1 / c l ≠ 0 := fun zero => by
    rw [zero, Field.mul_zero_direct] at unit
    exact (by decide +kernel : (0 : Rational) ≠ 1) unit
  have scale : w l / b l = w l * c l := by
    rw [head]
    apply Field.mul_right_cancel_of_ne bnz
    rw [Field.div_mul_cancel_of_ne _ _ bnz, Purelib.Data.Rat.Fraction.mul_assoc, unit, mul_one]
  by_cases hit : i = l
  · subst i
    rw [Pivot.apply, Pivot.undo, ite_eq_left rfl, ite_eq_left rfl, scale]
  · have tail : b i = 0 - c i * (1 / c l) := by
      rw [column, Pivot.apply, ite_eq_right hit, ite_eq_right hit, ite_eq_left rfl]
    rw [Pivot.apply, Pivot.undo, ite_eq_right hit, ite_eq_right hit, scale, tail]
    calc
      _ = w i + (c i * w l) * (c l * (1 / c l)) := by ring1
      _ = _ := by rw [unit, mul_one]

/-- Read the unperturbed basic values followed by all original row multipliers. -/
@[expose] def Tableau.perturbation (T : Tableau m n) : LexRHS m :=
  fun i => Fin.cases (T.rhs i) (T.rowMultiplier i)

private theorem Tableau.perturbation_pivot (T : Tableau m n) (l : Fin m) (e : Fin n) (nz : T.matrix l e ≠ 0)
    (i : Fin m) (k : Fin (m + 1)) :
    (T.pivot l e nz).perturbation i k = LexRHS.pivot T.perturbation (fun j => T.matrix j e) l i k := by
  refine Fin.cases ?_ (fun _ => ?_) k <;> rfl

set_option genInjectivity false in
/-- A feasible dictionary with positive symbolic basic values and an invertible perturbation suffix. -/
structure PerturbedDictionary (p : Program m n) where
  /-- The original primal dictionary. -/
  base : Dictionary p m
  /-- Recovery for the matrix of original row multipliers. -/
  inverse : LexRHS.Inverse base.tableau.perturbation
  /-- Every basic value is strictly positive in lexicographic order. -/
  positive : ∀ i, lexPos (base.tableau.perturbation i)

namespace PerturbedDictionary

variable {p : Program m n} (D : PerturbedDictionary p)

/-- Exchange a limiting basic row for the entering variable using the full symbolic ratio test. -/
def pivot (e : Fin n) (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i e)) :
    PerturbedDictionary p :=
  let T := D.base.tableau
  let c := fun i => T.matrix i e
  let next := T.pivot l.index e l.positive.ne'
  have eq (i k) := T.perturbation_pivot l.index e l.positive.ne' i k
  have pos (i : Fin m) : lexPos (next.perturbation i) :=
    LexOrder.congr (fun _ => rfl) (fun k => (eq i k).symm) (l.pivot_pos D.positive i)
  let inv := D.inverse.pivot c l.index l.positive.ne'
  have action (x : Fin m → Rational) (i : Fin m) :
      LexRHS.action next.perturbation x i = LexRHS.action (LexRHS.pivot T.perturbation c l.index) x i :=
    sumFin_congr fun k => congrArg (fun v => v * x k) (eq i k.succ)
  { base := { tableau := next, represents := D.base.represents.pivot _ _ _, canonical := D.base.canonical.pivot _ _ _
              feasible := fun i => LexOrder.first_nonnegative (pos i) }
    positive := pos
    inverse := { recover := inv.recover, congr := inv.congr
                 left := fun x i => (inv.congr (action x) i).trans (inv.left x i)
                 right := fun x i => (action _ i).trans (inv.right x i) } }

/-- The exchange changes only the selected basic label. -/
theorem pivot_basis (e : Fin n) (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i e))
    (i : Fin m) : (D.pivot e l).base.tableau.basis i = if i = l.index then e else D.base.tableau.basis i := (rfl)

/-- The exchanged matrix is the pivot of the original matrix at the actual selected row. -/
theorem pivot_matrix (e : Fin n)
    (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i e))
    (i : Fin m) (j : Fin n) : (D.pivot e l).base.tableau.matrix i j =
      Pivot.apply (fun k => D.base.tableau.matrix k e) l.index (fun k => D.base.tableau.matrix k j) i := (rfl)

/-- Symbolic values after a dictionary pivot are the actual elementary row operations on the old values. -/
theorem pivot_perturbation (e : Fin n)
    (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun j => D.base.tableau.matrix j e))
    (i : Fin m) (k : Fin (m + 1)) :
    (D.pivot e l).base.tableau.perturbation i k =
      LexRHS.pivot D.base.tableau.perturbation (fun j => D.base.tableau.matrix j e) l.index i k :=
  D.base.tableau.perturbation_pivot l.index e l.positive.ne' i k

/-- Reentering the outgoing variable selects the same row and restores the old symbolic coordinates. -/
def reverseRow (e : Fin n)
    (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i e)) :
    LexRHS.LeavingRow (D.pivot e l).base.tableau.perturbation
      (fun i => (D.pivot e l).base.tableau.matrix i (D.base.tableau.basis l.index)) := by
  let T := D.base.tableau
  let N := (D.pivot e l).base.tableau
  let c := fun i => T.matrix i e
  let b := fun i => N.matrix i (T.basis l.index)
  have col (i : Fin m) : b i = Pivot.apply c l.index (fun j => if j = l.index then 1 else 0) i :=
    (D.pivot_matrix e l i _).trans (Pivot.apply_congr c l.index (fun j => D.base.canonical.column j l.index) i)
  have head : b l.index = 1 / c l.index := by rw [col, Pivot.apply, ite_eq_left rfl, ite_eq_left rfl]
  apply LexRHS.leaving_of_positive_pivot N.perturbation b l.index
    ((Order.Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) l.positive).trans_eq head.symm)
  intro i _ _
  apply LexOrder.congr (fun _ => rfl) _ (D.positive i)
  intro k
  symm
  exact (Pivot.apply_former_unit c b l.index l.positive.ne' col (fun j => N.perturbation j k) i).trans
    ((Pivot.undo_congr c l.index (fun j => D.pivot_perturbation e l j k) i).trans
      (Pivot.undo_apply c l.index l.positive.ne' (fun j => T.perturbation j k) i))

/-- The reverse minimum-ratio row is the row occupied by the newly entered label. -/
theorem reverse_index (e : Fin n)
    (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i e)) :
    (D.reverseRow e l).index = l.index :=
  LexRHS.leaving_of_positive_pivot_index _ _ _ _ _

end PerturbedDictionary

end Purelib.LinearAlgebra.LinearProgramming

end
