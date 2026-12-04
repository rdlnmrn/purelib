module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite sums along retained bijections

Both finite index banks and both inverse maps remain supplied data. The
proof reindexes their original sums by finite indicator rows, without
choosing an inverse or identifying the indexing functions.
-/

public section

namespace Purelib.Data.Fin

/-- Encode an original row and column in their row-major finite block. -/
@[expose] def block {rows width : Nat} (row : Fin rows) (column : Fin width) : Fin (rows * width) :=
  ⟨row.val * width + column.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left column.isLt _)
      ((Nat.succ_mul row.val width) ▸ Nat.mul_le_mul_right width row.isLt)⟩

end Purelib.Data.Fin

namespace Purelib.Algebra.FiniteSum.Fin

open Purelib.Data.Fin (Bijection block)

/-- Reindex a finite sum through the two actual maps of a supplied finite bijection. -/
theorem sumFin_bijection {K : Type*} [CommRing K] {sourceCount targetCount : Nat}
    (bijection : Bijection sourceCount targetCount) (values : Fin targetCount → K) :
    sumFin (fun index => values (bijection.forward index)) = sumFin values := by
  have row (source : Fin sourceCount) :
      values (bijection.forward source) =
        sumFin (fun target => if target = bijection.forward source then values target else 0) :=
    (sumFin_ite_eq (bijection.forward source) values).symm
  have column (target : Fin targetCount) :
      sumFin (fun source => if target = bijection.forward source then values target else 0) = values target := by
    have each (source : Fin sourceCount) :
        (if target = bijection.forward source then values target else 0) =
          (if source = bijection.backward target then values target else 0) := by
      by_cases same : source = bijection.backward target
      · have mapped := (congrArg bijection.forward same).trans (bijection.forward_backward target)
        rewrite [ite_eq_left same, ite_eq_left mapped.symm]
        rfl
      · have different : ¬target = bijection.forward source := by
          intro mapped
          exact same ((bijection.backward_forward source).symm.trans (congrArg bijection.backward mapped.symm))
        rewrite [ite_eq_right same, ite_eq_right different]
        rfl
    exact (sumFin_congr each).trans (sumFin_ite_eq (bijection.backward target) (fun _ => values target))
  exact (sumFin_congr row).trans ((sumFin_swap _).trans (sumFin_congr column))

/-- A row-major finite sum equals the sum of its original consecutive row blocks. -/
theorem sumFin_blocks {K : Type*} [CommRing K] {rows width : Nat} (values : Fin (rows * width) → K) :
    sumFin values = sumFin (fun row => sumFin (fun column => values (block row column))) := by
  induction rows with
  | zero =>
      have empty {count : Nat} (zero : count = 0) (entries : Fin count → K) : sumFin entries = 0 := by
        subst count
        rfl
      exact empty (Nat.zero_mul width) values
  | succ rows ih =>
      let balance : width + rows * width = (rows + 1) * width := by
        rewrite [Nat.succ_mul, Nat.add_comm]
        rfl
      let flat (index : Fin (width + rows * width)) := values (Fin.cast balance index)
      have original := sumFin_bijection (Bijection.cast balance) values
      have adopted : sumFin flat = sumFin values :=
        (sumFin_congr (fun index => congrArg values (Bijection.cast_forward balance index))).symm.trans original
      have tail := ih (fun index => flat (Fin.natAdd width index))
      have first : sumFin (fun column => flat (Fin.castAdd (rows * width) column)) =
          sumFin (fun column => values (block (0 : Fin (rows + 1)) column)) := by
        apply sumFin_congr
        intro column
        apply congrArg values
        apply Fin.ext
        change column.val = 0 * width + column.val
        omega0
      have remaining : sumFin (fun row : Fin rows =>
          sumFin (fun column => flat (Fin.natAdd width (block row column)))) =
          sumFin (fun row : Fin rows => sumFin (fun column => values (block row.succ column))) := by
        apply sumFin_congr
        intro row
        apply sumFin_congr
        intro column
        apply congrArg values
        apply Fin.ext
        change width + (row.val * width + column.val) = (row.val + 1) * width + column.val
        rewrite [Nat.succ_mul]
        omega0
      exact adopted.symm.trans ((sumFin_split flat).trans
        ((congrArg₂ (· + ·) first (tail.trans remaining)).trans
          (sumFin_succ (fun row : Fin (rows + 1) => sumFin (fun column => values (block row column)))).symm))

end Purelib.Algebra.FiniteSum.Fin
