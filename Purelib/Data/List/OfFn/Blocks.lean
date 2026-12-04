module

import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
-- The original bounded row-major operation is owned by this finite-sum module.
public import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Tactic.QuotientFreeOmega

/-!
# Ordered row-major finite tables

The same original bounded block operation identifies each row and column.
The equality preserves the original consecutive row order and all entries,
including empty widths and repeated projected values.
-/

namespace Purelib.Data.List.OfFn.Basic

open Purelib.Data.List
open Purelib.Data.Fin (block)

/-- Flattening four retained ordered blocks concatenates those exact blocks in index order. -/
public theorem flatten_four {Value : Type*} (blocks : Fin 4 → List Value) :
    (List.ofFn blocks).flatten = blocks 0 ++ blocks 1 ++ blocks 2 ++ blocks 3 := by
  rewrite [ofFn_succ, ofFn_succ, ofFn_succ, ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, Append.append_nil, Append.append_assoc,
    -eq_self, -iff_self]
  rfl

/-- A row-major finite table is exactly the flattening of its original consecutive row tables. -/
public theorem ofFn_blocks {Value : Type*} {rows width : Nat} (values : Fin (rows * width) → Value) :
    List.ofFn values = (List.ofFn (fun row : Fin rows =>
      List.ofFn (fun column : Fin width => values (block row column)))).flatten := by
  induction rows with
  | zero =>
      have empty {count : Nat} (zero : count = 0) (entries : Fin count → Value) : List.ofFn entries = [] := by
        cases zero
        rfl
      exact empty (Nat.zero_mul width) values
  | succ rows retained =>
      let balance : width + rows * width = (rows + 1) * width := by
        rewrite [Nat.succ_mul, Nat.add_comm]
        rfl
      let flat (index : Fin (width + rows * width)) := values (Fin.cast balance index)
      have materialized {first last : Nat} (same : first = last) (entries : Fin last → Value) :
          List.ofFn (fun index : Fin first => entries (Fin.cast same index)) = List.ofFn entries := by
        cases same
        rfl
      have adopted : List.ofFn flat = List.ofFn values := materialized balance values
      have first : List.ofFn (fun column : Fin width =>
          flat (column.castLE (Nat.le_add_right width (rows * width)))) =
          List.ofFn (fun column : Fin width => values (block (0 : Fin (rows + 1)) column)) := by
        apply ofFn_congr
        intro column
        apply congrArg values
        apply Fin.ext
        change column.val = 0 * width + column.val
        omega0
      have remaining : List.ofFn (fun row : Fin rows => List.ofFn (fun column : Fin width =>
          flat (Fin.natAdd width (block row column)))) =
          List.ofFn (fun row : Fin rows => List.ofFn (fun column : Fin width =>
            values (block row.succ column))) := by
        apply ofFn_congr
        intro row
        apply ofFn_congr
        intro column
        apply congrArg values
        apply Fin.ext
        change width + (row.val * width + column.val) = (row.val + 1) * width + column.val
        rewrite [Nat.succ_mul]
        omega0
      have tail := (retained (fun index => flat (Fin.natAdd width index))).trans
        (congrArg List.flatten remaining)
      exact adopted.symm.trans ((ofFn_add (function := flat)).trans
        ((congrArg₂ List.append first tail).trans (by
          rewrite [ofFn_succ, List.flatten_cons]
          rfl)))

end Purelib.Data.List.OfFn.Basic
