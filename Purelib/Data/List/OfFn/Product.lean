module

import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Reverse.Flatten
import Purelib.Tactic.QuotientFreeOmega

/-! Exact row-major codes of retained rectangular finite tables preserve
both reversals when their final native column is removed. -/

namespace Purelib.Data.List.OfFn

open Purelib.Data.List

universe u

/-- Filtering retained entries accepted at every original member preserves their same list. -/
private theorem filter_all {Item : Type u} (test : Item → Bool) :
    ∀ entries : List Item, (∀ entry ∈ entries, test entry = true) → entries.filter test = entries
  | [], _ => rfl
  | entry :: remaining, accepted =>
      (Filter.filter_cons_of_pos (accepted entry (List.Mem.head remaining))).trans
        (congrArg (List.cons entry) (filter_all test remaining
          (fun value member => accepted value (List.Mem.tail entry member))))

/-- Filtering the original flattened blocks filters each retained block in the same order. -/
private theorem filter_flatten {Item : Type u} (test : Item → Bool) :
    ∀ blocks : List (List Item),
      blocks.flatten.filter test = (blocks.map (List.filter test)).flatten
  | [] => rfl
  | block :: remaining => by
      change (block ++ remaining.flatten).filter test =
        block.filter test ++ (remaining.map (List.filter test)).flatten
      exact (Filter.filter_append test block remaining.flatten).trans
        (congrArg (List.append (block.filter test)) (filter_flatten test remaining))

/-- Removing the last native column from its reversed row leaves the same reversed interior columns. -/
private theorem filter_reversed_row (row interior : Nat) :
    (List.ofFn (fun position : Fin (interior + 1) => (row, position.rev.val))).filter
        (fun pair => decide (pair.2 + 1 < interior + 1)) =
      List.ofFn (fun position : Fin interior => (row, position.rev.val)) := by
  let test : Nat × Nat → Bool := fun pair => decide (pair.2 + 1 < interior + 1)
  let tail := List.ofFn (fun position : Fin interior => (row, position.rev.val))
  have head : (row, (0 : Fin (interior + 1)).rev.val) = (row, interior) := by
    apply congrArg (Prod.mk row)
    change interior + 1 - (0 + 1) = interior
    omega0
  have following :
      List.ofFn (fun position : Fin interior => (row, position.succ.rev.val)) = tail := by
    apply Basic.ofFn_congr
    intro position
    apply congrArg (Prod.mk row)
    have bound := position.isLt
    change interior + 1 - (position.val + 1 + 1) = interior - (position.val + 1)
    omega0
  have split : List.ofFn (fun position : Fin (interior + 1) => (row, position.rev.val)) =
      (row, interior) :: tail :=
    Basic.ofFn_succ.trans (congr (congrArg List.cons head) following)
  have rejected : ¬ test (row, interior) = true := by
    intro accepted
    exact (Nat.lt_irrefl (interior + 1)) (of_decide_eq_true accepted)
  have accepted : ∀ pair ∈ tail, test pair = true := by
    intro pair member
    obtain ⟨position, same⟩ := Basic.mem_ofFn.mp member
    exact (congrArg test same).symm.trans
      (decide_eq_true (Nat.succ_lt_succ position.rev.isLt))
  exact (congrArg (List.filter test) split).trans
    ((Filter.filter_cons_of_neg rejected).trans (filter_all test tail accepted))

/-- A rectangular finite table enumerates its original consecutive row-major natural codes. -/
public theorem product_codes (width : Nat) : ∀ (count offset : Nat),
    (List.ofFn (fun row : Fin count =>
      List.ofFn (fun column : Fin width => offset + width * row.val + column.val))).flatten =
      List.ofFn (fun index : Fin (width * count) => offset + index.val) := by
  intro count
  induction count with
  | zero => intro offset; rfl
  | succ count previous =>
      intro offset
      have first :
          List.ofFn (fun column : Fin width => offset + width * (0 : Fin (count + 1)).val + column.val) =
            List.ofFn (fun column : Fin width => offset + column.val) := by
        apply Basic.ofFn_congr
        intro column
        change offset + width * 0 + column.val = offset + column.val
        rewrite [Nat.mul_zero, Nat.add_zero]
        rfl
      have following :
          List.ofFn (fun row : Fin count =>
            List.ofFn (fun column : Fin width => offset + width * row.succ.val + column.val)) =
          List.ofFn (fun row : Fin count =>
            List.ofFn (fun column : Fin width => (offset + width) + width * row.val + column.val)) := by
        apply Basic.ofFn_congr
        intro row
        apply Basic.ofFn_congr
        intro column
        change offset + width * (row.val + 1) + column.val =
          (offset + width) + width * row.val + column.val
        rewrite [Nat.mul_succ]
        omega0
      have split := Basic.ofFn_add (leftSize := width) (rightSize := width * count)
        (function := fun index : Fin (width + width * count) => offset + index.val)
      have rejoin : List.ofFn (fun column : Fin width => offset + column.val) ++
          List.ofFn (fun index : Fin (width * count) => (offset + width) + index.val) =
          List.ofFn (fun index : Fin (width + width * count) => offset + index.val) := by
        refine (congr (congrArg List.append (Basic.ofFn_congr (fun _ => rfl))) ?_).trans split.symm
        apply Basic.ofFn_congr
        intro index
        change (offset + width) + index.val = offset + (width + index.val)
        omega0
      have size : width + width * count = width * (count + 1) :=
        (Nat.add_comm _ _).trans (Nat.mul_succ _ _).symm
      calc
        _ = List.ofFn
              (fun column : Fin width => offset + width * (0 : Fin (count + 1)).val + column.val) ++
            (List.ofFn (fun row : Fin count =>
              List.ofFn (fun column : Fin width => offset + width * row.succ.val + column.val))).flatten := by
          rewrite [Basic.ofFn_succ, List.flatten_cons]
          rfl
        _ = List.ofFn (fun column : Fin width => offset + column.val) ++
            List.ofFn (fun index : Fin (width * count) => (offset + width) + index.val) :=
          congr (congrArg List.append first)
            ((congrArg List.flatten following).trans (previous (offset + width)))
        _ = List.ofFn (fun index : Fin (width + width * count) => offset + index.val) := rejoin
        _ = _ := Basic.ofFn_congr_size size _ _
          (fun _first _last same => congrArg (Nat.add offset) same)

/-- Reversing both original rectangular coordinates enumerates the complementary row-major codes. -/
public theorem reversed_product_codes (count width : Nat) :
    (List.ofFn (fun row : Fin count =>
      List.ofFn (fun column : Fin width => width * row.rev.val + column.rev.val))).flatten =
      List.ofFn (fun index : Fin (width * count) => index.rev.val) := by
  let rows := fun row : Fin count => List.ofFn (fun column : Fin width => width * row.val + column.val)
  have zeroRows : (List.ofFn rows).flatten =
      (List.ofFn (fun row : Fin count =>
        List.ofFn (fun column : Fin width => 0 + width * row.val + column.val))).flatten := by
    apply congrArg List.flatten
    apply Basic.ofFn_congr
    intro row
    apply Basic.ofFn_congr
    intro column
    exact congrArg (fun value => value + column.val) (Nat.zero_add (width * row.val)).symm
  have forward : (List.ofFn rows).flatten = List.ofFn (fun index : Fin (width * count) => index.val) :=
    zeroRows.trans ((product_codes width count 0).trans
      (Basic.ofFn_congr (fun index => Nat.zero_add index.val)))
  have blocks : ((List.ofFn rows).reverse.map List.reverse) =
      List.ofFn (fun row : Fin count =>
        List.ofFn (fun column : Fin width => width * row.rev.val + column.rev.val)) :=
    (congrArg (List.map List.reverse) (reverse_ofFn rows)).trans
      ((Basic.map_ofFn (function := fun row : Fin count => rows row.rev)
        (transform := List.reverse)).trans
          (Basic.ofFn_congr (fun row => reverse_ofFn
            (fun column : Fin width => width * row.rev.val + column.val))))
  exact (congrArg List.flatten blocks).symm.trans
    ((Reverse.reverse_flatten (List.ofFn rows)).symm.trans
      ((congrArg List.reverse forward).trans (reverse_ofFn (fun index : Fin (width * count) => index.val))))

/-- Filtering final native columns preserves the same reversed row-major interior code word.

Rows enumerate their original slots in forward order, while each child
row enumerates its original native columns in reverse. Removing only the
last native column leaves both retained interior reversals unchanged.
-/
public theorem filter_last_reversed_product (count interior : Nat) :
    (((List.ofFn (fun row : Fin count =>
      List.ofFn (fun column : Fin (interior + 1) => (row.val, column.rev.val)))).flatten).filter
        (fun pair => decide (pair.2 + 1 < interior + 1))).map
          (fun pair => interior * (count - (pair.1 + 1)) + pair.2) =
      List.ofFn (fun index : Fin (interior * count) => index.rev.val) := by
  let test : Nat × Nat → Bool := fun pair => decide (pair.2 + 1 < interior + 1)
  let value : Nat × Nat → Nat := fun pair => interior * (count - (pair.1 + 1)) + pair.2
  let rows := fun row : Fin count =>
    List.ofFn (fun column : Fin (interior + 1) => (row.val, column.rev.val))
  let kept := fun row : Fin count =>
    List.ofFn (fun column : Fin interior => (row.val, column.rev.val))
  have filtered : ((List.ofFn rows).flatten).filter test = (List.ofFn kept).flatten :=
    (filter_flatten test (List.ofFn rows)).trans
      (congrArg List.flatten
        ((Basic.map_ofFn (function := rows) (transform := List.filter test)).trans
          (Basic.ofFn_congr (fun row => filter_reversed_row row.val interior))))
  have mapped : ((List.ofFn kept).flatten).map value =
      (List.ofFn (fun row : Fin count =>
        List.ofFn (fun column : Fin interior => interior * row.rev.val + column.rev.val))).flatten :=
    (Flatten.map_flatten value (List.ofFn kept)).trans
      (congrArg List.flatten
        ((Basic.map_ofFn (function := kept) (transform := List.map value)).trans
          (Basic.ofFn_congr (fun _row => Basic.map_ofFn
            (function := fun column : Fin interior => (_row.val, column.rev.val))
            (transform := value)))))
  exact (congrArg (List.map value) filtered).trans (mapped.trans (reversed_product_codes count interior))

end Purelib.Data.List.OfFn
