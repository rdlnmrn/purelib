module

public import Purelib.Data.Fin
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.QuotientFreeOmega
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder

open Purelib.Data.Nat

/-!
# Row-major codes for finite pairs

The original bounded coordinates determine a natural row-major code.
Ordinary division and remainder recover both coordinates directly.
-/

namespace Purelib.Data.Fin.Product.Code

public section

/-- Division recovers the first coordinate of an original row-major pair code. -/
theorem div_code {n : Nat} (first : Nat) (second : Fin n) :
    (first * n + second.val) / n = first := by
  have positive : 0 < n := (Nat.zero_le second.val).trans_lt second.isLt
  rewrite [Nat.mul_comm first n, Division.mul_add_div positive,
    Division.div_eq_of_lt second.isLt, Nat.add_zero]
  rfl

/-- Remainder recovers the second coordinate of an original row-major pair code. -/
theorem mod_code {n : Nat} (first : Nat) (second : Fin n) :
    (first * n + second.val) % n = second.val := by
  rewrite [Nat.mul_comm first n, Remainder.mul_add_mod, Remainder.mod_eq_of_lt second.isLt]
  rfl

/-- Encode two original finite coordinates by the bounded row-major code `secondSize * first + second`. -/
@[expose] def encode {firstSize secondSize : Nat} (first : Fin firstSize) (second : Fin secondSize) :
    Fin (secondSize * firstSize) :=
  ⟨secondSize * first.val + second.val, by
    calc
      secondSize * first.val + second.val < secondSize * first.val + secondSize :=
        Nat.add_lt_add_left second.isLt _
      _ = secondSize * (first.val + 1) := (Nat.mul_succ _ _).symm
      _ ≤ secondSize * firstSize := Nat.mul_le_mul_left _ first.isLt⟩

/-- Decode the original first coordinate by division by the positive second-coordinate size. -/
@[expose] def first {firstSize secondSize : Nat} (_positive : 0 < secondSize)
    (index : Fin (secondSize * firstSize)) : Fin firstSize :=
  ⟨index.val / secondSize, by
    have productBound : secondSize * (index.val / secondSize) ≤ index.val := by
      calc
        secondSize * (index.val / secondSize) ≤
            index.val % secondSize + secondSize * (index.val / secondSize) := Nat.le_add_left _ _
        _ = index.val := Division.mod_add_div _ _
    have strict := productBound.trans_lt index.isLt
    by_cases below : index.val / secondSize < firstSize
    · exact below
    · exact (Nat.not_le_of_gt strict (Nat.mul_le_mul_left _ (Nat.le_of_not_gt below))).elim⟩

/-- Decode the original second coordinate by remainder modulo its positive size. -/
@[expose] def second {firstSize secondSize : Nat} (positive : 0 < secondSize)
    (index : Fin (secondSize * firstSize)) : Fin secondSize :=
  ⟨index.val % secondSize, Nat.mod_lt _ positive⟩

/-- Dividing the bounded row-major code recovers its original first coordinate. -/
theorem first_encode {firstSize secondSize : Nat} (positive : 0 < secondSize)
    (left : Fin firstSize) (right : Fin secondSize) : first positive (encode left right) = left := by
  apply Fin.ext
  change (secondSize * left.val + right.val) / secondSize = left.val
  rewrite [Division.mul_add_div positive, Division.div_eq_of_lt right.isLt, Nat.add_zero]
  rfl

/-- Taking the row-major code's remainder recovers its original second coordinate. -/
theorem second_encode {firstSize secondSize : Nat} (positive : 0 < secondSize)
    (left : Fin firstSize) (right : Fin secondSize) : second positive (encode left right) = right := by
  apply Fin.ext
  change (secondSize * left.val + right.val) % secondSize = right.val
  rewrite [Remainder.mul_add_mod, Remainder.mod_eq_of_lt right.isLt]
  rfl

/-- Re-encoding both decoded coordinates recovers the same original bounded index. -/
theorem encode_decode {firstSize secondSize : Nat} (positive : 0 < secondSize)
    (index : Fin (secondSize * firstSize)) : encode (first positive index) (second positive index) = index := by
  apply Fin.ext
  change secondSize * (index.val / secondSize) + index.val % secondSize = index.val
  exact (Nat.add_comm _ _).trans (Division.mod_add_div _ _)

/-- The original row-major code fits the product of the two retained finite dimensions. -/
theorem code_lt {m n : Nat} (pair : Fin m × Fin n) : pair.1.val * n + pair.2.val < m * n := by
  have row : pair.1.val * n + pair.2.val < (pair.1.val + 1) * n := by
    rewrite [Nat.succ_mul]
    exact Nat.add_lt_add_left pair.2.isLt _
  exact row.trans_le (Nat.mul_le_mul_right n (Nat.succ_le_of_lt pair.1.isLt))

/-- Retain the original pair as its bounded row-major position in `Fin (m * n)`. -/
@[expose] def encodePair {m n : Nat} (pair : Fin m × Fin n) : Fin (m * n) :=
  ⟨pair.1.val * n + pair.2.val, code_lt pair⟩

/-- A position in a finite product implies a positive column count. -/
theorem right_positive {m n : Nat} (index : Fin (m * n)) : 0 < n := by
  cases n with
  | zero =>
      exact (Nat.not_lt_zero _ (index.isLt.trans_le (Nat.le_of_eq (Nat.mul_zero m)))).elim
  | succ n => exact Nat.zero_lt_succ n

/-- The row recovered by division fits the original first dimension. -/
theorem left_lt {m n : Nat} (index : Fin (m * n)) : index.val / n < m := by
  apply Nat.lt_of_not_ge
  intro exceeded
  have lower : m * n ≤ n * (index.val / n) :=
    Nat.mul_comm (index.val / n) n ▸ Nat.mul_le_mul_right n exceeded
  have upper : n * (index.val / n) ≤ index.val :=
    Nat.le_trans (Nat.le_add_left (n * (index.val / n)) (index.val % n))
      (Nat.le_of_eq (Division.mod_add_div index.val n))
  exact Nat.not_le_of_gt index.isLt (Nat.le_trans lower upper)

/-- The column recovered by remainder fits the original second dimension. -/
theorem right_lt {m n : Nat} (index : Fin (m * n)) : index.val % n < n :=
  Nat.mod_lt _ (right_positive index)

/-- Read the original row coordinate of a bounded row-major position in `Fin (m * n)`. -/
@[expose] def left {m n : Nat} (index : Fin (m * n)) : Fin m := ⟨index.val / n, left_lt index⟩

/-- Read the original column coordinate of a bounded row-major position in `Fin (m * n)`. -/
@[expose] def right {m n : Nat} (index : Fin (m * n)) : Fin n := ⟨index.val % n, right_lt index⟩

/-- Decoding a retained pair restores its complete original row index. -/
theorem left_encode {m n : Nat} (pair : Fin m × Fin n) : left (encodePair pair) = pair.1 := by
  apply Fin.ext
  exact div_code pair.1.val pair.2

/-- Decoding a retained pair restores its complete original column index. -/
theorem right_encode {m n : Nat} (pair : Fin m × Fin n) : right (encodePair pair) = pair.2 := by
  apply Fin.ext
  exact mod_code pair.1.val pair.2

/-- The recovered original coordinates identify the same bounded row-major position in `Fin (m * n)`. -/
theorem encodePair_decode {m n : Nat} (index : Fin (m * n)) : encodePair (left index, right index) = index := by
  apply Fin.ext
  change index.val / n * n + index.val % n = index.val
  exact (Nat.add_comm _ _).trans
    ((congrArg (fun value => index.val % n + value) (Nat.mul_comm (index.val / n) n)).trans
      (Division.mod_add_div index.val n))

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.Fin.Cyclic

/-- The cyclic successor advances a row-major code within its row and wraps to the next row at its last slot.

Both dimensions are the original positive finite ranges. At the last slot
of the last row, the next code is the first slot of the first row.
-/
theorem cyclicSuccessor_encode {rows slots : Nat} (rowsPositive : 0 < rows) (slotsPositive : 0 < slots)
    (row : Fin rows) (slot : Fin slots) :
    Successor.cyclicSuccessor (Nat.mul_pos slotsPositive rowsPositive) (encode row slot) =
      if next : slot.val + 1 < slots then encode row ⟨slot.val + 1, next⟩
      else encode (Successor.cyclicSuccessor rowsPositive row) ⟨0, slotsPositive⟩ := by
  let widthPositive := Nat.mul_pos slotsPositive rowsPositive
  let current := encode row slot
  by_cases next : slot.val + 1 < slots
  · rw [dite_eq_left next]
    have before : current.val + 1 < slots * rows :=
      ((Nat.add_assoc _ _ _).trans_lt (Nat.add_lt_add_left next _)).trans_le
        ((Nat.mul_succ slots row.val).symm.trans_le (Nat.mul_le_mul_left slots row.isLt))
    exact (Successor.cyclicSuccessor_of_lt widthPositive current before).trans
      (Fin.ext (Nat.add_assoc _ _ _))
  · rw [dite_eq_right next]
    have last : slot.val + 1 = slots := Nat.le_antisymm slot.isLt (Nat.le_of_not_gt next)
    have cut : current.val + 1 = slots * (row.val + 1) :=
      (Nat.add_assoc _ _ _).trans ((congrArg (slots * row.val + ·) last).trans (Nat.mul_succ _ _).symm)
    by_cases nextRow : row.val + 1 < rows
    · have before : current.val + 1 < slots * rows :=
        cut.trans_lt (Nat.mul_lt_mul_of_pos_left nextRow slotsPositive)
      have advance := Successor.cyclicSuccessor_of_lt rowsPositive row nextRow
      apply Fin.ext
      exact (congrArg Fin.val (Successor.cyclicSuccessor_of_lt widthPositive current before)).trans
        (cut.trans (congrArg (fun index : Fin rows => slots * index.val + 0) advance).symm)
    · have lastRow : row.val + 1 = rows := Nat.le_antisymm row.isLt (Nat.le_of_not_gt nextRow)
      have before : ¬ current.val + 1 < slots * rows :=
        fun below => Nat.lt_irrefl _ ((cut.trans (congrArg (slots * ·) lastRow)).symm.trans_lt below)
      have wrap := Successor.cyclicSuccessor_of_not_lt rowsPositive row nextRow
      apply Fin.ext
      exact (congrArg Fin.val (Successor.cyclicSuccessor_of_not_lt widthPositive current before)).trans
        ((Nat.mul_zero slots).symm.trans (congrArg (fun index : Fin rows => slots * index.val + 0) wrap).symm)

/-- Read a cyclic successor through the exact original product-width equality. -/
theorem cast_cyclicSuccessor {before after : Nat} (same : before = after)
    (beforePositive : 0 < before) (afterPositive : 0 < after) (index : Fin before) :
    Fin.cast same (Successor.cyclicSuccessor beforePositive index) =
      Successor.cyclicSuccessor afterPositive (Fin.cast same index) := by
  cases same
  rfl

/-- Two original pair addresses at consecutive cyclic codes have the exact row-major successor relation. -/
theorem next_encode_coordinates {rows slots : Nat} (rowsPositive : 0 < rows) (slotsPositive : 0 < slots)
    (current next : Fin rows × Fin slots)
    (step : Successor.cyclicSuccessor (Nat.mul_pos slotsPositive rowsPositive) (encode current.1 current.2) =
      encode next.1 next.2) :
    next = if inside : current.2.val + 1 < slots then ⟨current.1, ⟨current.2.val + 1, inside⟩⟩
      else ⟨Successor.cyclicSuccessor rowsPositive current.1, ⟨0, slotsPositive⟩⟩ := by
  let following : Fin rows × Fin slots :=
    if inside : current.2.val + 1 < slots then (current.1, ⟨current.2.val + 1, inside⟩)
    else (Successor.cyclicSuccessor rowsPositive current.1, ⟨0, slotsPositive⟩)
  have follow : Successor.cyclicSuccessor (Nat.mul_pos slotsPositive rowsPositive) (encode current.1 current.2) =
      encode following.1 following.2 := by
    dsimp only [following]
    rw [cyclicSuccessor_encode]
    split
    · rfl
    · rfl
  have read := step.symm.trans follow
  exact Prod.ext ((first_encode slotsPositive next.1 next.2).symm.trans
      ((congrArg (first slotsPositive) read).trans (first_encode slotsPositive following.1 following.2)))
    ((second_encode slotsPositive next.1 next.2).symm.trans
      ((congrArg (second slotsPositive) read).trans (second_encode slotsPositive following.1 following.2)))

/-- Advance nested row-major addresses through an inner slot, a source, or the cyclic outer row. -/
theorem next_nested_coordinates {rounds sources slots : Nat}
    (roundsPositive : 0 < rounds) (sourcesPositive : 0 < sources) (slotsPositive : 0 < slots)
    (round nextRound : Fin rounds) (source nextSource : Fin sources) (slot nextSlot : Fin slots)
    (step : Successor.cyclicSuccessor (Nat.mul_pos slotsPositive (Nat.mul_pos sourcesPositive roundsPositive))
      (encode (encode round source) slot) = encode (encode nextRound nextSource) nextSlot) :
    if slot.val + 1 < slots then nextRound = round ∧ nextSource = source ∧ nextSlot.val = slot.val + 1
    else nextSlot.val = 0 ∧
      (if later : source.val + 1 < sources then nextRound = round ∧ nextSource = ⟨source.val + 1, later⟩
       else nextRound = Successor.cyclicSuccessor roundsPositive round ∧ nextSource.val = 0) := by
  have read := next_encode_coordinates (Nat.mul_pos sourcesPositive roundsPositive) slotsPositive
    (encode round source, slot) (encode nextRound nextSource, nextSlot) step
  by_cases inner : slot.val + 1 < slots
  · rw [ite_eq_left inner]
    have selected := read.trans (dite_eq_left inner)
    have row := congrArg Prod.fst selected
    have roundRead :=
      (first_encode sourcesPositive nextRound nextSource).symm.trans
        ((congrArg (first sourcesPositive) row).trans (first_encode sourcesPositive round source))
    have sourceRead :=
      (second_encode sourcesPositive nextRound nextSource).symm.trans
        ((congrArg (second sourcesPositive) row).trans (second_encode sourcesPositive round source))
    exact ⟨roundRead, sourceRead, congrArg (fun pair => pair.2.val) selected⟩
  · rw [ite_eq_right inner]
    have selected := read.trans (dite_eq_right inner)
    refine ⟨congrArg (fun pair => pair.2.val) selected, ?_⟩
    have fits := next_encode_coordinates roundsPositive sourcesPositive (round, source) (nextRound, nextSource)
      (congrArg Prod.fst selected).symm
    by_cases later : source.val + 1 < sources
    · rw [dite_eq_left later]
      have exactPair := fits.trans (dite_eq_left later)
      exact ⟨congrArg Prod.fst exactPair, congrArg Prod.snd exactPair⟩
    · rw [dite_eq_right later]
      have exactPair := fits.trans (dite_eq_right later)
      exact ⟨congrArg Prod.fst exactPair, congrArg (fun pair => pair.2.val) exactPair⟩

/-- One row-major successor advances through its four original slots before advancing the row.

The first three slot branches retain the same row. The final slot uses
the original row successor, including its actual last-to-first wrap at
any positive row count.
-/
private theorem cyclicSuccessor_mkDivMod_four {count : Nat} (positive : 0 < count)
    (row : Fin count) (slot : Fin 4) :
    Successor.cyclicSuccessor (Nat.mul_pos positive (by decide : 0 < 4)) (_root_.Fin.mkDivMod row slot) =
      if slot.val = 0 then _root_.Fin.mkDivMod row (1 : Fin 4)
      else if slot.val = 1 then _root_.Fin.mkDivMod row (2 : Fin 4)
      else if slot.val = 2 then _root_.Fin.mkDivMod row (3 : Fin 4)
      else _root_.Fin.mkDivMod (Successor.cyclicSuccessor positive row) (0 : Fin 4) := by
  have productPositive : 0 < count * 4 := Nat.mul_pos positive (by decide)
  have advance (following : Fin 4) (step : slot.val + 1 = following.val) :
      Successor.cyclicSuccessor productPositive (_root_.Fin.mkDivMod row slot) =
        _root_.Fin.mkDivMod row following := by
    have below : (_root_.Fin.mkDivMod row slot).val + 1 < count * 4 := by
      change 4 * row.val + slot.val + 1 < count * 4
      have rowBound := row.isLt
      have followingBound := following.isLt
      omega0
    have advanced :
        (Successor.cyclicSuccessor productPositive (_root_.Fin.mkDivMod row slot)).val =
          (_root_.Fin.mkDivMod row slot).val + 1 :=
      congrArg Fin.val
        (Successor.cyclicSuccessor_of_lt productPositive (_root_.Fin.mkDivMod row slot) below)
    apply Fin.ext
    change
      (Successor.cyclicSuccessor productPositive (_root_.Fin.mkDivMod row slot)).val =
        4 * row.val + following.val
    rewrite [advanced]
    change 4 * row.val + slot.val + 1 = 4 * row.val + following.val
    omega0
  by_cases zero : slot.val = 0
  · rewrite [ite_eq_left zero]
    exact advance 1 (by change slot.val + 1 = 1; omega0)
  · rewrite [ite_eq_right zero]
    by_cases one : slot.val = 1
    · rewrite [ite_eq_left one]
      exact advance 2 (by change slot.val + 1 = 2; omega0)
    · rewrite [ite_eq_right one]
      by_cases two : slot.val = 2
      · rewrite [ite_eq_left two]
        exact advance 3 (by change slot.val + 1 = 3; omega0)
      · rewrite [ite_eq_right two]
        have lastSlot : slot.val = 3 := by
          have bound := slot.isLt
          omega0
        by_cases rowBelow : row.val + 1 < count
        · have below : (_root_.Fin.mkDivMod row slot).val + 1 < count * 4 := by
            change 4 * row.val + slot.val + 1 < count * 4
            omega0
          have advanced :
              (Successor.cyclicSuccessor productPositive
                (_root_.Fin.mkDivMod row slot)).val = (_root_.Fin.mkDivMod row slot).val + 1 :=
            congrArg Fin.val
              (Successor.cyclicSuccessor_of_lt productPositive (_root_.Fin.mkDivMod row slot) below)
          have rowAdvanced : (Successor.cyclicSuccessor positive row).val = row.val + 1 :=
            congrArg Fin.val (Successor.cyclicSuccessor_of_lt positive row rowBelow)
          apply Fin.ext
          change
            (Successor.cyclicSuccessor productPositive (_root_.Fin.mkDivMod row slot)).val =
              4 * (Successor.cyclicSuccessor positive row).val + 0
          rewrite [advanced, rowAdvanced]
          change 4 * row.val + slot.val + 1 = 4 * (row.val + 1) + 0
          omega0
        · have rowLast : row.val + 1 = count := by
            have bound := row.isLt
            omega0
          have notBelow : ¬(_root_.Fin.mkDivMod row slot).val + 1 < count * 4 := by
            change ¬4 * row.val + slot.val + 1 < count * 4
            omega0
          have wrapped :
              (Successor.cyclicSuccessor productPositive
                (_root_.Fin.mkDivMod row slot)).val = 0 :=
            congrArg Fin.val
              (Successor.cyclicSuccessor_of_not_lt productPositive (_root_.Fin.mkDivMod row slot) notBelow)
          have rowWrapped : (Successor.cyclicSuccessor positive row).val = 0 :=
            congrArg Fin.val (Successor.cyclicSuccessor_of_not_lt positive row rowBelow)
          apply Fin.ext
          change
            (Successor.cyclicSuccessor productPositive (_root_.Fin.mkDivMod row slot)).val =
              4 * (Successor.cyclicSuccessor positive row).val + 0
          rewrite [wrapped, rowWrapped]
          rfl

/-- The original quotient/remainder split reads the same four-slot cyclic row-major successor.

Both coordinates belong to the original product index. Its three within-
row transitions and final next-row transition retain the displayed order,
including the original cyclic return at the final row.
-/
theorem split_cyclicSuccessor_four {count : Nat} (positive : 0 < count) (edge : Fin (count * 4)) :
    let row := divNat edge
    let slot := modNat edge
    (divNat (Successor.cyclicSuccessor (Nat.mul_pos positive (by decide : 0 < 4)) edge),
      modNat (Successor.cyclicSuccessor (Nat.mul_pos positive (by decide : 0 < 4)) edge)) =
      if slot.val = 0 then (row, (1 : Fin 4))
      else if slot.val = 1 then (row, (2 : Fin 4))
      else if slot.val = 2 then (row, (3 : Fin 4))
      else (Successor.cyclicSuccessor positive row, (0 : Fin 4)) := by
  have productPositive : 0 < count * 4 := Nat.mul_pos positive (by decide)
  let row := divNat edge
  let slot := modNat edge
  have retained : _root_.Fin.mkDivMod row slot = edge := mkDivMod_divNat_modNat edge
  have moved :=
    (congrArg (Successor.cyclicSuccessor productPositive) retained).symm.trans
      (cyclicSuccessor_mkDivMod_four positive row slot)
  have paired (following : Fin count × Fin 4)
      (selected : Successor.cyclicSuccessor productPositive edge =
        _root_.Fin.mkDivMod following.1 following.2) :
      (divNat (Successor.cyclicSuccessor productPositive edge),
        modNat (Successor.cyclicSuccessor productPositive edge)) = following :=
    (congrArg (fun current : Fin (count * 4) => (divNat current, modNat current)) selected).trans
      (Prod.ext (divNat_mkDivMod following.1 following.2) (modNat_mkDivMod following.1 following.2))
  change
    (divNat (Successor.cyclicSuccessor productPositive edge),
      modNat (Successor.cyclicSuccessor productPositive edge)) =
      if slot.val = 0 then (row, (1 : Fin 4))
      else if slot.val = 1 then (row, (2 : Fin 4))
      else if slot.val = 2 then (row, (3 : Fin 4))
      else (Successor.cyclicSuccessor positive row, (0 : Fin 4))
  by_cases zero : slot.val = 0
  · rewrite [ite_eq_left zero] at moved ⊢
    exact paired (row, 1) moved
  · rewrite [ite_eq_right zero] at moved ⊢
    by_cases one : slot.val = 1
    · rewrite [ite_eq_left one] at moved ⊢
      exact paired (row, 2) moved
    · rewrite [ite_eq_right one] at moved ⊢
      by_cases two : slot.val = 2
      · rewrite [ite_eq_left two] at moved ⊢
        exact paired (row, 3) moved
      · rewrite [ite_eq_right two] at moved ⊢
        exact paired (Successor.cyclicSuccessor positive row, 0) moved

end

/-- Encoding a finite pair in row-major order is injective.

For a pair in Fin m × Fin n, the natural code is the first coordinate times n plus the second coordinate. Division and
remainder recover the two coordinates whenever a pair exists. -/
public theorem pairCode_injective {m n : Nat} : Function.Injective
    (fun pair : Fin m × Fin n => pair.1.val * n + pair.2.val) := by
  intro first second equal
  have quotient := congrArg (fun value => value / n) equal
  have remainder := congrArg (fun value => value % n) equal
  have firstValues : first.1.val = second.1.val :=
    (div_code first.1.val first.2).symm.trans
      (quotient.trans (div_code second.1.val second.2))
  have secondValues : first.2.val = second.2.val :=
    (mod_code first.1.val first.2).symm.trans
      (remainder.trans (mod_code second.1.val second.2))
  exact Prod.ext (Fin.ext firstValues) (Fin.ext secondValues)

end Purelib.Data.Fin.Product.Code
