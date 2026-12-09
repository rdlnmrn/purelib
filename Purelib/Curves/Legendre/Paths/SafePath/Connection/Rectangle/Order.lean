module

import Purelib.Data.Fin
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.QuotientFreeOmega

/-! # Ordered cell exchanges for a rectangular Legendre transport grid -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Data.Fin.Product

variable {columns rows : Nat}

/-- The horizontal position on a route, with one vertical step at the displayed pivot. -/
private def turnColumn (columns row pivot time : Nat) : Nat :=
  if time ≤ row + pivot then time - row else min (time - (row + 1)) columns

/-- The horizontal position stays within the displayed number of columns. -/
private theorem turnColumn_le {row pivot time : Nat} (pivotBound : pivot ≤ columns) :
    turnColumn columns row pivot time ≤ columns := by
  unfold turnColumn
  by_cases before : time ≤ row + pivot
  · rewrite [ite_eq_left before]
    omega0
  · rewrite [ite_eq_right before]
    exact Nat.min_le_right _ _

/-- The horizontal position never exceeds the original time index. -/
private theorem turnColumn_le_time (columns row pivot time : Nat) :
    turnColumn columns row pivot time ≤ time := by
  unfold turnColumn
  by_cases before : time ≤ row + pivot
  · rewrite [ite_eq_left before]
    exact Nat.sub_le _ _
  · rewrite [ite_eq_right before]
    exact (Nat.min_le_left _ _).trans (Nat.sub_le _ _)

/-- The path with all rows before the displayed row completed and one vertical step at its pivot. -/
private def turn (row pivot : Nat) (rowBound : row ≤ rows) (pivotBound : pivot ≤ columns)
    (lastPivot : row = rows → pivot = columns) (time : Fin (columns + rows + 1)) :
    Fin (columns + 1) × Fin (rows + 1) :=
  let horizontal := turnColumn columns row pivot time.val
  ⟨⟨horizontal, Nat.lt_succ_of_le (turnColumn_le pivotBound)⟩,
    ⟨time.val - horizontal, by
      have timeBound := Nat.le_of_lt_succ time.isLt
      apply Nat.lt_succ_of_le
      by_cases rowRoom : row < rows
      · unfold horizontal turnColumn
        by_cases before : time.val ≤ row + pivot
        · rewrite [ite_eq_left before]
          omega0
        · rewrite [ite_eq_right before]
          by_cases cap : time.val - (row + 1) ≤ columns
          · rewrite [Nat.min_eq_left cap]
            omega0
          · rewrite [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge cap))]
            omega0
      · have final : row = rows := by omega0
        unfold horizontal turnColumn
        rewrite [ite_eq_left (by rewrite [final, lastPivot final]; omega0 : time.val ≤ row + pivot)]
        omega0⟩⟩

/-- An exact row-major position determines the same original row and reverse column. -/
private theorem slot_eq (slot : Fin (rows * columns)) :
    (Code.left slot).val * columns + (Code.right slot).val = slot.val :=
  congrArg Fin.val (Code.encodePair_decode slot)

/-- Each exchange retains its original lower row index. -/
def swapRow (slot : Fin (rows * columns)) : Fin rows := Code.left slot

/-- Each exchange retains its original left column index, visited from right to left within a row. -/
def swapColumn (slot : Fin (rows * columns)) : Fin columns :=
  ⟨columns - 1 - (Code.right slot).val, by
    have bound := (Code.right slot).isLt
    omega0⟩

/-- The two exchanged steps start after the original lower row and left column have been reached. -/
def swapStart (slot : Fin (rows * columns)) : Nat := (swapRow slot).val + (swapColumn slot).val

/-- Both local steps lie in the original route's step sequence. -/
theorem swapStart_bound (slot : Fin (rows * columns)) : swapStart slot + 2 ≤ columns + rows := by
  have row := (swapRow slot).isLt
  have column := (swapColumn slot).isLt
  unfold swapStart
  omega0

/-- Read the exact position of an original cell in the right-to-left, row-by-row sweep. -/
def swapSlot (row : Fin rows) (column : Fin columns) : Fin (rows * columns) :=
  Code.encodePair (row, ⟨columns - 1 - column.val, by
    have bound := column.isLt
    omega0⟩)

/-- Every original rectangular cell occurs at its original row and reverse-column address. -/
theorem swap_indices (row : Fin rows) (column : Fin columns) :
    swapRow (swapSlot row column) = row ∧ swapColumn (swapSlot row column) = column := by
  refine ⟨Code.left_encode _, Fin.ext ?_⟩
  unfold swapSlot
  change columns - 1 - (Code.right (Code.encodePair (row, ⟨columns - 1 - column.val, _⟩))).val = column.val
  rewrite [Code.right_encode]
  have bound := column.isLt
  change columns - 1 - (columns - 1 - column.val) = column.val
  omega0

/-- The retained row and original left column recover the same exchange slot. -/
theorem swapSlot_indices (slot : Fin (rows * columns)) : swapSlot (swapRow slot) (swapColumn slot) = slot := by
  have offset : (⟨columns - 1 - (swapColumn slot).val, by
      have bound := (swapColumn slot).isLt
      omega0⟩ : Fin columns) = Code.right slot := by
    apply Fin.ext
    change columns - 1 - (columns - 1 - (Code.right slot).val) = (Code.right slot).val
    have bound := (Code.right slot).isLt
    omega0
  exact (congrArg (fun column => Code.encodePair (Code.left slot, column)) offset).trans (Code.encodePair_decode slot)

/-- The exact finite sequence has one route before the first exchange and one after each original cell.

At each row it moves the next vertical step past each horizontal step from
right to left. Every route visits the same retained rectangular grid.
-/
def route (progress : Fin (rows * columns + 1))
    (time : Fin (columns + rows + 1)) : Fin (columns + 1) × Fin (rows + 1) :=
  Data.Fin.lastCases (turn rows columns (Nat.le_refl _) (Nat.le_refl _) (fun _ => rfl) time)
    (fun slot : Fin (rows * columns) =>
      turn (swapRow slot).val (columns - (Code.right slot).val)
        (Nat.le_of_lt (swapRow slot).isLt) (Nat.sub_le _ _)
        (fun equal => False.elim (Nat.ne_of_lt (swapRow slot).isLt equal)) time) progress

/-- The current route reads the exact original cell's row and the pivot one column to its right. -/
private theorem route_before (slot : Fin (rows * columns))
    (time : Fin (columns + rows + 1)) :
    (route slot.castSucc time).1.val =
      turnColumn columns (swapRow slot).val ((swapColumn slot).val + 1) time.val := by
  unfold route
  rewrite [Data.Fin.lastCases_castSucc]
  change turnColumn columns (swapRow slot).val (columns - (Code.right slot).val) time.val = _
  have bound := (Code.right slot).isLt
  have pivot : columns - (Code.right slot).val = (swapColumn slot).val + 1 := by
    change columns - (Code.right slot).val = columns - 1 - (Code.right slot).val + 1
    omega0
  rw [pivot]

/-- The first pivot in a row and the last pivot in the preceding row trace the same original points. -/
private theorem turnColumn_nextRow (row time : Nat) :
    turnColumn columns (row + 1) columns time = turnColumn columns row 0 time := by
  unfold turnColumn
  by_cases first : time ≤ row
  · have next : time ≤ row + 1 + columns := by omega0
    rewrite [ite_eq_left next, ite_eq_left (by omega0 : time ≤ row + 0)]
    omega0
  · rewrite [ite_eq_right (by omega0 : ¬ time ≤ row + 0)]
    by_cases next : time ≤ row + 1 + columns
    · rw [ite_eq_left next, Nat.min_eq_left (by omega0 : time - (row + 1) ≤ columns)]
    · rw [ite_eq_right next, Nat.min_eq_right (by omega0 : columns ≤ time - (row + 1 + 1)),
        Nat.min_eq_right (by omega0 : columns ≤ time - (row + 1))]

/-- The final route takes the vertical steps first. -/
theorem route_last (time : Fin (columns + rows + 1)) :
    (route (Fin.last (rows * columns)) time).1.val = time.val - rows := by
  unfold route
  rewrite [Data.Fin.lastCases_last]
  change turnColumn columns rows columns time.val = _
  unfold turnColumn
  have bound := Nat.le_of_lt_succ time.isLt
  rw [ite_eq_left (by omega0 : time.val ≤ rows + columns)]

/-- Natural coordinates add to the original visit index on every route. -/
theorem route_row (progress : Fin (rows * columns + 1))
    (time : Fin (columns + rows + 1)) :
    (route progress time).2.val = time.val - (route progress time).1.val := by
  apply Data.Fin.lastCases_induction (motive := fun index =>
    (route index time).2.val = time.val - (route index time).1.val) _ _ progress
  · unfold route
    rewrite [Data.Fin.lastCases_last]
    rfl
  · intro slot
    unfold route
    rewrite [Data.Fin.lastCases_castSucc]
    rfl

/-- The route immediately after an exchange has the exact same row with the pivot one column earlier. -/
private theorem route_after (slot : Fin (rows * columns))
    (time : Fin (columns + rows + 1)) :
    (route slot.succ time).1.val =
      turnColumn columns (swapRow slot).val (swapColumn slot).val time.val := by
  let row := swapRow slot
  let offset := Code.right slot
  have positive := Code.right_positive slot
  have code : row.val * columns + offset.val = slot.val := slot_eq slot
  by_cases wraps : offset.val + 1 = columns
  · have newCode : slot.val + 1 = (row.val + 1) * columns := by
      calc
        _ = row.val * columns + (offset.val + 1) :=
          (congrArg (· + 1) code).symm.trans (Nat.add_assoc _ _ _)
        _ = row.val * columns + columns := congrArg (row.val * columns + ·) wraps
        _ = _ := (Nat.succ_mul row.val columns).symm
    by_cases last : row.val + 1 = rows
    · have atLast : slot.succ = Fin.last (rows * columns) := Fin.ext (newCode.trans
          (congrArg (fun cur => cur * columns) last))
      rewrite [atLast, route_last]
      have limit := Nat.le_of_lt_succ time.isLt
      have pivot : (swapColumn slot).val = 0 := by
        change columns - 1 - offset.val = 0
        omega0
      have target := turnColumn_nextRow (columns := columns) row.val time.val
      rewrite [last] at target
      unfold turnColumn at target
      rewrite [ite_eq_left (by omega0 : time.val ≤ rows + columns)] at target
      exact pivot ▸ target
    · have nextRow : row.val + 1 < rows := by
        have rowBound := row.isLt
        omega0
      let next : Fin (rows * columns) :=
        Code.encodePair (⟨row.val + 1, nextRow⟩, (⟨0, positive⟩ : Fin columns))
      have atNext : slot.succ = next.castSucc := Fin.ext
        (newCode.trans (Nat.add_zero ((row.val + 1) * columns)).symm)
      rewrite [atNext, route_before]
      have nextRow_eq : swapRow next = ⟨row.val + 1, nextRow⟩ := Code.left_encode _
      have nextColumn : (swapColumn next).val = columns - 1 := by
        change columns - 1 - (Code.right next).val = _
        unfold next
        rewrite [Code.right_encode]
        exact Nat.sub_zero _
      have pivot : (swapColumn slot).val = 0 := by
        change columns - 1 - offset.val = 0
        omega0
      rewrite [nextRow_eq, nextColumn, pivot]
      have fullPivot : columns - 1 + 1 = columns := by omega0
      rewrite [fullPivot]
      exact turnColumn_nextRow _ _
  · have nextOffset : offset.val + 1 < columns := by
      have offsetBound := offset.isLt
      omega0
    let next : Fin (rows * columns) := Code.encodePair (row, ⟨offset.val + 1, nextOffset⟩)
    have atNext : slot.succ = next.castSucc := Fin.ext
      ((congrArg (· + 1) code).symm.trans (Nat.add_assoc _ _ _))
    rewrite [atNext, route_before]
    have nextRow_eq : swapRow next = row := Code.left_encode _
    have nextColumn : (swapColumn next).val = columns - 1 - (offset.val + 1) := by
      change columns - 1 - (Code.right next).val = _
      unfold next
      rw [Code.right_encode]
    rewrite [nextRow_eq, nextColumn]
    change turnColumn columns row.val (columns - 1 - (offset.val + 1) + 1) time.val =
      turnColumn columns row.val (columns - 1 - offset.val) time.val
    have pivot : columns - 1 - (offset.val + 1) + 1 = columns - 1 - offset.val := by omega0
    rw [pivot]

/-- Only the original exchanged middle vertex can change between successive routes. -/
theorem route_same (slot : Fin (rows * columns))
    (time : Fin (columns + rows + 1)) (outside : time.val ≠ swapStart slot + 1) :
    route slot.castSucc time = route slot.succ time := by
  have sameColumn : (route slot.castSucc time).1.val =
      (route slot.succ time).1.val := by
    rewrite [route_before, route_after]
    unfold turnColumn
    let row := (swapRow slot).val
    let pivot := (swapColumn slot).val
    change (if time.val ≤ row + (pivot + 1) then time.val - row else min (time.val - (row + 1)) columns) =
      (if time.val ≤ row + pivot then time.val - row else min (time.val - (row + 1)) columns)
    change time.val ≠ row + pivot + 1 at outside
    by_cases before : time.val ≤ row + pivot
    · rw [ite_eq_left before, ite_eq_left (by omega0 : time.val ≤ row + (pivot + 1))]
    · rw [ite_eq_right before, ite_eq_right (by omega0 : ¬ time.val ≤ row + (pivot + 1))]
  apply Prod.ext (Fin.ext sameColumn)
  apply Fin.ext
  rw [route_row, route_row, sameColumn]

/-- The canonical first route takes the horizontal steps before the vertical steps. -/
theorem route_first (positive : 0 < columns) (rowsPositive : 0 < rows)
    (time : Fin (columns + rows + 1)) :
    (route 0 time).1.val = min time.val columns := by
  let slot : Fin (rows * columns) := Code.encodePair (⟨0, rowsPositive⟩, ⟨0, positive⟩)
  have atZero : (0 : Fin (rows * columns + 1)) = slot.castSucc := by
    apply Fin.ext
    change 0 = 0 * columns + 0
    rw [Nat.zero_mul]
  rewrite [atZero, route_before]
  have row : swapRow slot = ⟨0, rowsPositive⟩ := Code.left_encode _
  have column : (swapColumn slot).val + 1 = columns := by
    change columns - 1 - (Code.right slot).val + 1 = columns
    unfold slot
    rewrite [Code.right_encode]
    change columns - 1 - 0 + 1 = columns
    omega0
  rewrite [row, column]
  change turnColumn columns 0 columns time.val = _
  unfold turnColumn
  by_cases before : time.val ≤ columns
  · rw [ite_eq_left (by omega0 : time.val ≤ 0 + columns), Nat.sub_zero, Nat.min_eq_left before]
  · rw [ite_eq_right (by omega0 : ¬ time.val ≤ 0 + columns),
      Nat.min_eq_right (by omega0 : columns ≤ time.val - (0 + 1)),
      Nat.min_eq_right (by omega0 : columns ≤ time.val)]

/-- Each next horizontal coordinate is unchanged or increases by exactly one. -/
private theorem turnColumn_step {row pivot time : Nat} (pivotBound : pivot ≤ columns) :
    turnColumn columns row pivot (time + 1) = turnColumn columns row pivot time + 1 ∨
      turnColumn columns row pivot (time + 1) = turnColumn columns row pivot time := by
  unfold turnColumn
  by_cases before : time < row + pivot
  · rewrite [ite_eq_left (by omega0 : time ≤ row + pivot), ite_eq_left (by omega0 : time + 1 ≤ row + pivot)]
    by_cases started : row ≤ time
    · exact Or.inl (by omega0)
    · exact Or.inr (by omega0)
  · by_cases middle : time = row + pivot
    · rewrite [ite_eq_left (by omega0 : time ≤ row + pivot), ite_eq_right (by omega0 : ¬ time + 1 ≤ row + pivot)]
      rewrite [Nat.min_eq_left (by omega0 : time + 1 - (row + 1) ≤ columns)]
      exact Or.inr (by omega0)
    · rewrite [ite_eq_right (by omega0 : ¬ time ≤ row + pivot), ite_eq_right (by omega0 : ¬ time + 1 ≤ row + pivot)]
      by_cases room : time + 1 - (row + 1) ≤ columns
      · rewrite [Nat.min_eq_left room, Nat.min_eq_left (by omega0 : time - (row + 1) ≤ columns)]
        exact Or.inl (by omega0)
      · rewrite [Nat.min_eq_right (by omega0 : columns ≤ time + 1 - (row + 1)),
          Nat.min_eq_right (by omega0 : columns ≤ time - (row + 1))]
        exact Or.inr rfl

/-- The horizontal coordinate is bounded by the elapsed step count on the same route. -/
private theorem route_column_le_time (progress : Fin (rows * columns + 1))
    (time : Fin (columns + rows + 1)) : (route progress time).1.val ≤ time.val := by
  apply Data.Fin.lastCases_induction (motive := fun index =>
    (route index time).1.val ≤ time.val) _ _ progress
  · unfold route
    rewrite [Data.Fin.lastCases_last]
    exact turnColumn_le_time _ _ _ _
  · intro slot
    unfold route
    rewrite [Data.Fin.lastCases_castSucc]
    exact turnColumn_le_time _ _ _ _

/-- Every intermediate route begins at the original lower-left index. -/
theorem route_start (progress : Fin (rows * columns + 1)) :
    route progress (0 : Fin (columns + rows + 1)) = (0, 0) := by
  have column : (route progress (0 : Fin (columns + rows + 1))).1.val = 0 :=
    Nat.le_antisymm (route_column_le_time progress 0) (Nat.zero_le _)
  refine Prod.ext (Fin.ext column) (Fin.ext ?_)
  rewrite [route_row, column]
  rfl

/-- Every intermediate route ends at the original upper-right index. -/
theorem route_finish (progress : Fin (rows * columns + 1)) :
    route progress (Fin.last (columns + rows)) = (Fin.last columns, Fin.last rows) := by
  let last := Fin.last (columns + rows)
  have column : (route progress last).1.val = columns := by
    have xBound := (route progress last).1.isLt
    have yBound := (route progress last).2.isLt
    have row := route_row progress last
    change (route progress last).2.val = columns + rows - (route progress last).1.val at row
    omega0
  refine Prod.ext (Fin.ext column) (Fin.ext ?_)
  change (route progress last).2.val = rows
  rewrite [route_row, column]
  change columns + rows - columns = rows
  omega0

/-- Each retained route step follows exactly one oriented horizontal or vertical grid edge. -/
theorem route_step (progress : Fin (rows * columns + 1))
    (step : Fin (columns + rows)) :
    let first := route progress step.castSucc
    let last := route progress step.succ
    (last.1.val = first.1.val + 1 ∧ last.2 = first.2) ∨
      (last.1 = first.1 ∧ last.2.val = first.2.val + 1) := by
  intro first last
  have stepColumn : last.1.val = first.1.val + 1 ∨ last.1.val = first.1.val := by
    change (route progress step.succ).1.val = (route progress step.castSucc).1.val + 1 ∨
      (route progress step.succ).1.val = (route progress step.castSucc).1.val
    apply Data.Fin.lastCases_induction (motive := fun index =>
      (route index step.succ).1.val = (route index step.castSucc).1.val + 1 ∨
      (route index step.succ).1.val = (route index step.castSucc).1.val) _ _ progress
    · unfold route
      rewrite [Data.Fin.lastCases_last, Data.Fin.lastCases_last]
      exact turnColumn_step (Nat.le_refl columns)
    · intro slot
      unfold route
      rewrite [Data.Fin.lastCases_castSucc, Data.Fin.lastCases_castSucc]
      exact turnColumn_step (Nat.sub_le _ _)
  have firstRow : first.2.val = step.val - first.1.val := route_row progress step.castSucc
  have lastRow : last.2.val = step.val + 1 - last.1.val := route_row progress step.succ
  have elapsed : first.1.val ≤ step.val := route_column_le_time progress step.castSucc
  cases stepColumn with
  | inl horizontal => exact Or.inl ⟨horizontal, Fin.ext (by omega0)⟩
  | inr vertical => exact Or.inr ⟨Fin.ext vertical, by omega0⟩

/-- The displayed time and column determine both retained coordinates of that same vertex. -/
private theorem route_reads (progress : Fin (rows * columns + 1))
    (time : Fin (columns + rows + 1)) {column row : Nat}
    (read : (route progress time).1.val = column) (timeEq : time.val = column + row) :
    (route progress time).1.val = column ∧ (route progress time).2.val = row := by
  refine ⟨read, ?_⟩
  rw [route_row, read, timeEq]
  omega0

/-- Both orders start at the same original lower-left vertex of the exchanged cell. -/
theorem route_exchange_start (slot : Fin (rows * columns)) :
    let time : Fin (columns + rows + 1) := ⟨swapStart slot, by
      have bound := swapStart_bound slot
      omega0⟩
    (route slot.castSucc time).1.val = (swapColumn slot).val ∧
      (route slot.castSucc time).2.val = (swapRow slot).val := by
  intro time
  apply route_reads
  · rewrite [route_before]
    let row := (swapRow slot).val
    let column := (swapColumn slot).val
    change turnColumn columns row (column + 1) (row + column) = column
    unfold turnColumn
    rewrite [ite_eq_left (by omega0 : row + column ≤ row + (column + 1))]
    omega0
  · exact Nat.add_comm _ _

/-- The original middle vertex before the swap is the lower-right corner. -/
theorem route_exchange_horizontal (slot : Fin (rows * columns)) :
    let time : Fin (columns + rows + 1) := ⟨swapStart slot + 1, by
      have bound := swapStart_bound slot
      omega0⟩
    (route slot.castSucc time).1.val = (swapColumn slot).val + 1 ∧
      (route slot.castSucc time).2.val = (swapRow slot).val := by
  intro time
  apply route_reads
  · rewrite [route_before]
    let row := (swapRow slot).val
    let column := (swapColumn slot).val
    change turnColumn columns row (column + 1) (row + column + 1) = column + 1
    unfold turnColumn
    rewrite [ite_eq_left (by omega0 : row + column + 1 ≤ row + (column + 1))]
    omega0
  · change (swapRow slot).val + (swapColumn slot).val + 1 = _
    omega0

/-- The original middle vertex after the swap is the upper-left corner. -/
theorem route_exchange_vertical (slot : Fin (rows * columns)) :
    let time : Fin (columns + rows + 1) := ⟨swapStart slot + 1, by
      have bound := swapStart_bound slot
      omega0⟩
    (route slot.succ time).1.val = (swapColumn slot).val ∧
      (route slot.succ time).2.val = (swapRow slot).val + 1 := by
  intro time
  apply route_reads
  · rewrite [route_after]
    let row := (swapRow slot).val
    let column := (swapColumn slot).val
    have bound : column < columns := (swapColumn slot).isLt
    change turnColumn columns row column (row + column + 1) = column
    unfold turnColumn
    rewrite [ite_eq_right (by omega0 : ¬ row + column + 1 ≤ row + column),
      Nat.min_eq_left (by omega0 : row + column + 1 - (row + 1) ≤ columns)]
    omega0
  · change (swapRow slot).val + (swapColumn slot).val + 1 = _
    omega0

/-- Both orders finish at the same original upper-right vertex of the exchanged cell. -/
theorem route_exchange_finish (slot : Fin (rows * columns)) :
    let time : Fin (columns + rows + 1) := ⟨swapStart slot + 2, by
      have bound := swapStart_bound slot
      omega0⟩
    (route slot.succ time).1.val = (swapColumn slot).val + 1 ∧
      (route slot.succ time).2.val = (swapRow slot).val + 1 := by
  intro time
  apply route_reads
  · rewrite [route_after]
    let row := (swapRow slot).val
    let column := (swapColumn slot).val
    have bound : column < columns := (swapColumn slot).isLt
    change turnColumn columns row column (row + column + 2) = column + 1
    unfold turnColumn
    rewrite [ite_eq_right (by omega0 : ¬ row + column + 2 ≤ row + column),
      Nat.min_eq_left (by omega0 : row + column + 2 - (row + 1) ≤ columns)]
    omega0
  · change (swapRow slot).val + (swapColumn slot).val + 2 = _
    omega0

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
