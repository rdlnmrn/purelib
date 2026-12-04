module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Geometry.Rational.Box.Refinement

/-! # Direct selection of an original dyadic rectangle by its rational focus -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.Fin (block)
open Purelib.Geometry.Rational.Box (refines_refl)

set_option genInjectivity false in
/-- One original dyadic occurrence containing the supplied rational focus.

The retained box and bounded ordinal use the original quadrant order.
Their equality keeps the exact full-grid geometry available to clients
without materializing any of the unselected occurrences.
-/
public structure Focused (root : Box) (point : Gaussian) (depth : Nat) where
  /-- The exact bounded occurrence in the original complete dyadic grid. -/
  index : Fin (cells depth root).length
  /-- The selected original rectangle, computed directly from its path. -/
  box : Box
  /-- The fast rectangle is the exact original grid lookup at that occurrence. -/
  box_eq : box = (cells depth root).get index
  /-- The same original focus lies in the selected rectangle. -/
  inside : box.Contains point
  /-- The selected rectangle refines the original parent. -/
  refines : box.Refines root

/-- Follow one actual quadrant per round, keeping its exact original dyadic ordinal. -/
public def Focused.build (point : Gaussian) : (depth : Nat) → (root : Box) → root.Contains point →
    Focused root point depth
  | 0, root, inside => ⟨⟨0, Nat.zero_lt_succ _⟩, root, rfl, inside, refines_refl root⟩
  | depth + 1, root, inside =>
    let horizontal := highHalf root.xLower root.xUpper point.re
    let vertical := highHalf root.yLower root.yUpper point.im
    let quadrant : Fin 4 := ⟨(if vertical then 2 else 0) + (if horizontal then 1 else 0), by
      cases horizontal <;> cases vertical <;> decide⟩
    let childBox := child root horizontal vertical
    let retained := build point depth childBox (child_contains inside)
    let subIndex := Fin.cast (cells_length depth childBox) retained.index
    have bound : quadrant.val * 4 ^ depth + retained.index.val < (cells (depth + 1) root).length := by
      have paid := (block quadrant subIndex).isLt
      change quadrant.val * 4 ^ depth + retained.index.val < 4 * 4 ^ depth at paid
      have size : (cells (depth + 1) root).length = 4 * 4 ^ depth := by
        rw [cells_length, pow_succ, Nat.mul_comm (4 ^ depth) 4]
      exact paid.trans_eq size.symm
    let index : Fin (cells (depth + 1) root).length :=
      ⟨quadrant.val * 4 ^ depth + retained.index.val, bound⟩
    have original : (cells (depth + 1) root).get index = (cells depth childBox).get retained.index :=
      cells_child_readback depth root horizontal vertical retained.index.val subIndex.isLt bound
    ⟨index, retained.box, retained.box_eq.trans original.symm, retained.inside,
      retained.refines.trans (child_refines root horizontal vertical)⟩

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
