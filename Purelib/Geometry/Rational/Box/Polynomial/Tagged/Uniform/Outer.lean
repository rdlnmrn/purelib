module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Approximation.Rational.Grid.Unit
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.NatCast
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! # Original outer-row uniform-mesh samples -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian.Basic (Canonical)

/-- An upper-half dyadic index becomes a bounded index after removing the lower half. -/
theorem upperIndexBound (depth : Nat) (index : Fin (2 ^ (depth + 1))) :
    index.val - 2 ^ depth < 2 ^ depth := by
  have bound : index.val < 2 ^ depth * 2 := calc
    index.val < 2 ^ (depth + 1) := index.isLt
    _ = 2 ^ depth * 2 := Nat.pow_succ 2 depth
  omega

/-- Select an original right-edge leaf according to its vertical dyadic index.

Every recursive step follows the original right subtree and then the lower or
upper subtree, retaining the source and original anchor tag at the selected leaf.
-/
@[expose] def outerSample : (box : Box) → (depth : Nat) → Fin (2 ^ depth) →
    (source : Canonical → Rational) → Sample source
  | box, 0, _, source => ⟨box, ⟨box.anchor, box.contains_anchor⟩,
      Box.Content.boxContent box, rfl, source box.anchor, rfl⟩
  | box, depth + 1, index, source =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let right := box.verticalRight x hx
      if lower : index.val < 2 ^ depth then
        outerSample (right.horizontalLower y hy) depth ⟨index.val, lower⟩ source
      else
        outerSample (right.horizontalUpper y hy) depth
          ⟨index.val - 2 ^ depth, upperIndexBound depth index⟩ source

/-- The selected leaf retains the parent box's upper horizontal endpoint. -/
theorem outerSample_xUpper (box : Box) (depth : Nat) (index : Fin (2 ^ depth))
    (source : Canonical → Rational) : (outerSample box depth index source).box.xUpper = box.xUpper := by
  induction depth generalizing box with
  | zero => rfl
  | succ depth ih =>
      dsimp only [outerSample]
      split
      · exact ih _ _
      · exact ih _ _

/-- The selected sample occurs in the original uniform tree's chronological sample list. -/
theorem outerSample_mem (box : Box) (depth : Nat) (index : Fin (2 ^ depth))
    (source : Canonical → Rational) : outerSample box depth index source ∈ (uniform box depth).samples source := by
  induction depth generalizing box with
  | zero => exact List.mem_cons_self
  | succ depth ih =>
      dsimp only [outerSample]
      split
      · apply List.mem_append_right
        apply List.mem_append_left
        exact ih _ _
      · apply List.mem_append_right
        apply List.mem_append_right
        exact ih _ _

/-- The original vertical endpoints, scaled by the dyadic subdivision count.

The two equations express the selected leaf endpoints as affine combinations
of the parent endpoints at the original bounded index and its successor.
The induction follows the actual midpoint children of the uniform tree.
-/
theorem outerSample_vertical_scaled (box : Box) (depth : Nat) (index : Fin (2 ^ depth))
    (source : Canonical → Rational) :
    let leaf := (outerSample box depth index source).box
    leaf.yLower * ((2 ^ depth : Nat) : Rational) =
      box.yLower * ((2 ^ depth : Nat) : Rational) +
        (box.yUpper - box.yLower) * (index.val : Rational) ∧
    leaf.yUpper * ((2 ^ depth : Nat) : Rational) =
      box.yLower * ((2 ^ depth : Nat) : Rational) +
        (box.yUpper - box.yLower) * ((index.val + 1 : Nat) : Rational) := by
  induction depth generalizing box with
  | zero =>
      have zero : index.val = 0 := by have h := index.isLt; omega
      simp only [outerSample, Nat.pow_zero, zero, Nat.zero_add, Nat.cast_one, Nat.cast_zero]
      constructor <;> ring1
  | succ depth ih =>
      let n := 2 ^ depth
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let right := box.verticalRight x hx
      have mid : y * 2 = box.yLower + box.yUpper := by
        change ((box.yLower + box.yUpper) / 2) * 2 = _
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      have upperMid : box.yUpper = y * 2 - box.yLower := by
        rw [mid]
        ring1
      have denominator : (((2 ^ (depth + 1) : Nat) : Rational)) = (n : Rational) * 2 := by
        rw [Nat.pow_succ, Purelib.Algebra.NatCast.mul]
        rfl
      dsimp only [outerSample]
      split
      · rename_i lower
        have childBounds := ih (right.horizontalLower y hy) ⟨index.val, lower⟩
        change (outerSample (right.horizontalLower y hy) depth ⟨index.val, lower⟩ source).box.yLower *
          (n : Rational) = box.yLower * n + (y - box.yLower) * index.val ∧
          (outerSample (right.horizontalLower y hy) depth ⟨index.val, lower⟩ source).box.yUpper *
          (n : Rational) = box.yLower * n + (y - box.yLower) * ((index.val + 1 : Nat) : Rational) at childBounds
        rw [denominator]
        constructor
        · calc
            _ = (_ * (n : Rational)) * 2 := by ring1
            _ = (box.yLower * n + (y - box.yLower) * index.val) * 2 := congrArg (· * 2) childBounds.1
            _ = _ := by rw [upperMid]; ring1
        · calc
            _ = (_ * (n : Rational)) * 2 := by ring1
            _ = (box.yLower * n + (y - box.yLower) * ((index.val + 1 : Nat) : Rational)) * 2 :=
              congrArg (· * 2) childBounds.2
            _ = _ := by rw [upperMid]; ring1
      · rename_i upper
        let j : Fin (2 ^ depth) := ⟨index.val - 2 ^ depth, upperIndexBound depth index⟩
        have childBounds := ih (right.horizontalUpper y hy) j
        change (outerSample (right.horizontalUpper y hy) depth j source).box.yLower *
          (n : Rational) = y * n + (box.yUpper - y) * (j.val : Rational) ∧
          (outerSample (right.horizontalUpper y hy) depth j source).box.yUpper *
          (n : Rational) = y * n + (box.yUpper - y) * ((j.val + 1 : Nat) : Rational) at childBounds
        have below : n ≤ index.val := Nat.le_of_not_gt upper
        have castJ : (j.val : Rational) = (index.val : Rational) - n :=
          Purelib.Algebra.NatCast.sub below
        have castSucc : ((j.val + 1 : Nat) : Rational) = ((index.val + 1 : Nat) : Rational) - n := by
          rw [Purelib.Algebra.NatCast.add, castJ, Purelib.Algebra.NatCast.add]
          ring1
        rw [denominator]
        constructor
        · calc
            _ = (_ * (n : Rational)) * 2 := by ring1
            _ = (y * n + (box.yUpper - y) * (j.val : Rational)) * 2 := congrArg (· * 2) childBounds.1
            _ = _ := by rw [castJ, upperMid]; ring1
        · calc
            _ = (_ * (n : Rational)) * 2 := by ring1
            _ = (y * n + (box.yUpper - y) * ((j.val + 1 : Nat) : Rational)) * 2 :=
              congrArg (· * 2) childBounds.2
            _ = _ := by rw [castSucc, upperMid]; ring1

/-- The selected unit-box leaf has exactly the two original dyadic grid endpoints.

The proof compares the retained midpoint children after multiplying by the
positive subdivision count. The first and last grid nodes are included.
-/
theorem outerSample_unit_vertical (depth : Nat) (index : Fin (2 ^ depth))
    (source : Canonical → Rational) :
    (outerSample Box.unit depth index source).box.yLower = Grid.Unit.node (2 ^ depth) index.castSucc ∧
    (outerSample Box.unit depth index source).box.yUpper = Grid.Unit.node (2 ^ depth) index.succ := by
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide : 0 < 2)
  have nonzero : (((2 ^ depth : Nat) : Rational)) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  have bounds := outerSample_vertical_scaled Box.unit depth index source
  constructor
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (0 : Rational) * ((2 ^ depth : Nat) : Rational) + (1 - 0) * (index.val : Rational) := bounds.1
      _ = (index.val : Rational) := by ring1
      _ = _ := (Grid.Unit.node_scaled positive index.castSucc).symm
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (0 : Rational) * ((2 ^ depth : Nat) : Rational) +
          (1 - 0) * ((index.val + 1 : Nat) : Rational) := bounds.2
      _ = ((index.val + 1 : Nat) : Rational) := by ring1
      _ = _ := (Grid.Unit.node_scaled positive index.succ).symm

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
