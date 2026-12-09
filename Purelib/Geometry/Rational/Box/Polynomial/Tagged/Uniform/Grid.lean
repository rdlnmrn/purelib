module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Outer
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
public import Purelib.Data.Fin.Product.Code
import Purelib.Algebra.NatCast
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! # Original uniform-mesh sample grid endpoints -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational

/-- Both endpoints, multiplied by the subdivision count, have affine index formulas. -/
private def Scaled (a b l u : Rational) (n k : Nat) : Prop :=
  l * (n : Rational) = a * n + (b - a) * k ∧
  u * (n : Rational) = a * n + (b - a) * ((k + 1 : Nat) : Rational)

/-- A lower midpoint child lifts its scaled endpoints to the lower index half. -/
private theorem scaled_lower (a b m l u : Rational) (n k : Nat)
    (mid : m * 2 = a + b) (h : Scaled a m l u n k) :
    Scaled a b l u (n * 2) k := by
  have b_eq : b = m * 2 - a := by rw [mid]; ring1
  rcases h with ⟨hl, hu⟩
  constructor
  · rw [Purelib.Algebra.NatCast.mul]
    calc
      _ = (l * (n : Rational)) * 2 := by ring1
      _ = (a * n + (m - a) * k) * 2 := congrArg (· * 2) hl
      _ = _ := by rw [b_eq]; ring1
  · rw [Purelib.Algebra.NatCast.mul]
    calc
      _ = (u * (n : Rational)) * 2 := by ring1
      _ = (a * n + (m - a) * ((k + 1 : Nat) : Rational)) * 2 := congrArg (· * 2) hu
      _ = _ := by rw [b_eq]; ring1

/-- An upper midpoint child lifts its scaled endpoints to the upper index half. -/
private theorem scaled_upper (a b m l u : Rational) (n k : Nat)
    (mid : m * 2 = a + b) (h : Scaled m b l u n k) :
    Scaled a b l u (n * 2) (n + k) := by
  have b_eq : b = m * 2 - a := by rw [mid]; ring1
  rcases h with ⟨hl, hu⟩
  constructor
  · rw [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.add]
    calc
      _ = (l * (n : Rational)) * 2 := by ring1
      _ = (m * n + (b - m) * k) * 2 := congrArg (· * 2) hl
      _ = _ := by rw [b_eq]; ring1
  · rw [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.add,
      Purelib.Algebra.NatCast.add]
    calc
      _ = (u * (n : Rational)) * 2 := by ring1
      _ = (m * n + (b - m) * ((k + 1 : Nat) : Rational)) * 2 := congrArg (· * 2) hu
      _ = _ := by rw [Purelib.Algebra.NatCast.add, b_eq]; ring1

/-- The actual midpoint tree gives scaled endpoint formulas for every original sample. -/
private theorem samples_scaled (box : Box) (depth : Nat) (source : Canonical → Rational)
    (sample : Sample source) (member : sample ∈ (uniform box depth).samples source) :
    ∃ i j : Fin (2 ^ depth),
      Scaled box.xLower box.xUpper sample.box.xLower sample.box.xUpper (2 ^ depth) i.val ∧
      Scaled box.yLower box.yUpper sample.box.yLower sample.box.yUpper (2 ^ depth) j.val := by
  induction depth generalizing box with
  | zero =>
      change sample ∈ [_] at member
      have equal := Membership.mem_singleton.mp member
      cases equal
      refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_, ?_⟩ <;>
        simp only [Scaled, Nat.pow_zero, Nat.cast_one, Nat.cast_zero, Nat.zero_add] <;>
        constructor <;> ring1
  | succ depth ih =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      have mx : x * 2 = box.xLower + box.xUpper := by
        change ((box.xLower + box.xUpper) / 2) * 2 = _
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      have my : y * 2 = box.yLower + box.yUpper := by
        change ((box.yLower + box.yUpper) / 2) * 2 = _
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      change sample ∈ ((uniform (left.horizontalLower y hy) depth).samples source ++
        (uniform (left.horizontalUpper y hy) depth).samples source) ++
        ((uniform (right.horizontalLower y hy) depth).samples source ++
        (uniform (right.horizontalUpper y hy) depth).samples source) at member
      have nbound (k : Fin (2 ^ depth)) : k.val < 2 ^ (depth + 1) := by
        rw [Nat.pow_succ]
        have h := k.isLt
        omega
      have sbound (k : Fin (2 ^ depth)) : 2 ^ depth + k.val < 2 ^ (depth + 1) := by
        rw [Nat.pow_succ]
        have h := k.isLt
        omega
      rcases Membership.mem_append.mp member with leftMem | rightMem
      · rcases Membership.mem_append.mp leftMem with lowerMem | upperMem
        · obtain ⟨i, j, xi, yj⟩ := ih (left.horizontalLower y hy) lowerMem
          refine ⟨⟨i.val, nbound i⟩, ⟨j.val, nbound j⟩, ?_, ?_⟩
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) i.val
            rw [Nat.pow_succ]
            exact scaled_lower _ _ _ _ _ _ _ mx xi
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) j.val
            rw [Nat.pow_succ]
            exact scaled_lower _ _ _ _ _ _ _ my yj
        · obtain ⟨i, j, xi, yj⟩ := ih (left.horizontalUpper y hy) upperMem
          refine ⟨⟨i.val, nbound i⟩, ⟨2 ^ depth + j.val, sbound j⟩, ?_, ?_⟩
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) i.val
            rw [Nat.pow_succ]
            exact scaled_lower _ _ _ _ _ _ _ mx xi
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) (2 ^ depth + j.val)
            rw [Nat.pow_succ]
            exact scaled_upper _ _ _ _ _ _ _ my yj
      · rcases Membership.mem_append.mp rightMem with lowerMem | upperMem
        · obtain ⟨i, j, xi, yj⟩ := ih (right.horizontalLower y hy) lowerMem
          refine ⟨⟨2 ^ depth + i.val, sbound i⟩, ⟨j.val, nbound j⟩, ?_, ?_⟩
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) (2 ^ depth + i.val)
            rw [Nat.pow_succ]
            exact scaled_upper _ _ _ _ _ _ _ mx xi
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) j.val
            rw [Nat.pow_succ]
            exact scaled_lower _ _ _ _ _ _ _ my yj
        · obtain ⟨i, j, xi, yj⟩ := ih (right.horizontalUpper y hy) upperMem
          refine ⟨⟨2 ^ depth + i.val, sbound i⟩, ⟨2 ^ depth + j.val, sbound j⟩, ?_, ?_⟩
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) (2 ^ depth + i.val)
            rw [Nat.pow_succ]
            exact scaled_upper _ _ _ _ _ _ _ mx xi
          · change Scaled _ _ _ _ (2 ^ (depth + 1)) (2 ^ depth + j.val)
            rw [Nat.pow_succ]
            exact scaled_upper _ _ _ _ _ _ _ my yj

/-- Select the actual uniform-tree leaf at a pair of dyadic coordinate indices.

Each branch follows the original midpoint children and retains their original
anchor tag, box content and source value. -/
@[expose] def gridSample : (box : Box) → (depth : Nat) →
    Fin (2 ^ depth) → Fin (2 ^ depth) → (source : Canonical → Rational) → Sample source
  | box, 0, _, _, source => ⟨box, ⟨box.anchor, box.contains_anchor⟩,
      Box.Content.boxContent box, rfl, source box.anchor, rfl⟩
  | box, depth + 1, i, j, source =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      if il : i.val < 2 ^ depth then
        if jl : j.val < 2 ^ depth then
          gridSample (left.horizontalLower y hy) depth ⟨i.val, il⟩ ⟨j.val, jl⟩ source
        else
          gridSample (left.horizontalUpper y hy) depth ⟨i.val, il⟩
            ⟨j.val - 2 ^ depth, upperIndexBound depth j⟩ source
      else
        if jl : j.val < 2 ^ depth then
          gridSample (right.horizontalLower y hy) depth
            ⟨i.val - 2 ^ depth, upperIndexBound depth i⟩ ⟨j.val, jl⟩ source
        else
          gridSample (right.horizontalUpper y hy) depth
            ⟨i.val - 2 ^ depth, upperIndexBound depth i⟩
            ⟨j.val - 2 ^ depth, upperIndexBound depth j⟩ source

/-- Every indexed selection is a sample from the original uniform tree. -/
theorem gridSample_mem (box : Box) (depth : Nat) (i j : Fin (2 ^ depth))
    (source : Canonical → Rational) :
    gridSample box depth i j source ∈ (uniform box depth).samples source := by
  induction depth generalizing box with
  | zero => exact List.mem_cons_self
  | succ depth ih =>
      dsimp only [gridSample]
      split
      · split
        · apply List.mem_append_left
          apply List.mem_append_left
          exact ih _ _ _
        · apply List.mem_append_left
          apply List.mem_append_right
          exact ih _ _ _
      · split
        · apply List.mem_append_right
          apply List.mem_append_left
          exact ih _ _ _
        · apply List.mem_append_right
          apply List.mem_append_right
          exact ih _ _ _

/-- The final bounded index of a nonempty dyadic subdivision. -/
@[expose] def lastIndex (depth : Nat) : Fin (2 ^ depth) :=
  ⟨2 ^ depth - 1, by have h : 0 < 2 ^ depth := Nat.pow_pos (by decide); omega⟩

/-- The lower index of two consecutive dyadic halves. -/
private def lowerHalf (depth : Nat) (index : Fin (2 ^ depth)) : Fin (2 ^ (depth + 1)) :=
  ⟨index.val, by have h := index.isLt; rw [Nat.pow_succ]; omega⟩

/-- The upper index of two consecutive dyadic halves. -/
private def upperHalf (depth : Nat) (index : Fin (2 ^ depth)) : Fin (2 ^ (depth + 1)) :=
  ⟨2 ^ depth + index.val, by have h := index.isLt; rw [Nat.pow_succ]; omega⟩

/-- A dyadic table is the concatenation of its lower and upper index halves. -/
private theorem dyadic_table_split {α : Type} (depth : Nat)
    (f : Fin (2 ^ (depth + 1)) → α) :
    List.ofFn f = List.ofFn (fun i => f (lowerHalf depth i)) ++
      List.ofFn (fun i => f (upperHalf depth i)) := by
  let n := 2 ^ depth
  have size : 2 ^ (depth + 1) = n + n := by dsimp [n]; rw [Nat.pow_succ]; omega
  let g : Fin (n + n) → α := fun i => f ⟨i.val, by rw [size]; exact i.isLt⟩
  have table : List.ofFn f = List.ofFn g :=
    OfFn.Basic.ofFn_congr_size size _ _ (by intro i j h; apply congrArg f; apply Fin.ext; exact h)
  rw [table, OfFn.Basic.ofFn_add]
  apply congrArg₂ List.append
  · apply OfFn.Basic.ofFn_congr
    intro i
    apply congrArg f
    apply Fin.ext
    rfl
  · apply OfFn.Basic.ofFn_congr
    intro i
    apply congrArg f
    apply Fin.ext
    rfl

/-- The last dyadic index lies in the upper half and retains the child's last index. -/
private theorem lastIndex_step (depth : Nat) :
    ¬ (lastIndex (depth + 1)).val < 2 ^ depth ∧
      (lastIndex (depth + 1)).val - 2 ^ depth = (lastIndex depth).val := by
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
  dsimp only [lastIndex]
  rw [Nat.pow_succ]
  constructor
  · intro below
    omega
  · omega

/-- The right-edge indexed samples occur in increasing vertical order in the original tree.

The proof follows the lower and upper right children of every midpoint node;
it retains each actual dependent sample and its original source and anchor. -/
theorem gridSample_right_sublist (box : Box) (depth : Nat) (source : Canonical → Rational) :
    List.Sublist (List.ofFn (fun i : Fin (2 ^ depth) => gridSample box depth (lastIndex depth) i source))
      ((uniform box depth).samples source) := by
  induction depth generalizing box with
  | zero =>
      change List.Sublist [_] [_]
      exact List.Sublist.refl _
  | succ depth ih =>
      let right := box.verticalRight (xMidpoint box) (xMidpoint_inside box)
      let lower := right.horizontalLower (yMidpoint box) (yMidpoint_inside box)
      let upper := right.horizontalUpper (yMidpoint box) (yMidpoint_inside box)
      have hlast := lastIndex_step depth
      have fixed : (⟨(lastIndex (depth + 1)).val - 2 ^ depth,
          upperIndexBound depth (lastIndex (depth + 1))⟩ : Fin (2 ^ depth)) = lastIndex depth :=
        Fin.ext hlast.2
      have low (i : Fin (2 ^ depth)) :
          gridSample box (depth + 1) (lastIndex (depth + 1)) (lowerHalf depth i) source =
            gridSample lower depth (lastIndex depth) i source := by
        have small : (lowerHalf depth i).val < 2 ^ depth := i.isLt
        simp only [gridSample, dite_eq_right hlast.1, dite_eq_left small, fixed]
        rfl
      have high (i : Fin (2 ^ depth)) :
          gridSample box (depth + 1) (lastIndex (depth + 1)) (upperHalf depth i) source =
            gridSample upper depth (lastIndex depth) i source := by
        have large : ¬ (upperHalf depth i).val < 2 ^ depth := by
          dsimp [upperHalf]
          omega
        have shifted : (⟨(upperHalf depth i).val - 2 ^ depth,
            upperIndexBound depth (upperHalf depth i)⟩ : Fin (2 ^ depth)) = i := by
          apply Fin.ext
          dsimp [upperHalf]
          omega
        simp only [gridSample, dite_eq_right hlast.1, dite_eq_right large, fixed, shifted]
        rfl
      rw [dyadic_table_split depth]
      rw [OfFn.Basic.ofFn_congr low, OfFn.Basic.ofFn_congr high]
      change List.Sublist _ ((_ ++ _) ++ ((uniform lower depth).samples source ++
        (uniform upper depth).samples source))
      exact List.sublist_append_of_sublist_right ((ih lower).append (ih upper))

/-- The upper-edge indexed samples occur in increasing horizontal order in the original tree.

The proof follows the upper left and upper right children of every midpoint node;
it retains each actual dependent sample and its original source and anchor. -/
theorem gridSample_upper_sublist (box : Box) (depth : Nat) (source : Canonical → Rational) :
    List.Sublist (List.ofFn (fun i : Fin (2 ^ depth) => gridSample box depth i (lastIndex depth) source))
      ((uniform box depth).samples source) := by
  induction depth generalizing box with
  | zero =>
      change List.Sublist [_] [_]
      exact List.Sublist.refl _
  | succ depth ih =>
      let left := box.verticalLeft (xMidpoint box) (xMidpoint_inside box)
      let right := box.verticalRight (xMidpoint box) (xMidpoint_inside box)
      let lower := left.horizontalUpper (yMidpoint box) (yMidpoint_inside box)
      let upper := right.horizontalUpper (yMidpoint box) (yMidpoint_inside box)
      have hlast := lastIndex_step depth
      have fixed : (⟨(lastIndex (depth + 1)).val - 2 ^ depth,
          upperIndexBound depth (lastIndex (depth + 1))⟩ : Fin (2 ^ depth)) = lastIndex depth :=
        Fin.ext hlast.2
      have low (i : Fin (2 ^ depth)) :
          gridSample box (depth + 1) (lowerHalf depth i) (lastIndex (depth + 1)) source =
            gridSample lower depth i (lastIndex depth) source := by
        have small : (lowerHalf depth i).val < 2 ^ depth := i.isLt
        simp only [gridSample, dite_eq_left small, dite_eq_right hlast.1, fixed]
        rfl
      have high (i : Fin (2 ^ depth)) :
          gridSample box (depth + 1) (upperHalf depth i) (lastIndex (depth + 1)) source =
            gridSample upper depth i (lastIndex depth) source := by
        have large : ¬ (upperHalf depth i).val < 2 ^ depth := by
          dsimp [upperHalf]
          omega
        have shifted : (⟨(upperHalf depth i).val - 2 ^ depth,
            upperIndexBound depth (upperHalf depth i)⟩ : Fin (2 ^ depth)) = i := by
          apply Fin.ext
          dsimp [upperHalf]
          omega
        simp only [gridSample, dite_eq_right large, dite_eq_right hlast.1, fixed, shifted]
        rfl
      rw [dyadic_table_split depth]
      rw [OfFn.Basic.ofFn_congr low, OfFn.Basic.ofFn_congr high]
      change List.Sublist _ ((_ ++ (uniform lower depth).samples source) ++
        (_ ++ (uniform upper depth).samples source))
      exact (List.sublist_append_of_sublist_right (ih lower)).append
        (List.sublist_append_of_sublist_right (ih upper))

/-- Lift a lower child without rewriting any dependent index type. -/
private theorem scaled_lower_step (a b m l u : Rational) (depth k : Nat)
    (mid : m * 2 = a + b) (h : Scaled a m l u (2 ^ depth) k) :
    Scaled a b l u (2 ^ (depth + 1)) k := by
  rw [Nat.pow_succ]
  exact scaled_lower a b m l u (2 ^ depth) k mid h

/-- Lift an upper child and transport its scalar index to the parent index. -/
private theorem scaled_upper_step (a b m l u : Rational) (depth k index : Nat)
    (mid : m * 2 = a + b) (h : Scaled m b l u (2 ^ depth) k)
    (index_eq : 2 ^ depth + k = index) : Scaled a b l u (2 ^ (depth + 1)) index := by
  cases index_eq
  rw [Nat.pow_succ]
  exact scaled_upper a b m l u (2 ^ depth) k mid h

/-- The selected leaf has affine endpoints at its supplied coordinate indices. -/
private theorem gridSample_scaled (box : Box) (depth : Nat) (i j : Fin (2 ^ depth))
    (source : Canonical → Rational) :
    Scaled box.xLower box.xUpper (gridSample box depth i j source).box.xLower
      (gridSample box depth i j source).box.xUpper (2 ^ depth) i.val ∧
    Scaled box.yLower box.yUpper (gridSample box depth i j source).box.yLower
      (gridSample box depth i j source).box.yUpper (2 ^ depth) j.val := by
  induction depth generalizing box with
  | zero =>
      have iz : i.val = 0 := by have h := i.isLt; omega
      have jz : j.val = 0 := by have h := j.isLt; omega
      simp only [gridSample, Scaled, Nat.pow_zero, iz, jz, Nat.cast_one, Nat.cast_zero,
        Nat.zero_add]
      constructor <;> constructor <;> ring1
  | succ depth ih =>
      have mx : xMidpoint box * 2 = box.xLower + box.xUpper := by
        change ((box.xLower + box.xUpper) / 2) * 2 = _
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      have my : yMidpoint box * 2 = box.yLower + box.yUpper := by
        change ((box.yLower + box.yUpper) / 2) * 2 = _
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      dsimp only [gridSample]
      split
      · rename_i il
        split
        · rename_i jl
          let child := (box.verticalLeft (xMidpoint box) (xMidpoint_inside box)).horizontalLower
            (yMidpoint box) (yMidpoint_inside box)
          have h := ih child ⟨i.val, il⟩ ⟨j.val, jl⟩
          exact ⟨scaled_lower_step _ _ _ _ _ depth _ mx h.1,
            scaled_lower_step _ _ _ _ _ depth _ my h.2⟩
        · rename_i ju
          let child := (box.verticalLeft (xMidpoint box) (xMidpoint_inside box)).horizontalUpper
            (yMidpoint box) (yMidpoint_inside box)
          have h := ih child ⟨i.val, il⟩ ⟨j.val - 2 ^ depth, upperIndexBound depth j⟩
          exact ⟨scaled_lower_step _ _ _ _ _ depth _ mx h.1,
            scaled_upper_step _ _ _ _ _ depth _ _ my h.2 (Nat.add_sub_of_le (Nat.le_of_not_gt ju))⟩
      · rename_i iu
        split
        · rename_i jl
          let child := (box.verticalRight (xMidpoint box) (xMidpoint_inside box)).horizontalLower
            (yMidpoint box) (yMidpoint_inside box)
          have h := ih child ⟨i.val - 2 ^ depth, upperIndexBound depth i⟩ ⟨j.val, jl⟩
          exact ⟨scaled_upper_step _ _ _ _ _ depth _ _ mx h.1 (Nat.add_sub_of_le (Nat.le_of_not_gt iu)),
            scaled_lower_step _ _ _ _ _ depth _ my h.2⟩
        · rename_i ju
          let child := (box.verticalRight (xMidpoint box) (xMidpoint_inside box)).horizontalUpper
            (yMidpoint box) (yMidpoint_inside box)
          have h := ih child ⟨i.val - 2 ^ depth, upperIndexBound depth i⟩
            ⟨j.val - 2 ^ depth, upperIndexBound depth j⟩
          exact ⟨scaled_upper_step _ _ _ _ _ depth _ _ mx h.1 (Nat.add_sub_of_le (Nat.le_of_not_gt iu)),
            scaled_upper_step _ _ _ _ _ depth _ _ my h.2 (Nat.add_sub_of_le (Nat.le_of_not_gt ju))⟩

/-- The selected unit-box sample has the four endpoints at its supplied grid indices.

The indices describe the original selected leaf, including the first and last
cells along each coordinate. -/
theorem gridSample_unit_grid (depth : Nat) (i j : Fin (2 ^ depth))
    (source : Canonical → Rational) :
    let sample := gridSample Box.unit depth i j source
    sample.box.xLower = Grid.Unit.node (2 ^ depth) i.castSucc ∧
      sample.box.xUpper = Grid.Unit.node (2 ^ depth) i.succ ∧
      sample.box.yLower = Grid.Unit.node (2 ^ depth) j.castSucc ∧
      sample.box.yUpper = Grid.Unit.node (2 ^ depth) j.succ := by
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide : 0 < 2)
  have nonzero : (((2 ^ depth : Nat) : Rational)) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  have endpoints (l u : Rational) (k : Fin (2 ^ depth)) (h : Scaled 0 1 l u (2 ^ depth) k.val) :
      l = Grid.Unit.node (2 ^ depth) k.castSucc ∧
      u = Grid.Unit.node (2 ^ depth) k.succ := by
    constructor
    · apply Fraction.Field.mul_right_cancel_of_ne nonzero
      calc
        _ = 0 * ((2 ^ depth : Nat) : Rational) + (1 - 0) * (k.val : Rational) := h.1
        _ = (k.val : Rational) := by ring1
        _ = _ := (Grid.Unit.node_scaled positive k.castSucc).symm
    · apply Fraction.Field.mul_right_cancel_of_ne nonzero
      calc
        _ = 0 * ((2 ^ depth : Nat) : Rational) + (1 - 0) * ((k.val + 1 : Nat) : Rational) := h.2
        _ = ((k.val + 1 : Nat) : Rational) := by ring1
        _ = _ := (Grid.Unit.node_scaled positive k.succ).symm
  have scaled := gridSample_scaled Box.unit depth i j source
  have x := endpoints _ _ i scaled.1
  have y := endpoints _ _ j scaled.2
  exact ⟨x.1, x.2, y.1, y.2⟩

/-- Equal selected unit-box samples have the same two coordinate indices. -/
theorem gridSample_unit_injective (depth : Nat) (source : Canonical → Rational)
    (i j k l : Fin (2 ^ depth))
    (equal : gridSample Box.unit depth i j source = gridSample Box.unit depth k l source) :
    i = k ∧ j = l := by
  have first := gridSample_scaled Box.unit depth i j source
  have second := gridSample_scaled Box.unit depth k l source
  have xeq : (i.val : Rational) = (k.val : Rational) := by
    have left := first.1.1
    have right := second.1.1
    change (gridSample Box.unit depth i j source).box.xLower * (2 ^ depth : Nat) =
      (0 : Rational) * (2 ^ depth : Nat) + (1 - 0) * i.val at left
    change (gridSample Box.unit depth k l source).box.xLower * (2 ^ depth : Nat) =
      (0 : Rational) * (2 ^ depth : Nat) + (1 - 0) * k.val at right
    rw [equal] at left
    calc
      (i.val : Rational) = 0 * (2 ^ depth : Nat) + (1 - 0) * i.val := by ring1
      _ = _ := left.symm.trans right
      _ = (k.val : Rational) := by ring1
  have yeq : (j.val : Rational) = (l.val : Rational) := by
    have left := first.2.1
    have right := second.2.1
    change (gridSample Box.unit depth i j source).box.yLower * (2 ^ depth : Nat) =
      (0 : Rational) * (2 ^ depth : Nat) + (1 - 0) * j.val at left
    change (gridSample Box.unit depth k l source).box.yLower * (2 ^ depth : Nat) =
      (0 : Rational) * (2 ^ depth : Nat) + (1 - 0) * l.val at right
    rw [equal] at left
    calc
      (j.val : Rational) = 0 * (2 ^ depth : Nat) + (1 - 0) * j.val := by ring1
      _ = _ := left.symm.trans right
      _ = (l.val : Rational) := by ring1
  exact ⟨Fin.ext (Fraction.Cast.Order.natCast_injective_direct xeq),
    Fin.ext (Fraction.Cast.Order.natCast_injective_direct yeq)⟩

/-- Enumerate the original unit-mesh samples in row-major coordinate order.

Each entry is selected from the original midpoint tree, preserving its box,
tag, content and cached source value. -/
@[expose] def gridSamples (depth : Nat) (source : Canonical → Rational) : List (Sample source) :=
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
  List.ofFn fun index : Fin ((2 ^ depth) * (2 ^ depth)) =>
    gridSample Box.unit depth (Product.Code.first positive index)
      (Product.Code.second positive index) source

/-- The row-major sample table has one distinct entry for each bounded pair. -/
theorem gridSamples_nodup (depth : Nat) (source : Canonical → Rational) :
    (gridSamples depth source).Nodup := by
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro first second equal
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
  have indices := gridSample_unit_injective depth source _ _ _ _ equal
  exact (Product.Code.encode_decode positive first).symm.trans
    ((congrArg₂ Product.Code.encode indices.1 indices.2).trans
      (Product.Code.encode_decode positive second))

/-- Every row-major entry is an actual retained sample from the uniform tree. -/
theorem gridSamples_mem (depth : Nat) (source : Canonical → Rational) (sample : Sample source)
    (member : sample ∈ gridSamples depth source) :
    sample ∈ (uniform Box.unit depth).samples source := by
  obtain ⟨index, equal⟩ := OfFn.Basic.mem_ofFn.mp member
  exact equal ▸ gridSample_mem Box.unit depth _ _ source

/-- The original recursive tree retains exactly the square number of leaves. -/
theorem samples_uniform_length (box : Box) (depth : Nat) (source : Canonical → Rational) :
    ((uniform box depth).samples source).length = (2 ^ depth) * (2 ^ depth) := by
  induction depth generalizing box with
  | zero => rfl
  | succ depth ih =>
      change (((uniform _ depth).samples source ++ (uniform _ depth).samples source) ++
        ((uniform _ depth).samples source ++ (uniform _ depth).samples source)).length = _
      simp only [List.length_append, ih, Nat.pow_succ]
      ring1

/-- A distinct finite sublist with the carrier's length preserves every occurrence. -/
private theorem perm_of_nodup_contained_length {α : Type} :
    ∀ (selected carrier : List α), selected.Nodup →
      (∀ value ∈ selected, value ∈ carrier) → selected.length = carrier.length →
      List.Perm selected carrier
  | [], carrier, _, _, sameLength => by
      cases carrier with
      | nil => exact .nil
      | cons head tail => cases sameLength
  | head :: tail, carrier, unique, contained, sameLength => by
      obtain ⟨before, after, split⟩ :=
        Membership.split_of_mem (contained head List.mem_cons_self)
      have tailContained : ∀ value ∈ tail, value ∈ before ++ after := by
        intro value member
        have h := contained value (List.mem_cons_of_mem head member)
        rw [split] at h
        rcases Membership.mem_append.mp h with left | right
        · exact Membership.mem_append.mpr (Or.inl left)
        · cases right with
          | head => exact False.elim ((List.pairwise_cons.mp unique).1 _ member rfl)
          | tail _ rest => exact Membership.mem_append.mpr (Or.inr rest)
      have tailLength : tail.length = (before ++ after).length := by
        rw [split, Append.length_append] at sameLength
        rw [Append.length_append]
        simp only [List.length_cons] at sameLength
        omega
      have p := perm_of_nodup_contained_length tail (before ++ after)
        (List.pairwise_cons.mp unique).2 tailContained tailLength
      rw [split]
      exact (List.Perm.cons head p).trans (Permutation.move_head head before after)

/-- The row-major table is an occurrence-preserving permutation of the original tree order.

The two lists contain the identical retained samples, including each original
tag and cached reading. The proof allows their different recursive orders. -/
theorem gridSamples_perm (depth : Nat) (source : Canonical → Rational) :
    List.Perm (gridSamples depth source) ((uniform Box.unit depth).samples source) := by
  apply perm_of_nodup_contained_length _ _ (gridSamples_nodup depth source)
  · exact gridSamples_mem depth source
  · change (List.ofFn _).length = _
    rw [OfFn.Basic.length_ofFn, samples_uniform_length]

/-- The original unit-mesh observation contains no repeated sample occurrence. -/
theorem samples_unit_nodup (depth : Nat) (source : Canonical → Rational) :
    ((uniform Box.unit depth).samples source).Nodup :=
  Permutation.nodup (gridSamples_perm depth source) (gridSamples_nodup depth source)

/-- Each original unit-mesh sample has exactly one pair of supplied grid indices.

The equality retains the entire original sample, including its box, tag,
cached content and source value. The separate occurrence permutation also
preserves multiplicity and the original tree order. -/
theorem samples_unit_indices (depth : Nat) (source : Canonical → Rational)
    (sample : Sample source) (member : sample ∈ (uniform Box.unit depth).samples source) :
    ∃ i j : Fin (2 ^ depth), gridSample Box.unit depth i j source = sample ∧
      ∀ k l : Fin (2 ^ depth), gridSample Box.unit depth k l source = sample → k = i ∧ l = j := by
  have inGrid := (Permutation.mem_iff (gridSamples_perm depth source) sample).mpr member
  obtain ⟨index, equal⟩ := OfFn.Basic.mem_ofFn.mp inGrid
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
  refine ⟨Product.Code.first positive index, Product.Code.second positive index, equal, ?_⟩
  intro k l same
  exact gridSample_unit_injective depth source k l _ _ (same.trans equal.symm)

/-- A permutation preserves the exact sum of the original signed weighted samples. -/
private theorem weighted_sum_perm {source : Canonical → Rational} {left right : List (Sample source)}
    (permutation : List.Perm left right) :
    (left.map Sample.weighted).sum = (right.map Sample.weighted).sum := by
  induction permutation with
  | nil => rfl
  | cons head tail ih =>
      change head.weighted + _ = head.weighted + _
      exact congrArg (head.weighted + ·) ih
  | swap first second tail =>
      change second.weighted + (first.weighted + _) = first.weighted + (second.weighted + _)
      ring1
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- Row-major regrouping exactly recovers the original uniform-tree weighted reading.

Every summand consumes the original selected sample's cached value and box
content. The equality changes only the finite summation order. -/
theorem gridSamples_weighted_sum (depth : Nat) (source : Canonical → Rational) :
    ((gridSamples depth source).map Sample.weighted).sum = (uniform Box.unit depth).reading source :=
  (weighted_sum_perm (gridSamples_perm depth source)).trans (samples_weighted_sum _ _)

/-- Every original unit uniform-mesh sample has consecutive dyadic grid endpoints.

Both bounded indices describe the same retained sample box. The witnesses follow
its membership in the original midpoint tree, including boundary cells. -/
theorem samples_unit_grid (depth : Nat) (source : Canonical → Rational)
    (sample : Sample source) (member : sample ∈ (uniform Box.unit depth).samples source) :
    ∃ i j : Fin (2 ^ depth),
      sample.box.xLower = Grid.Unit.node (2 ^ depth) i.castSucc ∧
      sample.box.xUpper = Grid.Unit.node (2 ^ depth) i.succ ∧
      sample.box.yLower = Grid.Unit.node (2 ^ depth) j.castSucc ∧
      sample.box.yUpper = Grid.Unit.node (2 ^ depth) j.succ := by
  obtain ⟨i, j, xi, yj⟩ := samples_scaled Box.unit depth source sample member
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide : 0 < 2)
  have nonzero : (((2 ^ depth : Nat) : Rational)) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  have endpoints (l u : Rational) (k : Fin (2 ^ depth)) (h : Scaled 0 1 l u (2 ^ depth) k.val) :
      l = Grid.Unit.node (2 ^ depth) k.castSucc ∧
      u = Grid.Unit.node (2 ^ depth) k.succ := by
    constructor
    · apply Fraction.Field.mul_right_cancel_of_ne nonzero
      calc
        _ = 0 * ((2 ^ depth : Nat) : Rational) + (1 - 0) * (k.val : Rational) := h.1
        _ = (k.val : Rational) := by ring1
        _ = _ := (Grid.Unit.node_scaled positive k.castSucc).symm
    · apply Fraction.Field.mul_right_cancel_of_ne nonzero
      calc
        _ = 0 * ((2 ^ depth : Nat) : Rational) + (1 - 0) * ((k.val + 1 : Nat) : Rational) := h.2
        _ = ((k.val + 1 : Nat) : Rational) := by ring1
        _ = _ := (Grid.Unit.node_scaled positive k.succ).symm
  have xEnds := endpoints _ _ i xi
  have outer := outerSample_vertical_scaled Box.unit depth j source
  have lowerEq : sample.box.yLower = (outerSample Box.unit depth j source).box.yLower := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = 0 * ((2 ^ depth : Nat) : Rational) + (1 - 0) * (j.val : Rational) := yj.1
      _ = _ := outer.1.symm
  have upperEq : sample.box.yUpper = (outerSample Box.unit depth j source).box.yUpper := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = 0 * ((2 ^ depth : Nat) : Rational) + (1 - 0) * ((j.val + 1 : Nat) : Rational) := yj.2
      _ = _ := outer.2.symm
  have yEnds := outerSample_unit_vertical depth j source
  exact ⟨i, j, xEnds.1, xEnds.2, lowerEq.trans yEnds.1, upperEq.trans yEnds.2⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
