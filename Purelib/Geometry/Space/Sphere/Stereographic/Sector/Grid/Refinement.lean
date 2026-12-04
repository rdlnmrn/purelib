module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
public import Purelib.Data.Fin.Product.Code
import Purelib.Algebra.FiniteSum.Bijection
public import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Dyadic refinement of original sector-grid indices

The two child coordinates retain the parent indices and their independent
binary positions. Division and remainder recover those same original indices.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Fin.Product

/-- The original fine-grid coordinate selected by a parent coordinate and one binary position. -/
@[expose] def childCoordinate {n : Nat} (parent : Fin n) (position : Fin 2) : Fin (2 * n) :=
  Fin.cast (Nat.mul_comm n 2) (Code.encode (parent, position))

/-- Recover the original parent coordinate of a fine-grid coordinate. -/
@[expose] def parentCoordinate {n : Nat} (child : Fin (2 * n)) : Fin n :=
  Code.left (Fin.cast (Nat.mul_comm n 2).symm child)

/-- Recover the binary position of a fine-grid coordinate within its parent. -/
@[expose] def childPosition {n : Nat} (child : Fin (2 * n)) : Fin 2 :=
  Code.right (Fin.cast (Nat.mul_comm n 2).symm child)

/-- The child coordinate retains its original parent coordinate. -/
theorem parentCoordinate_childCoordinate {n : Nat} (parent : Fin n) (position : Fin 2) :
    parentCoordinate (childCoordinate parent position) = parent := by
  exact Code.left_encode (parent, position)

/-- The child coordinate retains its original binary position. -/
theorem childPosition_childCoordinate {n : Nat} (parent : Fin n) (position : Fin 2) :
    childPosition (childCoordinate parent position) = position := by
  exact Code.right_encode (parent, position)

/-- The recovered parent and binary position reconstruct the same fine-grid coordinate. -/
theorem childCoordinate_parentCoordinate {n : Nat} (child : Fin (2 * n)) :
    childCoordinate (parentCoordinate child) (childPosition child) = child := by
  apply Fin.ext
  change (Code.encode (Code.left (Fin.cast (Nat.mul_comm n 2).symm child),
    Code.right (Fin.cast (Nat.mul_comm n 2).symm child))).val =
      (Fin.cast (Nat.mul_comm n 2).symm child).val
  exact congrArg Fin.val (Code.encode_decode (Fin.cast (Nat.mul_comm n 2).symm child))

/-- Select an actual fine-grid square from an original parent and two binary positions. -/
@[expose] def child {n : Nat} (parent : Index n) (horizontal vertical : Fin 2) : Index (2 * n) :=
  (childCoordinate parent.1 horizontal, childCoordinate parent.2 vertical)

/-- Recover the original parent square of an actual fine-grid square. -/
@[expose] def parent {n : Nat} (index : Index (2 * n)) : Index n :=
  (parentCoordinate index.1, parentCoordinate index.2)

/-- Recover both original binary positions of an actual fine-grid square. -/
@[expose] def positions {n : Nat} (index : Index (2 * n)) : Fin 2 × Fin 2 :=
  (childPosition index.1, childPosition index.2)

/-- Refinement retains the original parent square. -/
theorem parent_child {n : Nat} (index : Index n) (horizontal vertical : Fin 2) :
    parent (child index horizontal vertical) = index := by
  exact Prod.ext (parentCoordinate_childCoordinate _ _) (parentCoordinate_childCoordinate _ _)

/-- Refinement retains both original binary coordinates. -/
theorem positions_child {n : Nat} (index : Index n) (horizontal vertical : Fin 2) :
    positions (child index horizontal vertical) = (horizontal, vertical) := by
  exact Prod.ext (childPosition_childCoordinate _ _) (childPosition_childCoordinate _ _)

/-- Every fine square is exactly the child identified by its recovered coordinates. -/
theorem child_parent {n : Nat} (index : Index (2 * n)) :
    child (parent index) (positions index).1 (positions index).2 = index := by
  exact Prod.ext (childCoordinate_parentCoordinate _) (childCoordinate_parentCoordinate _)

/-- Equal children have the same original parent and both binary positions. -/
theorem child_injective {n : Nat} {first last : Index n} {h₁ h₂ v₁ v₂ : Fin 2}
    (same : child first h₁ v₁ = child last h₂ v₂) :
    first = last ∧ h₁ = h₂ ∧ v₁ = v₂ := by
  have parents := congrArg parent same
  have bits := congrArg positions same
  rw [parent_child, parent_child] at parents
  rw [positions_child, positions_child] at bits
  exact ⟨parents, congrArg Prod.fst bits, congrArg Prod.snd bits⟩

open Purelib.Approximation.Rational.Grid
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order

/-- Each fine coordinate interval lies in its original parent interval, including both endpoints. -/
theorem childCoordinate_bounds {n : Nat} (index : Fin n) (bit : Fin 2) :
    lower index ≤ lower (childCoordinate index bit) ∧
      upper (childCoordinate index bit) ≤ upper index := by
  have positive : 0 < n := (Nat.zero_le index.val).trans_lt index.isLt
  have positiveFine : 0 < 2 * n := Nat.mul_pos (by decide) positive
  have nPositive : (0 : Rational) < (n : Rational) := Fraction.Cast.Order.natCast_pos_direct positive
  have finePositive : (0 : Rational) < ((2 * n : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct positiveFine
  have lowNat : index.val * 2 ≤ index.val * 2 + bit.val := Nat.le_add_right _ _
  have highNat : index.val * 2 + bit.val + 1 ≤ (index.val + 1) * 2 := by
    have bound := bit.isLt
    omega0
  have low := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct lowNat) nPositive.le
  have high := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct highNat) nPositive.le
  constructor
  · change Unit.node n index.castSucc ≤ Unit.node (2 * n) (childCoordinate index bit).castSucc
    rw [Unit.node, Unit.node, Fraction.Arithmetic.normalizedDiv_eq,
      Fraction.Arithmetic.normalizedDiv_eq]
    apply Field.div_le_div_of_cross nPositive finePositive
    change (index.val : Rational) * ((2 * n : Nat) : Rational) ≤
      ((index.val * 2 + bit.val : Nat) : Rational) * (n : Rational)
    calc
      _ = ((index.val * 2 : Nat) : Rational) * (n : Rational) := by
        rw [Fraction.Cast.natCast_mul_direct, Fraction.Cast.natCast_mul_direct]
        ring1
      _ ≤ _ := low
  · change Unit.node (2 * n) (childCoordinate index bit).succ ≤ Unit.node n index.succ
    rw [Unit.node, Unit.node, Fraction.Arithmetic.normalizedDiv_eq,
      Fraction.Arithmetic.normalizedDiv_eq]
    apply Field.div_le_div_of_cross finePositive nPositive
    change ((index.val * 2 + bit.val + 1 : Nat) : Rational) * (n : Rational) ≤
      ((index.val + 1 : Nat) : Rational) * ((2 * n : Nat) : Rational)
    calc
      _ ≤ ((index.val + 1) * 2 : Nat) * (n : Rational) := high
      _ = _ := by
        rw [Fraction.Cast.natCast_mul_direct, Fraction.Cast.natCast_mul_direct]
        ring1

/-- Every actual closed child square is contained in its original closed parent square. -/
theorem child_contains {n : Nat} (index : Index n) (horizontal vertical : Fin 2)
    (point : Purelib.Geometry.Plane.Point Rational)
    (inside : Contains (child index horizontal vertical) point) : Contains index point := by
  have x := childCoordinate_bounds index.1 horizontal
  have y := childCoordinate_bounds index.2 vertical
  exact ⟨x.1.trans inside.1, inside.2.1.trans x.2,
    y.1.trans inside.2.2.1, inside.2.2.2.trans y.2⟩

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_ofFn
  coordinateSum_map_flatten_ofFn)

/-- Sum the fine coordinates by their original parent and binary position. -/
theorem sum_childCoordinate {n : Nat} (read : Fin (2 * n) → Rational) :
    sumFin read = sumFin (fun index : Fin n =>
      sumFin (fun bit : Fin 2 => read (childCoordinate index bit))) := by
  calc
    _ = sumFin (fun index : Fin (n * 2) => read (Fin.cast (Nat.mul_comm n 2) index)) :=
      (sumFin_cast (Nat.mul_comm n 2) read).symm
    _ = sumFin (fun index : Fin n =>
        sumFin (fun bit : Fin 2 => read (childCoordinate index bit))) := by
      apply (sumFin_blocks _).trans
      apply sumFin_congr
      intro index
      apply sumFin_congr
      intro bit
      apply congrArg read
      apply Fin.ext
      rfl

/-- The actual row-major fine-square sum regroups by original parent and child positions.

Both sides read the original bounded indices. The two middle traversals are
exchanged only using commutativity of the rational scalar sum.
-/
theorem squares_sum_children {n : Nat} (read : Index (2 * n) → Rational) :
    coordinateSum ((squares (2 * n)).map read) =
      sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        sumFin (fun horizontal : Fin 2 => sumFin (fun vertical : Fin 2 =>
          read (child (x, y) horizontal vertical))))) := by
  calc
    _ = sumFin (fun x : Fin (2 * n) => sumFin (fun y : Fin (2 * n) => read (x, y))) := by
      apply (coordinateSum_map_flatten_ofFn _ read).trans
      apply sumFin_congr
      intro x
      exact coordinateSum_map_ofFn _ read
    _ = sumFin (fun x : Fin n => sumFin (fun horizontal : Fin 2 =>
        sumFin (fun y : Fin n => sumFin (fun vertical : Fin 2 =>
          read (child (x, y) horizontal vertical))))) := by
      apply (sum_childCoordinate _).trans
      apply sumFin_congr
      intro x
      apply sumFin_congr
      intro horizontal
      exact sum_childCoordinate _
    _ = _ := by
      apply sumFin_congr
      intro x
      exact sumFin_swap _

/-- The two original ordered square lists have the same rational sum after child regrouping.

The parent list remains `squares n` and each entry reads its four actual fine
indices. The fine list remains `squares (2 * n)`, including the empty case.
-/
theorem squares_sum_grouped {n : Nat} (read : Index (2 * n) → Rational) :
    coordinateSum ((squares (2 * n)).map read) =
      coordinateSum ((squares n).map (fun index =>
        sumFin (fun horizontal : Fin 2 => sumFin (fun vertical : Fin 2 =>
          read (child index horizontal vertical))))) := by
  apply (squares_sum_children read).trans
  symm
  apply (coordinateSum_map_flatten_ofFn _ _).trans
  apply sumFin_congr
  intro x
  exact coordinateSum_map_ofFn _ _

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

end
