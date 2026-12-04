module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Original grid crossing neighborhoods

Each retained crossing contributes all 49 bounded offset occurrences. Clamping
at grid edges and overlaps between crossings can repeat indices; the list keeps
those occurrences and its area payment consequently counts them with multiplicity.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction.Order

/-- A pair of original grid indices differs by at most three in each coordinate. -/
@[expose] def Near {n : Nat} (first second : Index n) : Prop :=
  first.1.val ≤ second.1.val + 3 ∧ second.1.val ≤ first.1.val + 3 ∧
  first.2.val ≤ second.2.val + 3 ∧ second.2.val ≤ first.2.val + 3

/-- The 49 ordered offset pairs, including both ends of each offset range. -/
@[expose] def offsets : List (Fin 7 × Fin 7) :=
  (List.ofFn fun i : Fin 7 => List.ofFn fun j : Fin 7 => (i, j)).flatten

/-- Shift an original index by an offset from minus three to plus three, clamping at the ends. -/
@[expose] def shifted {n : Nat} (positive : 0 < n) (center : Fin n) (offset : Fin 7) : Fin n :=
  ⟨min (center.val + offset.val - 3) (n - 1), by
    have lastBound : n - 1 < n := by omega0
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) lastBound⟩

/-- Each retained crossing contributes its ordered 49 original-index offset occurrences. -/
@[expose] def neighborhood {n : Nat} (positive : 0 < n) : List (Index n) :=
  (crossings n).flatMap fun center => offsets.map fun offset =>
    (shifted positive center.1 offset.1, shifted positive center.2 offset.2)

/-- The multiplicity-counted area uses the original square area and retained list. -/
@[expose] def neighborhoodArea {n : Nat} (positive : 0 < n) : Rational :=
  ((neighborhood positive).length : Rational) * area n

/-- Every bounded offset pair occurs in the ordered table. -/
theorem mem_offsets (offset : Fin 7 × Fin 7) : offset ∈ offsets := by
  cases offset with
  | mk first second =>
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨first, rfl⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨second, rfl⟩)

/-- The offset table has exactly 49 occurrences. -/
theorem offsets_length : offsets.length = 49 := by
  exact Flatten.length_flatten_ofFn (fun i j => (i, j))

/-- Any original coordinate within distance three is represented by an offset. -/
theorem shifted_complete {n : Nat} (positive : 0 < n) (center target : Fin n)
    (low : target.val ≤ center.val + 3) (high : center.val ≤ target.val + 3) :
    ∃ offset : Fin 7, shifted positive center offset = target := by
  have offsetBound : target.val + 3 - center.val < 7 := by omega0
  let offset : Fin 7 := ⟨target.val + 3 - center.val, offsetBound⟩
  refine ⟨offset, ?_⟩
  apply Fin.ext
  change min (center.val + (target.val + 3 - center.val) - 3) (n - 1) = target.val
  have targetBound := target.isLt
  have shiftedEq : center.val + (target.val + 3 - center.val) - 3 = target.val := by omega0
  rewrite [shiftedEq, Nat.min_eq_left (by omega0)]
  rfl

/-- A clamped offset stays within three positions of its original center. -/
theorem shifted_near {n : Nat} (positive : 0 < n) (center : Fin n) (offset : Fin 7) :
    (shifted positive center offset).val ≤ center.val + 3 ∧
      center.val ≤ (shifted positive center offset).val + 3 := by
  change min (center.val + offset.val - 3) (n - 1) ≤ center.val + 3 ∧
    center.val ≤ min (center.val + offset.val - 3) (n - 1) + 3
  have offsetBound := offset.isLt
  have centerBound := center.isLt
  by_cases inRange : center.val + offset.val - 3 ≤ n - 1
  · rewrite [Nat.min_eq_left inRange]
    constructor <;> omega0
  · have other : n - 1 ≤ center.val + offset.val - 3 := by omega0
    rewrite [Nat.min_eq_right other]
    constructor <;> omega0

/-- Every original index within radius three of a retained crossing occurs in the list. -/
theorem mem_neighborhood {n : Nat} (positive : 0 < n) (center target : Index n)
    (crossing : center ∈ crossings n) (near : Near center target) :
    target ∈ neighborhood positive := by
  obtain ⟨first, firstEq⟩ := shifted_complete positive center.1 target.1 near.2.1 near.1
  obtain ⟨second, secondEq⟩ := shifted_complete positive center.2 target.2 near.2.2.2 near.2.2.1
  apply Flatten.mem_flatMap.mpr
  refine ⟨center, crossing, ?_⟩
  apply Map.mem_map.mpr
  refine ⟨(first, second), mem_offsets _, ?_⟩
  exact Prod.ext firstEq secondEq

/-- Every retained occurrence is within radius three of an actual retained crossing. -/
theorem near_of_mem_neighborhood {n : Nat} (positive : 0 < n) (target : Index n)
    (member : target ∈ neighborhood positive) :
    ∃ center, center ∈ crossings n ∧ Near center target := by
  obtain ⟨center, crossing, fromCenter⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨offset, _, equal⟩ := Map.mem_map.mp fromCenter
  have first := shifted_near positive center.1 offset.1
  have second := shifted_near positive center.2 offset.2
  cases equal
  exact ⟨center, crossing, first.2, first.1, second.2, second.1⟩

/-- The retained list has exactly 49 occurrences per retained crossing. -/
theorem neighborhood_length {n : Nat} (positive : 0 < n) :
    (neighborhood positive).length = (crossings n).length * 49 := by
  unfold neighborhood
  rewrite [Flatten.length_flatMap_map, offsets_length]
  rfl

/-- The retained list has at most 196 times the original grid width in occurrences. -/
theorem neighborhood_length_le {n : Nat} (positive : 0 < n) :
    (neighborhood positive).length ≤ 196 * n := by
  rewrite [neighborhood_length]
  have bound := crossings_length_le n
  omega0

/-- The multiplicity-counted neighborhood area is at most 196 mesh widths. -/
theorem neighborhoodArea_le {n : Nat} (positive : 0 < n) :
    neighborhoodArea positive ≤ (196 : Rational) / (n : Rational) := by
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  have meshNonnegative : (0 : Rational) ≤ 1 / (n : Rational) :=
    Field.div_nonneg_direct (by decide) positiveR.le
  have areaNonnegative : (0 : Rational) ≤ area n :=
    Arithmetic.mul_nonneg_direct meshNonnegative meshNonnegative
  have countBound := Fraction.Cast.Order.natCast_le_direct (neighborhood_length_le positive)
  rewrite [Fraction.Cast.natCast_mul_direct] at countBound
  change ((neighborhood positive).length : Rational) ≤ (196 : Rational) * (n : Rational) at countBound
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct countBound areaNonnegative
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational) positiveR.ne'
  calc
    neighborhoodArea positive ≤ ((196 : Rational) * (n : Rational)) * area n := scaled
    _ = (196 : Rational) * ((n : Rational) * (n : Rational)⁻¹) * (n : Rational)⁻¹ := by
      dsimp only [area]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (196 : Rational) / (n : Rational) := by
      rewrite [cancel, Fraction.Field.div_eq_mul_inv_direct]
      ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
