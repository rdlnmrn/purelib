module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # Original squares meeting the axis chord

The closed-square test retains both endpoints of the original chord. Its
finite count is independent of any curved-region or integral comparison.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.Grid

/-- The original closed square can meet the chord `x + y = 1`. -/
@[expose] def ChordCrossing {n : Nat} (index : Index n) : Prop :=
  index.1.val + index.2.val ≤ n ∧ n ≤ (index.1.val + 1) + (index.2.val + 1)

/-- Decide the two original integer endpoint comparisons. -/
instance chordCrossingDecidable {n : Nat} (index : Index n) : Decidable (ChordCrossing index) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Retain the chord candidates in the original row-major square order. -/
@[expose] def chordSquares (n : Nat) : List (Index n) :=
  (squares n).filter fun index => decide (ChordCrossing index)

/-- The retained list contains exactly the original chord candidates. -/
theorem mem_chordSquares {n : Nat} (index : Index n) :
    index ∈ chordSquares n ↔ ChordCrossing index := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro crossing
    exact Filter.mem_filter.mpr ⟨squares_complete index, decide_eq_true crossing⟩

/-- The original lower endpoint sum scales to its two original integer indices. -/
private theorem lower_sum_scaled {n : Nat} (positive : 0 < n) (index : Index n) :
    (lower index.1 + lower index.2) * (n : Rational) =
      ((index.1.val + index.2.val : Nat) : Rational) := by
  change (Unit.node n index.1.castSucc + Unit.node n index.2.castSucc) * (n : Rational) = _
  calc
    _ = Unit.node n index.1.castSucc * (n : Rational) +
        Unit.node n index.2.castSucc * (n : Rational) := by ring1
    _ = (index.1.val : Rational) + (index.2.val : Rational) := by
      rw [Unit.node_scaled positive, Unit.node_scaled positive]
      rfl
    _ = _ := (Fraction.Cast.natCast_add_direct _ _).symm

/-- The original upper endpoint sum scales to its two original successor indices. -/
private theorem upper_sum_scaled {n : Nat} (positive : 0 < n) (index : Index n) :
    (upper index.1 + upper index.2) * (n : Rational) =
      (((index.1.val + 1) + (index.2.val + 1) : Nat) : Rational) := by
  change (Unit.node n index.1.succ + Unit.node n index.2.succ) * (n : Rational) = _
  calc
    _ = Unit.node n index.1.succ * (n : Rational) +
        Unit.node n index.2.succ * (n : Rational) := by ring1
    _ = ((index.1.val + 1 : Nat) : Rational) + ((index.2.val + 1 : Nat) : Rational) := by
      rw [Unit.node_scaled positive, Unit.node_scaled positive]
      rfl
    _ = _ := (Fraction.Cast.natCast_add_direct _ _).symm

/-- On a positive grid, the integer test is exactly the inclusive original endpoint test. -/
theorem chordCrossing_iff_endpoints {n : Nat} (positive : 0 < n) (index : Index n) :
    ChordCrossing index ↔
      lower index.1 + lower index.2 ≤ 1 ∧ 1 ≤ upper index.1 + upper index.2 := by
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  constructor
  · intro crossing
    constructor
    · apply Arithmetic.le_of_mul_le_mul_right_direct _ positiveR
      rw [lower_sum_scaled positive index]
      exact (Fraction.Cast.Order.natCast_le_direct crossing.1).trans_eq (by ring1)
    · apply Arithmetic.le_of_mul_le_mul_right_direct _ positiveR
      rw [upper_sum_scaled positive index]
      exact (show (1 : Rational) * (n : Rational) = (n : Rational) by ring1).le.trans
        (Fraction.Cast.Order.natCast_le_direct crossing.2)
  · intro endpoints
    constructor
    · apply Fraction.Cast.Order.natCast_le_iff_direct.mp
      have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct endpoints.1 positiveR.le
      rw [lower_sum_scaled positive index] at scaled
      exact scaled.trans_eq (by ring1)
    · apply Fraction.Cast.Order.natCast_le_iff_direct.mp
      have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct endpoints.2 positiveR.le
      rw [upper_sum_scaled positive index] at scaled
      exact (show (n : Rational) = (1 : Rational) * (n : Rational) by ring1).le.trans scaled

/-- Every original square containing a point on the actual closed chord is retained. -/
theorem chordCrossing_of_point {n : Nat} (positive : 0 < n) (index : Index n)
    (point : Purelib.Geometry.Plane.Point Rational) (inside : Contains index point)
    (onChord : point.x + point.y = 1) : ChordCrossing index := by
  apply (chordCrossing_iff_endpoints positive index).mpr
  have lower := Arithmetic.add_le_add_direct inside.1 inside.2.2.1
  have upper := Arithmetic.add_le_add_direct inside.2.1 inside.2.2.2
  exact ⟨lower.trans_eq onChord, onChord.symm.le.trans upper⟩

/-- Charge a square to its original row and its column residue modulo three. -/
private def chordCharge {n : Nat} (index : Index n) : Fin (3 * n) :=
  ⟨3 * index.1.val + index.2.val % 3, by
    have remainder := Nat.mod_lt index.2.val (by decide : 0 < 3)
    have bounded := index.1.isLt
    omega0⟩

/-- The charge is injective on actual chord candidates. -/
private theorem chordCharge_injective {n : Nat} (left right : Index n)
    (leftCross : ChordCrossing left) (rightCross : ChordCrossing right)
    (same : chordCharge left = chordCharge right) : left = right := by
  rcases left with ⟨i, j⟩
  rcases right with ⟨k, l⟩
  have equal := congrArg Fin.val same
  change 3 * i.val + j.val % 3 = 3 * k.val + l.val % 3 at equal
  have jMod := Nat.mod_lt j.val (by decide : 0 < 3)
  have lMod := Nat.mod_lt l.val (by decide : 0 < 3)
  have rows : i.val = k.val := by omega0
  cases Fin.ext rows
  change i.val + j.val ≤ n ∧ n ≤ (i.val + 1) + (j.val + 1) at leftCross
  change i.val + l.val ≤ n ∧ n ≤ (i.val + 1) + (l.val + 1) at rightCross
  have columns : j.val = l.val := by omega0
  cases Fin.ext columns
  rfl

/-- Mapping a duplicate-free list through a function injective on its members preserves uniqueness. -/
private theorem nodup_map_on {Alpha Beta : Type} (function : Alpha → Beta) :
    ∀ {entries : List Alpha}, entries.Nodup →
      (∀ first ∈ entries, ∀ second ∈ entries, function first = function second → first = second) →
      (entries.map function).Nodup
  | [], _, _ => .nil
  | head :: tail, unique, injective => by
      have parts := List.pairwise_cons.mp unique
      apply List.Pairwise.cons
      · intro value member equal
        obtain ⟨source, sourceMember, sourceEqual⟩ := Map.mem_map.mp member
        apply parts.1 source sourceMember
        exact injective head List.mem_cons_self source (List.mem_cons_of_mem head sourceMember)
          (equal.trans sourceEqual.symm)
      · apply nodup_map_on function parts.2
        intro first firstMember second secondMember equal
        exact injective first (List.mem_cons_of_mem head firstMember)
          second (List.mem_cons_of_mem head secondMember) equal

/-- At most three original closed squares per row meet the chord candidate test. -/
theorem chordSquares_length_le (n : Nat) : (chordSquares n).length ≤ 3 * n := by
  let selected := chordSquares n
  let carrier : List (Fin (3 * n)) := List.ofFn fun index => index
  have selectedUnique : selected.Nodup := Nodup.filter _ (squares_nodup n)
  have mappedUnique : (selected.map chordCharge).Nodup := by
    apply nodup_map_on chordCharge selectedUnique
    intro first firstMember second secondMember same
    exact chordCharge_injective first second ((mem_chordSquares first).mp firstMember)
      ((mem_chordSquares second).mp secondMember) same
  have carrierUnique : carrier.Nodup := OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
  have contained : ∀ value ∈ selected.map chordCharge, value ∈ carrier := by
    intro value _
    exact OfFn.Basic.mem_ofFn.mpr ⟨value, rfl⟩
  have bound := Nodup.nodup_length_le_of_mem mappedUnique carrierUnique contained
  change (selected.map chordCharge).length ≤ carrier.length at bound
  rewrite [Map.length_map, OfFn.Basic.length_ofFn] at bound
  exact bound

/-- The total content of the original closed chord-candidate squares. -/
@[expose] def chordArea (n : Nat) : Rational :=
  ((chordSquares n).length : Rational) * area n

/-- The original chord candidates have total content at most three mesh widths. -/
theorem chordArea_le {n : Nat} (positive : 0 < n) : chordArea n ≤ (3 : Rational) / (n : Rational) := by
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  have meshNonnegative : (0 : Rational) ≤ 1 / (n : Rational) :=
    Field.div_nonneg_direct (by decide) positiveR.le
  have areaNonnegative : (0 : Rational) ≤ area n :=
    Arithmetic.mul_nonneg_direct meshNonnegative meshNonnegative
  have countBound := Fraction.Cast.Order.natCast_le_direct (chordSquares_length_le n)
  rewrite [Fraction.Cast.natCast_mul_direct] at countBound
  change ((chordSquares n).length : Rational) ≤ (3 : Rational) * (n : Rational) at countBound
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct countBound areaNonnegative
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational) positiveR.ne'
  calc
    chordArea n ≤ ((3 : Rational) * (n : Rational)) * area n := scaled
    _ = (3 : Rational) * ((n : Rational) * (n : Rational)⁻¹) * (n : Rational)⁻¹ := by
      dsimp only [area]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (3 : Rational) / (n : Rational) := by
      rewrite [cancel, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The original dyadic chord-candidate content has the corresponding decreasing bound. -/
theorem chordArea_dyadic (depth : Nat) :
    chordArea (2 ^ depth) ≤ (3 : Rational) / ((2 ^ depth : Nat) : Rational) :=
  chordArea_le (Nat.pow_pos (by decide))

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
