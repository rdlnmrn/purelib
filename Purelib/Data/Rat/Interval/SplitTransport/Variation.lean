module

public import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Quantitative separation for increasing split transport -/

namespace Purelib.Data.Rat.Interval.SplitTransport

open Fraction.Order

/-- A scaled coordinate expands every ordered gap by at least the supplied slope floor. -/
private theorem scaled_gap {a b floor x y : Fraction.Rational} (positive : 0 < a) (atMostOne : a ≤ 1)
    (floorNonnegative : 0 ≤ floor) (floorBound : floor ≤ b) (ordered : x ≤ y) :
    (y - x) * floor ≤ y / a * b - x / a * b := by
  have contract : floor * a ≤ floor :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct atMostOne floorNonnegative).trans_eq
      (Fraction.Field.mul_one_direct floor)
  have ratio := (Field.le_div_iff_pos positive).mpr (contract.trans floorBound)
  calc
    _ ≤ (y - x) * (b / a) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct ratio (Arithmetic.sub_nonneg_direct ordered)
    _ = _ := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The right affine formula also holds at the split itself. -/
private theorem right_of_le {a b x : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1) (after : a ≤ x) :
    map a b x = 1 - (1 - x) / (1 - a) * (1 - b) := by
  by_cases early : x ≤ a
  · have same := Basic.le_antisymm _ _ early after
    rw [same, split_point aPos]
    have positive := Arithmetic.sub_pos_direct aEnd
    have ratio : (1 - a) / (1 - a) = 1 :=
      Fraction.Field.mul_right_cancel_of_ne positive.ne'
        ((Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').trans (Fraction.Field.one_mul _).symm)
    rw [ratio, Fraction.Field.one_mul]
    ring1
  · unfold map
    rw [ite_eq_right early]

/-- The right affine formula expands ordered gaps by the right slope floor. -/
private theorem right_gap {a b floor x y : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1)
    (floorNonnegative : 0 ≤ floor) (floorBound : floor ≤ 1 - b) (after : a ≤ x) (ordered : x ≤ y) :
    (y - x) * floor ≤ map a b y - map a b x := by
  rw [right_of_le aPos aEnd after, right_of_le aPos aEnd (after.trans ordered)]
  have width := Arithmetic.sub_pos_direct aEnd
  have atMostOne : 1 - a ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct aPos.le 1).trans_eq (by ring1)
  have paid := scaled_gap width atMostOne floorNonnegative floorBound
    (Arithmetic.sub_le_sub_left_direct ordered 1)
  exact (show (y - x) * floor = ((1 - x) - (1 - y)) * floor by ring1).trans_le
    (paid.trans_eq (by ring1))

/-- Each piece has the supplied lower slope, including when the inputs straddle the split. -/
private theorem ordered_gap {a b floor x y : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1)
    (floorNonnegative : 0 ≤ floor) (leftFloor : floor ≤ b) (rightFloor : floor ≤ 1 - b) (ordered : x ≤ y) :
    (y - x) * floor ≤ map a b y - map a b x := by
  by_cases before : y ≤ a
  · unfold map
    rw [ite_eq_left before, ite_eq_left (ordered.trans before)]
    exact scaled_gap aPos aEnd.le floorNonnegative leftFloor ordered
  · have lastAfter := (Arithmetic.lt_of_not_ge_direct before).le
    by_cases firstBefore : x ≤ a
    · have left : (a - x) * floor ≤ map a b a - map a b x := by
        unfold map
        rw [ite_eq_left (Basic.le_refl a), ite_eq_left firstBefore]
        exact scaled_gap aPos aEnd.le floorNonnegative leftFloor firstBefore
      have right := right_gap aPos aEnd floorNonnegative rightFloor (Basic.le_refl a) lastAfter
      exact (show (y - x) * floor = (a - x) * floor + (y - a) * floor by ring1).trans_le
        ((Arithmetic.add_le_add_direct left right).trans_eq (by ring1))
    · exact right_gap aPos aEnd floorNonnegative rightFloor (Arithmetic.lt_of_not_ge_direct firstBefore).le
        ordered

/-- A floor on both target lengths pays the original input gap from the measured image gap.

The two source pieces have lengths at most one. A nonnegative common
floor for the target pieces is therefore a lower bound on both slopes.
-/
public theorem abs_gap_lower {a b floor x y : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1)
    (floorNonnegative : 0 ≤ floor) (leftFloor : floor ≤ b) (rightFloor : floor ≤ 1 - b) :
    Fraction.abs (x - y) * floor ≤ Fraction.abs (map a b x - map a b y) := by
  by_cases ordered : x ≤ y
  · rw [Bounds.Abs.abs_sub_comm_direct x y,
      Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered),
      Bounds.Abs.abs_sub_comm_direct (map a b x) (map a b y)]
    exact (ordered_gap aPos aEnd floorNonnegative leftFloor rightFloor ordered).trans (Basic.le_max_left _ _)
  · have reverse := (Arithmetic.lt_of_not_ge_direct ordered).le
    rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct reverse)]
    exact (ordered_gap aPos aEnd floorNonnegative leftFloor rightFloor reverse).trans (Basic.le_max_left _ _)

end Purelib.Data.Rat.Interval.SplitTransport
