module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Int.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

section
public section

/-!
# Exact rational floor and reciprocal-ceiling bounds

Integer bounds identify the floor of the original rational. A positive
rational width also determines a finite reciprocal-ceiling mesh count whose
reciprocal is strictly below that width.
-/

namespace Purelib.Data.Rat.Rounding.Floor.Bounds

open Purelib.Data.Rat in
/-- A rational between an integer and its successor has that integer as its computed floor. -/
theorem floor_eq_of_bounds (integer : Int) (value : Fraction.Rational)
    (lower : Fraction.Cast.fromInt integer ≤ value)
    (upper : value < Fraction.Cast.fromInt (integer + 1)) :
    Rounding.Floor.floor value = integer := by
  have below : integer ≤ Rounding.Floor.floor value :=
    (Rounding.Floor.intCast_le_iff_floor integer value).mp (by
      simpa only [Fraction.Cast.intCast_eq_fromInt] using lower)
  have notAbove : ¬ integer + 1 ≤ Rounding.Floor.floor value := by
    intro above
    have bound := (Rounding.Floor.intCast_le_iff_floor (integer + 1) value).mpr above
    rw [Fraction.Cast.intCast_eq_fromInt] at bound
    exact (not_lt_of_ge bound) upper
  omega

private theorem succ_toNat_le_iff {value : Int} {count : Nat} (positive : 0 < count) :
    value.toNat + 1 ≤ count ↔ value < (count : Int) := by
  cases value with
  | ofNat n => exact Purelib.Data.Int.Order.natCast_lt_iff.symm
  | negSucc n =>
    change 0 < count ↔ Int.negSucc n < (count : Int)
    exact ⟨fun _ => by omega0, fun _ => positive⟩

/-- For a positive width, one plus the natural truncation of the floor of `amount / width` is the
least positive count whose share is strictly below that width, for any signed rational amount. -/
theorem div_natCast_lt_iff {amount width : Fraction.Rational} {count : Nat}
    (positive : 0 < width) (countPositive : 0 < count) :
    amount / (count : Fraction.Rational) < width ↔ (floor (amount / width)).toNat + 1 ≤ count := by
  let ratio := amount / width
  have cut := intCast_le_iff_floor (count : Int) ratio
  rw [Int.cast_natCast] at cut
  have countPos := Fraction.Cast.Order.natCast_pos_direct countPositive
  constructor
  · intro small
    have scaled := (Fraction.Order.Field.div_lt_iff_pos countPos).mp small
    rw [Fraction.Field.mul_comm] at scaled
    have below : ratio < (count : Fraction.Rational) := (Fraction.Order.Field.div_lt_iff_pos positive).mpr scaled
    exact (succ_toNat_le_iff countPositive).mpr
      (Purelib.Data.Int.Order.lt_of_not_le (fun above => below.2 (cut.mpr above)))
  · intro enough
    have strict := (succ_toNat_le_iff countPositive).mp enough
    have below : ratio < (count : Fraction.Rational) := Fraction.Order.Arithmetic.lt_of_not_ge_direct
      (fun above => (Purelib.Data.Int.Order.lt_iff_le_and_not_ge.mp strict).2 (cut.mp above))
    have scaled := (Fraction.Order.Field.div_lt_iff_pos positive).mp below
    rw [Fraction.Field.mul_comm] at scaled
    exact (Fraction.Order.Field.div_lt_iff_pos countPos).mpr scaled

/-- Dividing any rational amount by any count above the ceiling of its ratio to a positive width
gives a reading strictly below that width. -/
theorem div_lt_of_ceilNat_lt {amount width : Fraction.Rational} {count : Nat}
    (positive : 0 < width) (above : Rounding.Floor.ceilNat (amount / width) < count) :
    amount / (count : Fraction.Rational) < width := by
  let ratio := amount / width
  have pos := Nat.zero_lt_of_lt above
  have floorLe := (Fraction.Cast.Order.intCast_le_intCast_iff_direct (floor ratio) (ceil ratio)).mp
    (Fraction.Order.Basic.le_trans _ _ _ (intCast_floor_le ratio) (le_intCast_ceil ratio))
  have ceilLt := (succ_toNat_le_iff (value := ceil ratio) pos).mp above
  apply (div_natCast_lt_iff positive pos).mpr
  apply (succ_toNat_le_iff pos).mpr
  exact Purelib.Data.Int.Order.lt_of_not_le (fun reverse =>
    (Purelib.Data.Int.Order.lt_iff_le_and_not_ge.mp ceilLt).2 (Purelib.Data.Int.Order.le_trans reverse floorLe))

/-- The reciprocal of the computed ceiling-plus-one count is below a positive rational width. -/
theorem reciprocal_ceilNat_lt (width : Fraction.Rational) (positive : 0 < width) :
    1 / ((Rounding.Floor.ceilNat (1 / width) + 1 : Nat) : Fraction.Rational) < width :=
  div_lt_of_ceilNat_lt positive (Nat.lt_succ_self _)

end Purelib.Data.Rat.Rounding.Floor.Bounds

end
