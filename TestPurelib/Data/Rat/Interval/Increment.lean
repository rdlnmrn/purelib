module
import Purelib.Data.Rat.Interval.Increment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! A finite quadratic increment estimate on the rational unit segment. -/

namespace TestPurelib.Data.Rat.Interval.Increment

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A rational square on the original unit interval. -/
private def square (point : Fraction.Rational) : Fraction.Rational := point ^ 2

/-- Its finite local lower bound retains a nonzero quadratic remainder. -/
private theorem localBound {first last : Fraction.Rational}
    (_firstInside : (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval).Contains first)
    (lastInside : (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval).Contains last) (ordered : last ≤ first) :
    0 * (first - last) - 1 * (first - last) ^ 2 ≤ square first - square last := by
  have distance := Arithmetic.sub_nonneg_direct ordered
  have product := Arithmetic.mul_nonneg_direct lastInside.1 distance
  have squared := Arithmetic.sq_nonneg_direct (first - last)
  have twice := Arithmetic.add_le_add_direct product product
  have squares := Arithmetic.add_le_add_direct squared squared
  have all := Arithmetic.add_le_add_direct twice squares
  have identity : 0 * (first - last) - 1 * (first - last) ^ 2 +
      (last * (first - last) + last * (first - last) +
        ((first - last) ^ 2 + (first - last) ^ 2)) = square first - square last := by
    unfold square
    ring1
  have zero : (0 : Fraction.Rational) + 0 + (0 + 0) = 0 := by decide
  rw [zero] at all
  have shifted := Arithmetic.add_le_add_right_direct all
    (0 * (first - last) - 1 * (first - last) ^ 2)
  have commute : (last * (first - last) + last * (first - last) +
      ((first - last) ^ 2 + (first - last) ^ 2)) +
      (0 * (first - last) - 1 * (first - last) ^ 2) = square first - square last := by
    rw [← identity]
    ring1
  rw [Fraction.Field.zero_add, commute] at shifted
  exact shifted

example {first last : Fraction.Rational}
    (firstInside : (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval).Contains first)
    (lastInside : (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval).Contains last) (ordered : last ≤ first) :
    0 * (first - last) ≤ square first - square last :=
  Purelib.Data.Rat.Interval.Increment.remove_quadratic square ⟨0, 1, by decide⟩ 0 1 localBound
    firstInside lastInside ordered

/-- Removing a fourth-order remainder by finite midpoint subdivision recovers a quadratic bound. -/
example {x y : Fraction.Rational}
    (xInside : (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval.Bounds).Contains x)
    (yInside : (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval.Bounds).Contains y) :
    (x - y) ^ 2 ≤ 1 * (x - y) ^ 2 :=
  Purelib.Data.Rat.Interval.Increment.remove_quartic_of_split
    (fun a b => (a - b) ^ 2) ⟨0, 1, by decide⟩
    (fun {a b} _ _ => by
      have id : (a - b) ^ 2 = 2 * ((a - (a + b) / 2) ^ 2 + ((a + b) / 2 - b) ^ 2) := by
        have h := Fraction.Field.div_mul_cancel_of_ne (a + b) 2 (by decide +kernel)
        apply Fraction.Field.mul_right_cancel_of_ne (c := (4 : Fraction.Rational)) (by decide +kernel)
        calc
          (a - b) ^ 2 * 4 = 4 * (a - b) ^ 2 := by ring1
          _ = 2 * ((2 * a - (a + b)) ^ 2 + ((a + b) - 2 * b) ^ 2) := by ring1
          _ = 2 * ((2 * a - (a + b) / 2 * 2) ^ 2 + ((a + b) / 2 * 2 - 2 * b) ^ 2) := by rw [h]
          _ = 2 * ((a - (a + b) / 2) ^ 2 + ((a + b) / 2 - b) ^ 2) * 4 := by ring1
      exact id.le)
    1 1
    (fun {a b} _ _ => by
      have fourth : 0 ≤ (a - b) ^ 4 :=
        (Fraction.Order.Arithmetic.pow_nonneg_direct (Fraction.Order.Arithmetic.sq_nonneg_direct (a - b)) 2).trans_eq
          (by ring1)
      have added := Fraction.Order.Arithmetic.add_le_add_direct
        (Fraction.Order.Basic.le_refl ((a - b) ^ 2)) fourth
      exact (by ring1 : (a - b) ^ 2 = (a - b) ^ 2 + 0).trans_le (added.trans_eq (by ring1)))
    xInside yInside

end TestPurelib.Data.Rat.Interval.Increment
