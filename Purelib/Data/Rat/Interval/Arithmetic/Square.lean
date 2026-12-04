module

public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Exact square enclosures for displayed rational bounds -/

namespace Purelib.Data.Rat.Interval.Bounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Enclose every square attained on the original interval.

The lower endpoint is zero when the interval contains zero. Otherwise it
is the smaller endpoint square. The upper endpoint is the larger
endpoint square in both cases.
-/
public def square (bounds : Bounds) : Bounds :=
  let squared := Interval.square ⟨bounds.lower, bounds.upper, bounds.valid⟩
  ⟨squared.lower, squared.upper, squared.valid⟩

/-- The squared bounds contain the square of every original contained value. -/
public theorem square_contains {bounds : Bounds} {point : Rational} (inside : bounds.Contains point) :
    bounds.square.Contains (point ^ 2) :=
  Interval.square_contains (bound := ⟨bounds.lower, bounds.upper, bounds.valid⟩) inside

/-- The square's lower endpoint is zero when the original interval contains zero. -/
public theorem square_lower_of_crossesZero (bounds : Bounds) (crosses : bounds.Contains 0) :
    bounds.square.lower = 0 :=
  Interval.square_lower_of_crossesZero ⟨bounds.lower, bounds.upper, bounds.valid⟩ crosses

/-- The upper endpoint is the larger of the original endpoint squares. -/
public theorem square_upper (bounds : Bounds) :
    bounds.square.upper = max (bounds.lower ^ 2) (bounds.upper ^ 2) :=
  Interval.square_upper ⟨bounds.lower, bounds.upper, bounds.valid⟩

/-- When the original interval excludes zero, the lower endpoint is the smaller endpoint square. -/
public theorem square_lower_of_not_crossesZero (bounds : Bounds)
    (excluded : ¬ (bounds.lower ≤ 0 ∧ 0 ≤ bounds.upper)) :
    bounds.square.lower = min (bounds.lower ^ 2) (bounds.upper ^ 2) :=
  Interval.square_lower_of_not_crossesZero ⟨bounds.lower, bounds.upper, bounds.valid⟩ excluded

/-- The squared interval has a positive lower endpoint when its original endpoints exclude zero. -/
public theorem square_lower_pos (bounds : Bounds) (excludes : ¬ bounds.Contains 0) : 0 < bounds.square.lower := by
  rw [bounds.square_lower_of_not_crossesZero excludes]
  have lowerNonzero : bounds.lower ≠ 0 := fun zero => excludes (zero ▸ ⟨le_rfl, bounds.valid⟩)
  have upperNonzero : bounds.upper ≠ 0 := fun zero => excludes (zero ▸ ⟨bounds.valid, le_rfl⟩)
  exact Basic.lt_min (Arithmetic.exact_rational_sq_pos lowerNonzero) (Arithmetic.exact_rational_sq_pos upperNonzero)

end Purelib.Data.Rat.Interval.Bounds
