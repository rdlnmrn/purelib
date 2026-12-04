module

public import Purelib.Geometry.Space.Box.Basic
public import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Signed value ranges of an implicit polynomial on its original box -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Interval (Bounds)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- A strict sign on a rational interval retains the corresponding nonzero endpoint. -/
public inductive StrictSign (range : Bounds) where
  /-- All values in the interval are positive. -/
  | positive (lowerPositive : 0 < range.lower)
  /-- All values in the interval are negative. -/
  | negative (upperNegative : range.upper < 0)

namespace StrictSign

/-- A value in the signed interval is nonzero. -/
public theorem ne_zero {range : Bounds} (sign : StrictSign range) {value : Rational}
    (inside : range.Contains value) : value ≠ 0 := by
  intro zero
  subst value
  cases sign with
  | positive lowerPositive => exact lowerPositive.2 inside.1
  | negative upperNegative => exact upperNegative.2 inside.2

/-- The positive distance of the nearest retained signed endpoint from zero. -/
public def margin {range : Bounds} (sign : StrictSign range) : Rational :=
  match sign with
  | .positive _ => range.lower
  | .negative _ => -range.upper

/-- A positive interval's margin is its original lower endpoint. -/
public theorem margin_positive {range : Bounds} (positive : 0 < range.lower) :
    (StrictSign.positive positive).margin = range.lower := (rfl)

/-- A negative interval's margin is the negation of its original upper endpoint. -/
public theorem margin_negative {range : Bounds} (negative : range.upper < 0) :
    (StrictSign.negative negative).margin = -range.upper := (rfl)

/-- The retained distance of the closest endpoint is strictly positive. -/
public theorem margin_pos {range : Bounds} (sign : StrictSign range) : 0 < sign.margin := by
  cases sign with
  | positive lowerPositive => exact lowerPositive
  | negative upperNegative =>
    change 0 < -range.upper
    have ordered := Arithmetic.neg_lt_neg_direct upperNegative
    rw [neg_zero] at ordered
    exact ordered

/-- The original signed interval gives a lower bound on every retained absolute value. -/
public theorem margin_le_abs {range : Bounds} (sign : StrictSign range) {value : Rational}
    (inside : range.Contains value) : sign.margin ≤ Fraction.abs value := by
  cases sign with
  | positive _ => exact inside.1.trans (Basic.le_max_left _ _)
  | negative _ => exact (Arithmetic.neg_le_neg_direct inside.2).trans (Basic.le_max_right _ _)

set_option genInjectivity false in
/-- A strict sign decision keeps its original interval and the checked endpoint evidence. -/
public inductive Check (range : Bounds) where
  /-- The original range excludes zero with a retained strict sign. -/
  | signed (sign : StrictSign range)
  /-- Both original endpoints allow zero. -/
  | possible (inside : range.Contains 0)

/-- Check the two retained endpoints of the original interval. -/
public def check (range : Bounds) : Check range :=
  if positive : 0 < range.lower then .signed (.positive positive)
  else if negative : range.upper < 0 then .signed (.negative negative)
  else .possible ⟨Arithmetic.le_of_not_gt_direct positive, Arithmetic.le_of_not_gt_direct negative⟩

end StrictSign

set_option genInjectivity false in
/-- The original equation's signed interval evaluation on a specified box. -/
public structure ValueRange (equation : Sparse Rational 3) (box : Box) where
  /-- The retained whole-box interval. -/
  range : Bounds
  /-- The interval was computed from the original equation and box. -/
  range_eq : range = equation.enclose box.axis

namespace ValueRange

/-- Compute the whole-box value range once from the original equation. -/
public def ofEquation (equation : Sparse Rational 3) (box : Box) : ValueRange equation box :=
  ⟨equation.enclose box.axis, rfl⟩

/-- The retained range contains the equation's value at every rational point in the original box. -/
public theorem contains {equation : Sparse Rational 3} {box : Box} (saved : ValueRange equation box)
    {point : Fin 3 → Rational} (inside : box.Contains point) : saved.range.Contains (equation.eval point) := by
  rewrite [saved.range_eq]
  exact equation.eval_mem_enclose box.axis point inside

/-- A strict sign in the original range excludes a zero at every rational point in its box. -/
public theorem eval_ne_zero {equation : Sparse Rational 3} {box : Box} (saved : ValueRange equation box)
    (sign : StrictSign saved.range) {point : Fin 3 → Rational} (inside : box.Contains point) :
    equation.eval point ≠ 0 :=
  sign.ne_zero (saved.contains inside)

end ValueRange

end Purelib.Geometry.Surfaces.Implicit
