module

public import Purelib.Geometry.Surfaces.Implicit.ValueRange
public import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-!
# Signed crossings along original coordinate fibers

An original transverse coordinate bank fixes a fiber through the rational
box. An interval for the exact polynomial secant controls its orientation
everywhere. Certified endpoint signs then initialize a nested root bracket.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- A fiber through the original box fixes all but one spatial coordinate. -/
public structure Fiber (box : Box) where
  /-- The original varying coordinate. -/
  direction : Fin 3
  /-- The original transverse coordinates. -/
  base : Fin 3 → Rational
  /-- Every transverse coordinate belongs to its original interval. -/
  base_inside : ∀ coordinate, coordinate ≠ direction → (box.axis coordinate).Contains (base coordinate)

namespace Fiber

/-- Form the original point whose selected coordinate has the supplied value. -/
@[expose] public def point {box : Box} (fiber : Fiber box) (parameter : Rational) (coordinate : Fin 3) : Rational :=
  if coordinate = fiber.direction then parameter else fiber.base coordinate

/-- The original point reads the supplied parameter in the selected coordinate. -/
public theorem point_direction {box : Box} (fiber : Fiber box) (parameter : Rational) :
    fiber.point parameter fiber.direction = parameter :=
  ite_eq_left rfl

/-- The original point reads the retained coordinate off the varying axis. -/
public theorem point_transverse {box : Box} (fiber : Fiber box) (parameter : Rational) (coordinate : Fin 3)
    (different : coordinate ≠ fiber.direction) : fiber.point parameter coordinate = fiber.base coordinate :=
  ite_eq_right different

/-- A parameter in the original axis interval gives an original in-box point. -/
public theorem point_inside {box : Box} (fiber : Fiber box) {parameter : Rational}
    (inside : (box.axis fiber.direction).Contains parameter) : box.Contains (fiber.point parameter) := by
  intro coordinate
  if same : coordinate = fiber.direction then
    subst coordinate
    rewrite [fiber.point_direction parameter]
    exact inside
  else
    rewrite [fiber.point_transverse parameter coordinate same]
    exact fiber.base_inside coordinate same

end Fiber

set_option genInjectivity false in
/-- The retained range of exact differences per unit along the specified original axis. -/
public structure AxisSecants (equation : Sparse Rational 3) (box : Box) (direction : Fin 3) where
  /-- The original signed interval for quotients, including coincident endpoints. -/
  range : Bounds
  /-- The retained range reads back to the same equation, box and selected direction. -/
  range_eq : range = equation.encloseSecant box.axis direction

namespace AxisSecants

/-- Compute the original equation's axis secant enclosure once. -/
public def ofEquation (equation : Sparse Rational 3) (box : Box) (direction : Fin 3) :
    AxisSecants equation box direction :=
  ⟨equation.encloseSecant box.axis direction, rfl⟩

/-- The exact partial derivative at an original in-box point lies in the same axis secant interval. -/
public theorem derivative_contains {equation : Sparse Rational 3} {box : Box} {direction : Fin 3}
    (saved : AxisSecants equation box direction) {point : Fin 3 → Rational} (inside : box.Contains point) :
    saved.range.Contains ((equation.coordinateDerivative direction).eval point) := by
  rw [saved.range_eq]
  exact equation.derivative_mem_encloseSecant box.axis direction point inside

/-- On the original fiber, each polynomial difference is the axis difference times an enclosed secant. -/
public theorem factor {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) {first last : Rational}
    (firstInside : (box.axis fiber.direction).Contains first)
    (lastInside : (box.axis fiber.direction).Contains last) :
    ∃ slope, saved.range.Contains slope ∧
      equation.eval (fiber.point last) - equation.eval (fiber.point first) = (last - first) * slope := by
  have original := equation.eval_sub_eq_mul_secant box.axis fiber.direction (fiber.point first) (fiber.point last)
    (fiber.point_inside firstInside) (fiber.point_inside lastInside)
    (fun coordinate different =>
      (fiber.point_transverse first coordinate different).trans (fiber.point_transverse last coordinate different).symm)
  rewrite [fiber.point_direction first, fiber.point_direction last] at original
  rewrite [saved.range_eq]
  exact original

/-- The oriented evaluation measures the original equation along its fiber with increasing sign. -/
public def orientedEval {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range) (parameter : Rational) :
    Rational :=
  match sign with
  | .positive _ => equation.eval (fiber.point parameter)
  | .negative _ => -equation.eval (fiber.point parameter)

/-- A positive axis evaluates the original equation without reversal. -/
public theorem orientedEval_positive {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (positive : 0 < saved.range.lower) (parameter : Rational) :
    saved.orientedEval (fiber := fiber) (.positive positive) parameter = equation.eval (fiber.point parameter) :=
  (rfl)

/-- A negative axis reverses the sign of the original equation. -/
public theorem orientedEval_negative {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (negative : saved.range.upper < 0) (parameter : Rational) :
    saved.orientedEval (fiber := fiber) (.negative negative) parameter = -equation.eval (fiber.point parameter) :=
  (rfl)

/-- The oriented value on the original fiber is strictly increasing between contained parameters. -/
public theorem orientedEval_lt {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range) {first last : Rational}
    (firstInside : (box.axis fiber.direction).Contains first)
    (lastInside : (box.axis fiber.direction).Contains last)
    (ordered : first < last) :
    saved.orientedEval (fiber := fiber) sign first < saved.orientedEval (fiber := fiber) sign last := by
  rcases saved.factor (fiber := fiber) firstInside lastInside with ⟨slope, inside, exactFactor⟩
  have axisGap := Arithmetic.sub_pos_direct ordered
  cases sign with
  | positive positive =>
    change equation.eval (fiber.point first) < equation.eval (fiber.point last)
    apply Arithmetic.lt_of_sub_pos_direct
    rewrite [exactFactor]
    exact Arithmetic.mul_pos_direct axisGap (positive.trans_le inside.1)
  | negative negative =>
    change -equation.eval (fiber.point first) < -equation.eval (fiber.point last)
    apply Arithmetic.neg_lt_neg_direct
    apply Arithmetic.lt_of_sub_neg_direct
    rewrite [exactFactor]
    exact Arithmetic.mul_neg_of_pos_of_neg_direct axisGap (inside.2.trans_lt negative)

/-- Initialize the original axis bracket after certifying both oriented endpoint comparisons. -/
public def bracket {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range)
    (below : saved.orientedEval (fiber := fiber) sign (box.axis fiber.direction).lower ≤ 0)
    (above : 0 ≤ saved.orientedEval (fiber := fiber) sign (box.axis fiber.direction).upper) :
    Bracket (saved.orientedEval (fiber := fiber) sign) 0 :=
  Bracket.ofInterval _ 0 (box.axis fiber.direction) below above

/-- The initial axis bracket keeps the entire original axis interval. -/
public theorem bracket_interval {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range)
    (below : saved.orientedEval (fiber := fiber) sign (box.axis fiber.direction).lower ≤ 0)
    (above : 0 ≤ saved.orientedEval (fiber := fiber) sign (box.axis fiber.direction).upper) :
    (saved.bracket (fiber := fiber) sign below above).interval = box.axis fiber.direction :=
  (rfl)

/-- The finite lower clock is an original in-box point with residual bounded by the actual image bracket.

The two cached observations bound the oriented map's zero target. Their
difference bounds the absolute value at the retained lower parameter.
-/
public theorem lower_residual_le {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range)
    (retained : Bracket (saved.orientedEval (fiber := fiber) sign) 0) :
    Fraction.abs (equation.eval (fiber.point retained.interval.lower)) ≤ retained.image.width := by
  let value := equation.eval (fiber.point retained.interval.lower)
  change Fraction.abs value ≤ retained.image.width
  have paid : -retained.lowerValue ≤ retained.image.width := by
    calc
      _ = 0 - retained.lowerValue := by ring1
      _ ≤ retained.upperValue - retained.lowerValue := Arithmetic.sub_le_sub_right_direct retained.above _
      _ = retained.image.width := rfl
  cases sign with
  | positive _ =>
    have observed : retained.lowerValue = value := retained.lower_eq
    have nonpositive := retained.below
    rw [observed] at nonpositive
    rw [Purelib.Data.Rat.Bounds.Abs.abs_of_nonpositive nonpositive, ← observed]
    exact paid
  | negative _ =>
    have observed : retained.lowerValue = -value := retained.lower_eq
    have nonnegative := Arithmetic.neg_le_neg_direct retained.below
    rw [neg_zero, observed, neg_neg] at nonnegative
    rw [Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative nonnegative]
    rw [observed, neg_neg] at paid
    exact paid

/-- The actual image bracket contracts at most at the original signed secant ceiling times parameter width.

Both endpoint evaluations are read from the same bracket and same
oriented restriction. The coefficient is the magnitude of the farther
retained signed endpoint.
-/
public theorem image_width_le {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range)
    (retained : Bracket (saved.orientedEval (fiber := fiber) sign) 0)
    (refines : retained.interval.Refines (box.axis fiber.direction)) :
    retained.image.width ≤ max (-saved.range.lower) saved.range.upper * retained.interval.width := by
  have lower : (box.axis fiber.direction).Contains retained.interval.lower :=
    ⟨refines.1, retained.interval.valid.trans refines.2⟩
  have upper : (box.axis fiber.direction).Contains retained.interval.upper :=
    ⟨refines.1.trans retained.interval.valid, refines.2⟩
  rcases saved.factor (fiber := fiber) lower upper with ⟨factor, factorInside, factor_eq⟩
  change retained.upperValue - retained.lowerValue ≤ _
  rw [retained.upper_eq, retained.lower_eq]
  have factorWidth : _ = retained.interval.width * factor := factor_eq
  cases sign with
  | positive _ =>
    change equation.eval (fiber.point retained.interval.upper) - equation.eval (fiber.point retained.interval.lower)
      ≤ _
    rw [factorWidth, mul_comm retained.interval.width factor]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (factorInside.2.trans (Basic.le_max_right _ _)) retained.interval.width_nonneg
  | negative _ =>
    change -equation.eval (fiber.point retained.interval.upper) -
      -equation.eval (fiber.point retained.interval.lower) ≤ _
    have factorNeg : -equation.eval (fiber.point retained.interval.upper) -
        -equation.eval (fiber.point retained.interval.lower) = (-factor) * retained.interval.width := by
      calc
        _ = -(equation.eval (fiber.point retained.interval.upper) -
          equation.eval (fiber.point retained.interval.lower)) := by ring1
        _ = _ := by rw [factorWidth]; ring1
    rw [factorNeg]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((Arithmetic.neg_le_neg_direct factorInside.1).trans (Basic.le_max_left _ _)) retained.interval.width_nonneg

/-- Every original zero in the axis interval belongs to the same retained refined bracket. -/
public theorem zero_inside {equation : Sparse Rational 3} {box : Box} {fiber : Fiber box}
    (saved : AxisSecants equation box fiber.direction) (sign : StrictSign saved.range)
    (retained : Bracket (saved.orientedEval (fiber := fiber) sign) 0)
    (refines : retained.interval.Refines (box.axis fiber.direction)) {parameter : Rational}
    (inside : (box.axis fiber.direction).Contains parameter) (zero : equation.eval (fiber.point parameter) = 0) :
    retained.interval.Contains parameter := by
  have orientedZero : saved.orientedEval (fiber := fiber) sign parameter = 0 := by
    cases sign with
    | positive _ => exact zero
    | negative _ =>
      change -equation.eval (fiber.point parameter) = 0
      rewrite [zero, neg_zero]
      rfl
  have lowerInside : (box.axis fiber.direction).Contains retained.interval.lower :=
    ⟨refines.1, retained.interval.valid.trans refines.2⟩
  have upperInside : (box.axis fiber.direction).Contains retained.interval.upper :=
    ⟨refines.1.trans retained.interval.valid, refines.2⟩
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro earlier
    have smaller := saved.orientedEval_lt (fiber := fiber) sign inside lowerInside earlier
    rewrite [orientedZero, ← retained.lower_eq] at smaller
    exact smaller.2 retained.below
  · apply Arithmetic.le_of_not_gt_direct
    intro later
    have smaller := saved.orientedEval_lt (fiber := fiber) sign upperInside inside later
    rewrite [← retained.upper_eq, orientedZero] at smaller
    exact smaller.2 retained.above

end AxisSecants

end Purelib.Geometry.Surfaces.Implicit
