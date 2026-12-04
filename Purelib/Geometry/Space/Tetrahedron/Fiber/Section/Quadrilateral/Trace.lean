module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Quadrilateral
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Affine seam traces in the original pair of complementary edge coordinates -/

namespace Purelib.Geometry.Space.Tetrahedron.Quadrilateral

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

set_option genInjectivity false in
/-- A scalar affine seam at the section crossing is bilinear in the two original edge coordinates. -/
public structure Trace where
  /-- The constant coefficient. -/
  constant : Rational
  /-- The coefficient of the first edge coordinate. -/
  first : Rational
  /-- The coefficient of the last edge coordinate. -/
  last : Rational
  /-- The coefficient of the product of the two coordinates. -/
  mixed : Rational

namespace Trace

/-- The part of the trace independent of the last edge coordinate. -/
@[expose] public def offset (trace : Trace) (first : Rational) : Rational :=
  trace.constant + trace.first * first

/-- The coefficient of the last edge coordinate at a fixed first coordinate. -/
@[expose] public def vertical (trace : Trace) (first : Rational) : Rational :=
  trace.last + trace.mixed * first

/-- The bilinear level in the original normalized edge coordinates. -/
public def level (trace : Trace) (first last : Rational) : Rational :=
  trace.offset first + trace.vertical first * last

/-- Compile the original interpolant and affine seam vertex values into their bilinear trace.

The trace is the positive-scaled affine seam value at the original
section, wherever the interpolant crosses from negative to positive.
-/
@[expose] public def ofAffine (values seam : Fin 4 → Rational) : Trace :=
  let firstValue := values 1 - values 0
  let lastValue := values 3 - values 2
  let firstSeam := seam 1 - seam 0
  let lastSeam := seam 3 - seam 2
  ⟨values 2 * seam 0 - values 0 * seam 2,
    values 2 * firstSeam - firstValue * seam 2,
    lastValue * seam 0 - values 0 * lastSeam,
    lastValue * firstSeam - firstValue * lastSeam⟩

/-- The trace is the cross product of the same four original endpoint readings. -/
public theorem level_eq_endpoint (fiber : Fiber labels) (values seam : Fin 4 → Rational) :
    (ofAffine values seam).level (fiber.first.weight 1) (fiber.last.weight 3) =
      fiber.last.affine values * fiber.first.affine seam - fiber.first.affine values * fiber.last.affine seam := by
  rw [first_affine fiber values, last_affine fiber values, first_affine fiber seam, last_affine fiber seam]
  unfold level offset vertical ofAffine
  ring1

/-- A retained original section root evaluates its trace with a strictly positive normalizer.

The original endpoint order is negative to positive. The factor is the
difference of the original interpolant readings at those exact endpoints.
-/
public theorem level_at_zero (fiber : Fiber labels) (values seam : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (zero : (fiber.atTime time lower upper).affine values = 0) :
    0 < fiber.last.affine values - fiber.first.affine values ∧
      (ofAffine values seam).level (fiber.first.weight 1) (fiber.last.weight 3) =
        (fiber.last.affine values - fiber.first.affine values) * (fiber.atTime time lower upper).affine seam := by
  refine ⟨Arithmetic.sub_pos_direct (negative.trans positive), ?_⟩
  rw [level_eq_endpoint, fiber.atTime_affine]
  rw [fiber.atTime_affine] at zero
  calc
    _ = (fiber.last.affine values - fiber.first.affine values) *
          ((1 - time) * fiber.first.affine seam + time * fiber.last.affine seam) +
        ((1 - time) * fiber.first.affine values + time * fiber.last.affine values) *
          (fiber.first.affine seam - fiber.last.affine seam) := by ring1
    _ = _ := by rw [zero, zero_mul, add_zero]

/-- The pulled-back weak side is exactly the original affine seam side at its retained section root. -/
public theorem level_nonneg_iff (fiber : Fiber labels) (values seam : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (zero : (fiber.atTime time lower upper).affine values = 0) :
    0 ≤ (ofAffine values seam).level (fiber.first.weight 1) (fiber.last.weight 3) ↔
      0 ≤ (fiber.atTime time lower upper).affine seam := by
  have scaled := level_at_zero fiber values seam negative positive time lower upper zero
  rw [scaled.2]
  constructor
  · intro inside
    rw [mul_comm] at inside
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := fiber.last.affine values - fiber.first.affine values)
    · rw [zero_mul]
      exact inside
    · exact scaled.1
  · intro inside
    exact Arithmetic.mul_nonneg_direct scaled.1.le inside

/-- The pulled-back zero trace is exactly the original affine seam at its retained section root. -/
public theorem level_zero_iff (fiber : Fiber labels) (values seam : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (zero : (fiber.atTime time lower upper).affine values = 0) :
    (ofAffine values seam).level (fiber.first.weight 1) (fiber.last.weight 3) = 0 ↔
      (fiber.atTime time lower upper).affine seam = 0 := by
  have scaled := level_at_zero fiber values seam negative positive time lower upper zero
  rw [scaled.2]
  constructor
  · intro product
    by_cases seamZero : (fiber.atTime time lower upper).affine seam = 0
    · exact seamZero
    · exact (Fraction.Field.mul_ne_zero_direct scaled.1.ne' seamZero product).elim
  · intro seamZero
    rw [seamZero, mul_zero]

/-- The last edge coordinate of a trace presented as a graph over the first coordinate. -/
@[expose] public def ordinate (trace : Trace) (first : Rational) : Rational :=
  -(trace.offset first) / trace.vertical first

/-- A nonzero vertical coefficient makes the original trace vanish at its rational ordinate. -/
public theorem level_ordinate (trace : Trace) (first : Rational) (nonzero : trace.vertical first ≠ 0) :
    trace.level first (trace.ordinate first) = 0 := by
  unfold level ordinate
  rw [mul_comm (trace.vertical first), Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  ring1

/-- At a nonvertical trace, the original seam level vanishes only at its graph ordinate. -/
public theorem level_eq_zero_iff (trace : Trace) (first last : Rational) (nonzero : trace.vertical first ≠ 0) :
    trace.level first last = 0 ↔ last = trace.ordinate first := by
  constructor
  · intro zero
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      last * trace.vertical first = trace.level first last - trace.offset first := by unfold level; ring1
      _ = trace.ordinate first * trace.vertical first := by
        rw [zero]
        unfold ordinate
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
        ring1
  · intro same
    exact same ▸ trace.level_ordinate first nonzero

end Trace

end Purelib.Geometry.Space.Tetrahedron.Quadrilateral
