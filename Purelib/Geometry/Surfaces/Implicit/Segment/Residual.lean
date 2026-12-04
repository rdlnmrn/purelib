module

public import Purelib.Geometry.Surfaces.Implicit.Segment
public import Purelib.Geometry.Space.Box.Tetrahedra.Segment
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# A residual allowance for the whole original segment

The original root-box secant magnitudes pay the distance from a retained
endpoint evaluation at every unit clock. Each coordinate contributes
its own absolute endpoint gap.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SecantRanges

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3}

/-- Read the allowance from the cached endpoint value and the actual three coordinate gaps. -/
public def segmentAllowance (saved : SecantRanges equation box) (first last : Fin 3 → Rational)
    (firstValue : Rational) : Rational :=
  Fraction.abs firstValue +
    coordinatePairing (fun axis => Fraction.abs (last axis - first axis))
      (fun axis => (saved axis).range.magnitude)

/-- The computed allowance reads the original cached value and the three secant-weighted coordinate gaps. -/
public theorem segmentAllowance_eq (saved : SecantRanges equation box) (first last : Fin 3 → Rational)
    (firstValue : Rational) :
    saved.segmentAllowance first last firstValue = Fraction.abs firstValue +
      coordinatePairing (fun axis => Fraction.abs (last axis - first axis))
        (fun axis => (saved axis).range.magnitude) := (rfl)

/-- The computed allowance bounds every point of the original unit-clock segment. -/
public theorem segmentAllowance_covers (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (start : box.Contains first) (finish : box.Contains last)
    (firstValue : { value : Rational // value = equation.eval first }) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Fraction.abs (equation.eval (Box.segmentPoint first last time)) ≤
      saved.segmentAllowance first last firstValue.val := by
  let point := Box.segmentPoint first last time
  have inside := box.segmentPoint_contains start finish lower upper
  have axisPayment (axis : Fin 3) : Fraction.abs (point axis - first axis) * (saved axis).range.magnitude ≤
      Fraction.abs (last axis - first axis) * (saved axis).range.magnitude := by
    apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ (saved axis).range.magnitude_nonneg
    have displacement : point axis - first axis = (last axis - first axis) * time := by
      change first axis + (last axis - first axis) * time - first axis = _
      ring1
    rw [displacement, abs_mul_direct, abs_of_nonnegative lower]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (Arithmetic.abs_nonneg_direct _)).trans_eq
      (mul_one _)
  have changeBound := saved.abs_eval_sub_le start inside
  have total := changeBound.trans (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (axisPayment 0) (axisPayment 1)) (axisPayment 2))
  have read : equation.eval point = equation.eval first + (equation.eval point - equation.eval first) := by ring1
  calc
    _ = Fraction.abs (equation.eval first + (equation.eval point - equation.eval first)) :=
      congrArg Fraction.abs read
    _ ≤ Fraction.abs (equation.eval first) + Fraction.abs (equation.eval point - equation.eval first) :=
      abs_add_le_direct _ _
    _ ≤ _ := Arithmetic.add_le_add_direct (congrArg Fraction.abs firstValue.property.symm).le total

set_option genInjectivity false in
/-- One exact residual computation for the original segment and cached endpoint evaluation. -/
public structure SegmentResidual (saved : SecantRanges equation box) (first last : Fin 3 → Rational)
    (firstValue : { value : Rational // value = equation.eval first }) where
  /-- The computed uniform residual allowance. -/
  bound : Rational
  /-- The bound is the exact allowance from the original saved inputs. -/
  bound_eq : bound = saved.segmentAllowance first last firstValue.val
  /-- Every original unit-clock sample has absolute residual within this allowance. -/
  covers : ∀ time, 0 ≤ time → time ≤ 1 →
    Fraction.abs (equation.eval (Box.segmentPoint first last time)) ≤ bound

/-- Compute and retain the whole segment's original residual allowance once. -/
public def segmentResidual (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (start : box.Contains first) (finish : box.Contains last)
    (firstValue : { value : Rational // value = equation.eval first }) :
    SegmentResidual saved first last firstValue :=
  ⟨saved.segmentAllowance first last firstValue.val, rfl, saved.segmentAllowance_covers start finish firstValue⟩

end Purelib.Geometry.Surfaces.Implicit.SecantRanges
