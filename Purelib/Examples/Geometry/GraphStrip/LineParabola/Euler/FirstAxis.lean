module

public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The rational first-axis Green estimate for the metric `(1+x)^2 I` -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.FirstAxis

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → Clock

/-- The positive first-axis connection coefficient of the square-conformal metric. -/
@[expose] public def reciprocal (x : Rational) : Rational := (1 + x)⁻¹

/-- Exact vertical-fibre evaluation of the original physical Gaussian density. -/
@[expose] public def fibre (height : Rational → Rational) (x : Rational) : Rational :=
  height x * reciprocal x ^ 2

/-- The signed connection coefficient along an original top graph directed towards decreasing first coordinate. -/
@[expose] public def top (slope : Rational → Rational) (x : Rational) : Rational :=
  -(slope x) * reciprocal x

/-- The negative endpoint term whose derivative is the sum of the two original coefficients. -/
@[expose] public def primitive (height : Rational → Rational) (x : Rational) : Rational :=
  -(height x * reciprocal x)

/-- A nonnegative first coordinate gives an original positive reciprocal with magnitude at most one. -/
public theorem reciprocal_bounds {x : Rational} (inside : 0 ≤ x) :
    0 < reciprocal x ∧ reciprocal x ≤ 1 := by
  have unit : (0 : Rational) < 1 := by decide +kernel
  have floor : (1 : Rational) ≤ 1 + x :=
    (by decide +kernel : (1 : Rational) = 1 + 0).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) inside)
  exact ⟨Field.inv_pos_direct (unit.trans_le floor),
    (Field.inv_le_inv_of_pos_direct unit floor).trans_eq (by decide +kernel)⟩

/-- The secant of the same original rational connection is its exact inverse product. -/
public theorem reciprocal_sub {x y : Rational} (first : 0 ≤ x) (last : 0 ≤ y) :
    reciprocal x - reciprocal y = (y - x) * (reciprocal x * reciprocal y) := by
  have firstPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1) first
  have lastPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1) last
  let a := 1 + x
  let b := 1 + y
  calc
    a⁻¹ - b⁻¹ = a⁻¹ * (b * b⁻¹) - b⁻¹ * (a * a⁻¹) := by
      rw [Fraction.Field.mul_inv_cancel b lastPositive.ne', Fraction.Field.mul_inv_cancel a firstPositive.ne']
      ring1
    _ = (b - a) * (a⁻¹ * b⁻¹) := by ring1
    _ = _ := by dsimp only [a, b, reciprocal]; ring1

/-- Multiplication by the original reciprocal does not enlarge absolute error. -/
private theorem abs_reciprocal_mul {x error : Rational} (inside : 0 ≤ x) :
    Fraction.abs (error * reciprocal x) ≤ Fraction.abs error := by
  have bounds := reciprocal_bounds inside
  rw [abs_mul_direct, abs_of_nonnegative bounds.1.le]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 (Arithmetic.abs_nonneg_direct _)).trans_eq (by ring1)

/-- One exact original secant pays the local defect between curvature plus connection and its endpoint difference.

The height and slope are the actual original graph laws. Their stated
second-order secant error and uniform bounds control the finite sample
without replacing either of the separately read coefficients.
-/
private theorem cell_paid (height slope : Rational → Rational) {start finish heightCeiling slopeCeiling bend : Rational}
    (first : 0 ≤ start) (ordered : start ≤ finish)
    (heightBound : Fraction.abs (height start) ≤ heightCeiling)
    (slopeBound : Fraction.abs (slope start) ≤ slopeCeiling)
    (secant : Fraction.abs (height finish - height start - (finish - start) * slope start) ≤
      bend * (finish - start) ^ 2) :
    Fraction.abs (primitive height finish - primitive height start -
      (finish - start) * (fibre height start + top slope start)) ≤
      (bend + slopeCeiling + heightCeiling) * (finish - start) ^ 2 := by
  let length := finish - start
  let firstInv := reciprocal start
  let lastInv := reciprocal finish
  let error := height finish - height start - length * slope start
  have last := first.trans ordered
  have reciprocalWidth : firstInv - lastInv = length * (firstInv * lastInv) := reciprocal_sub first last
  have decomposition :
      primitive height finish - primitive height start - length * (fibre height start + top slope start) =
        (-error) * lastInv + (length ^ 2 * slope start) * firstInv * lastInv +
          (length ^ 2 * (-height start)) * firstInv * firstInv * lastInv := by
    calc
      _ = (-error) * lastInv + length * slope start * (firstInv - lastInv) -
        length * height start * firstInv * (firstInv - lastInv) +
          height start * ((firstInv - lastInv) - length * (firstInv * lastInv)) := by
        change -(height finish * lastInv) - -(height start * firstInv) -
          length * (height start * firstInv ^ 2 + -slope start * firstInv) = _
        dsimp only [error]
        ring1
      _ = _ := by rw [reciprocalWidth]; ring1
  rw [decomposition]
  have second : Fraction.abs ((length ^ 2 * slope start) * firstInv * lastInv) ≤ slopeCeiling * length ^ 2 := by
    apply (abs_reciprocal_mul last).trans
    apply (abs_reciprocal_mul first).trans
    rw [abs_mul_direct, abs_of_nonnegative (Arithmetic.sq_nonneg_direct length)]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct slopeBound (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1)
  have third : Fraction.abs ((length ^ 2 * (-height start)) * firstInv * firstInv * lastInv) ≤
      heightCeiling * length ^ 2 := by
    apply (abs_reciprocal_mul last).trans
    apply (abs_reciprocal_mul first).trans
    apply (abs_reciprocal_mul first).trans
    rw [abs_mul_direct, abs_of_nonnegative (Arithmetic.sq_nonneg_direct length), abs_neg_direct]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct heightBound (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1)
  have firstPaid : Fraction.abs ((-error) * lastInv) ≤ bend * length ^ 2 := by
    apply (abs_reciprocal_mul last).trans
    rw [abs_neg_direct]
    exact secant
  calc
    _ ≤ Fraction.abs ((-error) * lastInv + (length ^ 2 * slope start) * firstInv * lastInv) +
      Fraction.abs ((length ^ 2 * (-height start)) * firstInv * firstInv * lastInv) := abs_add_le_direct _ _
    _ ≤ (bend * length ^ 2 + slopeCeiling * length ^ 2) + heightCeiling * length ^ 2 :=
      Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid second)) third
    _ = _ := by ring1

/-- On the same original cells, adding the two separately sampled coefficients gives their combined fold. -/
private theorem reading_add (cells : List Clock) (first last : Rational → Rational) :
    Clock.taggedReading cells (fun x => first x + last x) =
      Clock.taggedReading cells first + Clock.taggedReading cells last := by
  have same : Clock.taggedReading cells (fun x => first x + last x) =
      Clock.taggedReading cells (fun x => (1 : Rational) * first x + last x) :=
    Clock.taggedReading_congr cells (fun cell _ =>
      congrArg (fun value : Rational => value + last cell.start) (Fraction.Field.one_mul (first cell.start)).symm)
  exact same.trans ((Clock.taggedReading_linear cells 1 first last).trans
    (congrArg (fun value : Rational => value + Clock.taggedReading cells last)
      (Fraction.Field.one_mul (Clock.taggedReading cells first))))

/-- The original curvature-fibre and top-connection samples telescope up to the square-width secant rate.

Both finite reads retain their own original coefficients and use the same
actual dyadic horizontal tags. The exact local secant estimate controls
the difference from the original endpoint term on every retained cell.
-/
public theorem tagged_green (span : Bounds) (depth : Nat) (height slope : Rational → Rational)
    {heightCeiling slopeCeiling bend : Rational} (nonnegative : 0 ≤ span.lower)
    (heightBound : ∀ x, span.Contains x → Fraction.abs (height x) ≤ heightCeiling)
    (slopeBound : ∀ x, span.Contains x → Fraction.abs (slope x) ≤ slopeCeiling)
    (secant : ∀ x y, span.Contains x → span.Contains y → x ≤ y →
      Fraction.abs (height y - height x - (y - x) * slope x) ≤ bend * (y - x) ^ 2) :
    let cells := Clock.dyadic span depth
    Fraction.abs (Clock.taggedReading cells (fibre height) + Clock.taggedReading cells (top slope) -
      (primitive height span.upper - primitive height span.lower)) ≤
      (bend + slopeCeiling + heightCeiling) * span.width ^ 2 * (1 / 2 : Rational) ^ depth := by
  let cells := Clock.dyadic span depth
  let rate := bend + slopeCeiling + heightCeiling
  let step := span.width * (1 / 2 : Rational) ^ depth
  have estimate := (Clock.dyadic_chain span depth).taggedReading_sub_endpoint_le (primitive height)
    (fun x => fibre height x + top slope x) (error := rate * step) (fun cell member => by
      have within := Clock.dyadic_contained span depth member
      have ordered := Clock.dyadic_ordered span depth cell member
      have paid := cell_paid height slope (nonnegative.trans within.1.1) ordered
        (heightBound cell.start within.1) (slopeBound cell.start within.1)
        (secant cell.start cell.finish within.1 within.2 ordered)
      have weight := Clock.dyadic_signedLength span depth member
      change Fraction.abs (primitive height cell.finish - primitive height cell.start -
        cell.signedLength * (fibre height cell.start + top slope cell.start)) ≤ cell.signedLength * (rate * step)
      have equal : rate * cell.signedLength ^ 2 = cell.signedLength * (rate * step) := by
        rw [weight]
        dsimp only [step]
        ring1
      exact paid.trans_eq equal)
  rw [abs_sub_comm_direct, reading_add] at estimate
  exact estimate.trans_eq (by change span.width * (rate * step) = _; dsimp only [step]; ring1)

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.FirstAxis
