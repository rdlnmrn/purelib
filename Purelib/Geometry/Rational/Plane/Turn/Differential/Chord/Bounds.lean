module

public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord
-- Use the literal unchanged affine tags and original turning kernel.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Uniform clock bounds for the original affine ray observation -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable (first last : Pair Rational 1)

/-- The two true original ray endpoints determine the constant signed chord numerator. -/
@[expose] public def chordNumerator : Rational := first.re * last.im - first.im * last.re

/-- Every tagged chord clock has the same bound from the exact numerator and actual squared norm floor. -/
private theorem chordReading_abs_le (clock : Quadrature) {floor : Rational} (positive : 0 < floor)
    (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor ≤ (chordPoint first last time).norm) :
    Fraction.abs (chordReading first last clock) ≤ Fraction.abs (chordNumerator first last) / floor := by
  let recorded := fun time => eta (chordPoint first last time) (chordIncrement first last)
  let fee := Fraction.abs (chordNumerator first last) / floor
  have measured (time : Rational) (low : 0 ≤ time) (hi : time ≤ 1) : Fraction.abs (recorded time) ≤ fee := by
    let denominator := (chordPoint first last time).norm
    have known : floor ≤ denominator := bounded time low hi
    have actual : recorded time = chordNumerator first last / denominator := by
      dsimp only [recorded, eta, chordPoint, chordIncrement, chordNumerator, denominator]
      congr 1
      ring1
    rw [actual, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
      abs_of_nonnegative (Field.inv_pos_direct (positive.trans_le known)).le]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Field.inv_le_inv_of_pos_direct positive known) (Arithmetic.abs_nonneg_direct _)
  have finite := clock.chain.taggedReading_sub_endpoint_le (fun _ => 0) recorded (error := fee)
    (fun cell member => by
      have weight : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (clock.ordered cell member)
      have start := (clock.contained member).1
      change Fraction.abs (0 - 0 - cell.signedLength * recorded cell.start) ≤ cell.signedLength * fee
      have split : 0 - 0 - cell.signedLength * recorded cell.start = -(cell.signedLength * recorded cell.start) :=
        by ring1
      rw [split, abs_neg_direct, abs_mul_direct, abs_of_nonnegative weight]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (measured cell.start start.1 start.2) weight)
  have signed : 0 - 0 - Cell.taggedReading clock.cells recorded = -(chordReading first last clock) := by
    unfold chordReading
    change 0 - 0 - Cell.taggedReading clock.cells recorded = -(Cell.taggedReading clock.cells recorded)
    ring1
  rw [signed, abs_neg_direct, show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at finite
  exact finite

/-- A fixed positive squared norm floor pays the affine reading by a linear endpoint-motion bound.

The endpoint gap is the larger absolute Cartesian displacement. A quarter
of the original squared floor checks separation along the entire segment.
The estimate holds on every original finite chord clock.
-/
public theorem chordReading_abs_le_gap (clock : Quadrature) {floor : Rational} (positive : 0 < floor)
    (original : floor ≤ first.norm) (near : (chordIncrement first last).norm ≤ floor / 4) :
    Fraction.abs (chordReading first last clock) ≤
      (Fraction.abs first.re + Fraction.abs first.im) *
        max (Fraction.abs (last.re - first.re)) (Fraction.abs (last.im - first.im)) / (floor / 4) := by
  let gap := max (Fraction.abs (last.re - first.re)) (Fraction.abs (last.im - first.im))
  have numerator : Fraction.abs (chordNumerator first last) ≤
      (Fraction.abs first.re + Fraction.abs first.im) * gap := by
    have moved : chordNumerator first last =
        first.re * (last.im - first.im) + -(first.im * (last.re - first.re)) := by
      unfold chordNumerator
      ring1
    rw [moved]
    apply (abs_add_le_direct _ _).trans
    rw [abs_neg_direct, abs_mul_direct, abs_mul_direct]
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) (Arithmetic.abs_nonneg_direct _))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left _ _) (Arithmetic.abs_nonneg_direct _))).trans_eq
      (by unfold gap; ring1)
  have minPositive : 0 < floor / 4 := Field.div_pos_direct positive (by decide +kernel)
  have paid := chordReading_abs_le first last clock minPositive
    (fun time low hi => chordPoint_norm_lower first last original near time low hi)
  exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct numerator (Field.inv_pos_direct minPositive).le)

/-- Read the original horizontal or vertical pivot on an actual affine ray. -/
private def chordPivot (imaginary : Bool) (ray : Pair Rational 1) : Rational :=
  if imaginary then ray.im else ray.re

/-- The two actual pivot values supply the squared floor for a same-half-plane chord. -/
public def chordPivotFloor (imaginary : Bool) : Rational :=
  min ((chordPivot imaginary first) ^ 2) ((chordPivot imaginary last) ^ 2)

/-- The exact signed numerator and the common pivot floor bound a half-plane chord's reading. -/
public def chordPivotAllowance (imaginary : Bool) : Rational :=
  Fraction.abs (chordNumerator first last) / chordPivotFloor first last imaginary

/-- A shared strict coordinate sign gives a positive floor from the two actual endpoints. -/
public theorem chordPivotFloor_pos (imaginary : Bool)
    (sameSign : 0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re)) :
    0 < chordPivotFloor first last imaginary := by
  let a := chordPivot imaginary first
  let b := chordPivot imaginary last
  have same : 0 < a * b := sameSign
  have aNonzero : a ≠ 0 := fun zero => same.ne' (by rw [zero]; ring1)
  have bNonzero : b ≠ 0 := fun zero => same.ne' (by rw [zero]; ring1)
  exact Basic.lt_min (Arithmetic.exact_rational_sq_pos aNonzero) (Arithmetic.exact_rational_sq_pos bNonzero)

/-- The original shared coordinate floor bounds the complete same-half-plane affine chord. -/
public theorem chordPivotFloor_le (imaginary : Bool)
    (sameSign : 0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re))
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    chordPivotFloor first last imaginary ≤ (chordPoint first last time).norm := by
  let a := chordPivot imaginary first
  let b := chordPivot imaginary last
  let floor := chordPivotFloor first last imaginary
  have same : 0 < a * b := sameSign
  have positive : 0 < floor := chordPivotFloor_pos first last imaginary sameSign
  have paid := Bounds.Square.le_affine_sq_of_same_sign a b floor time positive.le
    (Basic.min_le_left _ _) (Basic.min_le_right _ _) same.le low high
  have embedded : (chordPivot imaginary (chordPoint first last time)) ^ 2 ≤
      (chordPoint first last time).norm := by
    let point := chordPoint first last time
    have norm : point.norm = point.re ^ 2 + point.im ^ 2 := by
      dsimp only [Pair.norm]
      ring1
    rw [show (chordPoint first last time).norm = point.re ^ 2 + point.im ^ 2 from norm]
    cases imaginary
    · change point.re ^ 2 ≤ point.re ^ 2 + point.im ^ 2
      exact (show point.re ^ 2 = point.re ^ 2 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
    · change point.im ^ 2 ≤ point.re ^ 2 + point.im ^ 2
      exact (Fraction.Field.zero_add _).symm.trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) le_rfl)
  have coordinate : chordPivot imaginary (chordPoint first last time) = a + time * (b - a) := by
    cases imaginary <;> rfl
  rw [coordinate] at embedded
  exact paid.trans embedded

/-- A shared strict coordinate sign pays the original affine chord at every rational clock depth.

The numerator uses the actual two rays, so positively rescaled rays
with the same direction give zero allowance. The norm is bounded
away from zero by the squared pivot on the entire original chord.
-/
public theorem chordReading_abs_le_of_pivot (clock : Quadrature) (imaginary : Bool)
    (sameSign : 0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re)) :
    Fraction.abs (chordReading first last clock) ≤ chordPivotAllowance first last imaginary :=
  chordReading_abs_le first last clock (chordPivotFloor_pos first last imaginary sameSign)
    (chordPivotFloor_le first last imaginary sameSign)

end Purelib.Geometry.Rational.Plane.Turn.Differential
