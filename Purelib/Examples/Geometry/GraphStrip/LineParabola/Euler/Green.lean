module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Boundary
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The first-axis Green cancellation on both retained actual exterior arcs -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean (slopeKernel)
open Purelib.Integration.Partition renaming Interval → Clock

/-- The exact original line has zero secant error against its own actual quotient slope. -/
private theorem line_secant (x y : Rational) :
    Fraction.abs (ordinate line y - ordinate line x - (y - x) * slope line x) ≤ 1 * (y - x) ^ 2 := by
  rw [line_ordinate, line_ordinate, line_slope]
  rw [show (3 / 4 : Rational) - 1 / 2 * y - (3 / 4 - 1 / 2 * x) - (y - x) * -(1 / 2) = 0 by ring1]
  rw [show Fraction.abs (0 : Rational) = 0 by decide +kernel, Fraction.Field.one_mul]
  exact Arithmetic.sq_nonneg_direct _

/-- The exact original parabola pays the secant defect by its actual constant second variation. -/
private theorem parabola_secant (x y : Rational) :
    Fraction.abs (ordinate parabola y - ordinate parabola x - (y - x) * slope parabola x) ≤
      1 * (y - x) ^ 2 := by
  rw [parabola_ordinate, parabola_ordinate, parabola_slope]
  rw [show (1 / 4 : Rational) + 1 / 2 * y ^ 2 - (1 / 4 + 1 / 2 * x ^ 2) - (y - x) * x =
    (1 / 2) * (y - x) ^ 2 by
      calc
        _ = 1 / 2 * (y - x) ^ 2 + ((2 * (1 / 2) - 1) * (y - x) * x) := by ring1
        _ = _ := by rw [show (2 : Rational) * (1 / 2) - 1 = 0 by decide +kernel]; ring1]
  have square := Arithmetic.sq_nonneg_direct (y - x)
  rw [abs_of_nonnegative (Arithmetic.mul_nonneg_direct (by decide +kernel) square)]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) square

/-- The actual left-wing curvature and smooth line satisfy the original finite Green estimate. -/
public theorem leftGreen (candidate : Cut crossing) (depth : Nat) :
    Fraction.abs (areaRead (leftSpan candidate) depth + leftArc candidate depth -
      (FirstAxis.primitive (ordinate line) (leftSpan candidate).upper - FirstAxis.primitive (ordinate line) 0)) ≤
      (3 : Rational) * (1 / 2 : Rational) ^ depth := by
  let span := leftSpan candidate
  have lower : 0 ≤ span.lower := by change (0 : Rational) ≤ 0; decide +kernel
  have applyLaw := FirstAxis.tagged_green span depth (ordinate line) (slope line)
    (heightCeiling := 1) (slopeCeiling := 1) (bend := 1) lower
    (fun x inside => by
      have allowed := (original_heights x (left_inside candidate inside)).1
      rw [abs_of_nonnegative ((by decide +kernel : (0 : Rational) ≤ 1 / 4).trans allowed.1)]
      exact allowed.2.trans (by decide +kernel))
    (fun x inside => by
      have bounded := (slopeModulus.bounded x (left_inside candidate inside)).1
      exact bounded.trans_eq slopeModulus_ceiling)
    (fun x y _ _ _ => line_secant x y)
  rw [leftArea, leftArc_read]
  have upper : span.width ≤ 1 := by
    change (middleSpan candidate).lower - 0 ≤ 1
    have whole := crossing.bracket_inside candidate.depth
    exact (show (middleSpan candidate).lower - 0 = (middleSpan candidate).lower by ring1).trans_le
      ((middleSpan candidate).valid.trans whole.2)
  have square := (Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct span.valid) upper 2).trans_eq (by decide +kernel : (1 : Rational) ^ 2 = 1)
  have center := Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide +kernel : (0 : Rational) ≤ 3)
  have decay := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) depth
  exact applyLaw.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct center decay).trans_eq (by ring1))

/-- The right-wing curvature and the original parabolic connection satisfy the same Green estimate. -/
public theorem rightGreen (candidate : Cut crossing) (depth : Nat) :
    Fraction.abs (areaRead (rightSpan candidate) depth + rightArc candidate depth +
      Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) slopeKernel -
      (FirstAxis.primitive (ordinate parabola) 1 -
        FirstAxis.primitive (ordinate parabola) (rightSpan candidate).lower)) ≤
      (3 : Rational) * (1 / 2 : Rational) ^ depth := by
  let span := rightSpan candidate
  let cells := Clock.dyadic span depth
  have applyLaw := FirstAxis.tagged_green span depth (ordinate parabola) (slope parabola)
    (heightCeiling := 1) (slopeCeiling := 1) (bend := 1)
    ((crossing.bracket_inside candidate.depth).1.trans (middleSpan candidate).valid)
    (fun x inside => by
      have allowed := (original_heights x (right_inside candidate inside)).2
      rw [abs_of_nonnegative ((by decide +kernel : (0 : Rational) ≤ 1 / 4).trans allowed.1)]
      exact allowed.2.trans (by decide +kernel))
    (fun x inside => by
      have bounded := (slopeModulus.bounded x (right_inside candidate inside)).2
      exact bounded.trans_eq slopeModulus_ceiling)
    (fun x y _ _ _ => parabola_secant x y)
  rw [rightArea, rightArc_read]
  have same :
      Clock.taggedReading cells (FirstAxis.fibre (ordinate parabola)) +
          (-Clock.taggedReading cells slopeKernel + Clock.taggedReading cells (FirstAxis.top (slope parabola))) +
          Clock.taggedReading cells slopeKernel =
        Clock.taggedReading cells (FirstAxis.fibre (ordinate parabola)) +
          Clock.taggedReading cells (FirstAxis.top (slope parabola)) := by ring1
  change Fraction.abs (_ + (_ + _) + _ - _) ≤ _
  rw [same]
  have upper : span.width ≤ 1 := by
    change (1 : Rational) - (middleSpan candidate).upper ≤ 1
    have nonnegative := (crossing.bracket_inside candidate.depth).1.trans (middleSpan candidate).valid
    exact (Arithmetic.sub_le_sub_left_direct nonnegative 1).trans_eq (by decide +kernel)
  have square := (Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct span.valid) upper 2).trans_eq (by decide +kernel : (1 : Rational) ^ 2 = 1)
  have center := Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide +kernel : (0 : Rational) ≤ 3)
  have decay := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) depth
  exact applyLaw.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct center decay).trans_eq (by ring1))

/-- The two original safe endpoint heights in the same enclosure can differ by at most its vertical width. -/
private theorem endpoint_height_error (candidate : Cut crossing) :
    Fraction.abs (ordinate parabola (middleSpan candidate).upper - ordinate line (middleSpan candidate).lower) ≤
      3 * (middleSpan candidate).width := by
  let span := middleSpan candidate
  let box := ordinateModulus.enclosure crossing candidate.depth
  have first := (ordinateModulus.arcs_inside crossing candidate.depth
    (x := span.lower) ⟨Basic.le_refl _, span.valid⟩).1
  have last := (ordinateModulus.arcs_inside crossing candidate.depth
    (x := span.upper) ⟨span.valid, Basic.le_refl _⟩).2
  have lower := Arithmetic.sub_le_sub_direct first.2.2.2 last.2.2.1
  have upper := Arithmetic.sub_le_sub_direct last.2.2.2 first.2.2.1
  have gap : box.widthY = 3 * span.width := by
    change ordinate line span.lower + ordinateModulus.ceiling * span.width -
        (ordinate line span.lower - 2 * (ordinateModulus.ceiling * span.width)) = _
    rw [ordinateModulus_ceiling]
    ring1
  apply LE.le.trans (b := box.widthY) _ gap.le
  apply Basic.max_le upper
  rw [show -(ordinate parabola span.upper - ordinate line span.lower) =
      ordinate line span.lower - ordinate parabola span.upper by ring1]
  exact lower

/-- The original Green endpoint terms at the two ends of the enclosure approach one another by the retained width. -/
public theorem endpointGreen (candidate : Cut crossing) :
    Fraction.abs (FirstAxis.primitive (ordinate line) (leftSpan candidate).upper -
        FirstAxis.primitive (ordinate parabola) (rightSpan candidate).lower) ≤ 4 * (middleSpan candidate).width := by
  let span := middleSpan candidate
  let a := span.lower
  let b := span.upper
  let first := FirstAxis.reciprocal a
  let last := FirstAxis.reciprocal b
  let lineEnd := ordinate line a
  let curveEnd := ordinate parabola b
  have inside := crossing.bracket_inside candidate.depth
  have boundHeight : lineEnd ≤ 1 := ((original_heights a ⟨inside.1, span.valid.trans inside.2⟩).1.2).trans
    (by decide +kernel : (3 / 4 : Rational) ≤ 1)
  have heightNonnegative : 0 ≤ lineEnd := (by decide +kernel : (0 : Rational) ≤ 1 / 4).trans
    (original_heights a ⟨inside.1, span.valid.trans inside.2⟩).1.1
  have firstBound : 0 < first ∧ first ≤ 1 := FirstAxis.reciprocal_bounds (x := a) inside.1
  have lastBound : 0 < last ∧ last ≤ 1 := FirstAxis.reciprocal_bounds (x := b) (inside.1.trans span.valid)
  have widthNonnegative : 0 ≤ span.width := Arithmetic.sub_nonneg_direct span.valid
  have invError : Fraction.abs (last - first) ≤ span.width := by
    have read : first - last = span.width * (first * last) :=
      FirstAxis.reciprocal_sub (x := a) (y := b) inside.1 (inside.1.trans span.valid)
    rw [abs_sub_comm_direct last first, read]
    change Fraction.abs (span.width * (first * last)) ≤ _
    rw [abs_mul_direct, abs_of_nonnegative widthNonnegative,
      abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstBound.1.le lastBound.1.le)]
    have product := (Arithmetic.mul_le_mul_direct firstBound.2 lastBound.2 lastBound.1.le
      (by decide +kernel : (0 : Rational) ≤ 1)).trans_eq (by decide +kernel : (1 : Rational) * 1 = 1)
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct product widthNonnegative).trans_eq (by ring1)
  have difference :
      FirstAxis.primitive (ordinate line) (leftSpan candidate).upper -
          FirstAxis.primitive (ordinate parabola) (rightSpan candidate).lower =
        (curveEnd - lineEnd) * last + lineEnd * (last - first) := by
    change -(lineEnd * first) - -(curveEnd * last) = _
    ring1
  rw [difference]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative lastBound.1.le, abs_of_nonnegative heightNonnegative]
  have q := Arithmetic.mul_le_mul_direct (endpoint_height_error candidate) lastBound.2 lastBound.1.le
    (Arithmetic.mul_nonneg_direct (by decide +kernel) widthNonnegative)
  have tail := Arithmetic.mul_le_mul_direct boundHeight invError (Arithmetic.abs_nonneg_direct _)
    (by decide +kernel : (0 : Rational) ≤ 1)
  exact (Arithmetic.add_le_add_direct q tail).trans_eq (by ring1)

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
