module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Tactic.Ring

/-! # The original reentrant turn at the isolated upper-envelope switch -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (environment environment_zero)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Partition renaming Interval → Clock

/-- The incoming parabolic tangent of the positively oriented region runs towards decreasing horizontal coordinates. -/
@[expose] public def incoming (x : Rational) : Canonical := ⟨-1, -(2 * x)⟩

/-- The original horizontal outgoing tangent continues towards decreasing horizontal coordinates. -/
@[expose] public def outgoing : Canonical := ⟨-1, 0⟩

/-- The incoming tangent reads the original parabolic graph derivative with the reversed clock. -/
public theorem incoming_original (x : Rational) :
    (incoming x).im = -((parabola.derivative 0).eval (environment ⟨x, 0⟩)) := by
  change -(2 * x) = -((((RationalFunction.coordinate 0).pow 2).derivative 0).eval (environment ⟨x, 0⟩))
  have defined : (RationalFunction.coordinate (0 : Fin 2)).Defined (environment ⟨x, 0⟩) :=
    RationalFunction.defined_ofPolynomial _ _
  rw [RationalFunction.derivative_eval_pow 0 _ (RationalFunction.coordinate 0) defined 2,
    RationalFunction.derivative_eval_coordinate, ite_eq_left rfl, RationalFunction.eval_coordinate, environment_zero,
    show ((2 : Nat) : Rational) = 2 by decide +kernel, show 2 - 1 = 1 by decide +kernel]
  ring1

/-- The original outgoing tangent reads the horizontal graph derivative with the same reversed clock. -/
public theorem outgoing_original (x : Rational) :
    outgoing.im = -((horizontal.derivative 0).eval (environment ⟨x, 0⟩)) := by
  rw [horizontal, RationalFunction.derivative_eval_constant]
  decide +kernel

/-- The original turn is the straight rational interpolation of the two original directed rays. -/
public def cornerCurve (x : Rational) : RationalCurve := Line.segment (incoming x) outgoing

/-- Prepare the exact original corner path while retaining the original turn owner. -/
public def corner (x : Rational) : Prepared (cornerCurve x) 0 1 :=
  Prepared.ofCurve (cornerCurve x) 0 1

/-- The signed Euclidean angle density is read on the actual original corner path. -/
public def cornerCoefficient (x time : Rational) : Rational :=
  ((corner x).turningCoefficient 1 time).re

/-- The exact denominator of the original interpolated direction's squared norm. -/
private def norm (x time : Rational) : Rational := 1 + (2 * x * (1 - time)) ^ 2

/-- The retained signed coefficient is negative on the reentrant corner when the crossing clock is positive. -/
public theorem cornerCoefficient_eq (x time : Rational) :
    cornerCoefficient x time = -(2 * x) / (1 + (2 * x * (1 - time)) ^ 2) := by
  unfold cornerCoefficient
  rw [(corner x).turningCoefficient_unit]
  have point := Line.segment_point (incoming x) outgoing time
  have tangent := Line.segment_tangent (incoming x) outgoing (corner x).differential time
  have position : (corner x).position 1 time = (⟨-1, -(2 * x * (1 - time))⟩ : Pair Rational 1) := by
    apply Pair.ext
    · exact (congrArg Canonical.re point).trans (by dsimp only [incoming, outgoing]; ring1)
    · exact (congrArg Canonical.im point).trans (by dsimp only [incoming, outgoing]; ring1)
  have tangents : (corner x).tangent 1 time = (⟨0, 2 * x⟩ : Pair Rational 1) := by
    apply Pair.ext
    · exact (congrArg Canonical.re tangent).trans
        ((Canonical.sub_re _ _).trans (by dsimp only [incoming, outgoing]; ring1))
    · exact (congrArg Canonical.im tangent).trans
        ((Canonical.sub_im _ _).trans (by dsimp only [incoming, outgoing]; ring1))
  change Turn.Differential.eta ((corner x).position 1 time) ((corner x).tangent 1 time) = _
  rw [position, tangents]
  dsimp only [Turn.Differential.eta, Pair.norm]
  exact congrArg₂ (fun a b : Rational => a / b) (by ring1) (by ring1)

/-- The first coordinate is fixed at minus one, giving a uniform positive squared norm floor. -/
private theorem norm_one_le (x time : Rational) : 1 ≤ norm x time := by
  exact (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))

/-- Both original direction norms are at least one, so their inverse product is positive and at most one. -/
private theorem inverse_norms_le {first last : Rational} (firstFloor : 1 ≤ first) (lastFloor : 1 ≤ last) :
    0 < (first * last)⁻¹ ∧ (first * last)⁻¹ ≤ 1 := by
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have floor : 1 ≤ first * last :=
    (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct firstFloor lastFloor onePositive.le (onePositive.le.trans firstFloor))
  exact ⟨Field.inv_pos_direct (onePositive.trans_le floor),
    (Field.inv_le_inv_of_pos_direct onePositive floor).trans_eq (by decide +kernel)⟩

/-- The nonnegative reversal factor has square at most one on the unit clock. -/
private theorem reverse_sq_bounds {time : Rational} (inside : extent.Contains time) :
    0 ≤ (1 - time) ^ 2 ∧ (1 - time) ^ 2 ≤ 1 := by
  have nonnegative := Arithmetic.sub_nonneg_direct inside.2
  have upper : (1 : Rational) - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by decide +kernel)
  exact ⟨Arithmetic.sq_nonneg_direct _, (Arithmetic.pow_le_pow_direct nonnegative upper 2).trans_eq
    (by decide +kernel)⟩

/-- An exact cross-multiplied subtraction on the original positive corner norms. -/
private theorem coefficient_sub (x y time : Rational) :
    cornerCoefficient x time - cornerCoefficient y time =
      (2 * (y - x) * (1 - 4 * x * y * (1 - time) ^ 2)) / (norm x time * norm y time) := by
  rw [cornerCoefficient_eq, cornerCoefficient_eq]
  change -(2 * x) / norm x time - -(2 * y) / norm y time = _
  have unitPositive : (0 : Rational) < 1 := by decide +kernel
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ (unitPositive.trans_le (norm_one_le x time)).ne'
    (unitPositive.trans_le (norm_one_le y time)).ne']
  apply congrArg (fun value : Rational => value / (norm x time * norm y time))
  dsimp only [norm]
  ring1

/-- Both original directed rays vary with the bracketed root under a uniform signed coefficient modulus. -/
public theorem cornerCoefficient_variation {x y time : Rational}
    (xInside : extent.Contains x) (yInside : extent.Contains y) (clock : extent.Contains time) :
    Fraction.abs (cornerCoefficient x time - cornerCoefficient y time) ≤ 10 * Fraction.abs (y - x) := by
  let factor := (1 - time) ^ 2
  have reverse := reverse_sq_bounds clock
  have xyNonnegative := Arithmetic.mul_nonneg_direct xInside.1 yInside.1
  have oneNonnegative : (0 : Rational) ≤ 1 := by decide +kernel
  have fourNonnegative : (0 : Rational) ≤ 4 := by decide +kernel
  have xyUpper : x * y ≤ 1 :=
    (Arithmetic.mul_le_mul_direct xInside.2 yInside.2 yInside.1 oneNonnegative).trans_eq (by decide +kernel)
  have productLower := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct fourNonnegative xyNonnegative) reverse.1
  have productUpper : 4 * (x * y) * factor ≤ 4 :=
    (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct xyUpper fourNonnegative)
      reverse.2 reverse.1 (by decide +kernel)).trans_eq (by decide +kernel)
  have coefficient : Fraction.abs (1 - 4 * x * y * factor) ≤ 5 := by
    rw [show (1 : Rational) - 4 * x * y * factor = 1 + -(4 * (x * y) * factor) by ring1]
    exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct
      (show Fraction.abs (1 : Rational) ≤ 1 by decide +kernel)
      ((abs_neg_direct _).le.trans ((abs_of_nonnegative productLower).le.trans productUpper))).trans_eq
      (by decide +kernel))
  obtain ⟨invPositive, reciprocal⟩ := inverse_norms_le (norm_one_le x time) (norm_one_le y time)
  have firstNonnegative := Arithmetic.abs_nonneg_direct (y - x)
  have numNonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) firstNonnegative
  rw [coefficient_sub, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative invPositive.le,
    abs_mul_direct (2 * (y - x)), abs_mul_direct 2, show Fraction.abs (2 : Rational) = 2 by decide +kernel]
  have num := Arithmetic.mul_le_mul_of_nonneg_left_direct coefficient numNonnegative
  have result := Arithmetic.mul_le_mul_direct num reciprocal invPositive.le
    (Arithmetic.mul_nonneg_direct numNonnegative (by decide +kernel))
  exact result.trans_eq (by ring1)

/-- The original signed coefficient varies at most linearly in its own corner clock. -/
public theorem cornerCoefficient_clock_variation {x first last : Rational}
    (xInside : extent.Contains x) (firstInside : extent.Contains first) (lastInside : extent.Contains last) :
    Fraction.abs (cornerCoefficient x first - cornerCoefficient x last) ≤ 16 * Fraction.abs (last - first) := by
  let axis := (1 - first) + (1 - last)
  let total := norm x first * norm x last
  have axisLower : 0 ≤ axis :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sub_nonneg_direct firstInside.2)
        (Arithmetic.sub_nonneg_direct lastInside.2))
  have reverse_le_one {time : Rational} (inside : extent.Contains time) : (1 : Rational) - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by decide +kernel)
  have axisUpper : axis ≤ 2 :=
    (Arithmetic.add_le_add_direct (reverse_le_one firstInside) (reverse_le_one lastInside)).trans_eq (by
      decide +kernel)
  have normalized : cornerCoefficient x first - cornerCoefficient x last =
      ((8 * x ^ 3 * axis) * (last - first)) / total := by
    rw [cornerCoefficient_eq, cornerCoefficient_eq]
    change -(2 * x) / norm x first - -(2 * x) / norm x last = _
    have onePositive : (0 : Rational) < 1 := by decide +kernel
    rw [Fraction.Field.div_sub_div_direct _ _ _ _
      (onePositive.trans_le (norm_one_le x first)).ne' (onePositive.trans_le (norm_one_le x last)).ne']
    apply congrArg (fun value : Rational => value / total)
    dsimp only [norm, axis]
    ring1
  have eightNonnegative : (0 : Rational) ≤ 8 := by decide +kernel
  have cubeNonnegative := Arithmetic.pow_nonneg_direct xInside.1 3
  have scaleNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct eightNonnegative cubeNonnegative) axisLower
  have cubeUpper : x ^ 3 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct xInside.1 xInside.2 3).trans_eq (by decide +kernel)
  have scaleUpper : 8 * x ^ 3 * axis ≤ 16 :=
    (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct cubeUpper eightNonnegative)
      axisUpper axisLower (by decide +kernel)).trans_eq (by decide +kernel)
  obtain ⟨inversePositive, inverseUpper⟩ := inverse_norms_le (norm_one_le x first) (norm_one_le x last)
  rw [normalized, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative inversePositive.le,
    abs_mul_direct (8 * x ^ 3 * axis), abs_of_nonnegative scaleNonnegative]
  have absoluteNonnegative := Arithmetic.abs_nonneg_direct (last - first)
  exact (Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct scaleUpper absoluteNonnegative) inverseUpper inversePositive.le
    (Arithmetic.mul_nonneg_direct (by decide +kernel) absoluteNonnegative)).trans_eq
      (Fraction.Field.mul_one_direct _)

/-- Every possible original corner direction in the retained bracket is paid by its midpoint observation. -/
public theorem corner_coefficient_error (depth : Nat) {x time : Rational}
    (inside : (crossing.bracket depth).interval.Contains x) (clock : extent.Contains time) :
    Fraction.abs (cornerCoefficient x time - cornerCoefficient (cut depth) time) ≤
      10 * ((1 / 2 : Rational) ^ depth * (1 / 20)) := by
  let b := (crossing.bracket depth).interval
  have bound := crossing.bracket_inside depth
  have xInside : extent.Contains x := ⟨bound.1.trans inside.1, inside.2.trans bound.2⟩
  have cutInside := cut_inside depth
  have cutExtent : extent.Contains (cut depth) := ⟨bound.1.trans cutInside.1, cutInside.2.trans bound.2⟩
  have widthNonnegative : 0 ≤ b.width := Arithmetic.sub_nonneg_direct b.valid
  have square := Interval.parameter_sub_sq_le_width_sq b cutInside inside
  rw [← abs_sq_direct (cut depth - x)] at square
  have small := Arithmetic.le_of_sq_le_sq_direct widthNonnegative square
  have paid := (cornerCoefficient_variation xInside cutExtent clock).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct small (by decide +kernel))
  rwa [width] at paid

/-- The two original signed corner folds use exactly the same rational clock tags and weights. -/
public theorem corner_tagged_error (depth : Nat) {x : Rational}
    (inside : (crossing.bracket depth).interval.Contains x)
    {cells : List Clock} (chain : Clock.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    Fraction.abs (Clock.taggedReading cells (cornerCoefficient x) -
      Clock.taggedReading cells (cornerCoefficient (cut depth))) ≤
      10 * ((1 / 2 : Rational) ^ depth * (1 / 20)) := by
  have paid := chain.weightedReading_sub_le (fun cell member => (contained cell member).2.1)
    (fun cell => cornerCoefficient x cell.start) (fun cell => cornerCoefficient (cut depth) cell.start)
    (fun cell member => let clock := contained cell member
      corner_coefficient_error depth inside ⟨clock.1, clock.2.1.trans clock.2.2⟩)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- The same signed local turn is compared directly across any two nested rational brackets. -/
public theorem two_brackets_corner {earlier later : Nat} (ordered : earlier ≤ later)
    {cells : List Clock} (chain : Clock.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    Fraction.abs (Clock.taggedReading cells (cornerCoefficient (cut later)) -
      Clock.taggedReading cells (cornerCoefficient (cut earlier))) ≤
      10 * ((1 / 2 : Rational) ^ earlier * (1 / 20)) := by
  have selected := cut_inside later
  have nested := crossing.bracket_refines ordered
  exact corner_tagged_error earlier ⟨nested.1.trans selected.1, selected.2.trans nested.2⟩ chain contained

/-- All possible original switch directions contribute a strictly negative turn bounded away from zero. -/
public theorem cornerCoefficient_negative (depth : Nat) {x time : Rational}
    (inside : (crossing.bracket depth).interval.Contains x) (clock : extent.Contains time) :
    (-2 : Rational) ≤ cornerCoefficient x time ∧ cornerCoefficient x time ≤ -(1 / 4 : Rational) := by
  let b := (crossing.bracket depth).interval
  have bracket := bracket_in_initial depth
  have xLower : (7 / 10 : Rational) ≤ x := bracket.1.trans inside.1
  have xUpper : x ≤ 1 := inside.2.trans ((crossing.bracket_inside depth).2)
  have xNonnegative : 0 ≤ x := (by decide +kernel : (0 : Rational) ≤ 7 / 10).trans xLower
  have reverseNonnegative := Arithmetic.sub_nonneg_direct clock.2
  have reverseUpper : (1 : Rational) - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct clock.1 1).trans_eq (by decide +kernel)
  have twoNonnegative : (0 : Rational) ≤ 2 := by decide +kernel
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct xUpper twoNonnegative
  have rateNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct twoNonnegative xNonnegative) reverseNonnegative
  have rateUpper : 2 * x * (1 - time) ≤ 2 :=
    (Arithmetic.mul_le_mul_direct scaled reverseUpper reverseNonnegative (by decide +kernel)).trans_eq
      (by decide +kernel)
  have square := Arithmetic.pow_le_pow_direct rateNonnegative rateUpper 2
  have normUpper : norm x time ≤ 5 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) square).trans_eq (by decide +kernel)
  have normLower := norm_one_le x time
  have normPositive := (by decide +kernel : (0 : Rational) < 1).trans_le normLower
  rw [cornerCoefficient_eq]
  change (-2 : Rational) ≤ -(2 * x) / norm x time ∧ -(2 * x) / norm x time ≤ -(1 / 4 : Rational)
  constructor
  · apply (Field.le_div_iff_pos normPositive).mpr
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct (xUpper.trans normLower) twoNonnegative
    have order := Arithmetic.neg_le_neg_direct bound
    exact (show (-2 : Rational) * norm x time = -(2 * norm x time) by ring1).trans_le order
  · apply (Field.div_le_iff_pos normPositive).mpr
    have rate := Arithmetic.mul_le_mul_of_nonneg_left_direct xLower twoNonnegative
    have weight := Arithmetic.mul_le_mul_of_nonneg_left_direct normUpper
      (by decide +kernel : (0 : Rational) ≤ 1 / 4)
    calc
      -(2 * x) ≤ -(2 * (7 / 10 : Rational)) := Arithmetic.neg_le_neg_direct rate
      _ ≤ -((1 / 4 : Rational) * 5) := by decide +kernel
      _ ≤ -((1 / 4 : Rational) * norm x time) := Arithmetic.neg_le_neg_direct weight
      _ = -(1 / 4 : Rational) * norm x time := by ring1

/-- The original signed corner stays strictly negative on any retained ordered unit tag word. -/
public theorem corner_tagged_negative (depth : Nat) {cells : List Clock} (chain : Clock.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    Clock.taggedReading cells (cornerCoefficient (cut depth)) ≤ -(1 / 4 : Rational) := by
  have paid := (chain.taggedReading_bounds (fun cell member => (contained cell member).2.1)
    (cornerCoefficient (cut depth)) (fun cell member => let clock := contained cell member
      cornerCoefficient_negative depth (cut_inside depth) ⟨clock.1, clock.2.1.trans clock.2.2⟩)).2
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- The omitted portion of either original top arc is paid by its same retained clock width.

The ordered sample list is on the full unresolved interval between the
original bracket endpoints. This estimate concerns the given smooth
coefficient along its original clock and keeps both possible signs.
-/
public theorem omitted_smooth_le (depth : Nat) {cells : List Clock}
    (chain : Clock.Chain (crossing.bracket depth).interval.lower (crossing.bracket depth).interval.upper cells)
    (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (coefficient : Rational → Rational) (ceiling : Rational)
    (bounds : ∀ cell ∈ cells, -ceiling ≤ coefficient cell.start ∧ coefficient cell.start ≤ ceiling) :
    let allowance := ((1 / 2 : Rational) ^ depth * (1 / 20)) * ceiling
    (-allowance) ≤ Clock.taggedReading cells coefficient ∧ Clock.taggedReading cells coefficient ≤ allowance := by
  have paid := chain.taggedReading_bounds ordered coefficient bounds
  let interval := (crossing.bracket depth).interval
  change interval.width * -ceiling ≤ Clock.taggedReading cells coefficient ∧
    Clock.taggedReading cells coefficient ≤ interval.width * ceiling at paid
  rw [width] at paid
  exact ⟨(show -(((1 / 2 : Rational) ^ depth * (1 / 20)) * ceiling) =
      ((1 / 2 : Rational) ^ depth * (1 / 20)) * -ceiling by ring1).trans_le paid.1, paid.2⟩

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
