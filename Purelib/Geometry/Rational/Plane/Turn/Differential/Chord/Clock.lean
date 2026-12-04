module

public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Bounds
-- Reuse the original chord numerator and unit-pair norm readbacks.
import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Exact modulus of the rational affine ray kernel on its original unit clock -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable (first last : Pair Rational 1)

/-- The true Cartesian dot product of the two original rays. -/
private def chordDot : Rational := first.re * last.re + first.im * last.im

/-- The nonnegative affine weights combine the three original squared norm coefficients. -/
public theorem chordPoint_norm_of_dot {floor : Rational}
    (firstFloor : floor ≤ first.norm) (dotFloor : floor ≤ first.re * last.re + first.im * last.im)
    (lastFloor : floor ≤ last.norm) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    floor ≤ (chordPoint first last time).norm := by
  let a := (1 - time) ^ 2
  let b := 2 * time * (1 - time)
  let c := time ^ 2
  have s : 0 ≤ a := Arithmetic.sq_nonneg_direct _
  have t : 0 ≤ b := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) low) (Arithmetic.sub_nonneg_direct high)
  have u : 0 ≤ c := Arithmetic.sq_nonneg_direct _
  have paid := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct firstFloor s)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct dotFloor t))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lastFloor u)
  refine (show floor = a * floor + b * floor + c * floor by unfold a b c; ring1).trans_le (paid.trans_eq ?_)
  rw [norm_one, norm_one, norm_one]
  dsimp only [chordPoint, chordIncrement, a, b, c]
  ring1

/-- The actual two endpoint rays give a common norm floor from their dot product and their squared norms. -/
public def chordDotFloor : Rational := min first.norm (min (chordDot first last) last.norm)

/-- The original affine norm has the retained candidate dot floor everywhere on its unit interval. -/
public theorem chordDotFloor_le (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    chordDotFloor first last ≤ (chordPoint first last time).norm :=
  chordPoint_norm_of_dot first last (Basic.min_le_left _ _)
    ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
    ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _)) time low high

/-- The exact linear and quadratic coefficients bound norm variation per unit clock displacement. -/
private def chordNormSlope : Rational :=
  let step := chordIncrement first last
  2 * Fraction.abs (chordDot first step) + 2 * step.norm

/-- The same scalar slope is nonnegative at all original endpoint rays. -/
private theorem chordNormSlope_nonneg : 0 ≤ chordNormSlope first last := by
  let step := chordIncrement first last
  have squared : 0 ≤ step.norm := by
    rw [norm_one]
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.abs_nonneg_direct _))
      (Arithmetic.mul_nonneg_direct (by decide +kernel) squared))

/-- The squared norm difference of two genuine chord tags has a direct factored variation bound. -/
private theorem chordNormSlope_paid (s t : Rational) (sLow : 0 ≤ s) (sHigh : s ≤ 1)
    (tLow : 0 ≤ t) (tHigh : t ≤ 1) :
    Fraction.abs ((chordPoint first last s).norm - (chordPoint first last t).norm) ≤
      chordNormSlope first last * Fraction.abs (s - t) := by
  let step := chordIncrement first last
  let dot := chordDot first step
  have factored : (chordPoint first last s).norm - (chordPoint first last t).norm =
      (s - t) * (2 * dot + (s + t) * step.norm) := by
    rw [norm_one, norm_one, norm_one]
    dsimp only [chordPoint, step, dot, chordDot]
    ring1
  have sumNonnegative : 0 ≤ s + t :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct sLow tLow)
  have sumUpper : s + t ≤ 2 := (Arithmetic.add_le_add_direct sHigh tHigh).trans_eq (by decide +kernel)
  have squared : 0 ≤ step.norm := by
    rw [norm_one]
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have two : (0 : Rational) ≤ 2 := by decide +kernel
  have inner : Fraction.abs (2 * dot + (s + t) * step.norm) ≤ chordNormSlope first last := by
    apply (abs_add_le_direct _ _).trans
    rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative two, abs_of_nonnegative sumNonnegative,
      abs_of_nonnegative squared]
    exact Arithmetic.add_le_add_direct le_rfl (Arithmetic.mul_le_mul_of_nonneg_right_direct sumUpper squared)
  rw [factored, abs_mul_direct, mul_comm (Fraction.abs (s - t))]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct inner (Arithmetic.abs_nonneg_direct _)

/-- The modulus of the genuine affine angular kernel uses a true whole-interval squared norm floor. -/
public def chordClockSlope (floor : Rational) : Rational :=
  Fraction.abs (chordNumerator first last) * chordNormSlope first last / floor ^ 2

/-- The retained rational modulus is nonnegative. -/
public theorem chordClockSlope_nonneg (floor : Rational) :
    0 ≤ chordClockSlope first last floor :=
  Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (chordNormSlope_nonneg first last))
    (Arithmetic.sq_nonneg_direct floor)

/-- The literal Euclidean turning coefficient is Lipschitz on the same original unit chord clock. -/
public theorem chordClockSlope_paid {floor : Rational} (positive : 0 < floor)
    (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor ≤ (chordPoint first last time).norm)
    (s t : Rational) (sLow : 0 ≤ s) (sHigh : s ≤ 1) (tLow : 0 ≤ t) (tHigh : t ≤ 1) :
    Fraction.abs (eta (chordPoint first last s) (chordIncrement first last) -
      eta (chordPoint first last t) (chordIncrement first last)) ≤
        chordClockSlope first last floor * Fraction.abs (s - t) := by
  let d := chordIncrement first last
  let a := chordPoint first last s
  let b := chordPoint first last t
  let numerator := chordNumerator first last
  have aFloor := bounded s sLow sHigh
  have bFloor := bounded t tLow tHigh
  have aPos := positive.trans_le aFloor
  have bPos := positive.trans_le bFloor
  have denominator : floor ^ 2 ≤ a.norm * b.norm := by
    rw [pow_two]
    exact Arithmetic.mul_le_mul_direct aFloor bFloor positive.le aPos.le
  have determinant (u : Rational) :
      (chordPoint first last u).re * d.im - (chordPoint first last u).im * d.re = numerator := by
    dsimp only [chordPoint, d, numerator, chordIncrement, chordNumerator]
    ring1
  have formula : eta a d - eta b d = numerator * (b.norm - a.norm) / (a.norm * b.norm) := by
    unfold eta
    change ((chordPoint first last s).re * d.im - (chordPoint first last s).im * d.re) / a.norm -
      ((chordPoint first last t).re * d.im - (chordPoint first last t).im * d.re) / b.norm = _
    rw [determinant, determinant, Fraction.Field.div_sub_div_direct _ _ _ _ aPos.ne' bPos.ne']
    apply congrArg (fun top : Rational => top / (a.norm * b.norm))
    ring1
  change Fraction.abs (eta a d - eta b d) ≤ _
  rw [formula, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct (Arithmetic.mul_pos_direct aPos bPos)).le,
    abs_sub_comm_direct b.norm a.norm]
  have top := Arithmetic.mul_le_mul_of_nonneg_left_direct (chordNormSlope_paid first last s t sLow sHigh tLow tHigh)
    (Arithmetic.abs_nonneg_direct numerator)
  have topNonnegative := (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct numerator)
    (Arithmetic.abs_nonneg_direct (a.norm - b.norm))).trans top
  calc
    _ ≤ (Fraction.abs numerator * (chordNormSlope first last * Fraction.abs (s - t))) * (a.norm * b.norm)⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct top (Field.inv_pos_direct (Arithmetic.mul_pos_direct aPos bPos)).le
    _ ≤ (Fraction.abs numerator * (chordNormSlope first last * Fraction.abs (s - t))) / floor ^ 2 :=
      Field.div_le_div_of_nonneg_left_direct topNonnegative (Arithmetic.pow_pos_direct positive 2) denominator
    _ = _ := by unfold chordClockSlope numerator; rw [Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- Two independent original dyadic clocks pay their chord reading difference using the same affine modulus.

The overlapping actual cells determine the comparison of their two original
tags. Both clocks use the same affine path, with no extra path sampling in
the coefficient or a comparison to a separately approximated angle.
-/
public theorem chordReading_clockGap_le (left right : Quadrature) {floor : Rational} (positive : 0 < floor)
    (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor ≤ (chordPoint first last time).norm) :
    Fraction.abs (chordReading first last left - chordReading first last right) ≤
      chordClockSlope first last floor * ((1 / 2 : Rational) ^ left.depth + (1 / 2 : Rational) ^ right.depth) := by
  let unit : Cell := ⟨0, 1⟩
  let read := fun time => eta (chordPoint first last time) (chordIncrement first last)
  have inside (clock : Quadrature) (cell : Cell) (member : cell ∈ clock.cells) :
      unit.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ unit.finish :=
    ⟨(clock.contained member).1.1, clock.ordered cell member, (clock.contained member).2.2⟩
  have compared := left.chain.taggedReading_sub_le (region := unit) right.chain (by decide +kernel)
    (inside left) (inside right) read (fun a leftMember b rightMember overlap => by
      have aInside := (left.contained leftMember).1
      have bInside := (right.contained rightMember).1
      have paid := chordClockSlope_paid first last positive bounded a.start b.start
        aInside.1 aInside.2 bInside.1 bInside.2
      have distance := Cell.abs_sub_start_le (left.ordered a leftMember) (right.ordered b rightMember) overlap
      rw [left.signedLength leftMember, right.signedLength rightMember] at distance
      exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance (chordClockSlope_nonneg first last floor)))
  rw [show unit.signedLength = 1 by decide +kernel, Fraction.Field.one_mul] at compared
  exact compared

end Purelib.Geometry.Rational.Plane.Turn.Differential
