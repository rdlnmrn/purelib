module

public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # First-order error of an original affine ray chord -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable (first last : Pair Rational 1)

/-- The exact increment between the two original rays. -/
@[expose] public def chordIncrement : Pair Rational 1 :=
  ⟨last.re - first.re, last.im - first.im⟩

/-- The actual affine ray chord at the original unit clock. -/
@[expose] public def chordPoint (time : Rational) : Pair Rational 1 :=
  let step := chordIncrement first last
  ⟨first.re + time * step.re, first.im + time * step.im⟩

/-- The affine chord at its original starting clock reads its exact first ray. -/
public theorem chordPoint_zero : chordPoint first last 0 = first := by
  apply Pair.ext
  · change first.re + 0 * (last.re - first.re) = first.re
    ring1
  · change first.im + 0 * (last.im - first.im) = first.im
    ring1

/-- Read the ordinary turning kernel at the actual affine chord and its constant jet. -/
@[expose] public def chordReading (clock : Quadrature) : Rational :=
  Cell.taggedReading clock.cells fun time => eta (chordPoint first last time) (chordIncrement first last)

/-- The signed increment changes the original norm inside this explicit quadratic allowance. -/
public def chordNormVariation : Rational :=
  let step := chordIncrement first last
  2 * Fraction.abs (first.re * step.re + first.im * step.im) + step.norm

/-- The exact frame-jet discrepancy pays the alternating form at the same starting ray. -/
@[expose] public def chordJetFee (nominal : Pair Rational 1) (floor : Rational) : Rational :=
  let step := chordIncrement first last
  (Fraction.abs first.re * Fraction.abs (step.im - nominal.im) +
    Fraction.abs first.im * Fraction.abs (step.re - nominal.re)) / floor

/-- The common positive chord norm pays the variation of the original chord's angular kernel. -/
public def chordVariationFee (floor : Rational) : Rational :=
  let step := chordIncrement first last
  Fraction.abs (first.re * step.im - first.im * step.re) * chordNormVariation first last / (floor / 4 * floor)

/-- In parameter one the original norm is the sum of the two coordinate squares. -/
public theorem norm_one (ray : Pair Rational 1) : ray.norm = ray.re ^ 2 + ray.im ^ 2 := by
  dsimp only [Pair.norm]
  ring1

/-- A quarter-floor displacement at the terminal ray pays the entire original affine chord. -/
public theorem chordPoint_norm_lower {floor : Rational}
    (original : floor ≤ first.norm) (near : (chordIncrement first last).norm ≤ floor / 4)
    (time : Rational) (timeLow : 0 ≤ time) (timeHigh : time ≤ 1) :
    floor / 4 ≤ (chordPoint first last time).norm := by
  let step := chordIncrement first last
  let center : Point Rational := ⟨first.re, first.im⟩
  let target : Point Rational := ⟨(chordPoint first last time).re, (chordPoint first last time).im⟩
  have source : floor ≤ center.x ^ 2 + center.y ^ 2 := original.trans_eq (norm_one first)
  have distance :
      (target.x - center.x) ^ 2 + (target.y - center.y) ^ 2 = time ^ 2 * step.norm := by
    rw [norm_one]
    dsimp only [center, target, chordPoint, step]
    ring1
  have stepNonneg : 0 ≤ step.norm := by
    rw [norm_one]
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have one : time ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct timeLow timeHigh 2).trans_eq (by decide +kernel)
  have displacement : (target.x - center.x) ^ 2 + (target.y - center.y) ^ 2 ≤ floor / 4 := by
    rw [distance]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct one stepNonneg).trans_eq
      (Fraction.Field.one_mul _)|>.trans near
  exact (Pivot.normSq_lower_of_displacement center target floor source displacement).trans_eq
    (norm_one (chordPoint first last time)).symm

/-- Every unit tag's actual norm difference is bounded by its linear and quadratic increment terms. -/
public theorem chordPoint_norm_gap (time : Rational) (timeLow : 0 ≤ time) (timeHigh : time ≤ 1) :
    Fraction.abs ((chordPoint first last time).norm - first.norm) ≤ chordNormVariation first last := by
  let step := chordIncrement first last
  let dot := first.re * step.re + first.im * step.im
  have split : (chordPoint first last time).norm - first.norm = (2 * time) * dot + time ^ 2 * step.norm := by
    rw [norm_one, norm_one, norm_one]
    dsimp only [chordPoint, step, dot]
    ring1
  have two : (0 : Rational) ≤ 2 := by decide +kernel
  have timeNonneg := Arithmetic.mul_nonneg_direct two timeLow
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct timeHigh two
  have one : time ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct timeLow timeHigh 2).trans_eq (by decide +kernel)
  have stepNonneg : 0 ≤ step.norm := by
    rw [norm_one]
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct (2 * time) dot, abs_mul_direct (time ^ 2) step.norm, abs_of_nonnegative timeNonneg,
    abs_of_nonnegative (Arithmetic.sq_nonneg_direct time), abs_of_nonnegative stepNonneg]
  exact Arithmetic.add_le_add_direct
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound (Arithmetic.abs_nonneg_direct dot)).trans_eq
      (by rw [Fraction.Field.mul_one_direct]))
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct one stepNonneg).trans_eq (Fraction.Field.one_mul _))

/-- The same numerator has one explicit rational denominator-variation allowance. -/
private theorem chordKernel_gap {floor : Rational} (floorPositive : 0 < floor)
    (original : floor ≤ first.norm)
    (time : Rational) (timeLow : 0 ≤ time) (timeHigh : time ≤ 1)
    (targetFloor : floor / 4 ≤ (chordPoint first last time).norm) :
    Fraction.abs (eta (chordPoint first last time) (chordIncrement first last) -
      eta first (chordIncrement first last)) ≤ chordVariationFee first last floor := by
  let step := chordIncrement first last
  let target := chordPoint first last time
  let numerator := first.re * step.im - first.im * step.re
  have invariant : target.re * step.im - target.im * step.re = numerator := by
    dsimp only [target, numerator, chordPoint, step]
    ring1
  have quarterPositive := Field.div_pos_direct floorPositive (by decide +kernel : (0 : Rational) < 4)
  have targetPositive := quarterPositive.trans_le targetFloor
  have sourcePositive := floorPositive.trans_le original
  have denom := Arithmetic.mul_le_mul_direct targetFloor original floorPositive.le targetPositive.le
  have denomPositive := Arithmetic.mul_pos_direct quarterPositive floorPositive
  have targetProduct := Arithmetic.mul_pos_direct targetPositive sourcePositive
  have split : eta target step - eta first step =
      (numerator * (first.norm - target.norm)) / (target.norm * first.norm) := by
    unfold eta
    rw [invariant, Fraction.Field.div_sub_div_direct _ _ _ _ targetPositive.ne' sourcePositive.ne']
    exact congrArg (fun value : Rational => value / (target.norm * first.norm)) (by ring1)
  change Fraction.abs (eta target step - eta first step) ≤ _
  rw [split, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct targetProduct).le, abs_sub_comm_direct first.norm target.norm]
  have top := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (chordPoint_norm_gap first last time timeLow timeHigh) (Arithmetic.abs_nonneg_direct numerator)
  have topNonneg := Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct numerator)
    (Arithmetic.abs_nonneg_direct (target.norm - first.norm))
  have major := topNonneg.trans top
  calc
    _ ≤ (Fraction.abs numerator * chordNormVariation first last) * (target.norm * first.norm)⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct top (Field.inv_pos_direct targetProduct).le
    _ ≤ _ := Field.div_le_div_of_nonneg_left_direct major denomPositive denom

/-- The first jet's exact coordinate residual pays the chord numerator on the true starting ray. -/
public theorem chordJet_gap (nominal : Pair Rational 1) {floor : Rational} (floorPositive : 0 < floor)
    (original : floor ≤ first.norm) :
    Fraction.abs (eta first (chordIncrement first last) - eta first nominal) ≤
      chordJetFee first last nominal floor := by
  let step := chordIncrement first last
  let left := first.re * (step.im - nominal.im)
  let right := first.im * (step.re - nominal.re)
  have normPositive := floorPositive.trans_le original
  have split : eta first step - eta first nominal = (left - right) / first.norm := by
    dsimp only [eta, left, right]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change Fraction.abs (eta first step - eta first nominal) ≤ _
  rw [split, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct normPositive).le]
  have bound := abs_add_le_direct left (-right)
  rw [abs_neg_direct] at bound
  have splitSub : Fraction.abs (left - right) ≤ Fraction.abs left + Fraction.abs right := bound
  dsimp only [chordJetFee]
  rw [← abs_mul_direct first.re (step.im - nominal.im), ← abs_mul_direct first.im (step.re - nominal.re)]
  calc
    _ ≤ (Fraction.abs left + Fraction.abs right) * first.norm⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct splitSub (Field.inv_pos_direct normPositive).le
    _ ≤ _ := Field.div_le_div_of_nonneg_left_direct
      ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _)))
      floorPositive original

/-- A common positive norm floor pays every actual tagged chord against the original starting jet.

The left endpoint and the retained affine path have explicit lower
bounds. The secant and denominator allowances use the same floor.
-/
public theorem chordReading_sub_eta_le_of_floor (clock : Quadrature) (nominal : Pair Rational 1)
    {floor : Rational} (floorPositive : 0 < floor)
    (original : floor ≤ first.norm)
    (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor / 4 ≤ (chordPoint first last time).norm) :
    Fraction.abs (chordReading first last clock - eta first nominal) ≤
      chordJetFee first last nominal floor + chordVariationFee first last floor := by
  let slope (time : Rational) := eta (chordPoint first last time) (chordIncrement first last)
  let expected := eta first nominal
  let value (time : Rational) := time * expected
  let error := chordJetFee first last nominal floor + chordVariationFee first last floor
  have paid (cell : Cell) (member : cell ∈ clock.cells) :
      Fraction.abs (value cell.finish - value cell.start - cell.signedLength * slope cell.start) ≤
        cell.signedLength * error := by
    let time := cell.start
    have inside := (clock.contained member).1
    have variation := chordKernel_gap first last floorPositive original time inside.1 inside.2
      (bounded time inside.1 inside.2)
    have jet := chordJet_gap first last nominal floorPositive original
    have split : slope time - expected = (slope time - eta first (chordIncrement first last)) +
        (eta first (chordIncrement first last) - expected) := by ring1
    have pointwise : Fraction.abs (slope time - expected) ≤ error := by
      rw [split]
      exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct variation jet).trans_eq (by
        unfold error
        ring1))
    have weight : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (clock.ordered cell member)
    have identity : value cell.finish - value cell.start - cell.signedLength * slope cell.start =
        cell.signedLength * (expected - slope time) := by
      change cell.finish * expected - cell.start * expected -
        (cell.finish - cell.start) * slope cell.start =
          (cell.finish - cell.start) * (expected - slope cell.start)
      ring1
    rw [identity, abs_mul_direct, abs_of_nonnegative weight, abs_sub_comm_direct expected (slope time)]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct pointwise weight
  have sum := clock.chain.taggedReading_sub_endpoint_le value slope paid
  have edgeValue : value 1 - value 0 = expected := by unfold value; ring1
  rw [edgeValue, abs_sub_comm_direct expected (Cell.taggedReading clock.cells slope)] at sum
  exact sum.trans_eq (by
    change ((1 : Rational) - 0) * error = error
    ring1)

/-- The genuine affine chord's full tagged reading pays a first-order jet and a quadratic direction variation.

The exact nominal increment may come from any original retained jet. The
denominator allowance follows from the two actual chord endpoints and is
uniform over all its actual unit tags. Neither observation is resampled.
-/
public theorem chordReading_sub_eta_le (clock : Quadrature) (nominal : Pair Rational 1)
    {floor : Rational} (floorPositive : 0 < floor)
    (original : floor ≤ first.norm) (near : (chordIncrement first last).norm ≤ floor / 4) :
    Fraction.abs (chordReading first last clock - eta first nominal) ≤
      chordJetFee first last nominal floor + chordVariationFee first last floor := by
  exact chordReading_sub_eta_le_of_floor first last clock nominal floorPositive original
    (chordPoint_norm_lower first last original near)

end Purelib.Geometry.Rational.Plane.Turn.Differential
