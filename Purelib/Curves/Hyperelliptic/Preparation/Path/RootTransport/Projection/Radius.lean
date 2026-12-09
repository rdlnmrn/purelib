module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Family
public import Purelib.Data.Gaussian.Coordinates.Rotation.Selection
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.RootIsolation.Newton.Restart.Separated.Boundary
import Purelib.Tactic.Ring
import Purelib.RootIsolation.Newton.Restart.Separated.Overlap.Separation

/-! # A uniform restart radius paid by a separating projection

The original root budget supplies a uniform uniqueness scale. A smaller
radius depends only on that scale and the original finite strand count.
The original Taylor, derivative and movement data are retained, and the
same boundary formula pays the resulting finer continuation schedule.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootStepBudget

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound denseTaylorRemainderBound_pos)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.Newton.Restart.Separated (uniquenessRadius_paid)
open Purelib.RootIsolation.Newton.Restart.Separated.Basic (SeparatedRestartInput)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}

/-- Cap the actual root restart radius and pay the matching original boundary floor.

The original movement and derivative bounds are reused. Shrinking the
common radius preserves every original fibre's Taylor payment, and the
same restart boundary formula computes a strictly positive replacement
floor for the narrower boxes.
-/
public def withRadiusCap (original : RootStepBudget bounds) (cap : Rational) (positive : 0 < cap) :
    RootStepBudget bounds := by
  let radius := min original.radius cap
  have radiusPositive : 0 < radius := Basic.lt_min original.radiusPositive positive
  have radiusLe : radius ≤ original.radius := Basic.min_le_left _ _
  let floor := SeparatedRestartInput.boundaryFloor bounds.separation.threshold radius original.derivativeBound
  refine
    { movement := original.movement
      radius := radius
      derivativeBound := original.derivativeBound
      floor := floor
      laws :=
        { radiusPositive := radiusPositive
          radiusSmall := (Arithmetic.mul_le_mul_of_nonneg_left_direct radiusLe
            (by decide +kernel : (0 : Rational) ≤ 2)).trans_lt original.radiusSmall
          taylorQuarterPaid := ?_
          derivativePositive := original.derivativePositive
          derivativeUpper := original.derivativeUpper
          floor_eq := rfl
          floorPositive := SeparatedRestartInput.boundaryFloor_positive bounds.separation.positive radiusPositive
            original.derivativePositive } }
  intro parameter inside
  have positiveCoefficient := denseTaylorRemainderBound_pos (data.polynomialAt parameter) bounds.fibreBox
  have scaleNonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 36)
    positiveCoefficient.le
  have square := Arithmetic.pow_le_pow_direct radiusPositive.le radiusLe 2
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct square scaleNonnegative)
    (by decide +kernel : (0 : Rational) ≤ 2)).trans (original.taylorQuarterPaid inside)

/-- The capped budget has precisely the smaller displayed radius. -/
public theorem withRadiusCap_radius (original : RootStepBudget bounds) (cap : Rational) (positive : 0 < cap) :
    (original.withRadiusCap cap positive).radius = min original.radius cap := by
  unfold withRadiusCap
  rfl

/-- Capping the restart radius keeps the exact original polynomial movement cache. -/
public theorem withRadiusCap_movement (original : RootStepBudget bounds) (cap : Rational) (positive : 0 < cap) :
    (original.withRadiusCap cap positive).movement = original.movement := by
  unfold withRadiusCap
  rfl

/-- The original finite candidate upper bound is nonnegative. -/
private theorem candidateBound_nonnegative (count : Nat) :
    (0 : Rational) ≤ ((count * count : Nat) : Rational) :=
  Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)

/-- The width multiplier counts both outward allowances of a pair at the largest candidate slope. -/
@[expose] public def projectedPairWidthFactor (count : Nat) : Rational :=
  8 * (1 + ((count * count : Nat) : Rational))

/-- The pair width multiplier is positive for every finite family size. -/
public theorem projectedPairWidthFactor_positive (count : Nat) : 0 < projectedPairWidthFactor count := by
  have lower := Arithmetic.add_le_add_direct (le_refl (1 : Rational)) (candidateBound_nonnegative count)
  rw [show (1 : Rational) + 0 = 1 by ring1] at lower
  exact Arithmetic.mul_pos_direct (by decide +kernel) ((by decide +kernel : (0 : Rational) < 1).trans_le lower)

/-- Pay both the same-fibre distance threshold and the worst projected pair width. -/
private def projectionCap (count : Nat) (scale : Rational) : Rational :=
  min (scale / 2) (((1 / 2 : Rational) * Rotation.separationAccuracy count scale) / projectedPairWidthFactor count)

/-- Both independent radius caps are positive for the original positive uniqueness scale. -/
private theorem projectionCap_positive (count : Nat) {scale : Rational} (positive : 0 < scale) :
    0 < projectionCap count scale :=
  Basic.lt_min (Field.div_pos_direct positive (by decide +kernel))
    (Field.div_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel)
      (Rotation.separationAccuracy_positive count positive)) (projectedPairWidthFactor_positive count))

/-- Tighten the original common restart radius for the same finite strand count throughout the leg. -/
public def forProjection (original : RootStepBudget bounds) (count : Nat) : RootStepBudget bounds :=
  original.withRadiusCap (projectionCap count original.radius) (projectionCap_positive count original.radiusPositive)

/-- Two new radii fit inside the original paid uniqueness scale. -/
public theorem forProjection_distance (original : RootStepBudget bounds) (count : Nat) :
    2 * (original.forProjection count).radius ≤ original.radius := by
  have upper : (original.forProjection count).radius ≤ original.radius / 2 := by
    unfold forProjection
    rw [withRadiusCap_radius]
    exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have paid := (Field.le_div_iff_pos (by decide +kernel : (0 : Rational) < 2)).mp upper
  exact (show 2 * (original.forProjection count).radius =
    (original.forProjection count).radius * 2 by ring1).le.trans paid

/-- The largest two restarted projection allowances fit the common uniform sample margin. -/
public theorem forProjection_pairWidth (original : RootStepBudget bounds) (count : Nat) :
    projectedPairWidthFactor count * (original.forProjection count).radius ≤
      (1 / 2 : Rational) * Rotation.separationAccuracy count original.radius := by
  have upper : (original.forProjection count).radius ≤
      ((1 / 2 : Rational) * Rotation.separationAccuracy count original.radius) / projectedPairWidthFactor count := by
    unfold forProjection
    rw [withRadiusCap_radius]
    exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have paid := (Field.le_div_iff_pos (projectedPairWidthFactor_positive count)).mp upper
  exact (show projectedPairWidthFactor count * (original.forProjection count).radius =
    (original.forProjection count).radius * projectedPairWidthFactor count by ring1).le.trans paid

/-- The tighter projection budget retains the literal original movement cache. -/
public theorem forProjection_movement (original : RootStepBudget bounds) (count : Nat) :
    (original.forProjection count).movement = original.movement :=
  original.withRadiusCap_movement _ _

/-- Both actual side lengths of a restarted owner are twice its prescribed radius. -/
public theorem Recentered.owner_widths {budget : RootStepBudget bounds} {parameter : Rational} {parentBox : Box}
    {inside : interval.Contains parameter} {track : WindingOneTrack (data.polynomialAt parameter) parentBox}
    (restart : Recentered budget inside track) :
    restart.owner.val.box.widthX = 2 * budget.radius ∧ restart.owner.val.box.widthY = 2 * budget.radius := by
  have same := restart.owner_box.trans restart.box_eq
  rw [same]
  have x : restart.overlap.input.centeredBox.widthX = 2 * restart.overlap.input.radius := by
    change (_ + restart.overlap.input.radius) - (_ - restart.overlap.input.radius) = _
    ring1
  have y : restart.overlap.input.centeredBox.widthY = 2 * restart.overlap.input.radius := by
    change (_ + restart.overlap.input.radius) - (_ - restart.overlap.input.radius) = _
    ring1
  exact ⟨x.trans (congrArg (fun r : Rational => 2 * r) restart.overlap.radius_eq),
    y.trans (congrArg (fun r : Rational => 2 * r) restart.overlap.radius_eq)⟩

/-- The original uniform budgets separate any two points of distinct actual smaller restarts.

The initial separation belongs to the literal original tracks. Their
actual common winding refinements and the larger original Taylor scale
give the distance floor independently of the new dyadic subdivision.
-/
public theorem Recentered.ownersDistanceLower {budget : RootStepBudget bounds}
    {parameter : Rational} {leftBox rightBox : Box} {inside : interval.Contains parameter}
    {leftTrack : WindingOneTrack (data.polynomialAt parameter) leftBox}
    {rightTrack : WindingOneTrack (data.polynomialAt parameter) rightBox}
    (left : Recentered budget inside leftTrack) (right : Recentered budget inside rightTrack)
    (original : RootStepBudget bounds) (degreePositive : 0 < (data.polynomialAt parameter).natDegree)
    (apart : leftTrack.initial.box.Separated rightTrack.initial.box)
    (radiusFits : 2 * budget.radius ≤ original.radius)
    {leftPoint rightPoint : Canonical}
    (leftInside : left.owner.val.box.Contains leftPoint) (rightInside : right.owner.val.box.Contains rightPoint) :
    original.radius ^ 2 ≤ normSq (leftPoint - rightPoint) := by
  have paid := original.taylorQuarterPaid inside
  rw [← bounds.atParameter_margin inside] at paid
  have leftContained := Eq.mp (congrArg (fun box : Box => box.Contains leftPoint)
    (left.owner_box.trans left.box_eq)) leftInside
  have rightContained := Eq.mp (congrArg (fun box : Box => box.Contains rightPoint)
    (right.owner_box.trans right.box_eq)) rightInside
  exact left.overlap.centeredDistanceLower_of_initialApart right.overlap degreePositive budget.radiusPositive
    original.radiusPositive apart radiusFits (uniquenessRadius_paid original.radiusPositive paid)
    leftContained rightContained

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootStepBudget
