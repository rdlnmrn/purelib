module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.MeshCoords.Variation
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained query variation on an actual supplied polynomial box

Both original queries retain the same inverse bank and sheet. A supplied
finite box contains their actual inputs. Its original polynomial slope
pays the same original inverse bound and temporal residuals, including
open source squares crossing the original leaf boundary.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Track.Inverse.Neighborhood

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {lastHalf : Fin 2} {firstOuter firstInner lastOuter lastInner : Fraction.Rational}
  {firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1} {firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1}
  {lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1} {lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1}

/-- Actual saved inverse readings satisfy the original spatial bound with retained numerical value arguments.

The supplied slope and margin are scalar readbacks of the original
polynomial box bound and original selected inverse certificate. Both
queries keep the same leaf/sheet neighborhood. Independent query clocks,
independent stages and both original residual allowances remain visible.
-/
theorem readings_bound_on_box (first : QueryAt budget mesh coordinates position firstOuter firstInner
    firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (box : Box) (slope margin : Fraction.Rational)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial box)
    (margin_eq : margin =
      (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin)
    (firstIndex lastIndex : Nat)
    (firstInside : box.Contains (first.input.sample firstIndex))
    (lastInside : box.Contains (last.input.sample lastIndex)) :
    normSq (first.geometric.sample firstIndex - last.geometric.sample lastIndex) ≤
      16 * (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
        quarterRadius 1 firstIndex + quarterRadius 1 lastIndex) / margin := by
  have original := CoordinateSamples.readings_bound first.original last.original firstIndex lastIndex
  have firstRead := congrArg (fun output : GeometricApproximation => output.sample firstIndex) first.geometric_eq
  have lastRead := congrArg (fun output : GeometricApproximation => output.sample lastIndex) last.geometric_eq
  have outputs := congrArg normSq (congrArg₂ (fun left right : Canonical => left - right) firstRead lastRead)
  have displacement := congrArg normSq (first.displacement_sub last firstIndex lastIndex)
  have spatial := (Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    firstInside lastInside).trans_eq
      (congrArg (fun value => value * normSq (first.input.sample firstIndex - last.input.sample lastIndex))
        slope_eq.symm)
  have paid := Arithmetic.add_le_add_right_direct
    (Arithmetic.add_le_add_right_direct (displacement.trans_le spatial) (quarterRadius 1 firstIndex))
    (quarterRadius 1 lastIndex)
  have marginPositive : 0 < margin := margin_eq.symm ▸
    (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin_pos
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct paid (by decide : (0 : Fraction.Rational) ≤ 16))
    (Field.inv_pos_direct marginPositive).le
  have originalMargin := congrArg
    (fun value => 16 * (normSq (first.displacement.sample firstIndex - last.displacement.sample lastIndex) +
      quarterRadius 1 firstIndex + quarterRadius 1 lastIndex) / value) margin_eq.symm
  exact outputs.trans_le ((original.trans_eq originalMargin).trans upper)

/-- A common paid floor bounds both original residual allowances at every independent later pair of stages. -/
theorem readings_bound_of_floor_on_box (first : QueryAt budget mesh coordinates position firstOuter firstInner
    firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (box : Box) (slope margin : Fraction.Rational)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial box)
    (margin_eq : margin =
      (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin)
    (floor firstIndex lastIndex : Nat) (firstLater : floor ≤ firstIndex) (lastLater : floor ≤ lastIndex)
    (firstInside : box.Contains (first.input.sample firstIndex))
    (lastInside : box.Contains (last.input.sample lastIndex)) :
    normSq (first.geometric.sample firstIndex - last.geometric.sample lastIndex) ≤
      16 * (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
        2 * quarterRadius 1 floor) / margin := by
  have marginPositive : 0 < margin := margin_eq.symm ▸
    (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin_pos
  have firstPaid := quarterRadius_antitone (by decide : (0 : Fraction.Rational) ≤ 1) firstLater
  have lastPaid := quarterRadius_antitone (by decide : (0 : Fraction.Rational) ≤ 1) lastLater
  have paid := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl
      (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex))) firstPaid) lastPaid
  have paid' : slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
      quarterRadius 1 firstIndex + quarterRadius 1 lastIndex ≤
      slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
        2 * quarterRadius 1 floor := paid.trans_eq (by ring1)
  exact (first.readings_bound_on_box last box slope margin slope_eq margin_eq firstIndex lastIndex
      firstInside lastInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct paid' (by decide : (0 : Fraction.Rational) ≤ 16))
      (Field.inv_pos_direct marginPositive).le)

namespace VariationPayment

variable {slope margin tolerance : Fraction.Rational} {current : Nat} {cap : Fraction.Rational}

/-- Two independent later inverse readings meet the same requested displacement tolerance.

The actual query base-point quadrance is bounded by the paid square's
squared diagonal. Both original inverse residual allowances are retained
and paid at the same finite floor; no equality of independent samples is
assumed or asserted.
-/
theorem readings_close_on_box (payment : VariationPayment slope margin tolerance current cap)
    (first : QueryAt budget mesh coordinates position firstOuter firstInner firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (box : Box)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial box)
    (margin_eq : margin =
      (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin)
    (firstIndex lastIndex : Nat) (firstLater : payment.selection.stage ≤ firstIndex)
    (lastLater : payment.selection.stage ≤ lastIndex)
    (firstInside : box.Contains (first.input.sample firstIndex))
    (lastInside : box.Contains (last.input.sample lastIndex))
    (distance : normSq (first.input.sample firstIndex - last.input.sample lastIndex) ≤
      2 * payment.radius ^ 2) :
    normSq (first.geometric.sample firstIndex - last.geometric.sample lastIndex) ≤ tolerance := by
  have slopePositive : 0 < slope := slope_eq.symm ▸
    Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos polynomial box
  have marginPositive : 0 < margin := margin_eq.symm ▸
    (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin_pos
  have sixteenPositive : (0 : Fraction.Rational) < 16 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)
  have thirtyTwoPositive : (0 : Fraction.Rational) < 32 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  have radiusPositive := payment.radius_bounds.1
  have radiusSquare : payment.radius ^ 2 ≤ payment.radius := by
    calc
      payment.radius ^ 2 = payment.radius * payment.radius := by ring1
      _ ≤ payment.radius * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct
        payment.radius_bounds.2.1 radiusPositive.le
      _ = payment.radius := Fraction.Field.mul_one_direct _
  have radiusPaid := (Field.le_div_iff_pos
    (Arithmetic.mul_pos_direct sixtyFourPositive slopePositive)).mp
      payment.2.property.2.2.2.2
  have spatial : slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) ≤
      tolerance * margin / 32 := by
    apply (Field.le_div_iff_pos thirtyTwoPositive).mpr
    calc
      (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex)) * 32 ≤
          (slope * (2 * payment.radius ^ 2)) * 32 :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct distance slopePositive.le) thirtyTwoPositive.le
      _ = payment.radius ^ 2 * (64 * slope) := by ring1
      _ ≤ payment.radius * (64 * slope) := Arithmetic.mul_le_mul_of_nonneg_right_direct radiusSquare
        (Arithmetic.mul_nonneg_direct sixtyFourPositive.le slopePositive.le)
      _ ≤ tolerance * margin := radiusPaid
  have stagePaid : quarterRadius 1 payment.selection.stage ≤ tolerance * margin / 64 :=
    payment.selection.allowance_eq.symm.trans_le payment.selection.accurate.le
  have temporal : 2 * quarterRadius 1 payment.selection.stage ≤ tolerance * margin / 32 := by
    apply (Field.le_div_iff_pos thirtyTwoPositive).mpr
    have paid := (Field.le_div_iff_pos sixtyFourPositive).mp stagePaid
    exact (show (2 * quarterRadius 1 payment.selection.stage) * 32 =
      quarterRadius 1 payment.selection.stage * 64 by ring1).trans_le paid
  have total : slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
      2 * quarterRadius 1 payment.selection.stage ≤ tolerance * margin / 16 :=
    (Arithmetic.add_le_add_direct spatial temporal).trans_eq (by
      apply Fraction.Field.mul_right_cancel_of_ne (c := (16 : Fraction.Rational)) sixteenPositive.ne'
      calc
        (tolerance * margin / 32 + tolerance * margin / 32) * 16 =
            (tolerance * margin / 32) * 32 := by ring1
        _ = tolerance * margin := Fraction.Field.div_mul_cancel_of_ne _ _ thirtyTwoPositive.ne'
        _ = (tolerance * margin / 16) * 16 :=
          (Fraction.Field.div_mul_cancel_of_ne _ _ sixteenPositive.ne').symm)
  have upper : 16 * (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
      2 * quarterRadius 1 payment.selection.stage) / margin ≤ tolerance := by
    apply (Field.div_le_iff_pos marginPositive).mpr
    calc
      16 * (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
          2 * quarterRadius 1 payment.selection.stage) ≤ 16 * (tolerance * margin / 16) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct total sixteenPositive.le
      _ = (tolerance * margin / 16) * 16 := by ring1
      _ = tolerance * margin := Fraction.Field.div_mul_cancel_of_ne _ _ sixteenPositive.ne'
  exact (first.readings_bound_of_floor_on_box last box slope margin slope_eq margin_eq
    payment.selection.stage firstIndex lastIndex firstLater lastLater firstInside lastInside).trans upper

end VariationPayment

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
