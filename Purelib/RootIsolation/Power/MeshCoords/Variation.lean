module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Bounds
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
# Spatial variation of two retained whole-face query outputs

Both queries use the same original leaf, physical sheet and inverse
neighborhood. Their actual displacement streams share the same anchor.
The original inverse bound and polynomial box bound therefore control the
actual saved output readings at independent stages and simplex clocks.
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

/-- Two retained face-query displacement samples differ by the same original polynomial values.

The original lower-left anchor is identical. Only scalar sample readbacks
and Gaussian subtraction cancel it; neither query nor its Coordinate,
inverse sample family, stored output or paid stage is reconstructed.
-/
theorem displacement_sub (first : QueryAt budget mesh coordinates position firstOuter firstInner
    firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (firstIndex lastIndex : Nat) :
    first.displacement.sample firstIndex - last.displacement.sample lastIndex =
      polynomial.eval (first.input.sample firstIndex) - polynomial.eval (last.input.sample lastIndex) := by
  let origin := Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val
  have firstRead := (congrArg (fun value : GeometricApproximation => value.sample firstIndex)
    first.deltaData.property).trans (budget.displacement_sample origin first.input firstIndex)
  have lastRead := (congrArg (fun value : GeometricApproximation => value.sample lastIndex)
    last.deltaData.property).trans (budget.displacement_sample origin last.input lastIndex)
  exact (congrArg₂ (fun left right : Canonical => left - right) firstRead lastRead).trans (by ring1)

/-- Actual saved inverse readings satisfy the original spatial bound with retained numerical value arguments.

The supplied slope and margin are scalar readbacks of the original
polynomial box bound and original selected inverse certificate. Both
queries keep the same leaf/sheet neighborhood. Independent query clocks,
independent stages and both original residual allowances remain visible.
-/
theorem readings_bound (first : QueryAt budget mesh coordinates position firstOuter firstInner
    firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (slope margin : Fraction.Rational)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial
      (coordinates.leaf mesh position.1).1.val)
    (margin_eq : margin =
      (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin)
    (firstIndex lastIndex : Nat) :
    normSq (first.geometric.sample firstIndex - last.geometric.sample lastIndex) ≤
      16 * (slope * normSq (first.input.sample firstIndex - last.input.sample lastIndex) +
        quarterRadius 1 firstIndex + quarterRadius 1 lastIndex) / margin := by
  have original := CoordinateSamples.readings_bound first.original last.original firstIndex lastIndex
  have firstRead := congrArg (fun output : GeometricApproximation => output.sample firstIndex) first.geometric_eq
  have lastRead := congrArg (fun output : GeometricApproximation => output.sample lastIndex) last.geometric_eq
  have outputs := congrArg normSq (congrArg₂ (fun left right : Canonical => left - right) firstRead lastRead)
  have displacement := congrArg normSq (first.displacement_sub last firstIndex lastIndex)
  have spatial := (Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    (first.input_inside firstIndex) (last.input_inside lastIndex)).trans_eq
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
theorem readings_bound_of_floor (first : QueryAt budget mesh coordinates position firstOuter firstInner
    firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (slope margin : Fraction.Rational)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial
      (coordinates.leaf mesh position.1).1.val)
    (margin_eq : margin =
      (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin)
    (floor firstIndex lastIndex : Nat) (firstLater : floor ≤ firstIndex) (lastLater : floor ≤ lastIndex) :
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
  exact (first.readings_bound last slope margin slope_eq margin_eq firstIndex lastIndex).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct paid' (by decide : (0 : Fraction.Rational) ≤ 16))
      (Field.inv_pos_direct marginPositive).le)

/-- One original inverse-residual search and a positive spatial half-width for the same numerical request.

The exact view retains the original Search.Selection and one rational
radius. It adds no query, inverse owner or alternative comparison record.
The actual slope, inverse margin, tolerance and radius cap are values.
-/
@[expose] def VariationPayment (slope margin tolerance : Fraction.Rational) (current : Nat)
    (cap : Fraction.Rational) : Type :=
  (_selection : Search.Selection 1 current (tolerance * margin / 64)) ×
    {radius : Fraction.Rational //
      radius = min 1 (min cap (tolerance * margin / (64 * slope))) ∧
        0 < radius ∧ radius ≤ 1 ∧ radius ≤ cap ∧ radius ≤ tolerance * margin / (64 * slope)}

/-- Retain an already-paid original temporal selection and construct only its capped spatial radius.

The actual polynomial slope is available after the selection has been
paid. The same original request is stored without running its search
again; the radius has the original unit, cap and spatial payment laws.
-/
def VariationPayment.ofSelection (slope margin tolerance : Fraction.Rational) (current : Nat)
    (cap : Fraction.Rational) (selection : Search.Selection 1 current (tolerance * margin / 64))
    (slopePositive : 0 < slope) (marginPositive : 0 < margin)
    (tolerancePositive : 0 < tolerance) (capPositive : 0 < cap) :
    VariationPayment slope margin tolerance current cap := by
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  have numeratorPositive : 0 < tolerance * margin := Arithmetic.mul_pos_direct tolerancePositive marginPositive
  let radius := min 1 (min cap (tolerance * margin / (64 * slope)))
  have ratioPositive : 0 < tolerance * margin / (64 * slope) := Field.div_pos_direct numeratorPositive
    (Arithmetic.mul_pos_direct sixtyFourPositive slopePositive)
  have radiusPositive : 0 < radius := Basic.lt_min (by decide) (Basic.lt_min capPositive ratioPositive)
  exact ⟨selection, ⟨radius, rfl, radiusPositive, Basic.min_le_left _ _,
    (Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
    (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)⟩⟩

/-- Pay both original inverse residuals and one positive spatial radius before observing either output.

The original finite quarter-radius search retains its stopping stage.
The radius is the minimum of the unit, supplied cap and actual paid ratio;
no mesh, sample, query, branch owner or polynomial program is constructed.
-/
def prepareVariationPayment (slope margin tolerance : Fraction.Rational) (current : Nat)
    (cap : Fraction.Rational) (slopePositive : 0 < slope) (marginPositive : 0 < margin)
    (tolerancePositive : 0 < tolerance) (capPositive : 0 < cap) :
    VariationPayment slope margin tolerance current cap := by
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  let target := tolerance * margin / 64
  have numeratorPositive : 0 < tolerance * margin := Arithmetic.mul_pos_direct tolerancePositive marginPositive
  have targetPositive : 0 < target := Field.div_pos_direct numeratorPositive sixtyFourPositive
  let selection := Search.Selection.build 1 (by decide) current target targetPositive
  exact VariationPayment.ofSelection slope margin tolerance current cap selection
    slopePositive marginPositive tolerancePositive capPositive

namespace VariationPayment

variable {slope margin tolerance : Fraction.Rational} {current : Nat} {cap : Fraction.Rational}

/-- Read the same original finite quarter-radius selection. -/
@[expose] def selection (payment : VariationPayment slope margin tolerance current cap) :
    Search.Selection 1 current (tolerance * margin / 64) := payment.1

/-- The same supplied selection is the first retained payment field. -/
private theorem selectionRead (slope margin tolerance : Fraction.Rational) (current : Nat)
    (cap : Fraction.Rational) (selection : Search.Selection 1 current (tolerance * margin / 64))
    (slopePositive : 0 < slope) (marginPositive : 0 < margin)
    (tolerancePositive : 0 < tolerance) (capPositive : 0 < cap) :
    (ofSelection slope margin tolerance current cap selection slopePositive marginPositive
      tolerancePositive capPositive).selection = selection := rfl

/-- The constructor reads the actual supplied temporal selection without replacing its stage or payment. -/
theorem ofSelection_selection (slope margin tolerance : Fraction.Rational) (current : Nat)
    (cap : Fraction.Rational) (selection : Search.Selection 1 current (tolerance * margin / 64))
    (slopePositive : 0 < slope) (marginPositive : 0 < margin)
    (tolerancePositive : 0 < tolerance) (capPositive : 0 < cap) :
    (ofSelection slope margin tolerance current cap selection slopePositive marginPositive
      tolerancePositive capPositive).selection = selection :=
  selectionRead slope margin tolerance current cap selection slopePositive marginPositive
    tolerancePositive capPositive

/-- Read the same positive capped spatial radius. -/
@[expose] def radius (payment : VariationPayment slope margin tolerance current cap) : Fraction.Rational :=
  payment.2.val

/-- The actual spatial radius is positive, below one and below the original radius request. -/
theorem radius_bounds (payment : VariationPayment slope margin tolerance current cap) :
    0 < payment.radius ∧ payment.radius ≤ 1 ∧ payment.radius ≤ cap :=
  ⟨payment.2.property.2.1, payment.2.property.2.2.1, payment.2.property.2.2.2.1⟩

/-- The original selected stage does not precede the supplied starting stage. -/
theorem floor_ge (payment : VariationPayment slope margin tolerance current cap) :
    current ≤ payment.selection.stage := payment.selection.lower

/-- Two independent later inverse readings meet the same requested displacement tolerance.

The actual query base-point quadrance is bounded by the paid square's
squared diagonal. Both original inverse residual allowances are retained
and paid at the same finite floor; no equality of independent samples is
assumed or asserted.
-/
theorem readings_close (payment : VariationPayment slope margin tolerance current cap)
    (first : QueryAt budget mesh coordinates position firstOuter firstInner firstOuterUnit firstInnerUnit)
    (last : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial
      (coordinates.leaf mesh position.1).1.val)
    (margin_eq : margin =
      (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
        (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin)
    (firstIndex lastIndex : Nat) (firstLater : payment.selection.stage ≤ firstIndex)
    (lastLater : payment.selection.stage ≤ lastIndex)
    (distance : normSq (first.input.sample firstIndex - last.input.sample lastIndex) ≤
      2 * payment.radius ^ 2) :
    normSq (first.geometric.sample firstIndex - last.geometric.sample lastIndex) ≤ tolerance := by
  have slopePositive : 0 < slope := slope_eq.symm ▸
    Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos polynomial (coordinates.leaf mesh position.1).1.val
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
  exact (first.readings_bound_of_floor last slope margin slope_eq margin_eq
    payment.selection.stage firstIndex lastIndex firstLater lastLater).trans upper

end VariationPayment

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
