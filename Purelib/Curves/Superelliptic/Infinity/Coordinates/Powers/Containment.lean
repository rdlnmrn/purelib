module

import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Bounds

import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Residual.Global.Stability
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Nat.Positive
public import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers.Payments

/-!
# Quantitative containment of paid moving powers

The original retained spatial and residual payments keep later moving
powers in their selected source boxes through the same scalar readbacks.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Residual.Global.Assignment.Preparation (RootSelection)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}

section

open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

namespace PowerPayments

variable {charts : ComponentCoordinates prepared} {powers : LeadingPowers charts} {requested : Nat}

/-- Scalar transport of the three original inverse-bound coefficients keeps the same actual distance and residuals. -/
private theorem bound_transport (firstPower secondPower firstSlope secondSlope firstMargin secondMargin
    distance firstResidual secondResidual : Fraction.Rational)
    (powerRead : firstPower = secondPower) (slopeRead : firstSlope = secondSlope)
    (marginRead : firstMargin = secondMargin) :
    firstPower * (16 * (firstSlope * distance + firstResidual + secondResidual) / firstMargin) =
      secondPower * (16 * (secondSlope * distance + firstResidual + secondResidual) / secondMargin) := by
  cases powerRead
  cases slopeRead
  cases marginRead
  rfl

-- Retain the caller's named proof arguments in the proposition telescope.
set_option linter.unusedVariables false in
/-- Containment of each paid moving sample in its original leading-power component. -/
@[expose] def SampleInside : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {powers : LeadingPowers charts} {requested : Nat}
    (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) (radius : Fraction.Rational)
    (radiusNonnegative : 0 ≤ radius) (radiusBound : radius ≤ (payments.values component).width.val)
    (input : GeometricApproximation)
    {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    (samples : (charts.coordinates component).Progressive input inside)
    (inputBox : ∀ index, (Box.Square.Centered.BoxTransport.centeredBox 0 radius radiusNonnegative).Contains
      (input.sample index)) {index : Nat} (later : (payments.outputRequest component).stage ≤ index),
    (powers.frame.track (powers.owner component)).val.initial.box.Contains
      (samples.geometric.sample index ^ curve.infinityBasePower)

/-- Every later actual moving unit power stays in its same retained leading-power owner on the paid common square.

The original cached center power supplies the fixed reference reading. The
same actual source box supplies the power slope; the original stored margin
and polynomial slope pay spatial variation. Both residual searches retain
their independent indices, and no parameter apartness is used at zero.
-/
theorem sample_inside : SampleInside := by
  intro sheets curve prepared charts powers requested payments component radius radiusNonnegative radiusBound
    input inside samples inputBox index later
  let entry := payments.get component
  let tail := entry.1
  let slope := entry.2.1
  let powerSlope := entry.2.2.1
  let margin := entry.2.2.2.1
  let values := entry.2.2.2.2.1
  let originRequest := entry.2.2.2.2.2.1
  let outputRequest := entry.2.2.2.2.2.2
  let originIndex := originRequest.stage
  let distance := normSq (input.sample index -
    (GeometricApproximation.exact charts.site.val.center).sample originIndex)
  have centerZero : charts.site.val.center = (0 : Canonical) :=
    congrArg ObservationNeighborhood.center charts.site.property
  have referenceZero : (GeometricApproximation.exact charts.site.val.center).sample originIndex = (0 : Canonical) :=
    (GeometricApproximation.exact_sample charts.site.val.center originIndex).trans centerZero
  have distanceBound : distance ≤ 8 * radius ^ 2 :=
    (congrArg (fun point : Canonical => normSq (input.sample index - point)) referenceZero).trans_le
      (((Box.Square.Centered.BoxTransport.centeredBox 0 radius radiusNonnegative).normSq_sub_le_diagonalSq
        (inputBox index) (centeredBox_center 0 radiusNonnegative)).trans_eq
          (Box.Square.Centered.BoxTransport.centeredBox_diagonalSq 0 radius radiusNonnegative))
  have widthBound : radius ≤ variationRadius (4 * values.allowance.val) slope.val :=
    radiusBound.trans_eq values.width.property.1
  have spatial := variation_error_le_quarter slope.property.2.le radiusNonnegative widthBound
  have quarterIdentity (value : Fraction.Rational) : (4 * value) / 4 = value := by
    have regroup : (4 * value) / 4 = value * ((4 : Fraction.Rational)⁻¹ * 4) := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact regroup.trans ((congrArg (fun scalar : Fraction.Rational => value * scalar)
      (Fraction.Field.inv_mul_cancel 4 (by decide))).trans (Fraction.Field.mul_one_direct value))
  have movementPaid : slope.val * distance ≤ values.allowance.val :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct distanceBound slope.property.2.le).trans
      (spatial.trans_eq (quarterIdentity values.allowance.val))
  have originPaid : quarterRadius 1 originIndex ≤ values.allowance.val :=
    (originRequest.later_accurate (Nat.le_refl originIndex)).le
  have outputPaid : quarterRadius 1 index ≤ values.allowance.val :=
    (outputRequest.later_accurate later).le
  have paid := values.bound powerSlope.property.2 margin.property.2
    distance (quarterRadius 1 index) (quarterRadius 1 originIndex) movementPaid outputPaid originPaid
  have original := samples.power_readings_bound (charts.origin component) curve.infinityBasePower index originIndex
  have slopeRead : slope.val = Dense.Gaussian.Bounds.Box.denseLipschitzBound
      (curve.infinityPolynomial curve.infinityBasePower) (charts.coordinates component).box :=
    slope.property.1.trans
      (congrArg (fun polynomial : CoefficientPolynomial =>
        Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial (charts.coordinates component).box)
          payments.polynomial.property)
  have upperRead := bound_transport
    (ApproximationQuotientVariation.powerSlope (charts.realization component).val.2.1.initial.box.normSqBound
      curve.infinityBasePower) powerSlope.val
    (Dense.Gaussian.Bounds.Box.denseLipschitzBound (curve.infinityPolynomial curve.infinityBasePower)
      (charts.coordinates component).box) slope.val
    (charts.realization component).val.2.2.sourceSeparation.margin margin.val
    distance (quarterRadius 1 index) (quarterRadius 1 originIndex)
    powerSlope.property.1.symm slopeRead.symm margin.property.1.symm
  have close : normSq (samples.geometric.sample index ^ curve.infinityBasePower -
      (charts.origin component).geometric.sample originIndex ^ curve.infinityBasePower) ≤
      (Box.Interior.strictBoxGap tail.inner.val.box
        (powers.frame.track (powers.owner component)).val.initial.box / 2) ^ 2 :=
    ((original.trans_eq upperRead).trans paid).trans_eq values.target.property.1
  have referenceRead : (powers.power component).sample originIndex =
      (charts.origin component).geometric.sample originIndex ^ curve.infinityBasePower :=
    (congrArg (fun value : GeometricApproximation => value.sample originIndex)
      (powers.get component).1.property).trans ((charts.origin component).geometric.power_sample _ _)
  have referenceInside := Eq.mp (congrArg (fun point : Canonical =>
    tail.inner.val.box.Contains point)
    referenceRead) (tail.contains originRequest.lower)
  exact Box.Interior.contains_of_normSq_sub_le_halfGap tail.strict_initial referenceInside close

end PowerPayments

end

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
