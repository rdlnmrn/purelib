module

import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Bounds

import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Data.List.OfFn.Basic
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Basic

import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Nat.Positive
import Purelib.Data.Vector.Dependent
public import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers.Leading
public import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers.PaymentValues

/-!
# Retained component power payments

The supplied leading-power owners determine the original interior tails,
scalar payments, independent requests and once-materialized width list.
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

/-- One component's cached leading-power interior, scalar values and two independent Search payments.

The original root certificate owns the interior reference. The polynomial
slope, source-box power slope and derivative margin retain their actual
values; the origin and moving-output requests keep different start indices.
-/
@[expose] def PowerPaymentEntry (polynomial : CoefficientPolynomial) {charts : ComponentCoordinates prepared}
    (powers : LeadingPowers charts) (requested : Nat) (component : Fin prepared.components.components.length) :=
  (tail : (powers.frame.root powers.roots (powers.owner component)).InteriorTail
    (powers.outputs.get (powers.owner component)) (powers.power component) requested) ×
    (slope : {value : Fraction.Rational // value = Dense.Gaussian.Bounds.Box.denseLipschitzBound
      polynomial (charts.coordinates component).box ∧ 0 < value}) ×
      (powerSlope : {value : Fraction.Rational // value = ApproximationQuotientVariation.powerSlope
        (charts.realization component).val.2.1.initial.box.normSqBound curve.infinityBasePower ∧ 0 ≤ value}) ×
        (margin : {value : Fraction.Rational // value =
          (charts.realization component).val.2.2.sourceSeparation.margin ∧ 0 < value}) ×
          (values : PowerPaymentValues tail.inner.val.box (powers.frame.track (powers.owner component)).val.initial.box
            slope.val powerSlope.val margin.val) ×
            (_origin : Selection 1 tail.floor values.allowance.val) ×
              Selection 1 requested values.allowance.val

/-- Read the width value stored with one original component's independent requests. -/
@[expose] def PowerPaymentEntry.width {polynomial : CoefficientPolynomial} {charts : ComponentCoordinates prepared}
    {powers : LeadingPowers charts} {requested : Nat} {component : Fin prepared.components.components.length}
    (entry : PowerPaymentEntry polynomial powers requested component) : Fraction.Rational :=
  entry.2.2.2.2.1.width.val

/-- The original ordered component widths with their exact saved-entry readback.

This type retains the same materialized list and its defining equality.
Its component reads use the supplied payment vector, so the view adds no
cache and prepares no component entry.
-/
@[expose] def PowerPaymentWidths (polynomial : CoefficientPolynomial) {charts : ComponentCoordinates prepared}
    (powers : LeadingPowers charts) (requested : Nat)
    (entries : DependentVector (PowerPaymentEntry polynomial powers requested)) : Type :=
  {widths : List Fraction.Rational // widths = List.ofFn
    (fun component : Fin prepared.components.components.length => (entries.get component).width)}

/-- Materialize ordered widths once from the original payment vector. -/
private def prepareWidths (polynomial : CoefficientPolynomial) {charts : ComponentCoordinates prepared}
    (powers : LeadingPowers charts) (requested : Nat)
    (entries : DependentVector (PowerPaymentEntry polynomial powers requested)) :
    PowerPaymentWidths polynomial powers requested entries :=
  ⟨_, rfl⟩

/-- The width at an original index occurs in its ordered materialization. -/
private theorem width_mem_ofFn {count : Nat} (width : Fin count → Fraction.Rational)
    (widths : List Fraction.Rational) (same : widths = List.ofFn width) (component : Fin count) :
    width component ∈ widths :=
  Eq.mpr (congrArg (fun values => width component ∈ values) same)
    (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨component, rfl⟩)

/-- Positivity of each original width gives positivity throughout the materialized list. -/
private theorem widths_positive_ofFn {count : Nat} (width : Fin count → Fraction.Rational)
    (widths : List Fraction.Rational) (same : widths = List.ofFn width)
    (positive : ∀ component, 0 < width component) :
    ∀ value ∈ widths, 0 < value := by
  intro value membership
  have original : value ∈ List.ofFn width :=
    Eq.mp (congrArg (fun values => value ∈ values) same) membership
  exact Exists.elim (b := 0 < value) (Data.List.OfFn.Basic.mem_ofFn.mp original)
    (fun component sameValue => Eq.mp (congrArg (fun entry : Fraction.Rational => 0 < entry) sameValue)
      (positive component))

/-- The actual balanced polynomial, component payment vector and once-materialized ordered width list.

Each component entry belongs to the same leading-power preparation. The
width list reads those entries in their original order and retains its
defining equality beside the saved values.
-/
@[expose] def PowerPayments {charts : ComponentCoordinates prepared}
    (powers : LeadingPowers charts) (requested : Nat) :=
  (polynomial : {value : CoefficientPolynomial // value = curve.infinityPolynomial curve.infinityBasePower}) ×
    (entries : DependentVector (PowerPaymentEntry polynomial.val powers requested)) ×
      PowerPaymentWidths polynomial.val powers requested entries

/-- Prepare each actual component's leading-power interior and all numerical requests from the same retained values.

The leading polynomial, its ambient and the divided base exponent are bound
before callbacks. The balanced polynomial is the supplied actual saved value.
Each callback reads the original leading-power certificate, source state and
supplied actual slope/margin values. It pays one comparison and computes one
width plus two independent Searches.
-/
def preparePowerPayments (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) (powers : LeadingPowers charts)
    (polynomial : {value : CoefficientPolynomial // value = curve.infinityPolynomial curve.infinityBasePower})
    (slopes : (component : Fin prepared.components.components.length) →
      {value : Fraction.Rational // value = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial.val
        (charts.coordinates component).box ∧ 0 < value})
    (margins : (component : Fin prepared.components.components.length) →
      {value : Fraction.Rational // value = (charts.realization component).val.2.2.sourceSeparation.margin ∧ 0 < value})
    (requested : Nat) : PowerPayments powers requested := by
  let degree := powers.degree.val
  let leadingPolynomial := Power.Gaussian.rootPolynomial curve.polynomial.leadingCoeff degree
  let ambient := RootRadius.Box.largeSquareBox leadingPolynomial
  let exponent := curve.infinityBasePower
  let actualPolynomial := polynomial.val
  let count := prepared.components.components.length
  let entries : DependentVector (PowerPaymentEntry actualPolynomial powers requested) :=
    DependentVector.ofFn fun component : Fin count =>
      let owner := powers.owner component
      let track : Track.Basic.WindingOneTrack leadingPolynomial ambient := (powers.frame.track owner).val
      let certificate := powers.frame.root powers.roots owner
      let output := powers.outputs.get owner
      let source := powers.power component
      let same := powers.frame.selected_output powers.roots powers.outputs powers.localization.val
        powers.localization.property source (powers.selection component)
      let tail := CoherentRoot.CertifiedName.prepareInteriorTail leadingPolynomial ambient track certificate output
        source same requested
      let original := (charts.realization component).val.2.1
      let slope := slopes component
      let powerSlope := ApproximationQuotientVariation.powerSlope original.initial.box.normSqBound exponent
      have powerSlopeNonnegative : 0 ≤ powerSlope :=
        ApproximationQuotientVariation.powerSlope_nonnegative
          original.initial.box.normSqBound_nonneg exponent
      let margin := margins component
      let values := preparePowerPaymentValues tail.inner.val.box track.initial.box tail.strict_initial
        slope.val powerSlope margin.val slope.property.2.le powerSlopeNonnegative margin.property.2
      let origin := Selection.build 1 (by decide) tail.floor values.allowance.val values.allowance.property.2
      let later := Selection.build 1 (by decide) requested values.allowance.val values.allowance.property.2
      (⟨tail, slope, ⟨powerSlope, rfl, powerSlopeNonnegative⟩,
        margin, values, origin, later⟩ : PowerPaymentEntry actualPolynomial powers requested component)
  exact ⟨polynomial, entries, prepareWidths actualPolynomial powers requested entries⟩

namespace PowerPayments

variable {charts : ComponentCoordinates prepared} {powers : LeadingPowers charts} {requested : Nat}

/-- Read the SAME supplied balanced-polynomial value retained before all component callbacks. -/
@[expose] def polynomial (payments : PowerPayments powers requested) :
    {value : CoefficientPolynomial // value = curve.infinityPolynomial curve.infinityBasePower} := payments.1

/-- Read one materialized original state/comparison/scalar/Search entry without preparing it again. -/
@[expose] def get (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :
    PowerPaymentEntry payments.polynomial.val powers requested component :=
  DependentVector.get (size := prepared.components.components.length)
    (family := PowerPaymentEntry (sheets := sheets) (curve := curve) (prepared := prepared)
      payments.polynomial.val (charts := charts) powers requested)
    payments.2.1 component

/-- Read the same original cached-state interior and its actual comparison. -/
@[expose] def tail (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).1

/-- Read the same balanced-polynomial scalar slope. -/
@[expose] def slope (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).2.1

/-- Read the same actual original source-box power slope. -/
@[expose] def powerSlope (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).2.2.1

/-- Read the original actual derivative margin used by the two-index inverse estimate. -/
@[expose] def margin (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).2.2.2.1

/-- Read the same retained target, multiplier, allowance and width values. -/
@[expose] def values (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).2.2.2.2.1

/-- Read the original origin-reference request, including its paid comparison floor. -/
@[expose] def originRequest (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).2.2.2.2.2.1

/-- Read the independent original request for every later moving-output index. -/
@[expose] def outputRequest (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :=
  (payments.get component).2.2.2.2.2.2

/-- An actual component output request pays a supplied observation index.

The bound is the stage of the original retained output selection. Its
component key and independently supplied index are unchanged; the
predicate introduces no request, resampling clock or extra payment.
-/
@[expose] def OutputPaid (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) (index : Nat) : Prop :=
  (payments.outputRequest component).stage ≤ index

/-- Read the once-materialized width list in the SAME original component order. -/
@[expose] def widths (payments : PowerPayments powers requested) :
    PowerPaymentWidths payments.polynomial.val powers requested payments.2.1 := payments.2.2

/-- Every original component's actual retained width occurs in that same saved list. -/
theorem width_member (payments : PowerPayments powers requested)
    (component : Fin prepared.components.components.length) :
    (payments.get component).width ∈ payments.widths.val :=
  width_mem_ofFn (fun index => (payments.get index).width)
    payments.widths.val payments.widths.property component

/-- The SAME retained width list has positive entries, including all original gcd components. -/
theorem widths_positive (payments : PowerPayments powers requested) : ∀ width ∈ payments.widths.val, 0 < width :=
  widths_positive_ofFn (fun component => (payments.get component).width)
    payments.widths.val payments.widths.property
    (fun component => PowerPaymentValues.width_positive (payments.values component))

end PowerPayments

end

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
