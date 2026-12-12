module

import Purelib.Roots.Power.Track.Value
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Value
public import Purelib.Polynomial.Dense.Gaussian.PowerSum
public import Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel
public import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Rational.Geometric.Search

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-!
# Reciprocal Models of the SAME retained infinity-component unit banks

The actual balanced polynomial, common residual floor, root-error payments
and weighted rows are prepared outside the component callback. Each saved
component origin supplies one division-safe name, source margin and seed.
Finite refinements retain the original Model and full mixed primitive.
The polynomial may be constant, and all original gcd components remain.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Roots
open Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation InversePreparation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension}

/-- One original observation residual floor, definitionally shared by every saved component coordinate bank. -/
@[expose] def CommonFloor (charts : ComponentCoordinates prepared) : Type :=
  {floor : Nat // quarterRadius 1 floor < charts.site.val.denominatorValue / 16}

/-- One saved component's unit, slope, source margin, original Model and completed finite error payments. -/
@[expose] def ReciprocalEntry (charts : ComponentCoordinates prepared)
    (rows : curve.RowPolynomials coefficients) (weighted : rows.InfinityRows)
    (floor : CommonFloor charts) (lower bound ceiling : Fraction.Rational)
    (constants : InverseRootComparison.Power.MismatchConstants curve.rootDegree) (start : Nat)
    (component : Fin prepared.components.components.length) : Type 1 :=
  ValuePreparation.PreparedValue floor (charts.origin component) ×
    (slope : {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound
      (curve.infinityPolynomial curve.infinityBasePower) (charts.coordinates component).box ∧ 0 < value}) ×
    ((margin : {value : Fraction.Rational // value =
      (charts.realization component).val.2.2.sourceSeparation.margin ∧ 0 < value}) ×
      (seed : InversePreparation (curve.infinityPolynomial curve.infinityBasePower)
        (charts.coordinates component) floor (charts.origin component)
        lower ceiling constants.allowance slope.val margin.val start) ×
      InversePreparation.RefinementRequest constants.inverse bound constants.allowance seed.request.stage ×
      PowerSum.PrimitivePayment weighted.val seed.domain bound)

namespace ReciprocalEntry

variable {charts : ComponentCoordinates prepared}
  {rows : curve.RowPolynomials coefficients} {weighted : rows.InfinityRows}
  {floor : CommonFloor charts} {lower bound ceiling : Fraction.Rational}
  {constants : InverseRootComparison.Power.MismatchConstants curve.rootDegree} {start : Nat}
  {component : Fin prepared.components.components.length}

/-- Read the prepared origin unit value at the common observation residual floor. -/
@[expose] def unit
    (entry : ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component) :
    ValuePreparation.PreparedValue floor (charts.origin component) :=
  entry.1

/-- Read the positive Lipschitz slope bound of the balanced infinity polynomial on this chart box. -/
@[expose] def slope
    (entry : ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component) :
    {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound
      (curve.infinityPolynomial curve.infinityBasePower) (charts.coordinates component).box ∧ 0 < value} :=
  entry.2.1

/-- Read the positive source-separation derivative margin of this component's realization. -/
@[expose] def margin
    (entry : ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component) :
    {value : Fraction.Rational // value =
      (charts.realization component).val.2.2.sourceSeparation.margin ∧ 0 < value} :=
  entry.2.2.1

/-- Read the prepared inverse model, anchor, request and domain seed for this component. -/
@[expose] def seed
    (entry : ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component) :
    InversePreparation (curve.infinityPolynomial curve.infinityBasePower)
      (charts.coordinates component) floor (charts.origin component)
      lower ceiling constants.allowance entry.slope.val entry.margin.val start :=
  entry.2.2.2.1

/-- Read the finite later-stage comparison refinement request for this component. -/
@[expose] def request
    (entry : ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component) :
    InversePreparation.RefinementRequest constants.inverse bound constants.allowance entry.seed.request.stage :=
  entry.2.2.2.2.1

/-- Read the weighted-row primitive error payment on the retained seed domain. -/
@[expose] def payment
    (entry : ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component) :
    PowerSum.PrimitivePayment weighted.val entry.seed.domain bound :=
  entry.2.2.2.2.2

end ReciprocalEntry

/-- Shared actual polynomial/floor/scalars and a materialized original component-family preparation.

Only exact records and the existing DependentVector are used. The saved
polynomial is a numerical value with its original identity; every Model
continues to have the original balanced-polynomial source as its parent.
-/
structure ReciprocalPreparation (charts : ComponentCoordinates prepared)
    (rows : curve.RowPolynomials coefficients) (start : Nat) : Type 2 where
  /-- The SAME actual balanced polynomial retained before all component callbacks. -/
  polynomial : {value : CoefficientPolynomial // value = curve.infinityPolynomial curve.infinityBasePower}
  /-- The one original residual floor shared by the saved component family. -/
  floor : CommonFloor charts
  /-- The original actual clipped unit-reading lower quadrance. -/
  lower : {value : Fraction.Rational // value = min 1 (charts.site.val.denominatorValue / 16) ∧ 0 < value}
  /-- The original actual closed-region radicand lower quadrance. -/
  bound : {value : Fraction.Rational // value = charts.site.val.denominatorValue / 4 ∧ 0 < value}
  /-- The same original supplied Model residual ceiling. -/
  ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold curve.rootDegree}
  /-- The once-computed original mismatch polynomial and Taylor payments. -/
  constants : InverseRootComparison.Power.MismatchConstants curve.rootDegree
  /-- The original weighted polynomial values materialized before component preparation. -/
  weighted : rows.InfinityRows
  /-- The materialized per-component reciprocal entries indexed by component. -/
  entries : DependentVector (ReciprocalEntry charts rows weighted floor lower.val bound.val ceiling.val constants start)
  /-- The SAME original full coefficient vector retained for the named legal-index comparison. -/
  coefficientValues :
    {savedCoefficients : GaussianVector curve.differentialDimension // savedCoefficients = coefficients}

/-- Prepare reciprocal Models from the saved component origins without repeating root or chart preparation. -/
def prepareReciprocals (charts : ComponentCoordinates prepared) (rows : curve.RowPolynomials coefficients)
    (start : Nat) : ReciprocalPreparation charts rows start := by
  let polynomial := curve.infinityPolynomial curve.infinityBasePower
  let observation := charts.site.val
  let floorIndex := Approximation.Rational.Geometric.Search.firstQuarterBelow 1 0 (observation.denominatorValue / 16)
  have floorPaid : quarterRadius 1 floorIndex < observation.denominatorValue / 16 :=
    Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate 1 (by decide) 0
      (observation.denominatorValue / 16) (Field.div_pos_direct observation.denominatorValue_positive (by decide))
  let floor : CommonFloor charts := ⟨floorIndex, floorPaid⟩
  let lower := min 1 (observation.denominatorValue / 16)
  have lowerPositive : 0 < lower := Basic.lt_min (by decide)
    (Field.div_pos_direct observation.denominatorValue_positive (by decide))
  let bound := observation.denominatorValue / 4
  have boundPositive : 0 < bound := Field.div_pos_direct observation.denominatorValue_positive (by decide)
  let ceiling := InverseRootPolynomial.Power.threshold curve.rootDegree
  let constants := InverseRootComparison.Power.prepareMismatchConstants curve.rootDegree
  let weighted := rows.prepareInfinityRows
  let entries := DependentVector.ofFn fun component : Fin prepared.components.components.length =>
    let coordinates := charts.coordinates component
    let output := charts.origin component
    let unit := ValuePreparation.prepareValue floor output
    let slope := Bounds.Box.denseLipschitzBound polynomial coordinates.box
    have slopePositive : 0 < slope := Bounds.Box.denseLipschitzBound_pos polynomial coordinates.box
    let separation := (charts.realization component).val.2.2.sourceSeparation
    let margin := separation.margin
    have marginPositive : 0 < margin := separation.margin_pos
    let seed := Power.Track.Neighborhood.Coordinates.Progressive.prepareInverse polynomial coordinates floor output
      lower rfl lowerPositive ceiling rfl constants.allowance constants.allowance_positive
      slope rfl slopePositive margin marginPositive start
    let request := InversePreparation.prepareRefinementRequest constants.inverse bound constants.allowance
      boundPositive constants.allowance_positive seed.request.stage
    let payment := PowerSum.preparePrimitivePayment weighted.val seed.domain bound boundPositive
    (⟨unit, ⟨slope, rfl, slopePositive⟩, ⟨margin, rfl, marginPositive⟩, seed, request, payment⟩ :
      ReciprocalEntry charts rows weighted floor lower bound ceiling constants start component)
  exact ⟨⟨polynomial, rfl⟩, floor, ⟨lower, rfl, lowerPositive⟩, ⟨bound, rfl, boundPositive⟩,
    ⟨ceiling, rfl⟩, constants, weighted, entries, ⟨coefficients, rfl⟩⟩

namespace ReciprocalPreparation

variable {charts : ComponentCoordinates prepared} {rows : curve.RowPolynomials coefficients} {start : Nat}

/-- Read the same materialized component entry; no producer is called by lookup. -/
@[expose] def get (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    ReciprocalEntry charts rows retained.weighted retained.floor retained.lower.val retained.bound.val
      retained.ceiling.val retained.constants start component := retained.entries.get component

/-- Read the SAME actual polynomial slope retained by the original component preparation. -/
@[expose] def slope (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound
      (curve.infinityPolynomial curve.infinityBasePower) (charts.coordinates component).box ∧ 0 < value} :=
  (retained.get component).slope

/-- Read the SAME actual source derivative margin without constructing its indexed separation certificate. -/
@[expose] def margin (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    {value : Fraction.Rational // value =
      (charts.realization component).val.2.2.sourceSeparation.margin ∧ 0 < value} :=
  (retained.get component).margin

/-- Read the same actual component Model, anchor, request and radius. -/
@[expose] def seed (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    InversePreparation (curve.infinityPolynomial curve.infinityBasePower)
      (charts.coordinates component) retained.floor (charts.origin component)
      retained.lower.val retained.ceiling.val retained.constants.allowance
      (retained.slope component).val (retained.margin component).val start :=
  (retained.get component).seed

/-- Read the same actual finite later-stage comparison request. -/
@[expose] def request (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    InversePreparation.RefinementRequest retained.constants.inverse retained.bound.val
      retained.constants.allowance (retained.seed component).request.stage :=
  (retained.get component).request

/-- Read the same actual full-row uniform error multiplier and reciprocal disk bound. -/
@[expose] def payment (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    PowerSum.PrimitivePayment retained.weighted.val (retained.seed component).domain retained.bound.val :=
  (retained.get component).payment

/-- The original observation certifies the saved Model domain even when the balanced polynomial is constant. -/
def clearance (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :=
  (retained.seed component).domainClearance retained.bound.val retained.bound.property.1

/-- The component clearance retains the original common radicand bound. -/
theorem clearance_bound (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    (retained.clearance component).bound = retained.bound.val := by
  exact (retained.seed component).domainClearance_bound retained.bound.val retained.bound.property.1

/-- Compare scalar readbacks after reading the corresponding original dependent-vector entries. -/
private theorem ofFn_read_eq {size : Nat} {firstFamily lastFamily : Fin size → Type u}
    {Scalar : Type v} (index : Fin size) (first : (i : Fin size) → firstFamily i)
    (last : (i : Fin size) → lastFamily i) (firstRead : firstFamily index → Scalar)
    (lastRead : lastFamily index → Scalar)
    (read : firstRead (first index) = lastRead (last index)) :
    firstRead ((DependentVector.ofFn first).get index) =
      lastRead ((DependentVector.ofFn last).get index) :=
  (congrArg firstRead (DependentVector.ofFn_get first index)).trans
    (read.trans (congrArg lastRead (DependentVector.ofFn_get last index)).symm)

set_option cleanup.letToHave false in
/-- Changing the coefficient vector of the prepared family preserves the seed box and every reciprocal Model value.

These are scalar readbacks of the same original component chart, start and
refinement stage. The direction only changes the weighted-row payment.
-/
theorem prepareReciprocals_model_geometry_eq
    {otherCoefficients : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials coefficients) (lastRows : curve.RowPolynomials otherCoefficients)
    (charts : ComponentCoordinates prepared) (start stage : Nat)
    (component : Fin prepared.components.components.length) :
    let first := prepareReciprocals charts firstRows start
    let last := prepareReciprocals charts lastRows start
    (first.seed component).domain = (last.seed component).domain ∧
      ((first.seed component).model.refinePower first.constants.inverse first.constants.inverse_eq stage).value =
        ((last.seed component).model.refinePower last.constants.inverse last.constants.inverse_eq stage).value := by
  intro first last
  constructor
  · let firstRead (entry : type_of% (first.get component)) := entry.seed.domain
    let lastRead (entry : type_of% (last.get component)) := entry.seed.domain
    change firstRead (first.get component) = lastRead (last.get component)
    dsimp only [first, last, get, prepareReciprocals]
    apply ofFn_read_eq component _ _ firstRead lastRead
    rfl
  · let firstRead (entry : type_of% (first.get component)) :=
      (entry.seed.model.refinePower first.constants.inverse first.constants.inverse_eq stage).value
    let lastRead (entry : type_of% (last.get component)) :=
      (entry.seed.model.refinePower last.constants.inverse last.constants.inverse_eq stage).value
    change firstRead (first.get component) = lastRead (last.get component)
    dsimp only [first, last, get, prepareReciprocals]
    apply ofFn_read_eq component _ _ firstRead lastRead
    rfl

end ReciprocalPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
