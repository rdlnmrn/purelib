module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.RootIsolation.Power.Mesh.Sewing.Queries.InverseModel
public import Purelib.RootIsolation.Power.MeshCoords.InverseModel.Payment
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Retained full-row primitives on a common reciprocal seam

Each side keeps its own finite model refinement and full saved-row
polynomial. The same query comparison supplies its two cached observations,
and the original primitive values at the common origin determine the offset.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates
open EdgeBank (Seam)
open EdgeBank.Seam (QueriesAt)
open EdgeBank.Seam.QueriesAt.BoundaryPreparation (CommonDomain CommonSegment)
open QueryAt.BoundaryPreparation (RefinementBudget)
open Geometry.Grid (ClearGrid)
open Clearance.Box.Region (RegionClearance)
open Purelib.Riemann.Normalization
open Purelib.Approximation.Gaussian.Equivalence (Comparison)

attribute [local irreducible] Seam Seam.first Seam.last Seam.lastSheet EdgeBank.signedKey
  Mesh.Coordinates Mesh.Coordinates.sideOuter Mesh.Coordinates.sideInner Mesh.Coordinates.sidePosition
  QueryAt.OpenDomain QueryAt.AlignedInversePreparation QueryAt.AlignedInversePreparation.domain
  QueryAt.AlignedInversePreparation.scalars QueryAt.AlignedInversePreparation.seed
  QueryAt.AlignedInversePreparation.variation QueryAt.VariationPayment
  QueryAt.BoundaryPreparation QueryAt.BoundaryPreparation.center QueryAt.BoundaryPreparation.aligned
  QueryAt.BoundaryPreparation.source QueryAt.BoundaryPreparation.denominator QueryAt.BoundaryPreparation.output
  QueryAt.BoundaryPreparation.radicand QueryAt.BoundaryPreparation.region EdgeBank.Entry.signedPoint
  QueryAt.AlignmentDomain CommonSegment CommonSegment.common CommonSegment.clock
  CommonSegment.endpoint CommonSegment.finish RefinementBudget RefinementBudget.clock
  RefinementBudget.refinement BoundaryPrimitive BoundaryPrimitive.primitive prepareBoundaryPrimitive
  MixedPrimitive prepareMixedPrimitive Curve.RowPolynomials reciprocalVariationBound

/-- The larger of two shifted reciprocal-disk radii is nonnegative when the first floor is positive. -/
private theorem radius_nonneg {firstBound lastBound : Fraction.Rational} (firstPos : 0 < firstBound) :
    0 ≤ max (1 + 4 / firstBound) (1 + 4 / lastBound) :=
  (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
    (Field.div_nonneg_direct (by decide) firstPos.le)).le.trans (Basic.le_max_left _ _)

/-- The product of three positive rationals is positive. -/
private theorem eta_pos {tolerance firstLower lastLower : Fraction.Rational}
    (positive : 0 < tolerance) (firstPos : 0 < firstLower) (lastPos : 0 < lastLower) :
    0 < tolerance * firstLower * lastLower :=
  Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive firstPos) lastPos

/-- Adding the second value to an exact difference recovers the first value. -/
private theorem offset_add_eq {offset firstValue lastValue : Canonical} (h : offset = firstValue - lastValue) :
    offset + lastValue = firstValue :=
  (congrArg (fun value : Canonical => value + lastValue) h).trans (_root_.sub_add_cancel firstValue lastValue)

set_option genInjectivity false in
/-- Purely scalar reciprocal-disk radius, full-row variation bound and cross-program request data. -/
structure SeamPaymentScalars (firstBound lastBound : Fraction.Rational)
    (variation : Fraction.Rational → Fraction.Rational)
    (tolerance firstLower lastLower : Fraction.Rational) : Type where
  /-- The nonnegative reciprocal-disk radius covering both seam sides. -/
  radiusData : {value : Fraction.Rational // value = max (1 + 4 / firstBound) (1 + 4 / lastBound) ∧ 0 ≤ value}
  /-- The nonnegative full-row reciprocal variation bound on the common subsegment. -/
  boundData : {value : Fraction.Rational // value = variation radiusData.val ∧ 0 ≤ value}
  /-- The positive cross-program squared-distance request derived from both root floors. -/
  etaData : {eta : Fraction.Rational // eta = tolerance * firstLower * lastLower ∧ 0 < eta}

/-- Compute the scalar radius, variation bound and cross-program request once from the retained floors. -/
private def prepareSeamPaymentScalars (firstBound lastBound : Fraction.Rational)
    (firstBoundPos : 0 < firstBound)
    (variation : Fraction.Rational → Fraction.Rational)
    (variationNonneg : ∀ radius : Fraction.Rational, 0 ≤ radius → 0 ≤ variation radius)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (firstLower lastLower : Fraction.Rational)
    (firstLowerPos : 0 < firstLower) (lastLowerPos : 0 < lastLower) :
    SeamPaymentScalars firstBound lastBound variation tolerance firstLower lastLower :=
  let radius := max (1 + 4 / firstBound) (1 + 4 / lastBound)
  have radiusNonnegative : 0 ≤ radius := radius_nonneg firstBoundPos
  let bound := variation radius
  let eta := tolerance * firstLower * lastLower
  ⟨⟨radius, rfl, radiusNonnegative⟩, ⟨bound, rfl, variationNonneg radius radiusNonnegative⟩,
    ⟨eta, rfl, eta_pos positive firstLowerPos lastLowerPos⟩⟩

section

attribute [local irreducible] RefinementBudget.lower RefinementBudget.lowerData prepareSeamPaymentScalars

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient otherAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : ClearGrid.Cell curve.polynomial otherAmbient}
  {otherClearance : RegionClearance curve.polynomial otherCell.box}
  {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
  {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
  {seam : Seam bank other edge} {firstCoordinates : Coordinates mesh}
  {lastCoordinates : Coordinates otherMesh}
  {firstLocation : EntryLocation firstCoordinates seam.first.1}
  {lastLocation : EntryLocation lastCoordinates seam.last.1}
  {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
    firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
  {firstCurrent firstStart lastCurrent lastStart : Nat}

set_option cleanup.letToHave false in
/-- Original reciprocal-disk and complete-row bounds with independent uniform finite payments for both saved Models.

Every field is a scalar subtype or original finite payment. The displayed
seam, common subsegment and both independently owned actual query programs
remain the original values; no analytic matching premise is supplied.
-/
@[expose] def SeamPayment (rows : curve.RowPolynomials coefficients)
    (prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart)
    (segment : CommonSegment prepared)
    (tolerance : Fraction.Rational) : Type :=
  (budgets : RefinementBudget prepared.1 tolerance × RefinementBudget prepared.2 tolerance) ×
    SeamPaymentScalars prepared.1.region.bound prepared.2.region.bound
      (rows.reciprocalVariationBound segment.common.2.val) tolerance budgets.1.lower budgets.2.lower

variable {prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
  {segment : CommonSegment prepared}

namespace SeamPayment

variable {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}

include degree DegreeShape curve coefficients baseAmbient otherAmbient cell clearance budget mesh
  otherCell otherClearance otherBudget otherMesh bank other edge seam firstCoordinates lastCoordinates
  firstLocation lastLocation sheet time unit queries firstCurrent firstStart lastCurrent lastStart
  prepared segment rows tolerance

set_option cleanup.letToHave false in
/-- Read the original first Model's uniform finite payment. -/
@[expose] def first (paid : rows.SeamPayment prepared segment tolerance) :
    RefinementBudget prepared.1 tolerance := paid.1.1

set_option cleanup.letToHave false in
/-- Read the independently retained second Model's uniform finite payment. -/
@[expose] def last (paid : rows.SeamPayment prepared segment tolerance) :
    RefinementBudget prepared.2 tolerance := paid.1.2

set_option cleanup.letToHave false in
/-- Read the nonnegative reciprocal-disk radius covering both seam sides and its defining properties. -/
@[expose] def radiusData (paid : rows.SeamPayment prepared segment tolerance) :
    {value : Fraction.Rational // value =
      max (1 + 4 / prepared.1.region.bound) (1 + 4 / prepared.2.region.bound) ∧ 0 ≤ value} :=
  paid.2.radiusData

set_option cleanup.letToHave false in
/-- Read the nonnegative full-row reciprocal variation bound on the common subsegment and its properties. -/
@[expose] def boundData (paid : rows.SeamPayment prepared segment tolerance) :
    {value : Fraction.Rational // value = rows.reciprocalVariationBound segment.common.2.val paid.radiusData.val ∧
      0 ≤ value} :=
  paid.2.boundData

set_option cleanup.letToHave false in
/-- Read the positive cross-program squared-distance request derived from both root floors and its properties. -/
@[expose] def etaData (paid : rows.SeamPayment prepared segment tolerance) :
    {eta : Fraction.Rational // eta = tolerance * paid.first.lower * paid.last.lower ∧ 0 < eta} :=
  paid.2.etaData

attribute [local irreducible] CommonDomain

set_option cleanup.letToHave false in
/-- Read the same retained reciprocal-disk radius. -/
@[expose] def radius (paid : rows.SeamPayment prepared segment tolerance) : Fraction.Rational :=
  paid.2.radiusData.val

set_option cleanup.letToHave false in
/-- Read the same retained full-row variation bound. -/
@[expose] def coefficientBound (paid : rows.SeamPayment prepared segment tolerance) : Fraction.Rational :=
  paid.2.boundData.val

set_option cleanup.letToHave false in
/-- Read the same fixed positive cross-program squared-distance request. -/
@[expose] def eta (paid : rows.SeamPayment prepared segment tolerance) : Fraction.Rational :=
  paid.2.etaData.val

attribute [local irreducible] SeamPayment first last radiusData boundData etaData radius coefficientBound eta

set_option cleanup.letToHave false in
/-- One original point-query comparison and its two actual cached independent Y observations.

The comparison chooses its original independent indices above the saved
uniform floors. The two readings are materialized once after that choice.
No same-stage or numeric-sheet identity is imposed.
-/
@[expose] def Observation (paid : rows.SeamPayment prepared segment tolerance)
    (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1)
    (actual : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet
      (segment.clock parameter) (segment.clock_inside parameterUnit)) : Type :=
  (comparison : Comparison actual.firstQuery.geometric.toApproximation actual.lastQuery.geometric.toApproximation
    paid.first.clock.stage paid.last.clock.stage paid.eta) ×
  ({value : Canonical // value = actual.firstQuery.geometric.sample comparison.leftIndex} ×
    {value : Canonical // value = actual.lastQuery.geometric.sample comparison.rightIndex})

end SeamPayment

attribute [local irreducible] CommonDomain SeamPayment SeamPayment.first SeamPayment.last SeamPayment.eta

section

variable {tolerance : Fraction.Rational}

include degree DegreeShape curve coefficients baseAmbient otherAmbient cell clearance budget mesh
  otherCell otherClearance otherBudget otherMesh bank other edge seam firstCoordinates lastCoordinates
  firstLocation lastLocation sheet time unit queries firstCurrent firstStart lastCurrent lastStart
  prepared segment tolerance

set_option cleanup.letToHave false in
/-- The two actual complete mixed primitives and their same-origin additive offset.

Both original finite Model refinements, all saved row/power occurrences,
and their original DensePrimitive values remain exact cached fields. The
offset reads each actual primitive once at the common saved origin.
-/
@[expose] def SeamPrimitives (rows : curve.RowPolynomials coefficients)
    (paid : rows.SeamPayment prepared segment tolerance) : Type :=
  (first : rows.BoundaryPrimitive prepared.1 paid.first.refinement.stage) ×
  (last : rows.BoundaryPrimitive prepared.2 paid.last.refinement.stage) ×
    {offset : Canonical // offset = first.primitive.value.eval prepared.1.center -
      last.primitive.value.eval prepared.1.center}

end

namespace SeamPrimitives

variable {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}
  {paid : rows.SeamPayment prepared segment tolerance}

include degree DegreeShape curve coefficients baseAmbient otherAmbient cell clearance budget mesh
  otherCell otherClearance otherBudget otherMesh bank other edge seam firstCoordinates lastCoordinates
  firstLocation lastLocation sheet time unit queries firstCurrent firstStart lastCurrent lastStart
  prepared segment rows tolerance paid

set_option cleanup.letToHave false in
/-- Read the first unchanged saved full-row primitive. -/
@[expose] def first (retained : rows.SeamPrimitives paid) :
    rows.BoundaryPrimitive prepared.1 paid.first.refinement.stage := retained.1

set_option cleanup.letToHave false in
/-- Read the second independently retained full-row primitive. -/
@[expose] def last (retained : rows.SeamPrimitives paid) :
    rows.BoundaryPrimitive prepared.2 paid.last.refinement.stage := retained.2.1

set_option cleanup.letToHave false in
/-- Read the actual retained additive origin offset. -/
@[expose] def offset (retained : rows.SeamPrimitives paid) : Canonical := retained.2.2.val

end SeamPrimitives

end

section

attribute [local irreducible] prepareSeamPaymentScalars

set_option cleanup.letToHave false in
/-- Closed callable signature for `prepareSeamPayment`. -/
@[expose] def PrepareSeamPayment : Type _ :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient otherAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : ClearGrid.Cell curve.polynomial otherAmbient}
    {otherClearance : RegionClearance curve.polynomial otherCell.box}
    {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Coordinates mesh}
    {lastCoordinates : Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    (rows : curve.RowPolynomials coefficients)
    (prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart)
    (segment : CommonSegment prepared)
    (tolerance : Fraction.Rational),
    0 < tolerance → rows.SeamPayment prepared segment tolerance

set_option cleanup.letToHave false in
/-- Retain both original uniform Model/observation requests and the complete original saved-row multiplier once. -/
def prepareSeamPayment : PrepareSeamPayment := by
  intro _degree _DegreeShape _curve _coefficients _baseAmbient _otherAmbient _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam _firstCoordinates _lastCoordinates
    _firstLocation _lastLocation _sheet _time _unit _queries _firstCurrent _firstStart _lastCurrent _lastStart
    rows prepared segment tolerance positive
  let first := QueryAt.BoundaryPreparation.prepareRefinementBudget prepared.1 tolerance positive
  let last := QueryAt.BoundaryPreparation.prepareRefinementBudget prepared.2 tolerance positive
  let scalars := prepareSeamPaymentScalars prepared.1.region.bound prepared.2.region.bound
    prepared.1.region.positive (rows.reciprocalVariationBound segment.common.2.val)
    (rows.reciprocalVariationBound_nonnegative segment.common.2.val)
    tolerance positive first.lower last.lower first.lowerData.property.2 last.lowerData.property.2
  exact ⟨⟨first, last⟩, scalars⟩

end

section

attribute [local irreducible] CommonDomain RefinementBudget.lower RefinementBudget.lowerData
  prepareSeamPaymentScalars

namespace SeamPayment

set_option cleanup.letToHave false in
/-- Closed statement that the saved cross-program request is positive for the two original root floors. -/
@[expose] def eta_positiveStatement : Prop :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient otherAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : ClearGrid.Cell curve.polynomial otherAmbient}
    {otherClearance : RegionClearance curve.polynomial otherCell.box}
    {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Coordinates mesh}
    {lastCoordinates : Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    {segment : CommonSegment prepared} {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}
    (paid : rows.SeamPayment prepared segment tolerance),
    0 < paid.eta

set_option cleanup.letToHave false in
/-- The saved cross-program request is positive for the two original root floors. -/
theorem eta_positive : eta_positiveStatement := by
  intro _degree _DegreeShape _curve _coefficients _baseAmbient _otherAmbient _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam _firstCoordinates _lastCoordinates
    _firstLocation _lastLocation _sheet _time _unit _queries _firstCurrent _firstStart _lastCurrent _lastStart
    _prepared _segment _rows _tolerance paid
  exact paid.2.etaData.property.2

attribute [local irreducible] SeamPayment first last radiusData boundData etaData radius coefficientBound eta

section

set_option cleanup.letToHave false in
/-- Closed callable signature for `SeamPayment.prepareObservation`. -/
@[expose] def PrepareObservation : Type _ :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient otherAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : ClearGrid.Cell curve.polynomial otherAmbient}
    {otherClearance : RegionClearance curve.polynomial otherCell.box}
    {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Coordinates mesh}
    {lastCoordinates : Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    {segment : CommonSegment prepared} {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}
    (paid : rows.SeamPayment prepared segment tolerance)
    (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1)
    (actual : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet
      (segment.clock parameter) (segment.clock_inside parameterUnit)),
    paid.Observation parameter parameterUnit actual

set_option cleanup.letToHave false in
/-- Consume the actual saved y comparison once and retain its two original selected readings before scalar estimates. -/
def prepareObservation : PrepareObservation := by
  intro _degree _DegreeShape _curve _coefficients _baseAmbient _otherAmbient _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam _firstCoordinates _lastCoordinates
    _firstLocation _lastLocation _sheet _time _unit _queries _firstCurrent _firstStart _lastCurrent _lastStart
    _prepared _segment _rows _tolerance paid _parameter _parameterUnit actual
  let equivalent := actual.outputs_equivalent
  let compared := equivalent.compare paid.first.clock.stage paid.last.clock.stage paid.eta paid.eta_positive
  let first := actual.firstQuery.geometric.sample compared.leftIndex
  let last := actual.lastQuery.geometric.sample compared.rightIndex
  exact ⟨compared, ⟨first, rfl⟩, ⟨last, rfl⟩⟩

end

end SeamPayment

attribute [local irreducible] SeamPayment SeamPayment.first SeamPayment.last SeamPayment.eta

set_option cleanup.letToHave false in
/-- Closed callable signature for `prepareSeamPrimitives`. -/
@[expose] def PrepareSeamPrimitives : Type _ :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient otherAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : ClearGrid.Cell curve.polynomial otherAmbient}
    {otherClearance : RegionClearance curve.polynomial otherCell.box}
    {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Coordinates mesh}
    {lastCoordinates : Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    {segment : CommonSegment prepared} {tolerance : Fraction.Rational}
    (rows : curve.RowPolynomials coefficients)
    (paid : rows.SeamPayment prepared segment tolerance),
    rows.SeamPrimitives paid

set_option cleanup.letToHave false in
/-- Prepare both full saved-row primitive values once and retain the two evaluated origin values' difference. -/
def prepareSeamPrimitives : PrepareSeamPrimitives := by
  intro _degree _DegreeShape _curve _coefficients _baseAmbient _otherAmbient _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam _firstCoordinates _lastCoordinates
    _firstLocation _lastLocation _sheet _time _unit _queries _firstCurrent _firstStart _lastCurrent _lastStart
    prepared _segment _tolerance rows paid
  let first := rows.prepareBoundaryPrimitive prepared.1 paid.first.refinement.stage
  let last := rows.prepareBoundaryPrimitive prepared.2 paid.last.refinement.stage
  let firstValue := first.primitive.value.eval prepared.1.center
  let lastValue := last.primitive.value.eval prepared.1.center
  exact ⟨first, last, ⟨firstValue - lastValue, rfl⟩⟩

namespace SeamPrimitives

set_option cleanup.letToHave false in
/-- Closed statement that the retained offset aligns the two actual primitive values at their original common center. -/
@[expose] def at_originStatement : Prop :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient otherAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : ClearGrid.Cell curve.polynomial otherAmbient}
    {otherClearance : RegionClearance curve.polynomial otherCell.box}
    {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Coordinates mesh}
    {lastCoordinates : Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    {segment : CommonSegment prepared} {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}
    {paid : rows.SeamPayment prepared segment tolerance}
    (retained : rows.SeamPrimitives paid),
    retained.offset + retained.last.primitive.value.eval prepared.1.center =
      retained.first.primitive.value.eval prepared.1.center

set_option cleanup.letToHave false in
/-- The retained offset aligns the two actual primitive values exactly at their original common center. -/
theorem at_origin : at_originStatement := by
  intro _degree _DegreeShape _curve _coefficients _baseAmbient _otherAmbient _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam _firstCoordinates _lastCoordinates
    _firstLocation _lastLocation _sheet _time _unit _queries _firstCurrent _firstStart _lastCurrent _lastStart
    _prepared _segment _rows _tolerance _paid retained
  exact offset_add_eq retained.2.2.property

end SeamPrimitives

end

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
