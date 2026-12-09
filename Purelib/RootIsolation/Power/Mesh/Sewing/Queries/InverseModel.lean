module

public import Purelib.RootIsolation.Power.Mesh.Sewing.Queries.InverseModel.Domain
public import Purelib.Geometry.Rational.Affine.Segment.Neighborhood
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Interval.ConvexCombination

/-!
# Local segments in retained reciprocal-model domains

The actual common square gives a positive one-sided step on the original
signed edge. Its points retain the independent query and model owners on
both sides and use the original shared edge clock.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Seam

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Box.Square
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

attribute [local irreducible] Seam Seam.first Seam.last Seam.lastSheet signedKey
  Mesh.Coordinates Mesh.Coordinates.sideOuter Mesh.Coordinates.sideInner Mesh.Coordinates.sidePosition
  QueryAt.OpenDomain QueryAt.AlignedInversePreparation QueryAt.AlignedInversePreparation.domain
  QueryAt.AlignedInversePreparation.scalars QueryAt.AlignedInversePreparation.seed
  QueryAt.AlignedInversePreparation.variation QueryAt.VariationPayment
  QueryAt.BoundaryPreparation QueryAt.BoundaryPreparation.center QueryAt.BoundaryPreparation.aligned
  QueryAt.BoundaryPreparation.source QueryAt.BoundaryPreparation.denominator
  QueryAt.BoundaryPreparation.output QueryAt.BoundaryPreparation.radicand
  Entry.signedPoint

/-- The one-sided affine endpoint lies in the centered square around the original center point. -/
private theorem commonSegment_finish_inside {origin center direction : Canonical}
    {time endpoint radius stepValue : Fraction.Rational} {box : Box} (radiusPos : 0 < radius)
    (box_eq : box = Centered.Affine.centeredSquare center radius radiusPos.le)
    (stepBound : normSq direction * stepValue ^ 2 < radius ^ 2)
    (clockSq : (endpoint - time) ^ 2 = stepValue ^ 2)
    (center_eq : center = Affine.line origin direction time) :
    box.Contains (Affine.line origin direction endpoint) := by
  let finish := Affine.line origin direction endpoint
  have read := congrArg (fun point : Canonical => normSq (finish - point)) center_eq
  have original := Affine.normSq_line_sub origin direction endpoint time
  have clock := congrArg (fun value : Fraction.Rational => normSq direction * value) clockSq
  have distance : normSq (finish - center) ≤ radius ^ 2 :=
    (read.trans (original.trans clock)).trans_le stepBound.le
  exact (congrArg (fun current : Box => current.Contains finish) box_eq).mpr
    (Centered.centeredBox_contains_of_normSq_sub_le radiusPos.le distance)

/-- Distinct clocks on a nondegenerate affine line yield distinct physical endpoints. -/
private theorem finish_ne_center_scalar {origin target center finish direction : Canonical}
    {time endpoint : Fraction.Rational} (nonzero : target - origin ≠ 0)
    (direction_eq : direction = target - origin)
    (finish_eq : finish = Affine.line origin direction endpoint)
    (center_eq : center = Affine.line origin (target - origin) time)
    (clock_ne : endpoint ≠ time) : finish ≠ center := by
  have finishRead : finish = Affine.line origin (target - origin) endpoint :=
    finish_eq.trans (congrArg (fun vector : Canonical => Affine.line origin vector endpoint) direction_eq)
  intro same
  exact clock_ne (Affine.line_injective origin (target - origin) nonzero
    (finishRead.symm.trans (same.trans center_eq)))

/-- Reparametrizing an affine line between two clocks preserves every affine point. -/
private theorem signedPoint_eq_scalar {origin target center finish direction point : Canonical}
    {time endpoint parameter : Fraction.Rational}
    (direction_eq : direction = target - origin)
    (finish_eq : finish = Affine.line origin direction endpoint)
    (center_eq : center = Affine.line origin (target - origin) time)
    (point_eq : point = Affine.line origin (target - origin) (time + parameter * (endpoint - time))) :
    point = Affine.line center (finish - center) parameter := by
  have finishRead : finish = Affine.line origin (target - origin) endpoint :=
    finish_eq.trans (congrArg (fun vector : Canonical => Affine.line origin vector endpoint) direction_eq)
  have endpoints := congrArg₂ (fun first last : Canonical => Affine.line first (last - first) parameter)
    center_eq finishRead
  have original := Affine.line_between origin target time endpoint parameter
  exact point_eq.trans (endpoints.trans original).symm

set_option genInjectivity false in
/-- Purely scalar direction, quadrance, local step, endpoint clock and physical finish data. -/
structure LocalSegmentData (origin target : Canonical) (time : Fraction.Rational)
    (radius : Fraction.Rational) (box : Box) : Type where
  /-- The signed edge direction vector and its endpoint-difference identity. -/
  directionData : {value : Canonical // value = target - origin}
  /-- The quadrance of the signed edge direction vector. -/
  quadranceData : {value : Fraction.Rational // value = normSq directionData.val}
  /-- The local step payment inside the common domain radius. -/
  step : Affine.Segment.LocalStep directionData.val quadranceData.val radius
  /-- The one-sided endpoint clock inside the unit interval and distinct from the start clock. -/
  endpointData : {value : Fraction.Rational // (0 ≤ value ∧ value ≤ 1) ∧
    (value - time) ^ 2 = step.2.val ^ 2 ∧ value ≠ time}
  /-- The materialized physical endpoint and its containment in the common domain box. -/
  finishData : {finish : Canonical // finish = Affine.line origin directionData.val endpointData.val ∧
    box.Contains finish}

/-- Compute the scalar local-step and endpoint data from a centered common square. -/
private def prepareLocalSegmentData (origin target center : Canonical)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (radius : Fraction.Rational) (radiusPos : 0 < radius)
    (box : Box) (box_eq : box = Centered.Affine.centeredSquare center radius radiusPos.le)
    (center_eq : center = Affine.line origin (target - origin) time) :
    LocalSegmentData origin target time radius box :=
  let direction := target - origin
  let quadrance := normSq direction
  let step := Affine.Segment.prepareLocalStep direction quadrance radius rfl radiusPos
  let endpoint := Affine.Segment.clockEnd time unit step.2.val step.2.property.2.1 step.2.property.2.2.1
  let finish := Affine.line origin direction endpoint.val
  ⟨⟨direction, rfl⟩, ⟨quadrance, rfl⟩, step, endpoint,
    ⟨finish, rfl, commonSegment_finish_inside radiusPos box_eq step.2.property.2.2.2
      endpoint.property.2.1 center_eq⟩⟩

namespace QueriesAt

namespace BoundaryPreparation

set_option cleanup.letToHave false in
/-- Closed statement for `BoundaryPreparation.center_line`. -/
private def center_lineStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    (prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart),
    prepared.1.center = Affine.line (signedKey seam.first.1 seam.first.2.val).1
      ((signedKey seam.first.1 seam.first.2.val).2 - (signedKey seam.first.1 seam.first.2.val).1) time

set_option cleanup.letToHave false in
/-- The saved first center is the actual original signed edge point at the retained clock. -/
private theorem center_line : center_lineStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance budget mesh
    _otherCell _otherClearance _otherBudget _otherMesh bank _other _edge seam
    firstCoordinates _lastCoordinates firstLocation _lastLocation sheet time unit
    queries _firstCurrent _firstStart _lastCurrent _lastStart prepared
  exact prepared.1.center_eq.trans
    ((QueryAt.side_point budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
      seam.first.1 firstLocation.2.property.symm seam.first.2.val sheet time unit queries.firstQuery 0).trans
        (seam.first.1.signedPoint_eq seam.first.2.val time))

section

attribute [local irreducible] QueriesAt.BoundaryPreparation EntryLocation QueryAt.AlignmentDomain
  Affine.Segment.LocalStep Affine.line Centered.Affine.centeredSquare normSq prepareLocalSegmentData

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
  {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
  {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
  {lastCoordinates : Mesh.Coordinates otherMesh}
  {firstLocation : EntryLocation firstCoordinates seam.first.1}
  {lastLocation : EntryLocation lastCoordinates seam.last.1}
  {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
    firstLocation lastLocation sheet time unit}
  {firstCurrent firstStart lastCurrent lastStart : Nat}

/-- The actual common box, direction, positive local clock and physical endpoint on the original signed seam.

Every cache is an original value, scalar subtype or existing finite-search
receipt. The two original Models and paired query are not replaced, and
the endpoint's membership in both domains is derived internally.
-/
@[expose] def CommonSegment
    (prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart) : Type :=
  (common : CommonDomain prepared) ×
    LocalSegmentData (signedKey seam.first.1 seam.first.2.val).1
      (signedKey seam.first.1 seam.first.2.val).2 time common.1.val common.2.val

namespace CommonSegment

variable {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}

include polynomial baseAmbient otherAmbient degree cell clearance budget mesh
  otherCell otherClearance otherBudget otherMesh bank other edge seam
  firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit
  queries firstCurrent firstStart lastCurrent lastStart prepared

set_option cleanup.letToHave false in
/-- Read the identical saved common-domain tuple. -/
@[expose] def common (segment : CommonSegment prepared) : CommonDomain prepared := segment.1

set_option cleanup.letToHave false in
/-- Read the same materialized physical endpoint and its containment in the common domain box. -/
@[expose] def finishData (segment : CommonSegment prepared) :
    {finish : Canonical // finish = Affine.line (signedKey seam.first.1 seam.first.2.val).1
      segment.2.directionData.val segment.2.endpointData.val ∧ segment.common.2.val.Contains finish} :=
  segment.2.finishData

attribute [local irreducible] CommonDomain

set_option cleanup.letToHave false in
/-- Read the same saved endpoint clock. -/
@[expose] def endpoint (segment : CommonSegment prepared) : Fraction.Rational := segment.2.endpointData.val

set_option cleanup.letToHave false in
/-- Read the same materialized physical endpoint. -/
@[expose] def finish (segment : CommonSegment prepared) : Canonical := segment.2.finishData.val

attribute [local irreducible] CommonSegment

set_option cleanup.letToHave false in
/-- Map a local unit parameter to its original signed edge clock without changing orientation. -/
@[expose] def clock (segment : CommonSegment prepared) (parameter : Fraction.Rational) : Fraction.Rational :=
  time + parameter * (segment.endpoint - time)

end CommonSegment

end

set_option cleanup.letToHave false in
/-- Closed callable signature for `prepareCommonSegment`. -/
@[expose] def PrepareCommonSegment : Type _ :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    (prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart),
    CommonSegment prepared

section

attribute [local irreducible] QueryAt.AlignmentDomain Affine.Segment.LocalStep
  Affine.line Centered.Affine.centeredSquare normSq prepareLocalSegmentData

set_option cleanup.letToHave false in
/-- Construct a nontrivial local parameter subsegment of the same retained signed edge inside both saved Model domains.

One original quarter search pays the actual direction quadrance and
common radius. A one-sided unit clock handles endpoints as well as
interior centers. The source/finish points are the same original affine
edge points; neither input program or model is prepared here.
-/
def prepareCommonSegment : PrepareCommonSegment := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge seam
    _firstCoordinates _lastCoordinates _firstLocation _lastLocation _sheet time unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart prepared
  let common := prepared.prepareCommonBox
  let signed := signedKey seam.first.1 seam.first.2.val
  let data := prepareLocalSegmentData signed.1 signed.2 prepared.1.center time unit
    common.1.val common.1.property.2 common.2.val common.2.property.1 (center_line prepared)
  exact ⟨common, data⟩

end

namespace CommonSegment

set_option cleanup.letToHave false in
/-- Closed statement for `CommonSegment.clock_inside`. -/
@[expose] def clock_insideStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared) {parameter : Fraction.Rational},
    0 ≤ parameter ∧ parameter ≤ 1 →
    0 ≤ segment.clock parameter ∧ segment.clock parameter ≤ 1

set_option cleanup.letToHave false in
/-- Every local unit clock remains in the same original signed edge interval. -/
theorem clock_inside : clock_insideStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam
    _firstCoordinates _lastCoordinates _firstLocation _lastLocation _sheet _time unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart _prepared segment _parameter parameterUnit
  exact Box.coordinate_between unit segment.2.endpointData.property.1 parameterUnit

set_option cleanup.letToHave false in
/-- Closed statement for `CommonSegment.finish_ne_center`. -/
@[expose] def finish_ne_centerStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared),
    segment.finish ≠ prepared.1.center

set_option cleanup.letToHave false in
/-- The materialized segment has distinct physical endpoints on the same original proper leaf side. -/
theorem finish_ne_center : finish_ne_centerStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge seam
    firstCoordinates _lastCoordinates firstLocation _lastLocation _sheet _time _unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart prepared segment
  exact finish_ne_center_scalar
    (EntryLocation.signed_direction_ne firstCoordinates seam.first.1 firstLocation seam.first.2.val)
    segment.2.directionData.property segment.2.finishData.property.1 (center_line prepared)
    segment.2.endpointData.property.2.2

set_option cleanup.letToHave false in
/-- Closed statement for `CommonSegment.first_inside`. -/
@[expose] def first_insideStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared) {parameter : Fraction.Rational},
    0 ≤ parameter ∧ parameter ≤ 1 →
    prepared.1.aligned.domain.2.val.Contains
      (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter)

set_option cleanup.letToHave false in
/-- Every local segment point lies in the same first retained Model domain. -/
theorem first_inside : first_insideStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam
    _firstCoordinates _lastCoordinates _firstLocation _lastLocation _sheet _time _unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart _prepared segment _parameter parameterUnit
  exact segment.1.2.property.2.2.1.contains
    (Box.contains_line segment.1.2.property.2.2.2.2 segment.2.finishData.property.2 parameterUnit)

set_option cleanup.letToHave false in
/-- Closed statement for `CommonSegment.last_inside`. -/
@[expose] def last_insideStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared) {parameter : Fraction.Rational},
    0 ≤ parameter ∧ parameter ≤ 1 →
    prepared.2.aligned.domain.2.val.Contains
      (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter)

set_option cleanup.letToHave false in
/-- Every local segment point lies in the same independently retained second Model domain. -/
theorem last_inside : last_insideStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge _seam
    _firstCoordinates _lastCoordinates _firstLocation _lastLocation _sheet _time _unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart _prepared segment _parameter parameterUnit
  exact segment.1.2.property.2.2.2.1.contains
    (Box.contains_line segment.1.2.property.2.2.2.2 segment.2.finishData.property.2 parameterUnit)

set_option cleanup.letToHave false in
/-- Closed statement for `CommonSegment.signedPoint_eq`. -/
@[expose] def signedPoint_eqStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared) (parameter : Fraction.Rational),
    seam.first.1.signedPoint seam.first.2.val (segment.clock parameter) =
      Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter

set_option cleanup.letToHave false in
/-- The original signed edge and the saved common subsegment read exactly the same affine point. -/
theorem signedPoint_eq : signedPoint_eqStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance _budget _mesh
    _otherCell _otherClearance _otherBudget _otherMesh _bank _other _edge seam
    _firstCoordinates _lastCoordinates _firstLocation _lastLocation _sheet _time _unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart prepared segment parameter
  exact signedPoint_eq_scalar segment.2.directionData.property segment.2.finishData.property.1
    (center_line prepared) (seam.first.1.signedPoint_eq seam.first.2.val (segment.clock parameter))

set_option cleanup.letToHave false in
/-- Closed statement for `CommonSegment.point_domains`. -/
@[expose] def point_domainsStatement : Prop :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared) (parameter : Fraction.Rational)
    (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1)
    (actual : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet (segment.clock parameter) (segment.clock_inside parameterUnit)),
    prepared.1.aligned.domain.2.val.Contains (actual.firstQuery.input.sample 0) ∧
      prepared.2.aligned.domain.2.val.Contains (actual.lastQuery.input.sample 0)

set_option cleanup.letToHave false in
/-- Both actual returned point-query inputs lie in their own saved Model domains.

The same original signed edge and complementary clocks supply the first
point readback. The actual returned x comparison identifies the second
base point. Neither sheet indices nor Y programs are identified.
-/
theorem point_domains : point_domainsStatement := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance budget mesh
    _otherCell _otherClearance _otherBudget _otherMesh bank _other _edge seam
    firstCoordinates _lastCoordinates firstLocation _lastLocation sheet _time _unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart prepared segment parameter parameterUnit actual
  have firstRead := (QueryAt.side_point budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
    seam.first.1 firstLocation.2.property.symm seam.first.2.val sheet (segment.clock parameter)
    (segment.clock_inside parameterUnit) actual.firstQuery 0).trans (segment.signedPoint_eq parameter)
  have lastRead := actual.input_point_eq.symm.trans firstRead
  exact ⟨(congrArg prepared.1.aligned.domain.2.val.Contains firstRead).mpr (segment.first_inside parameterUnit),
    (congrArg prepared.2.aligned.domain.2.val.Contains lastRead).mpr (segment.last_inside parameterUnit)⟩

section

attribute [local irreducible] QueriesAt.BoundaryPreparation EntryLocation QueryAt.AlignmentDomain
  CommonDomain CommonSegment Affine.Segment.LocalStep CommonSegment.clock CommonSegment.endpoint
  CommonSegment.finish Affine.line Centered.Affine.centeredSquare normSq

set_option cleanup.letToHave false in
/-- Closed callable signature for `CommonSegment.prepareAt`. -/
@[expose] def PrepareAt : Type _ :=
  ∀ {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
    {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
    {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
    {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
    {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
    {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
    {lastCoordinates : Mesh.Coordinates otherMesh}
    {firstLocation : EntryLocation firstCoordinates seam.first.1}
    {lastLocation : EntryLocation lastCoordinates seam.last.1}
    {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit}
    {firstCurrent firstStart lastCurrent lastStart : Nat}
    {prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
    (segment : CommonSegment prepared),
    Entry.Coordinates mesh seam.first.1 →
    Entry.Coordinates otherMesh seam.last.1 →
    ∀ (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1),
    QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet (segment.clock parameter) (segment.clock_inside parameterUnit)

set_option cleanup.letToHave false in
/-- Prepare one actual paired point query using both original retained edge inverse banks.

Each original signed sample cache and whole-face query is constructed once
for this point, before any tolerance request. The original returned x/y
comparisons are retained in the same QueriesAt value. No coordinate bank,
source sheet, seam classification, boundary Model or primitive is rebuilt.
-/
def prepareAt : PrepareAt := by
  intro _polynomial _baseAmbient _otherAmbient _degree _cell _clearance budget mesh
    _otherCell _otherClearance otherBudget otherMesh bank other edge seam
    firstCoordinates lastCoordinates firstLocation lastLocation sheet _time _unit
    _queries _firstCurrent _firstStart _lastCurrent _lastStart _prepared segment
    firstInverse lastInverse parameter parameterUnit
  let clock := segment.clock parameter
  have clockUnit := segment.clock_inside parameterUnit
  let firstSamples := Entry.signedSamples budget mesh bank seam.first.1 seam.first.2.property.1
    firstInverse seam.first.2.val sheet clock clockUnit
  let lastSamples := Entry.signedSamples otherBudget otherMesh other seam.last.1 seam.last.2.property.1
    lastInverse seam.last.2.val (seam.lastSheet sheet) (1 - clock) (Entry.orientedTime_inside true clockUnit)
  exact Seam.prepareQueries budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
    firstLocation lastLocation firstInverse lastInverse sheet clock clockUnit firstSamples lastSamples

end

end CommonSegment

end BoundaryPreparation

end QueriesAt

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Seam
