module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.RootIsolation.Power.MeshCoords.InverseModel.Alignment
import Purelib.RootIsolation.Power.MeshCoords.Neighborhood
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Same-output reciprocal preparation at actual ordinary boundary queries

An actual retained QueryAt supplies its input, Y output and original leaf
bank. Its actual radicand and ValuePreparation are retained. The strict
original leaf allowance supplies an open domain crossing the boundary;
the original five-field seed and alignment consume those actual caches.
No mixed-numerator nonvanishing or new root classification is required.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {lastHalf : Fin 2} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- The retained open-domain ambient box, slope, radius, square and region clearance at a boundary query. -/
@[expose] def OpenDomain
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) : Type :=
  (ambient : {box : Box // box.StrictContains (query.input.sample 0)}) ×
  (_slope : {value : Fraction.Rational //
    value = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial ambient.val ∧ 0 < value}) ×
  ((radius : {value : Fraction.Rational // 0 < value}) ×
    (box : {value : Box // value = Box.Square.Centered.Affine.centeredSquare
      (query.input.sample 0) radius.val radius.property.le ∧ value.Proper ∧
        value.StrictContains (query.input.sample 0) ∧ value.Refines ambient.val}) ×
    {region : Clearance.Box.Region.RegionClearance polynomial box.val //
      region.bound = clearance.bound / 2 ∧
      ∀ point, box.val.Contains point →
        normSq (polynomial.eval point -
          polynomial.eval (Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val)) ≤
            (coordinates.get mesh position.1).radius ^ 2})

/-- The same query's saved point/output/radicand/Y payment/open domain and original five-field aligned Model.

Every component is an original owner or exact dependent product. The open
domain is the exact return type of prepareOpenDomain. Its original
RegionClearance, radius, ambient and slope remain actual retained values;
no alternate domain/model/atlas certificate datatype is introduced.
-/
@[expose] def BoundaryPreparation
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (current start : Nat) : Type :=
  (center : {value : Canonical // value = query.input.sample 0}) ×
  (output : {value : GeometricApproximation // value = query.geometric}) ×
  ((radicand : {value : Canonical // value = polynomial.eval center.val}) ×
    (denominator : ValuePreparation output.val radicand.val current) ×
    (source : OpenDomain query) ×
    AlignedInversePreparation (slopeBox := source.1.val) coordinates position center.val
      source.2.2.2.1.val source.2.2.1.val denominator start)

/-- Prepare a reciprocal Model from the actual saved boundary Y program without an H nonvanishing hypothesis.

The input point, output and radicand are retained before one Y payment and
one open-domain construction. That original open-domain construction also
evaluates the polynomial at the center; its API is unchanged. One alignment selection precedes one seed
observation. The actual saved slope is passed to the shared seed producer,
and the same scalars/seed values are passed to ofSeed exactly once.
-/
def prepareBoundary
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (current start : Nat) : BoundaryPreparation query current start := by
  let center := query.input.sample 0
  let output := query.geometric
  let radicand := polynomial.eval center
  have insideCell : cell.box.Contains center :=
    budget.leaf_contains (coordinates.leaf mesh position.1).1.property (query.input_inside 0)
  have nonzero : radicand ≠ 0 := clearance.eval_ne_zero insideCell
  let denominator := prepareValue query output rfl radicand rfl nonzero current
  let source := prepareOpenDomain query
  let scalars := prepareAlignmentScalars coordinates position denominator start
  let seed := prepareInverseModel query center rfl output rfl radicand rfl denominator
    source.2.2.2.1.val source.2.2.1.val source.2.2.1.property source.2.2.2.1.property.1
    source.1.val source.2.1.val source.2.1.property.1 source.2.1.property.2
    (fun _point inside => source.2.2.2.1.property.2.2.2.contains inside) scalars.selection.stage
  let aligned := AlignedInversePreparation.ofSeed scalars seed source.2.2.1.property
  exact ⟨⟨center, rfl⟩, ⟨output, rfl⟩, ⟨radicand, rfl⟩, denominator, source, aligned⟩

namespace BoundaryPreparation

variable {query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit} {current start : Nat}

/-- Read the actual saved boundary input point. -/
@[expose] def center (retained : BoundaryPreparation query current start) : Canonical := retained.1.val

/-- Read the identical original Y output value. -/
@[expose] def output (retained : BoundaryPreparation query current start) : GeometricApproximation :=
  retained.2.1.val

/-- Read the actual retained defining-polynomial value. -/
@[expose] def radicand (retained : BoundaryPreparation query current start) : Canonical := retained.2.2.1.val

/-- Read the original same-Y finite residual payment and tail. -/
@[expose] def denominator (retained : BoundaryPreparation query current start) :
    ValuePreparation retained.output retained.radicand current :=
  retained.2.2.2.1

/-- Read the identical returned open-domain tuple without preparing it again. -/
@[expose] def source (retained : BoundaryPreparation query current start) : OpenDomain query :=
  retained.2.2.2.2.1

/-- Read the actual retained original five-field aligned preparation. -/
@[expose] def aligned (retained : BoundaryPreparation query current start) :
    AlignedInversePreparation (slopeBox := retained.source.1.val) coordinates position retained.center
      retained.source.2.2.2.1.val retained.source.2.2.1.val retained.denominator start :=
  retained.2.2.2.2.2

/-- Read the scalar radius of the actual saved aligned model domain.

The value is the first field of the same retained domain. Its body stays
private so dependent bounds can name the radius without expanding the
domain's square, containment and positivity field types.
-/
def radius (retained : BoundaryPreparation query current start) : Fraction.Rational :=
  retained.aligned.domain.1.val

/-- The hidden scalar operation reads the original saved radius field. -/
private theorem radius_value (retained : BoundaryPreparation query current start) :
    retained.radius = retained.aligned.domain.1.val := rfl

/-- The scalar radius is exactly the first value of the same saved aligned domain. -/
theorem radius_eq (retained : BoundaryPreparation query current start) :
    retained.radius = retained.aligned.domain.1.val := radius_value retained

/-- The actual saved aligned-domain radius is nonnegative. -/
theorem radius_nonneg (retained : BoundaryPreparation query current start) : 0 ≤ retained.radius := by
  exact (congrArg (fun value : Fraction.Rational => 0 ≤ value) retained.radius_eq).mpr
    retained.aligned.domain.1.property.2.le

/-- Read the original positive region-clearance value on the retained open source square. -/
@[expose] def region (retained : BoundaryPreparation query current start) :
    Clearance.Box.Region.RegionClearance polynomial retained.source.2.2.2.1.val :=
  retained.source.2.2.2.2.val

/-- The stored center is the same actual retained query input. -/
theorem center_eq (retained : BoundaryPreparation query current start) :
    retained.center = query.input.sample 0 := retained.1.property

/-- The saved output is the identical actual original query program. -/
theorem output_eq (retained : BoundaryPreparation query current start) :
    retained.output = query.geometric := retained.2.1.property

/-- The saved radicand is the original defining value at the same saved center. -/
theorem radicand_eq (retained : BoundaryPreparation query current start) :
    retained.radicand = polynomial.eval retained.center := retained.2.2.1.property

/-- The actual boundary point lies in the retained model domain without a caller containment certificate. -/
theorem center_inside (retained : BoundaryPreparation query current start) :
    retained.aligned.domain.2.val.Contains (query.input.sample 0) :=
  (congrArg retained.aligned.domain.2.val.Contains retained.center_eq).mp
    retained.aligned.domain.2.property.2.2.2.1

/-- The same boundary query is aligned to its own paid anchor using both actual source-box containments internally. -/
theorem initial_mismatch (retained : BoundaryPreparation query current start) (stage : Nat)
    (later : retained.aligned.scalars.selection.stage ≤ stage) :
    normSq (1 - query.geometric.sample stage * retained.aligned.model.value.eval (query.input.sample 0)) ≤
      retained.aligned.scalars.allowance / 4 :=
  retained.aligned.initial_mismatch query retained.center_eq retained.output_eq
    (fun _point inside => retained.source.2.2.2.1.property.2.2.2.contains inside)
    query retained.center_inside stage later

/-- Pay the original root-noise request using the actual saved open-domain clearance value. -/
def preparePayment (retained : BoundaryPreparation query current start) :
    AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned :=
  AlignedInversePreparation.prepareRefinementPayment retained.region.bound retained.region.positive retained.aligned

/-- Every original reciprocal refinement approaches the same actual boundary Y reciprocal at its paid stage.

The original paired seam consumer supplies this retained query. The source
and model containments, actual center/output readbacks and same-bank
initial alignment are derived here; no analytic matching certificate or
nonvanishing mixed numerator is accepted from the caller.
-/
theorem refine_reading_error (retained : BoundaryPreparation query current start)
    (payment : AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    (stage : Nat) (later : payment.2.stage ≤ stage) (index : Nat) :
    normSq ((retained.aligned.model.refinePower retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property index).value.eval (query.input.sample 0) -
        (query.geometric.sample stage)⁻¹) ≤
      (quarterRadius (retained.aligned.scalars.allowance / 4) index +
        64 * normSq retained.aligned.scalars.inverse * (quarterRadius 1 stage / retained.region.bound)) /
          normSq (query.geometric.sample stage) :=
  retained.aligned.refine_reading_error query retained.center_eq retained.output_eq
    (fun _point inside => retained.source.2.2.2.1.property.2.2.2.contains inside)
    retained.region payment query retained.center_inside stage later index

/-- Every later reading of an actual same-position query pays the saved open-domain root floor.

Only its actual Model-domain containment is used. The original input
clock and power residual give the radicand bound at that point, while the
same saved open RegionClearance supplies a uniform positive floor.
-/
theorem reading_lower_at (retained : BoundaryPreparation query current start)
    (payment : AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : payment.2.stage ≤ stage) :
    min 1 (retained.region.bound / 4) ≤ normSq (nearby.geometric.sample stage) := by
  let point := nearby.input.sample stage
  have same : point = nearby.input.sample 0 := (nearby.input_sample stage).trans (nearby.input_sample 0).symm
  have modelInside := (congrArg retained.aligned.domain.2.val.Contains same).mpr inside
  have sourceInside := retained.aligned.seed.domain.2.property.2.2.1.contains
    (retained.aligned.domain.2.property.2.2.1.contains modelInside)
  have lower := retained.region.lower point sourceInside
  have paid : quarterRadius 1 stage ≤ retained.region.bound / 4 :=
    (payment.2.later_accurate later).le.trans (payment.1.property.1.trans_le (Basic.min_le_left _ _))
  have residual := (nearby.power_residual stage).trans (paid.trans (Field.divide_mono lower (by decide)))
  have original := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive residual
  have minimum : min 1 (retained.region.bound / 4) ≤ min 1 (normSq (polynomial.eval point) / 4) :=
    Basic.le_min (Basic.min_le_left _ _)
      ((Basic.min_le_right _ _).trans (Field.divide_mono lower (by decide)))
  exact minimum.trans original

/-- The same saved Model approaches an independent nearby query on its original leaf/sheet, on either half.

Both original query programs are actual arguments. The center association
and both actual slope-box containments are derived from the retained
boundary data. The point's Model-domain containment is supplied by the
actual common-subsegment construction, not an analytic matching witness.
-/
theorem refine_reading_error_at (retained : BoundaryPreparation query current start)
    (payment : AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : payment.2.stage ≤ stage) (index : Nat) :
    normSq ((retained.aligned.model.refinePower retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property index).value.eval (nearby.input.sample 0) -
        (nearby.geometric.sample stage)⁻¹) ≤
      (quarterRadius (retained.aligned.scalars.allowance / 4) index +
        64 * normSq retained.aligned.scalars.inverse * (quarterRadius 1 stage / retained.region.bound)) /
          normSq (nearby.geometric.sample stage) :=
  retained.aligned.refine_reading_error query retained.center_eq retained.output_eq
    (fun _point included => retained.source.2.2.2.1.property.2.2.2.contains included)
    retained.region payment nearby inside stage later index

end BoundaryPreparation

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
