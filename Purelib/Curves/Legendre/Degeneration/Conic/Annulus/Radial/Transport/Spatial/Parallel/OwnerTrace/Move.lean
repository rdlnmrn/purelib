module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Roots.PreparedSheetContinuation.Congruence
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Roots.Continuation.UniformSquareRootPreparation
import Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Geometry.Rational.Box.Point
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Roots.OwnerTracePath
import Purelib.Roots.OwnerTraceReadings
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedCachedParentRoots
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Programs
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Cells
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Primitive
import Purelib.Polynomial.Dense.Power
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
import Purelib.Roots.SquareRoot.Owner.Transport
import Purelib.Tactic.Ring

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots

open Purelib.Roots.Coherent
open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Paid owner moves and their retained primitive comparisons

One common numerical preparation frame and one original finite search pay
every actual affine chart chord. Original one-time preparations, actual
paid targets, signed residual comparisons and all-future OwnerLinks remain
cached beside the same original Reading, Geometry, Edge and Chain banks.
Each move retains the original owner continuation and its actual primitive comparisons.

This construction concerns the computed affine-chord path. Comparing it to
the independently prepared spatial L-route Blocks, cyclic seams, geometric
twist assembly and period transport remain separate mathematical operations.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

open Purelib.Approximation.Rational
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Waist.Differential.Bounds renaming Data → WaistBounds
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds (PointRadius)

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Data.Rat
open Purelib.Data.List (DependentProduct)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Roots.OwnerTracePath (OwnerPath OwnerLink)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Roots.OwnerTraceReadings (OwnerTail OwnerJoin ownerApproximation)
open Purelib.Roots.PreparedSheetContinuation (StepRequest CachedSource)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Approximation
open Purelib.Roots.SquareRoot.Owner
open Purelib.Integration.Path.Dyadic
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Cells (Model)

variable {site : Fin 2} {parameter : Canonical} {quarter : UnitCircuitQuarter}
  {limit : Option AccuracyRequest}
  {leg : Leg site parameter quarter} {coarse : Leg.TraceBudget leg}
  {first last : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
  {lastInside : FixedRootBoxPath.Inside last}
  {reading : Reading leg.actual first firstInside} {targetReading : Reading leg.actual last lastInside}
  {payment : (last - first) ^ 2 ≤ quarterRadius 1 7}

namespace OwnerBudget

/-- The positive root-box diameter used before each actual parallel-chart move. -/
@[expose] def diameter (site : Fin 2) (parameter : Canonical) : Fraction.Rational :=
  Radial.Clearance.rootFloor site parameter / 1024

/-- Regularity makes the common actual source-preparation diameter positive. -/
theorem diameter_positive (regular : parameter ≠ criticalValue site) : 0 < diameter site parameter :=
  Fraction.Order.Field.div_pos_direct (Radial.Clearance.rootFloor_positive site parameter regular)
    (natCast_pos_direct (n := 1024) (by decide +kernel))

/-- The actual original preparation request uses the genuine target endpoint and common root-box diameter. -/
@[expose] def request (regular : parameter ≠ criticalValue site) : StepRequest :=
  ⟨ClearSheetContinuation.Subdivision.Endpoint.last,
    diameter site parameter, diameter_positive regular⟩

/-- The original move request retains the exact common source-diameter allowance. -/
theorem request_diameter (regular : parameter ≠ criticalValue site) :
    (request regular).rootDiameter = Radial.Clearance.rootFloor site parameter / 1024 := rfl

/-- The retained original source region-clearance cache at the genuine start of this Leg. -/
@[expose] def SourceClearance (leg : Leg site parameter quarter) : Type :=
  {retained : RegionClearance (Paths.polynomial parameter)
      (box site parameter quarter 0 leg.regular) //
    retained = Radial.Clearance.clearance site parameter (Waist.direction quarter 0)
      leg.regular leg.actual.data.bound}

/-- A stationary genuine source chord fixes only the common numerical preparation frame.

The endpoints are the original Leg's actual source coordinate. Its complete
region clearance and original whole ambient Horner cache are supplied and
retained by the original affine constructor. No root owner is created here.
-/
@[expose] def frame (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg)
    (clearance : SourceClearance leg) :
    ClearSegment (Paths.polynomial parameter) (spatialBox site)
      (coordinate site parameter 2 quarter (by decide +kernel) 0)
      (coordinate site parameter 2 quarter (by decide +kernel) 0) .region :=
  let within := point_inside site parameter 2 (Waist.direction quarter 0) (by decide +kernel)
    leg.actual.data.lower leg.actual.data.upper leg.actual.data.bound
  .affine _ _ (box site parameter quarter 0 leg.regular) ⟨within, within⟩ clearance.val
    (source_inside leg.regular) (source_inside leg.regular) coarse.bounds coarse.bounds_eq

/-- The cached numerical frame floor remains linked to the exact original preparation operation. -/
@[expose] def Floor (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg)
    (clearance : SourceClearance leg) : Type :=
  {retained : Fraction.Rational // retained = UniformSquareRootPreparation.predictedClearance
    (frame leg coarse clearance) (diameter site parameter)}

/-- The retained actual frame floor is positive by the original uniform preparation theorem. -/
theorem floor_positive {leg : Leg site parameter quarter} {coarse : Leg.TraceBudget leg}
    {clearance : SourceClearance leg} (floor : Floor leg coarse clearance) : 0 < floor.val := by
  rewrite [floor.property]
  exact UniformSquareRootPreparation.predictedClearance_positive _ _ (diameter_positive leg.regular)

section

open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Geometry.Rational (Box)

/-- Original uniform primitive bounds in the same retained source frame with one whole-ambient point radius.

The exact original Bounds owner stores the common point and root ambients,
polynomial slope, seed ceiling and preparation radius. It is a numerical
cache over the actual Leg and whole original Horner record, not a new root
owner or a certificate of target agreement.
-/
@[expose] def PrimitiveBounds (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg)
    (clearance : SourceClearance leg) : Type :=
  UniformPrimitiveNeighborhoods.Bounds (frame leg coarse clearance)
    (some (PointRadius.ofAmbient (frame leg coarse clearance) True.intro))

/-- Compute the original whole-ambient primitive cache once on the actual retained Leg frame. -/
@[expose] def primitiveBounds (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg)
    (clearance : SourceClearance leg) : PrimitiveBounds leg coarse clearance :=
  UniformPrimitiveNeighborhoods.Bounds.build (frame leg coarse clearance)
    (some (PointRadius.ofAmbient (frame leg coarse clearance) True.intro))

namespace PrimitiveBounds

variable {clearance : SourceClearance leg}

/-- Consume the same complete numerical primitive cache on an actual retained chord of this original Leg.

Both genuine region segments carry the same original ambient Horner record
and the proved intrinsic clearance floor. Their ambient point-radius choice
is identical, so every numerical bound and the final positive radius are
retained while the segment-specific readback proofs are transported.
-/
@[expose] def chord (cached : PrimitiveBounds leg coarse clearance)
    (geometry : Geometry reading targetReading leg.regular payment) :
    UniformPrimitiveNeighborhoods.Bounds (geometry.chord coarse.bounds coarse.bounds_eq)
      (some (PointRadius.ofAmbient
        (geometry.chord coarse.bounds coarse.bounds_eq) True.intro)) := by
  apply cached.retarget (geometry.chord coarse.bounds coarse.bounds_eq)
    (some (PointRadius.ofAmbient
      (geometry.chord coarse.bounds coarse.bounds_eq) True.intro))
  · exact (PointRadius.ofAmbient_value
      (geometry.chord coarse.bounds coarse.bounds_eq) True.intro).trans
        (cached.pointRadius_eq.trans
          (PointRadius.ofAmbient_value (frame leg coarse clearance)
            True.intro)).symm
  · rewrite [cached.rootAmbient_eq]
    unfold Geometry.chord frame UniformSquareRootPreparation.rootAmbient
      UniformSquareRootPreparation.rootAmbientRadius UniformSquareRootPreparation.rootSampleCoordinateRadius
      UniformSquareRootPreparation.radicandNormBound
    rfl
  · unfold Geometry.chord frame
    change geometry.clearance.bound = clearance.val.bound
    rewrite [geometry.clearance_eq, clearance.property]
    rfl
  · rewrite [cached.clearance_eq]
    unfold Geometry.chord frame
    apply UniformSquareRootPreparation.predictedClearance_affine_eq
    rewrite [geometry.clearance_eq, clearance.property]
    rfl

/-- Every actual chord consumes exactly the radius cached once on the original source frame. -/
theorem chord_radius (cached : PrimitiveBounds leg coarse clearance)
    (geometry : Geometry reading targetReading leg.regular payment) :
    (cached.chord geometry).radius = cached.radius := by
  dsimp only [chord, UniformPrimitiveNeighborhoods.Bounds.retarget]

/-- The positive squared common primitive radius as an original numerical accuracy request. -/
@[expose] def radiusRequest (cached : PrimitiveBounds leg coarse clearance) : AccuracyRequest :=
  ⟨cached.radius ^ 2, Arithmetic.pow_pos_direct cached.radius_positive 2⟩

/-- A computed chart-time allowance putting intrinsic base movement within the same cached primitive radius.

The exact original residual/time request is applied to the squared radius and
the intrinsic quarter movement scale. Its positive finite tolerance depends
only on the retained Leg and numerical cache, before any root or edge is
selected.
-/
@[expose] def timeRequest (cached : PrimitiveBounds leg coarse clearance) : AccuracyRequest :=
  leg.source.residualTimeRequest cached.radiusRequest
    ((25 / 4) * Norm.Basic.normSq (halfGap site parameter))
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Norm.Basic.normSq_nonneg _))

/-- A stronger original Leg request paying the computed common-domain time allowance. -/
@[expose] def accuracy (cached : PrimitiveBounds leg coarse clearance) : Leg.TraceAccuracy leg :=
  ⟨⟨min (leg.source.traceRequest leg.regular).tolerance cached.timeRequest.tolerance,
    Fraction.Order.Basic.lt_min (leg.source.traceRequest leg.regular).positive cached.timeRequest.positive⟩,
    Fraction.Order.Basic.min_le_left _ _⟩

/-- Select an actual original finite Leg budget consuming the same whole coarse Horner cache and common-domain request.

The original bounded geometric search retains every ceiling, stage and
payment. This operation constructs a refinement request; it does not replace
a previously supplied OwnerTrace or assert equality of distinct path integrals.
-/
@[expose] def traceBudget (cached : PrimitiveBounds leg coarse clearance) : Leg.TraceBudget leg cached.accuracy :=
  Leg.TraceBudget.ofBounds leg coarse.bounds coarse.bounds_eq cached.accuracy

/-- The computed common-domain budget retains the identical original whole Horner value. -/
theorem traceBudget_bounds (cached : PrimitiveBounds leg coarse clearance) :
    cached.traceBudget.bounds = coarse.bounds := by
  dsimp only [traceBudget, Leg.TraceBudget.ofBounds, Leg.TraceBudget.bounds]

/-- Every actually selected stronger edge fits the intrinsic base-movement radius.

The original finite Selection pays the nested residual/time request. Direct
positive denominator bounds weaken that payment to the stored common-domain
request, whose original payment law gives the displayed squared-distance scale.
-/
theorem base_paid (cached : PrimitiveBounds leg coarse clearance)
    (refined : Leg.TraceBudget leg cached.accuracy)
    (edge : Fin (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1).length) :
    ((25 / 4) * Norm.Basic.normSq (halfGap site parameter)) *
      (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc -
        DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ) ^ 2 <
      cached.radius ^ 2 := by
  have movementNonnegative := leg.traceMovement_nonnegative refined.bounds refined.bounds_eq
  have requestBound := leg.source.residualTimeRequest_le cached.accuracy.val
    (leg.traceMovement refined.bounds) movementNonnegative
  have paid := ((refined.edge_paid_lt edge).trans_le requestBound).trans_le
    (show cached.accuracy.val.tolerance ≤ cached.timeRequest.tolerance from
      Fraction.Order.Basic.min_le_right _ _)
  exact leg.source.residualTimeRequest_pays_lt cached.radiusRequest
    ((25 / 4) * Norm.Basic.normSq (halfGap site parameter))
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Norm.Basic.normSq_nonneg _)) _ paid

/-- Every curved-quarter point of a selected stronger interval lies in the actual common centered primitive domain.

The original quarter coordinate estimate and interval ordering derive the
squared displacement bound internally from the actual finite Selection.
No successful model-coverage or root-comparison premise is supplied.
-/
theorem curve_inside (cached : PrimitiveBounds leg coarse clearance)
    (refined : Leg.TraceBudget leg cached.accuracy)
    (edge : Fin (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1).length)
    (time : Fraction.Rational)
    (between :
      DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc ≤ time ∧
      time ≤ DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ) :
    (Box.Square.Centered.BoxTransport.centeredBox
      (coordinate site parameter 2 quarter (by decide +kernel)
        (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc))
      cached.radius cached.radius_positive.le).Contains
        (coordinate site parameter 2 quarter (by decide +kernel) time) := by
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le cached.radius_positive.le
  have distance := quarter_base_distance_le site parameter 2 quarter (by decide +kernel)
    leg.actual.data.lower leg.actual.data.upper time
    (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc)
  have width := Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct between.1)
    (Arithmetic.sub_le_sub_right_direct between.2 _) 2
  have bounded := distance.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct width
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Norm.Basic.normSq_nonneg _)))
  have signedWidth :
      (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ -
        DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc) ^ 2 =
      (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc -
        DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ) ^ 2 := by
    ring1
  rewrite [signedWidth] at bounded
  exact bounded.trans (cached.base_paid refined edge).le

/-- Every point of the actual stronger edge's endpoint rectangle lies in the same common primitive domain.

The actual endpoint point boxes and their retained hull give the displacement
bound, including degenerate edges. Original spatial-route confinement can
therefore consume this certificate without replacing either endpoint.
-/
theorem hull_inside (cached : PrimitiveBounds leg coarse clearance)
    (refined : Leg.TraceBudget leg cached.accuracy)
    (edge : Fin (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1).length)
    (value : Canonical)
    (inside : (Box.Hull.hull
      (Box.Point.pointBox (coordinate site parameter 2 quarter (by decide +kernel)
        (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc)))
      (Box.Point.pointBox (coordinate site parameter 2 quarter (by decide +kernel)
        (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1)
          edge.succ)))).Contains value) :
    (Box.Square.Centered.BoxTransport.centeredBox
      (coordinate site parameter 2 quarter (by decide +kernel)
        (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc))
      cached.radius cached.radius_positive.le).Contains value := by
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le cached.radius_positive.le
  have displacement := Box.normSq_sub_le_diagonalSq inside
    (Box.Hull.hull_contains_left (Box.Point.pointBox_contains
      (coordinate site parameter 2 quarter (by decide +kernel)
        (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc))))
  rewrite [Box.Hull.pointBoxes_diagonalSq] at displacement
  have distance := quarter_base_distance_le site parameter 2 quarter (by decide +kernel)
    leg.actual.data.lower leg.actual.data.upper
    (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ)
    (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc)
  have signedWidth :
      (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ -
        DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc) ^ 2 =
      (DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.castSucc -
        DyadicTrace.indexed 0 (DyadicTrace.tail refined.selection.stage (0 : Fraction.Rational) 1) edge.succ) ^ 2 := by
    ring1
  rewrite [signedWidth] at distance
  exact (displacement.trans distance).trans (cached.base_paid refined edge).le

end PrimitiveBounds

end

/-- One exact residual request pays the original edge, root margin, actual owner preparation and signed alignment.

The preparation floor is retained executable data. It bounds each actual
cached prepared source through the same original prediction law; it is not
an assumption about an inherited owner or a future successful trace.
-/
@[expose] def accuracy (leg : Leg site parameter quarter) {coarse : Leg.TraceBudget leg}
    {clearance : SourceClearance leg} (floor : Floor leg coarse clearance)
    (limit : Option AccuracyRequest := none) : Leg.TraceAccuracy leg :=
  let retained : Leg.TraceAccuracy leg :=
    let lower := Radial.Clearance.rootFloor site parameter
    let pair := (lower / 64) * leg.source.traceSumFloor / 16
    have lowerPositive := Radial.Clearance.rootFloor_positive site parameter leg.regular
    have pairPositive : 0 < pair := Fraction.Order.Field.div_pos_direct
      (Arithmetic.mul_pos_direct
        (Fraction.Order.Field.div_pos_direct lowerPositive (by decide +kernel))
        (leg.source.traceFloors_positive leg.regular).2) (by decide +kernel)
    ⟨⟨min (leg.source.traceRequest leg.regular).tolerance
        (min (lower ^ 2 / 1024) (min floor.val pair)),
      Fraction.Order.Basic.lt_min (leg.source.traceRequest leg.regular).positive
        (Fraction.Order.Basic.lt_min
          (Fraction.Order.Field.div_pos_direct (Arithmetic.pow_pos_direct lowerPositive 2)
            (by decide +kernel))
          (Fraction.Order.Basic.lt_min (floor_positive floor) pairPositive))⟩,
      Fraction.Order.Basic.min_le_left _ _⟩
  match limit with
  | none => retained
  | some request =>
      ⟨⟨min retained.val.tolerance request.tolerance,
        Fraction.Order.Basic.lt_min retained.val.positive request.positive⟩,
        (Fraction.Order.Basic.min_le_left _ _).trans retained.property⟩

/-- The omitted cap retains the complete original owner-preparation and signed-selection request. -/
theorem accuracy_default (leg : Leg site parameter quarter) {coarse : Leg.TraceBudget leg}
    {clearance : SourceClearance leg} (floor : Floor leg coarse clearance) :
    accuracy leg floor none = (
    let lower := Radial.Clearance.rootFloor site parameter
    let pair := (lower / 64) * leg.source.traceSumFloor / 16
    have lowerPositive := Radial.Clearance.rootFloor_positive site parameter leg.regular
    have pairPositive : 0 < pair := Fraction.Order.Field.div_pos_direct
      (Arithmetic.mul_pos_direct
        (Fraction.Order.Field.div_pos_direct lowerPositive (by decide +kernel))
        (leg.source.traceFloors_positive leg.regular).2) (by decide +kernel)
    ⟨⟨min (leg.source.traceRequest leg.regular).tolerance
        (min (lower ^ 2 / 1024) (min floor.val pair)),
      Fraction.Order.Basic.lt_min (leg.source.traceRequest leg.regular).positive
        (Fraction.Order.Basic.lt_min
          (Fraction.Order.Field.div_pos_direct (Arithmetic.pow_pos_direct lowerPositive 2)
            (by decide +kernel))
          (Fraction.Order.Basic.lt_min (floor_positive floor) pairPositive))⟩,
      Fraction.Order.Basic.min_le_left _ _⟩
      : Leg.TraceAccuracy leg) := rfl

/-- Every capped request retains all bounds of the complete original owner request. -/
theorem accuracy_le_default (leg : Leg site parameter quarter) {coarse : Leg.TraceBudget leg}
    {clearance : SourceClearance leg} (floor : Floor leg coarse clearance) (limit : Option AccuracyRequest) :
    (accuracy leg floor limit).val.tolerance ≤ (accuracy leg floor none).val.tolerance := by
  cases limit with
  | none => exact Fraction.Order.Basic.le_refl _
  | some request => exact Fraction.Order.Basic.min_le_left _ _

/-- A supplied positive cap bounds the same actual original owner request. -/
theorem accuracy_le_limit (leg : Leg site parameter quarter) {coarse : Leg.TraceBudget leg}
    {clearance : SourceClearance leg} (floor : Floor leg coarse clearance) (request : AccuracyRequest) :
    (accuracy leg floor (some request)).val.tolerance ≤ request.tolerance :=
  Fraction.Order.Basic.min_le_right _ _

end OwnerBudget

section

attribute [local irreducible] OwnerBudget.accuracy
  Entry.next CoherentRoot.StateCache.first
  Fraction.mul Fraction.add Fraction.div

/-- The original refined TraceBudget with its actual source clearance and numerical preparation floor retained once.

The coarse budget's entire original Horner cache is consumed unchanged. Its
old numerical selection is not used for owner moves. No coarse interior
Reading or sample table is constructed. The finer table is materialized only
after this bounded selection, retaining the original Leg's endpoint Readings.
-/
structure OwnerBudget (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg)
    (limit : optParam (Option AccuracyRequest) none) : Type where
  /-- The exact original source-region clearance stored by this actual budget. -/
  clearance : OwnerBudget.SourceClearance leg
  /-- The actual original numerical preparation floor without recomputing it for a chord. -/
  floor : OwnerBudget.Floor leg coarse clearance
  /-- The same actual refined original budget and its retained bounded search. -/
  fine : Leg.TraceBudget leg (OwnerBudget.accuracy leg floor limit)
  /-- The complete refined budget is the original factory consuming the identical retained coarse Horner cache. -/
  fine_eq : fine = Leg.TraceBudget.ofBounds leg coarse.bounds coarse.bounds_eq (OwnerBudget.accuracy leg floor limit)

end

namespace OwnerBudget

/-- Compute the genuine source clearance, common preparation floor and one refined finite selection. -/
@[expose] def build (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg)
    (limit : Option AccuracyRequest := none) : OwnerBudget leg coarse limit :=
  let clearance : SourceClearance leg := ⟨Radial.Clearance.clearance site parameter (Waist.direction quarter 0)
    leg.regular leg.actual.data.bound, rfl⟩
  let floor : Floor leg coarse clearance :=
    ⟨UniformSquareRootPreparation.predictedClearance (frame leg coarse clearance) (diameter site parameter), rfl⟩
  let fine := Leg.TraceBudget.ofBounds leg coarse.bounds coarse.bounds_eq (accuracy leg floor limit)
  ⟨clearance, floor, fine, rfl⟩

/-- The omitted cap retains the complete original budget factory, numerical caches and bounded search. -/
theorem build_default (leg : Leg site parameter quarter) (coarse : Leg.TraceBudget leg) :
    build leg coarse none = (
    let clearance : SourceClearance leg := ⟨Radial.Clearance.clearance site parameter (Waist.direction quarter 0)
      leg.regular leg.actual.data.bound, rfl⟩
    let floor : Floor leg coarse clearance :=
      ⟨UniformSquareRootPreparation.predictedClearance (frame leg coarse clearance) (diameter site parameter), rfl⟩
    let fine := Leg.TraceBudget.ofBounds leg coarse.bounds coarse.bounds_eq (accuracy leg floor)
    ⟨clearance, floor, fine, rfl⟩
      : OwnerBudget leg coarse) := rfl

/-- Every chord consumes the identical whole Horner cache rather than recomputing the original fold. -/
theorem fine_bounds (budget : OwnerBudget leg coarse limit) : budget.fine.bounds = coarse.bounds := by
  exact (congrArg Leg.TraceBudget.bounds budget.fine_eq).trans
    (Leg.TraceBudget.ofBounds_bounds leg coarse.bounds coarse.bounds_eq (accuracy leg budget.floor limit))

/-- The actual selected depth has the original finite fuel bound at the stronger computed request. -/
theorem depth_le (budget : OwnerBudget leg coarse limit) :
    budget.fine.selection.stage ≤ 7 + budget.fine.selection.fuel := budget.fine.depth_le

/-- The actual residual tolerance is below the retained preparation floor. -/
theorem tolerance_le_floor (budget : OwnerBudget leg coarse limit) :
    (accuracy leg budget.floor limit).val.tolerance ≤ budget.floor.val :=
  (accuracy_le_default leg budget.floor limit).trans
    ((Fraction.Order.Basic.min_le_right _ _).trans
      ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)))

/-- The actual residual tolerance pays the common owner-reading squared margin. -/
theorem tolerance_le_root (budget : OwnerBudget leg coarse limit) :
    (accuracy leg budget.floor limit).val.tolerance ≤ Radial.Clearance.rootFloor site parameter ^ 2 / 1024 :=
  (accuracy_le_default leg budget.floor limit).trans
    ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))

/-- Every bounded actual fine-mesh movement strictly fits the common actual-preparation floor. -/
theorem edge_movement_lt (budget : OwnerBudget leg coarse limit)
    (edge : Fin (DyadicTrace.tail budget.fine.selection.stage (0 : Fraction.Rational) 1).length) :
    leg.traceMovement coarse.bounds *
      (DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage 0 1) edge.castSucc -
        DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage (0 : Fraction.Rational) 1) edge.succ) ^ 2 <
      budget.floor.val := by
  have retained := (budget.fine.movement_paid_lt edge).trans_le budget.tolerance_le_floor
  have same := congrArg (fun bounds => leg.traceMovement bounds *
    (DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage 0 1) edge.castSucc -
      DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage 0 1) edge.succ) ^ 2)
    budget.fine_bounds
  exact same.symm.le.trans_lt retained

/-- Every bounded actual fine-mesh movement pays the common owner-link margin. -/
theorem edge_movement_root (budget : OwnerBudget leg coarse limit)
    (edge : Fin (DyadicTrace.tail budget.fine.selection.stage (0 : Fraction.Rational) 1).length) :
    leg.traceMovement coarse.bounds *
      (DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage 0 1) edge.castSucc -
        DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage (0 : Fraction.Rational) 1) edge.succ) ^ 2 ≤
      Radial.Clearance.rootFloor site parameter ^ 2 / 1024 := by
  have retained := (budget.fine.movement_paid_lt edge).le.trans budget.tolerance_le_root
  have same := congrArg (fun bounds => leg.traceMovement bounds *
    (DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage 0 1) edge.castSucc -
      DyadicTrace.indexed 0 (DyadicTrace.tail budget.fine.selection.stage 0 1) edge.succ) ^ 2)
    budget.fine_bounds
  exact same.symm.le.trans retained

/-- Every actual affine chart chord has the identical retained numerical preparation floor.

The whole original Horner cache is shared and both actual region clearances
carry the same proved full-cubic lower bound. Only the scalar preparation
formula is equated; the actual region boxes and root owners stay distinct.
-/
theorem chord_floor (budget : OwnerBudget leg coarse limit)
    {first last : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
    {lastInside : FixedRootBoxPath.Inside last}
    {reading : Reading leg.actual first firstInside} {targetReading : Reading leg.actual last lastInside}
    {payment : (last - first) ^ 2 ≤ quarterRadius 1 7}
    (geometry : Geometry reading targetReading leg.regular payment) :
    UniformSquareRootPreparation.predictedClearance (geometry.chord coarse.bounds coarse.bounds_eq)
      (diameter site parameter) = budget.floor.val := by
  rewrite [budget.floor.property]
  unfold Geometry.chord frame
  apply UniformSquareRootPreparation.predictedClearance_affine_eq
  rewrite [geometry.clearance_eq, budget.clearance.property]
  rfl

/-- The retained common floor bounds the clearance of this very cached prepared source owner.

The inherited owner's original box may be arbitrarily small. This bound is
for the actual one-time preparation cache, before creating the target owner,
using the original prepared-clearance theorem and the shared numerical frame.
-/
theorem floor_le_prepared (budget : OwnerBudget leg coarse limit)
    {first last : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
    {lastInside : FixedRootBoxPath.Inside last}
    {reading : Reading leg.actual first firstInside} {targetReading : Reading leg.actual last lastInside}
    {payment : (last - first) ^ 2 ≤ quarterRadius 1 7}
    (geometry : Geometry reading targetReading leg.regular payment)
    (source : Owner ((Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first)))
    (cached : PreparedSheetContinuation.CachedSource.Start
      (geometry.chord coarse.bounds coarse.bounds_eq) source (request leg.regular)) :
    budget.floor.val ≤ (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached).track.initial.clearance.bound :=
  (budget.chord_floor geometry).symm.le.trans (CachedSource.startPrepared_clearance
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached)

/-- The actual complete original source cache on one retained affine chart chord. -/
@[expose] def StartCache (_budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    (source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))) :
    Type :=
  CachedSource.Start (geometry.chord coarse.bounds coarse.bounds_eq) source (request leg.regular)

/-- The original region-clearance certificate proves nonvanishing at the actual target before the move. -/
theorem target_nonzero (geometry : Geometry reading targetReading leg.regular payment) :
    (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) last) ≠ 0 :=
  geometry.clearance.eval_ne_zero (target_inside leg.regular payment)

/-- A computed strong time payment fits this actual prepared source's unchanged original clearance. -/
theorem move_small (budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    {source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))}
    (cached : StartCache budget geometry source)
    (paid : leg.traceMovement coarse.bounds * (first - last) ^ 2 < (accuracy leg budget.floor limit).val.tolerance) :
    Norm.Basic.normSq ((Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first) -
      (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) last)) <
      (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached).track.initial.clearance.bound := by
  have movement := coarse.movement_endpoints first last
  change Norm.Basic.normSq ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first) -
    (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) last)) ≤
      leg.traceMovement coarse.bounds * (first - last) ^ 2 at movement
  exact (movement.trans_lt (paid.trans_le budget.tolerance_le_floor)).trans_le
    (budget.floor_le_prepared geometry source cached)

/-- The actual prepared-source sample margin pays the source diameter used by an original OwnerLink. -/
theorem prepared_link_diameter (budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    {source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))}
    (cached : StartCache budget geometry source) :
    (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached).track.initial.box.diagonalSq ≤
      Radial.Clearance.rootFloor site parameter / 1024 :=
  (CachedSource.startPrepared_diagonal
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached).le

/-- The same prepared source has the signed-selection diameter for every actual owner in its retained spatial square.

The original source cache supplies its diameter, and the full-cubic region
floor bounds the supplied owner's own apartness. The owner may lie at any
contained point; it is not reconstructed from the region certificate.
-/
theorem prepared_small_on_box (budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    {source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))}
    (cached : StartCache budget geometry source) {point : Canonical}
    (inside : (box site parameter quarter first leg.regular).Contains point)
    (target : Owner ((Paths.polynomial parameter).eval point)) :
    (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached).track.initial.box.diagonalSq ≤
      (target.certificate target.parameterNonzero).apart.certificate.lowerSq / 16 := by
  have targetLower := Radial.Clearance.rootFloor_le_owner site parameter (Waist.direction quarter first)
    leg.regular leg.actual.data.bound inside target
  exact (budget.prepared_link_diameter geometry cached).trans
    ((Fraction.Order.Field.div_le_div_of_nonneg_left_direct
      (Radial.Clearance.rootFloor_positive site parameter leg.regular).le
      (natCast_pos_direct (n := 16) (by decide +kernel))
      (natCast_le_direct (m := 16) (n := 1024) (by decide +kernel))).trans
      (Fraction.Order.Field.divide_mono targetLower (by decide +kernel)))

/-- The same actual source preparation is small enough for every actual target certificate's signed selection scale. -/
theorem prepared_small (budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    {source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))}
    (cached : StartCache budget geometry source)
    (target : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last))) :
    (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached).track.initial.box.diagonalSq ≤
      (target.certificate target.parameterNonzero).apart.certificate.lowerSq / 16 :=
  budget.prepared_small_on_box geometry cached (target_inside leg.regular payment) target

/-- The computed strong request pays signed comparison with any actual owner in the retained source square. -/
theorem tolerance_le_pair_on_box (budget : OwnerBudget leg coarse limit)
    (_geometry : Geometry reading targetReading leg.regular payment)
    {point : Canonical} (inside : (box site parameter quarter first leg.regular).Contains point)
    (target : Owner ((Paths.polynomial parameter).eval point)) :
    (accuracy leg budget.floor limit).val.tolerance ≤
      (reading.pairRequest leg.regular (Reading.ownerDistance target)).tolerance := by
  have targetLower := Radial.Clearance.rootFloor_le_owner site parameter (Waist.direction quarter first)
    leg.regular leg.actual.data.bound inside target
  have selected : (accuracy leg budget.floor limit).val.tolerance ≤
      (Radial.Clearance.rootFloor site parameter / 64) * reading.traceSumFloor / 16 :=
    (accuracy_le_default leg budget.floor limit).trans
      ((Fraction.Order.Basic.min_le_right _ _).trans ((Fraction.Order.Basic.min_le_right _ _).trans
        (Fraction.Order.Basic.min_le_right _ _)))
  exact selected.trans (Fraction.Order.Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Order.Field.divide_mono targetLower (by decide +kernel))
      (reading.traceFloors_positive leg.regular).2.le) (by decide +kernel))

/-- The computed strong residual request pays signed comparison with this actual target owner. -/
theorem tolerance_le_pair (budget : OwnerBudget leg coarse limit)
    (_geometry : Geometry reading targetReading leg.regular payment)
    (target : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last))) :
    (accuracy leg budget.floor limit).val.tolerance ≤
      (reading.pairRequest leg.regular (Reading.ownerDistance target)).tolerance :=
  budget.tolerance_le_pair_on_box _geometry (target_inside leg.regular payment) target

/-- The actual finite chart-time payment is also valid for the computed signed owner-selection request. -/
theorem pair_paid (budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    (target : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last)))
    (paid : (first - last) ^ 2 < (leg.source.residualTimeRequest (accuracy leg budget.floor limit).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance) :
    (first - last) ^ 2 ≤ (reading.residualTimeRequest
      (reading.pairRequest leg.regular (Reading.ownerDistance target)) (leg.traceMovement coarse.bounds)
      (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance :=
  paid.le.trans (reading.residualTimeRequest_mono _ _ (budget.tolerance_le_pair geometry target)
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq))

end OwnerBudget

namespace OwnerMove

/-- The exact original source preparation cache with its complete production identity. -/
@[expose] def Preparation {leg : Leg site parameter quarter} {coarse : Leg.TraceBudget leg}
    (budget : OwnerBudget leg coarse limit)
    {first last : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
    {lastInside : FixedRootBoxPath.Inside last}
    {reading : Reading leg.actual first firstInside} {targetReading : Reading leg.actual last lastInside}
    {payment : (last - first) ^ 2 ≤ quarterRadius 1 7}
    (geometry : Geometry reading targetReading leg.regular payment)
    (source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))) : Type :=
  {retained : OwnerBudget.StartCache budget geometry source //
    retained = CachedSource.atStart
      (geometry.chord coarse.bounds coarse.bounds_eq) source (OwnerBudget.request leg.regular)}

/-- The original complete same-point join cache with its production identity. -/
@[expose] def Join {parameter : Canonical} (left right : Owner parameter)
    (agreement : NamedEquivalent
      (left.certificate left.parameterNonzero).value.name
      (right.certificate right.parameterNonzero).value.name) : Type :=
  {retained : OwnerJoin left right // retained = OwnerJoin.acquire left right agreement}

/-- The actual original paid target owner with its exact movement equation. -/
@[expose] def Target {sourceParameter targetParameter : Canonical} (source : Owner sourceParameter)
    (nonzero : targetParameter ≠ 0)
    (small : Norm.Basic.normSq (sourceParameter - targetParameter) <
      source.track.initial.clearance.bound) : Type :=
  {retained : Owner targetParameter // retained = source.advance
    (source := sourceParameter) (target := targetParameter) nonzero small}

namespace Target

/-- The exact original paid target refines the same supplied source's original box. -/
theorem refines {sourceParameter targetParameter : Canonical} {source : Owner sourceParameter}
    {nonzero : targetParameter ≠ 0}
    {small : Norm.Basic.normSq (sourceParameter - targetParameter) <
      source.track.initial.clearance.bound}
    (target : Target source nonzero small) : target.val.track.initial.box.Refines source.track.initial.box := by
  have equal := congrArg (fun retained : Owner targetParameter => retained.track.initial.box) target.property
  have completed := source.advance_initial_box_refines
    (source := sourceParameter) (target := targetParameter) nonzero small
  exact equal.symm ▸ completed

end Target

/-- The whole original acquired owner tail with its exact acquisition equation. -/
@[expose] def Tail {parameter : Canonical} (owner : Owner parameter) : Type :=
  {retained : OwnerTail owner // retained = OwnerTail.acquire owner}

/-- The two original square-residual comparisons at their actual supplied starts. -/
@[expose] def Residuals {positive : (0 : Fraction.Rational) < 2}
    {actual : Quarter site parameter 2 quarter positive} {first last : Fraction.Rational}
    {firstInside : FixedRootBoxPath.Inside first} {lastInside : FixedRootBoxPath.Inside last}
    (firstReading : Reading actual first firstInside) (lastReading : Reading actual last lastInside)
    (regular : parameter ≠ criticalValue site) (distance : AccuracyRequest) (firstStart lastStart : Nat) : Type :=
  {retained : Reading.PairResiduals firstReading lastReading regular distance firstStart lastStart //
    retained = Reading.PairResiduals.build firstReading lastReading regular distance firstStart lastStart}

/-- The exact original signed comparison cache with its complete production equation. -/
@[expose] def Compared {positive : (0 : Fraction.Rational) < 2}
    {actual : Quarter site parameter 2 quarter positive} {first last : Fraction.Rational}
    {firstInside : FixedRootBoxPath.Inside first} {lastInside : FixedRootBoxPath.Inside last}
    (firstReading : Reading actual first firstInside) (lastReading : Reading actual last lastInside)
    (regular : parameter ≠ criticalValue site)
    (source : Owner ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) positive).base))
    (target : Owner ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter last) positive).base))
    (sourceAgreement : NamedEquivalent (source.certificate source.parameterNonzero).value.name
      firstReading.lift.value.name)
    (refines : target.track.initial.box.Refines source.track.initial.box)
    (small : source.track.initial.box.diagonalSq ≤
      (target.certificate target.parameterNonzero).apart.certificate.lowerSq / 16)
    (movementScale : Fraction.Rational) (nonnegative : 0 ≤ movementScale)
    (movement : Norm.Basic.normSq ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) positive).base -
      (Paths.polynomial parameter).eval (point site parameter 2 (Waist.direction quarter last) positive).base) ≤
        movementScale * (first - last) ^ 2)
    (paid : (first - last) ^ 2 ≤ (firstReading.residualTimeRequest
      (firstReading.pairRequest regular (Reading.ownerDistance target)) movementScale nonnegative).tolerance)
    (firstStart lastStart : Nat)
    (residuals : Reading.PairResiduals firstReading lastReading regular
      (Reading.ownerDistance target) firstStart lastStart) :
    Type :=
  {retained : Reading.OwnerAgreement firstReading lastReading regular source target sourceAgreement residuals //
    retained = firstReading.ownerAgreementOfResiduals lastReading regular source target sourceAgreement refines small
      movementScale nonnegative movement paid firstStart lastStart residuals}

/-- The unchanged original moving link with its original tails, bounds and complete production equation. -/
@[expose] def Link {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {baseStart baseFinish oldFirst oldLast : Canonical}
    {left : Owner (polynomial.eval baseStart)} {right : Owner (polynomial.eval baseFinish)}
    (data : SquareRootTrace.EdgeData polynomial oldFirst oldLast baseStart baseFinish)
    (leftTail : OwnerTail left) (rightTail : OwnerTail right)
    (lower : Fraction.Rational) (positive : 0 < lower)
    (lowerBound : ∀ index : Nat,
      lower ≤ Norm.Basic.normSq ((OwnerTraceReadings.ownerApproximation left).sample index))
    (refines : right.track.initial.box.Refines left.track.initial.box)
    (diameter : left.track.initial.box.diagonalSq ≤ lower / 1024)
    (movement : data.movementBound ≤ lower ^ 2 / 1024) : Type :=
  {retained : OwnerLink polynomial baseStart baseFinish left right //
    retained = OwnerLink.ofRefiningBox (left := left) (right := right) data leftTail rightTail
      lower positive lowerBound refines diameter movement}

end OwnerMove

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval
  Fraction.mul Fraction.add Fraction.div

variable
  {leg : Leg site parameter quarter} {coarse : Leg.TraceBudget leg}
  (budget : OwnerBudget leg coarse limit)
  {first last : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
  {lastInside : FixedRootBoxPath.Inside last}
  {reading : Reading leg.actual first firstInside} {targetReading : Reading leg.actual last lastInside}
  {payment : (last - first) ^ 2 ≤ quarterRadius 1 7}

/-- The actual preparation, paid move, signed comparison and OwnerLink caches for one retained chart edge.

This structure retains the original operation values, not a second
continuation or comparison family. The genuine inherited source is prepared
once. That fixed prepared owner is used to create the actual target before
any residual comparison or later preparation. Every original factory identity
remains attached to its whole retained value.
-/
structure OwnerMove
    (geometry : Geometry reading targetReading leg.regular payment)
    {oldFirst oldLast : Canonical}
    (data : SquareRootTrace.EdgeData (Paths.polynomial parameter) oldFirst oldLast
      (coordinate site parameter 2 quarter (by decide +kernel) first)
      (coordinate site parameter 2 quarter (by decide +kernel) last))
    (paid : (first - last) ^ 2 < (leg.source.residualTimeRequest (OwnerBudget.accuracy leg budget.floor limit).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance)
    (dataPaid : data.movementBound ≤ Radial.Clearance.rootFloor site parameter ^ 2 / 1024)
    (source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first)))
    (sourceAgreement : NamedEquivalent
      (source.certificate source.parameterNonzero).value.name reading.lift.value.name) : Type where
  /-- The retained source preparation cache with its production identity. -/
  preparation : OwnerMove.Preparation budget geometry source
  /-- The retained same-point join cache between the inherited and prepared source owners. -/
  join : OwnerMove.Join source (CachedSource.startPrepared
    (start := coordinate site parameter 2 quarter (by decide +kernel) first)
    (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
    (mode := .region) (request := OwnerBudget.request leg.regular)
    (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
    preparation.val) (CachedSource.startAgreement
    (start := coordinate site parameter 2 quarter (by decide +kernel) first)
    (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
    (mode := .region) (request := OwnerBudget.request leg.regular)
    (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
    preparation.val)
  /-- The retained paid target owner with its exact movement equation. -/
  targetEntry : OwnerMove.Target
    (sourceParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))
    (targetParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last))
    (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      preparation.val) (OwnerBudget.target_nonzero geometry)
    (budget.move_small (source := source) geometry preparation.val
      (leg.source.residualTimeRequest_pays_lt (OwnerBudget.accuracy leg budget.floor limit).val
        (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
        (first - last) paid))
  /-- The retained target owner tail with its exact acquisition equation. -/
  tailEntry : OwnerMove.Tail targetEntry.val
  /-- The retained square-residual comparison caches at their zero starts. -/
  residualsEntry : OwnerMove.Residuals reading targetReading leg.regular (Reading.ownerDistance targetEntry.val) 0 0
  /-- The retained signed comparison cache with its complete production equation. -/
  compared : OwnerMove.Compared reading targetReading leg.regular
    (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      preparation.val) targetEntry.val
    ((CachedSource.startAgreement
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      preparation.val).symm.trans sourceAgreement)
    (OwnerMove.Target.refines
      (sourceParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (targetParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (nonzero := OwnerBudget.target_nonzero geometry)
      (small := budget.move_small (source := source) geometry preparation.val
        (leg.source.residualTimeRequest_pays_lt (OwnerBudget.accuracy leg budget.floor limit).val
          (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
          (first - last) paid))
      (source := (CachedSource.startPrepared
        (start := coordinate site parameter 2 quarter (by decide +kernel) first)
        (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
        (mode := .region) (request := OwnerBudget.request leg.regular)
        (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
        preparation.val)) targetEntry)
    (budget.prepared_small (source := source) geometry preparation.val targetEntry.val)
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
    (coarse.movement_endpoints first last) (budget.pair_paid geometry targetEntry.val paid) 0 0 residualsEntry.val
  /-- The retained moving OwnerLink consuming the stored tails and edge data. -/
  linkEntry : OwnerMove.Link
    (left := CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) preparation.val)
    (right := targetEntry.val) data join.val.rightTail tailEntry.val
    (Radial.Clearance.rootFloor site parameter)
    (Radial.Clearance.rootFloor_positive site parameter leg.regular)
    (Radial.Clearance.rootFloor_le_sample site parameter (Waist.direction quarter first)
      leg.regular leg.actual.data.bound (source_inside leg.regular) (CachedSource.startPrepared
        (start := coordinate site parameter 2 quarter (by decide +kernel) first)
        (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
        (mode := .region) (request := OwnerBudget.request leg.regular)
        (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
        preparation.val))
    (OwnerMove.Target.refines
      (sourceParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (targetParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (nonzero := OwnerBudget.target_nonzero geometry)
      (small := budget.move_small (source := source) geometry preparation.val
        (leg.source.residualTimeRequest_pays_lt (OwnerBudget.accuracy leg budget.floor limit).val
          (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
          (first - last) paid))
      (source := (CachedSource.startPrepared
        (start := coordinate site parameter 2 quarter (by decide +kernel) first)
        (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
        (mode := .region) (request := OwnerBudget.request leg.regular)
        (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
        preparation.val)) targetEntry)
    (budget.prepared_link_diameter (source := source) geometry preparation.val) dataPaid

end

namespace OwnerMove

variable {geometry : Geometry reading targetReading leg.regular payment} {oldFirst oldLast : Canonical}
  {data : SquareRootTrace.EdgeData (Paths.polynomial parameter) oldFirst oldLast
    (coordinate site parameter 2 quarter (by decide +kernel) first)
    (coordinate site parameter 2 quarter (by decide +kernel) last)}
  {dataPaid : data.movementBound ≤ Radial.Clearance.rootFloor site parameter ^ 2 / 1024}
  {source : Owner ((Paths.polynomial parameter).eval
    (coordinate site parameter 2 quarter (by decide +kernel) first))}
  {sourceAgreement : NamedEquivalent
    (source.certificate source.parameterNonzero).value.name reading.lift.value.name}

section

variable {budget : OwnerBudget leg coarse limit}
  {paid : (first - last) ^ 2 < (leg.source.residualTimeRequest (OwnerBudget.accuracy leg budget.floor limit).val
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance}

/-- Prepare and move the inherited owner once, retaining the actual target before constructing its signed comparison. -/
@[expose] def build (budget : OwnerBudget leg coarse limit)
    (geometry : Geometry reading targetReading leg.regular payment)
    (data : SquareRootTrace.EdgeData (Paths.polynomial parameter) oldFirst oldLast
      (coordinate site parameter 2 quarter (by decide +kernel) first)
      (coordinate site parameter 2 quarter (by decide +kernel) last))
    (paid : (first - last) ^ 2 < (leg.source.residualTimeRequest (OwnerBudget.accuracy leg budget.floor limit).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance)
    (dataPaid : data.movementBound ≤ Radial.Clearance.rootFloor site parameter ^ 2 / 1024)
    (source : Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first)))
    (sourceAgreement : NamedEquivalent
      (source.certificate source.parameterNonzero).value.name reading.lift.value.name) :
    OwnerMove budget geometry data paid dataPaid source sourceAgreement :=
  have movementPaid : leg.traceMovement coarse.bounds * (first - last) ^ 2 <
      (OwnerBudget.accuracy leg budget.floor limit).val.tolerance :=
    leg.source.residualTimeRequest_pays_lt (OwnerBudget.accuracy leg budget.floor limit).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
      (first - last) paid
  (fun cached : OwnerMove.Preparation budget geometry source =>
(fun joined : OwnerMove.Join source (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val) (CachedSource.startAgreement
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val) =>
(fun target : OwnerMove.Target
      (sourceParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (targetParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val) (OwnerBudget.target_nonzero geometry)
      (budget.move_small (source := source) geometry cached.val movementPaid) =>
(fun targetTail : OwnerMove.Tail target.val =>
(fun residuals : OwnerMove.Residuals reading targetReading leg.regular (Reading.ownerDistance target.val) 0 0 =>
(fun compared : OwnerMove.Compared reading targetReading leg.regular
      (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val) target.val
      ((CachedSource.startAgreement
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val).symm.trans sourceAgreement)
      (OwnerMove.Target.refines
      (sourceParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (targetParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (nonzero := OwnerBudget.target_nonzero geometry)
      (small := budget.move_small (source := source) geometry cached.val movementPaid)
      (source := (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val)) target)
      (budget.prepared_small (source := source) geometry cached.val target.val)
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
      (coarse.movement_endpoints first last) (budget.pair_paid geometry target.val paid) 0 0 residuals.val =>
(fun linked : OwnerMove.Link
        (left := CachedSource.startPrepared
          (start := coordinate site parameter 2 quarter (by decide +kernel) first)
          (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
          (mode := .region) (request := OwnerBudget.request leg.regular)
          (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) cached.val)
        (right := target.val) data joined.val.rightTail targetTail.val
        (Radial.Clearance.rootFloor site parameter)
        (Radial.Clearance.rootFloor_positive site parameter leg.regular)
        (Radial.Clearance.rootFloor_le_sample site parameter (Waist.direction quarter first)
          leg.regular leg.actual.data.bound (source_inside leg.regular) (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val))
        (OwnerMove.Target.refines
      (sourceParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (targetParameter := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (nonzero := OwnerBudget.target_nonzero geometry)
      (small := budget.move_small (source := source) geometry cached.val movementPaid)
      (source := (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val)) target)
        (budget.prepared_link_diameter (source := source) geometry cached.val) dataPaid =>
(show OwnerMove budget geometry data paid dataPaid source sourceAgreement from
  ⟨cached, joined, target, targetTail, residuals, compared, linked⟩))
  ⟨OwnerLink.ofRefiningBox
        (left := CachedSource.startPrepared
          (start := coordinate site parameter 2 quarter (by decide +kernel) first)
          (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
          (mode := .region) (request := OwnerBudget.request leg.regular)
          (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) cached.val)
        (right := target.val) data joined.val.rightTail targetTail.val (Radial.Clearance.rootFloor site parameter)
    (Radial.Clearance.rootFloor_positive site parameter leg.regular)
    (Radial.Clearance.rootFloor_le_sample site parameter (Waist.direction quarter first)
      leg.regular leg.actual.data.bound (source_inside leg.regular) (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val)) (OwnerMove.Target.refines
    (sourceParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))
    (targetParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last))
    (source := (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val)) (nonzero := OwnerBudget.target_nonzero geometry)
    (small := budget.move_small (source := source) geometry cached.val movementPaid) target)
    (budget.prepared_link_diameter (source := source) geometry cached.val) dataPaid, rfl⟩)
  ⟨reading.ownerAgreementOfResiduals targetReading leg.regular (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val) target.val
    ((CachedSource.startAgreement
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val).symm.trans sourceAgreement) (OwnerMove.Target.refines
    (sourceParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))
    (targetParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last))
    (source := (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val)) (nonzero := OwnerBudget.target_nonzero geometry)
    (small := budget.move_small (source := source) geometry cached.val movementPaid) target)
    (budget.prepared_small (source := source) geometry cached.val target.val)
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
    (coarse.movement_endpoints first last) (budget.pair_paid geometry target.val paid) 0 0 residuals.val, rfl⟩)
  ⟨Reading.PairResiduals.build reading targetReading leg.regular (Reading.ownerDistance target.val) 0 0, rfl⟩)
  ⟨OwnerTail.acquire target.val, rfl⟩)
  ⟨(CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val).advance
      (source := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (target := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (OwnerBudget.target_nonzero geometry)
      (budget.move_small (source := source) geometry cached.val movementPaid), rfl⟩)
  ⟨OwnerJoin.acquire source (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val) (CachedSource.startAgreement
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      cached.val), rfl⟩)
  ⟨CachedSource.atStart (geometry.chord coarse.bounds coarse.bounds_eq) source
    (OwnerBudget.request leg.regular), rfl⟩

/-- Read the actual complete original source preparation without running its producer again. -/
@[expose] def cached (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    OwnerBudget.StartCache budget geometry source := move.preparation.val

/-- Read the same cached prepared source at its original geometric point without preparing another owner.

Only the exact starting-point equality transports the complete original
prepared owner. Its track, observations and numerical channel stay attached
to the existing source cache.
-/
@[expose] def prepared (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first)) :=
  CachedSource.startPrepared
    (start := coordinate site parameter 2 quarter (by decide +kernel) first)
    (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
    (mode := .region) (request := OwnerBudget.request leg.regular)
    (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) move.cached

/-- The displayed prepared source is the entire same retained cache with only its radicand index transported. -/
theorem prepared_heq (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    HEq move.prepared move.cached.preparedOwner := CachedSource.startPrepared_heq _

/-- The same prepared owner retains its initial box after parameter transport. -/
private theorem cached_prepared_box
    {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish .region}
    {owner : Owner (polynomial.eval start)} {request : StepRequest}
    (cached : CachedSource.Start segment owner request) :
    (CachedSource.startPrepared cached).track.initial.box =
      cached.preparedOwner.track.initial.box :=
  Transport.castOwnerParameter_initial_box (congrArg polynomial.eval segment.pointAt_zero) cached.preparedOwner

/-- The same prepared owner retains its certified bound after parameter transport. -/
private theorem cached_prepared_clearance_bound
    {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish .region}
    {owner : Owner (polynomial.eval start)} {request : StepRequest}
    (cached : CachedSource.Start segment owner request) :
    (CachedSource.startPrepared cached).track.initial.clearance.bound =
      cached.preparedOwner.track.initial.clearance.bound :=
  Transport.castOwnerParameter_clearance_bound (congrArg polynomial.eval segment.pointAt_zero) cached.preparedOwner

attribute [local irreducible] coordinate Paths.polynomial in
include sourceAgreement in
/-- Parameter transport preserves the original prepared source's complete initial root box. -/
theorem prepared_box (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    move.prepared.track.initial.box = move.cached.preparedOwner.track.initial.box :=
  cached_prepared_box
    (start := coordinate site parameter 2 quarter (by decide +kernel) first)
    (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
    (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
    (request := OwnerBudget.request leg.regular) move.cached

attribute [local irreducible] coordinate Paths.polynomial in
include sourceAgreement in
/-- Parameter transport preserves the actual retained initial clearance bound. -/
private theorem prepared_clearance_bound
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    move.prepared.track.initial.clearance.bound = move.cached.preparedOwner.track.initial.clearance.bound :=
  cached_prepared_clearance_bound
    (start := coordinate site parameter 2 quarter (by decide +kernel) first)
    (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
    (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
    (request := OwnerBudget.request leg.regular) move.cached

/-- Read the actual complete original same-point join retaining both inherited and prepared source owners. -/
@[expose] def joined (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    OwnerJoin source (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      move.cached) := move.join.val

/-- Read the very target created by the original paid move, preserving its actual track and fixed source box. -/
@[expose] def target (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    Owner ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last)) := move.targetEntry.val

/-- The complete target owner is the original advance on this retained cache and actual computed payment. -/
theorem target_eq (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    move.target = (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      move.cached).advance
      (source := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) first))
      (target := (Paths.polynomial parameter).eval
        (coordinate site parameter 2 quarter (by decide +kernel) last))
      (OwnerBudget.target_nonzero geometry)
      (budget.move_small (source := source) geometry move.cached
        (leg.source.residualTimeRequest_pays_lt (OwnerBudget.accuracy leg budget.floor limit).val
          (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
          (first - last) paid)) :=
  move.targetEntry.property

/-- Read the same target tail acquired once on the actual moved owner. -/
@[expose] def targetTail (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    OwnerTail move.target := move.tailEntry.val

/-- Read both actual square-residual comparison caches attached to their original requested starts. -/
@[expose] def residuals (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    Reading.PairResiduals reading targetReading leg.regular (Reading.ownerDistance move.target) 0 0 :=
  move.residualsEntry.val

/-- The actual moved owner agrees with the retained target product through the computed signed comparison. -/
@[expose] def agrees (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    NamedEquivalent (move.target.certificate move.target.parameterNonzero).value.name
      targetReading.lift.value.name :=
  Reading.OwnerAgreement.agrees reading targetReading leg.regular (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) move.cached) move.target
    ((CachedSource.startAgreement
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) move.cached).symm.trans
      sourceAgreement) move.residuals move.compared.val

/-- Read the original moving link consuming the identical source/target tails and retained EdgeData. -/
@[expose] def link (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    OwnerLink (Paths.polynomial parameter)
      (coordinate site parameter 2 quarter (by decide +kernel) first)
      (coordinate site parameter 2 quarter (by decide +kernel) last) (CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source)
      move.cached) move.target :=
  move.linkEntry.val

/-- The actual inherited source, preparation join and paid moving link assemble the original OwnerPath. -/
@[expose] def path (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    OwnerPath (Paths.polynomial parameter)
      (coordinate site parameter 2 quarter (by decide +kernel) first) source
      (coordinate site parameter 2 quarter (by decide +kernel) last) move.target :=
  .cons (OwnerLink.stationary _ _ move.joined) (.cons move.link (.nil _ move.target))

/-- Compare the spatial cover finish with the same affine target through its original prepared-source join.

Both paths consume the same geometry and inherited source. The stored Leg
budget pays every spatial vertex internally; its original endpoint bound
pays the actual affine link. The comparison reuses the existing prepared
source join, not a new source attachment or a presumed target agreement.
-/
@[expose] def spatialAgreement (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    (covered : Covered geometry source) :
    Gaussian.Equivalence.Equivalent (ownerApproximation covered.finishOwner) (ownerApproximation move.target) := by
  have movementPaid : leg.traceMovement coarse.bounds * (first - last) ^ 2 ≤
      Radial.Clearance.rootFloor site parameter ^ 2 / 1024 :=
    (leg.source.residualTimeRequest_pays_lt (OwnerBudget.accuracy leg budget.floor limit).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
      (first - last) paid).le.trans budget.tolerance_le_root
  apply OwnerPath.approximationEquivalent covered.trace
    (.cons move.link (.nil _ move.target)) move.joined
    (Radial.Clearance.rootFloor site parameter) (Radial.Clearance.rootFloor_positive site parameter leg.regular)
  · intro index
    have bound := Radial.Clearance.rootFloor_le_sample site parameter (Waist.direction quarter first)
      leg.regular leg.actual.data.bound (source_inside leg.regular) source index
    rewrite [Norm.Basic.normSq_eq_canonical] at bound
    exact bound
  · intro value member
    have bound := covered.trace_movement leg coarse value member
    rewrite [Norm.Basic.normSq_eq_canonical] at bound
    have reverse : normSq
        ((Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first) -
          (Paths.polynomial parameter).eval value) = normSq
        ((Paths.polynomial parameter).eval value -
          (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first)) := by
      rewrite [show (Paths.polynomial parameter).eval
          (coordinate site parameter 2 quarter (by decide +kernel) first) - (Paths.polynomial parameter).eval value =
        -((Paths.polynomial parameter).eval value - (Paths.polynomial parameter).eval
          (coordinate site parameter 2 quarter (by decide +kernel) first)) by ring1,
        Basic.Canonical.normSq_neg]
      rfl
    rewrite [reverse]
    exact bound.trans movementPaid
  · intro value member
    change value ∈ [coordinate site parameter 2 quarter (by decide +kernel) last] at member
    cases member with
    | head =>
        have bound := coarse.movement_endpoints first last
        rewrite [Norm.Basic.normSq_eq_canonical] at bound
        exact bound.trans movementPaid
    | tail _ absent => cases absent

/-- Retain the actual spatial terminal tail and original affine target tail in their computed same-point owner join.

The spatial tail is projected from the original cached OwnerLinks, with the
same inherited tail in the empty branch. Both original owners and all paid
comparison indices remain in the original OwnerJoin; neither is replaced.
-/
@[expose] def spatialJoin (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    (covered : Covered geometry source) : OwnerJoin covered.finishOwner move.target :=
  OwnerJoin.ofApproximationTails (covered.trace.terminalTail move.joined.leftTail) move.targetTail
    (move.spatialAgreement covered)

/-- Prepend the actual spatial block and internally computed same-point join to the retained affine-target tail.

The original covered preparation is built once on the inherited source.
Its real terminal owner is retained by the block, and the complete original
join transfers the tail to the very same affine target already stored in
the supplied OwnerMove. No successful join is a caller argument.
-/
@[expose] def prependSpatial (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    {finish : Canonical} {target : Owner ((Paths.polynomial parameter).eval finish)}
    (tail : CoveredTracedPath.Blocks (Paths.polynomial parameter)
      (coordinate site parameter 2 quarter (by decide +kernel) last) move.target finish target) :
    CoveredTracedPath.Blocks (Paths.polynomial parameter)
      (coordinate site parameter 2 quarter (by decide +kernel) first) source finish target :=
  let covered := Covered.build geometry source
  let joined := move.spatialJoin covered
  .cons covered.block (.handoff ⟨move.target, joined⟩ tail)

/-- One internally compared spatial block contributes one geometric block with its separate retained join payment. -/
theorem prependSpatial_length (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    {finish : Canonical} {target : Owner ((Paths.polynomial parameter).eval finish)}
    (tail : CoveredTracedPath.Blocks (Paths.polynomial parameter)
      (coordinate site parameter 2 quarter (by decide +kernel) last) move.target finish target) :
    (move.prependSpatial tail).length = tail.length + 1 := by
  unfold prependSpatial
  rewrite (config := {transparency := .default})
    [CoveredTracedPath.Blocks.length_cons, CoveredTracedPath.Blocks.length_handoff]
  rfl

end

section Primitive

open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods (Bounds)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Geometry.Rational (Box)

variable {clearance : OwnerBudget.SourceClearance leg}
  (bounds : OwnerBudget.PrimitiveBounds leg coarse clearance)
  {budget : OwnerBudget leg coarse (some bounds.timeRequest)}
  {paid : (first - last) ^ 2 < (leg.source.residualTimeRequest
    (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance}

/-- The original uniform primitive seed on this same move's retained fixed prepared source.

The whole source CachedSource and actual target remain in the supplied
OwnerMove. This exact type view changes no root parent or index; the shared
numerical bounds are retargeted to its actual original chord.
-/
@[expose] def PrimitiveSeed
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) : Type :=
  Bounds.PreparedSeed (bounds.chord geometry) 0 (by decide +kernel) move.cached.preparedOwner

/-- Acquire one original uniform seed from the same actual fixed prepared source after its target was created. -/
@[expose] def primitiveSeed
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) : PrimitiveSeed bounds move :=
  Bounds.PreparedSeed.acquire (bounds.chord geometry) 0 (by decide +kernel) move.cached.preparedOwner

attribute [local irreducible] coordinate Paths.polynomial in
include sourceAgreement in
/-- The actual moved target refines that very same retained source cache before primitive reconditioning. -/
theorem primitiveTarget_refines
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    move.target.track.initial.box.Refines move.cached.preparedOwner.track.initial.box := by
  have movementPaid : leg.traceMovement coarse.bounds * (first - last) ^ 2 <
      (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val.tolerance :=
    leg.source.residualTimeRequest_pays_lt
      (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq) _ paid
  have retained := Target.refines
    (sourceParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first))
    (targetParameter := (Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) last))
    (source := CachedSource.startPrepared
      (start := coordinate site parameter 2 quarter (by decide +kernel) first)
      (finish := coordinate site parameter 2 quarter (by decide +kernel) last)
      (mode := .region) (request := OwnerBudget.request leg.regular)
      (segment := geometry.chord coarse.bounds coarse.bounds_eq) (owner := source) move.cached)
    (nonzero := OwnerBudget.target_nonzero geometry)
    (small := budget.move_small (source := source) geometry move.cached movementPaid) move.targetEntry
  have original : move.target.track.initial.box.Refines move.prepared.track.initial.box := retained
  exact move.prepared_box ▸ original

attribute [local irreducible] coordinate Paths.polynomial in
include sourceAgreement in
/-- The same original paid movement fits the retained source cache used by the shared primitive seed. -/
theorem primitiveTarget_small
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    Norm.Basic.normSq ((Paths.polynomial parameter).eval
        ((geometry.chord coarse.bounds coarse.bounds_eq).pointAt 0) -
      (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) last)) <
      move.cached.preparedOwner.track.initial.clearance.bound := by
  have movementPaid : leg.traceMovement coarse.bounds * (first - last) ^ 2 <
      (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val.tolerance :=
    leg.source.residualTimeRequest_pays_lt
      (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq) _ paid
  have retained := budget.move_small (source := source) geometry move.cached movementPaid
  have atPrepared : Norm.Basic.normSq ((Paths.polynomial parameter).eval
      (coordinate site parameter 2 quarter (by decide +kernel) first) -
      (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) last)) <
      move.prepared.track.initial.clearance.bound := retained
  have original := atPrepared.trans_le move.prepared_clearance_bound.le
  exact Eq.mpr (congrArg (fun start : Canonical =>
    Norm.Basic.normSq ((Paths.polynomial parameter).eval start -
      (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) last)) <
        move.cached.preparedOwner.track.initial.clearance.bound)
    (geometry.chord coarse.bounds coarse.bounds_eq).pointAt_zero) original

/-- The retained cap pays the actual intrinsic quarter displacement scale on this move. -/
theorem primitiveBase_paid
    (_move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) :
    ((25 / 4) * Norm.Basic.normSq (halfGap site parameter)) * (first - last) ^ 2 < bounds.radius ^ 2 := by
  have requestBound := leg.source.residualTimeRequest_le
    (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
  have paidCap := paid.trans_le
    (requestBound.trans (OwnerBudget.accuracy_le_limit leg budget.floor bounds.timeRequest))
  exact leg.source.residualTimeRequest_pays_lt bounds.radiusRequest
    ((25 / 4) * Norm.Basic.normSq (halfGap site parameter))
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Norm.Basic.normSq_nonneg _)) _ paidCap

/-- Every paid intrinsic quarter displacement lies in the same retained seed neighborhood.

The supplied scalar inequality bounds only the actual time displacement.
The same cap, quarter coordinate bound and uniform-box refinement construct
the domain certificate without another preparation or owner selection.
-/
theorem primitivePoint_inside
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    (seed : PrimitiveSeed bounds move) (count : Nat) (time : Fraction.Rational)
    (within : (time - first) ^ 2 ≤ (first - last) ^ 2) :
    (seed.neighborhood count).box.Contains (coordinate site parameter 2 quarter (by decide +kernel) time) := by
  have distance := quarter_base_distance_le site parameter 2 quarter (by decide +kernel)
    leg.actual.data.lower leg.actual.data.upper time first
  have inRadius : Norm.Basic.normSq
      (coordinate site parameter 2 quarter (by decide +kernel) time -
        (geometry.chord coarse.bounds coarse.bounds_eq).pointAt 0) ≤
      (bounds.chord geometry).radius ^ 2 := by
    rewrite [(geometry.chord coarse.bounds coarse.bounds_eq).pointAt_zero, bounds.chord_radius geometry]
    exact (distance.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct within
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Norm.Basic.normSq_nonneg _)))).trans
      (primitiveBase_paid bounds move).le
  exact (seed.uniformBox_refines count).contains
    (Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
      (bounds.chord geometry).radius_positive.le inRadius)

/-- The cap and stored payment put the actual target in the same retained seed neighborhood. -/
theorem primitiveTarget_inside
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    (seed : PrimitiveSeed bounds move) (count : Nat) :
    (seed.neighborhood count).box.Contains (coordinate site parameter 2 quarter (by decide +kernel) last) := by
  apply primitivePoint_inside bounds move seed count last
  have same : (last - first) ^ 2 = (first - last) ^ 2 := by ring1
  exact same.le

/-- Compare the actual stored target with a retained point of the same shared primitive seed on its signed sheet.

The original common-source comparison consumes the actual target refinement
and stored movement. Its neighborhood containment is derived from the same
positive cap rather than supplied as a successful comparison or coverage.
-/
@[expose] def primitiveTarget_equivalent
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    (seed : PrimitiveSeed bounds move) (count : Nat)
    (sample : ContinuedNeighborhood.Point (seed.neighborhood count)
      (coordinate site parameter 2 quarter (by decide +kernel) last)) :
    NamedEquivalent (move.target.certificate move.target.parameterNonzero).value.name
      sample.certificate.value.name := by
  have small := primitiveTarget_small bounds move
  rewrite [Norm.Basic.normSq_eq_canonical] at small
  exact UniformPrimitiveSheetCompatibility.Bounds.PreparedSeed.pointEquivalent seed count
    (primitiveTarget_inside bounds move seed count) move.target
    (primitiveTarget_refines bounds move) small sample

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  primitiveSeed
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval
  Fraction.mul Fraction.add Fraction.div

/-- The retained actual move and its once-built original seed, neighborhood, target point and signed root link.

This structure retains the complete supplied OwnerMove and original cache
values. Their full factory equations preserve source attachment and numerical
channel identity without introducing a second root or comparison record
family.
-/
structure PrimitiveTarget
    (original : OwnerMove budget geometry data paid dataPaid source sourceAgreement) (count : Nat) : Type where
  /-- The complete original paid move retained with its actual shared primitive values. -/
  move : OwnerMove budget geometry data paid dataPaid source sourceAgreement
  /-- The retained move is the entire supplied original value, including its target and source caches. -/
  move_eq : move = original
  /-- The original prepared primitive seed on the actual stored move's fixed source cache. -/
  seed : PrimitiveSeed bounds move
  /-- The stored seed is the complete original seed factory result on this same actual move. -/
  seed_eq : seed = primitiveSeed bounds move
  /-- The original continued neighborhood stored once beside its same seed. -/
  patch : ContinuedNeighborhood (Paths.polynomial parameter) count
  /-- The whole retained neighborhood is the original same-seed neighborhood at this refinement index. -/
  patch_eq : patch = seed.neighborhood count
  /-- The actual stored target Point without acquiring another owner or observation. -/
  sample : ContinuedNeighborhood.Point patch
    (coordinate site parameter 2 quarter (by decide +kernel) last)
  /-- The same retained signed relation from the original moved target to the original patch Point. -/
  equivalent : NamedEquivalent
    (move.target.certificate move.target.parameterNonzero).value.name sample.certificate.value.name

end

/-- Build and retain each original shared primitive value once on the supplied actual paid move. -/
@[expose] def primitiveTarget
    (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) (count : Nat) :
    PrimitiveTarget bounds move count :=
  let segment := geometry.chord coarse.bounds coarse.bounds_eq
  let common := bounds.chord geometry
  let seed : PrimitiveSeed bounds move :=
    Bounds.PreparedSeed.acquire (segment := segment) common 0 (by decide +kernel) move.cached.preparedOwner
  let patch : ContinuedNeighborhood (Paths.polynomial parameter) count :=
    Bounds.PreparedSeed.neighborhood (segment := segment) (bounds := common) seed count
  let sample : ContinuedNeighborhood.Point patch
      (coordinate site parameter 2 quarter (by decide +kernel) last) :=
    ContinuedNeighborhood.Point.acquire patch _ (primitiveTarget_inside bounds move seed count)
  let equivalent := primitiveTarget_equivalent bounds move seed count sample
  ⟨move, rfl, seed, rfl, patch, rfl, sample, equivalent⟩

namespace PrimitiveTarget

variable {original : OwnerMove budget geometry data paid dataPaid source sourceAgreement} {count : Nat}

/-- Link the supplied original scalar target Reading to the same stored primitive Point and actual target move.

Both computed relations are read from the actual retained cache. The target
owner, scalar Reading, primitive sample and their numerical names stay
unchanged when this relation is requested at a later accuracy.
-/
@[expose] def readingEquivalent (cached : PrimitiveTarget bounds original count) :
    NamedEquivalent targetReading.lift.value.name cached.sample.certificate.value.name :=
  cached.move.agrees.symm.trans cached.equivalent

/-- The actual original quarter source belongs to the same stored primitive patch.

Only the retained whole patch equality and the original exact center law are
used. This coverage proof does not enlarge the inverse-root model's domain.
-/
theorem source_inside (cached : PrimitiveTarget bounds original count) :
    cached.patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) first) := by
  have retained := (cached.seed.neighborhood count).center_inside
  have centered := (cached.seed.neighborhood_center count).trans
    (geometry.chord coarse.bounds coarse.bounds_eq).pointAt_zero
  have covered := Eq.mp (congrArg (fun center : Canonical =>
    (cached.seed.neighborhood count).box.Contains center) centered) retained
  exact Eq.mpr (congrArg (fun patch : ContinuedNeighborhood (Paths.polynomial parameter) count =>
    patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) first)) cached.patch_eq) covered

/-- The same stored primitive patch contains the actual paid target from the original capped move. -/
theorem target_inside (cached : PrimitiveTarget bounds original count) :
    cached.patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) last) :=
  Eq.mpr (congrArg (fun patch : ContinuedNeighborhood (Paths.polynomial parameter) count =>
    patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) last)) cached.patch_eq)
    (primitiveTarget_inside bounds cached.move cached.seed count)

/-- The actual original spatial route lies in the same stored common primitive patch as the paid curve interval.

The cap puts both original endpoints in this retained box. Its coordinate
hull then contains the complete computed spatial route, including stationary
branches; no successful overlap or enlarged approximation domain is assumed.
-/
theorem spatial_path_inside (cached : PrimitiveTarget bounds original count) :
    Polynomial.Geometry.ClearPath.InBox cached.patch.box geometry.route.path := by
  have firstRefines : (Box.Point.pointBox
      (coordinate site parameter 2 quarter (by decide +kernel) first)).Refines cached.patch.box :=
    cached.source_inside
  have lastRefines : (Box.Point.pointBox
      (coordinate site parameter 2 quarter (by decide +kernel) last)).Refines cached.patch.box :=
    cached.target_inside
  exact Polynomial.Geometry.ClearPath.InBox.mono (Box.Hull.refines firstRefines lastRefines) geometry.route_inBox

/-- The squared displacement of an interior chart time fits the actual retained endpoint payment. -/
theorem curve_width (_cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    (between : first ≤ time ∧ time ≤ last) : (time - first) ^ 2 ≤ (first - last) ^ 2 := by
  have retained := Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct between.1)
    (Arithmetic.sub_le_sub_right_direct between.2 first) 2
  have signedWidth : (last - first) ^ 2 = (first - last) ^ 2 := by ring1
  exact retained.trans_eq signedWidth

/-- Every actual intermediate quarter point belongs to the identical retained common primitive patch.

The interval endpoints are those of the stored move. Its original positive
cap supplies containment through the same seed and full patch equality;
no independently successful coverage is an input.
-/
theorem curve_inside (cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    (between : first ≤ time ∧ time ≤ last) :
    cached.patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) time) :=
  Eq.mpr (congrArg (fun patch : ContinuedNeighborhood (Paths.polynomial parameter) count =>
    patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) time)) cached.patch_eq)
    (primitivePoint_inside bounds cached.move cached.seed count time (curve_width bounds cached time between))

/-- The actual retained region-clearance certifies nonvanishing at the given intermediate quarter coordinate. -/
theorem curve_nonzero (_cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    (between : first ≤ time ∧ time ≤ last) :
    (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) time) ≠ 0 :=
  geometry.clearance.eval_ne_zero (interval_inside leg.regular payment time between)

/-- The actual intermediate time consumes no more of the retained residual request than the original moved endpoint. -/
theorem curve_paid (cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    (between : first ≤ time ∧ time ≤ last) :
    (first - time) ^ 2 < (leg.source.residualTimeRequest
      (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
      (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance := by
  have signedWidth : (first - time) ^ 2 = (time - first) ^ 2 := by ring1
  rewrite [signedWidth]
  exact (curve_width bounds cached time between).trans_lt paid

/-- Retain the original seed owner as the source Point of the same stored primitive neighborhood.

Only the exact neighborhood and spatial-point equalities transport the
original Point. Its owner is the existing aligned seed owner; no advance,
root acquisition or neighborhood factory is called again.
-/
@[expose] def sourceSample (cached : PrimitiveTarget bounds original count) :
    ContinuedNeighborhood.Point cached.patch
      (coordinate site parameter 2 quarter (by decide +kernel) first) :=
  let sample : ContinuedNeighborhood.Point (cached.seed.neighborhood count)
      ((geometry.chord coarse.bounds coarse.bounds_eq).pointAt 0) :=
    ContinuedNeighborhood.Point.ofOwner cached.seed.aligned.seed.owner (by
      rewrite [cached.seed.neighborhood_owner count]
      exact Box.refines_refl _)
  ContinuedNeighborhood.Point.castPoint
    (geometry.chord coarse.bounds coarse.bounds_eq).pointAt_zero.symm
    (ContinuedNeighborhood.Point.castPatch cached.patch_eq sample)

/-- Compare the actual original scalar source with a supplied Point of that same retained primitive patch.

The original stored OwnerJoin supplies the all-accuracy inherited-to-prepared
link. The existing sheet procedure compares the literal prepared owner with
the actual Point, using zero base movement and the stored patch equality.
Neither original source preparation nor the seed preparation is reconstructed.
-/
@[expose] def sourceEquivalent (cached : PrimitiveTarget bounds original count)
    (sample : ContinuedNeighborhood.Point cached.patch
      (coordinate site parameter 2 quarter (by decide +kernel) first)) :
    NamedEquivalent reading.lift.value.name sample.certificate.value.name := by
  have refines : cached.move.prepared.track.initial.box.Refines cached.move.cached.preparedOwner.track.initial.box := by
    exact Eq.mpr (congrArg (fun box : Box =>
      box.Refines cached.move.cached.preparedOwner.track.initial.box) (OwnerMove.prepared_box cached.move))
      (Box.refines_refl _)
  have inside : (cached.seed.neighborhood count).box.Contains
      (coordinate site parameter 2 quarter (by decide +kernel) first) := by
    exact Eq.mp (congrArg (fun patch : ContinuedNeighborhood (Paths.polynomial parameter) count =>
      patch.box.Contains (coordinate site parameter 2 quarter (by decide +kernel) first)) cached.patch_eq)
      cached.source_inside
  have small : normSq ((Paths.polynomial parameter).eval
      ((geometry.chord coarse.bounds coarse.bounds_eq).pointAt 0) -
      (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first)) <
      cached.move.cached.preparedOwner.track.initial.clearance.bound := by
    have zero : (Paths.polynomial parameter).eval
        ((geometry.chord coarse.bounds coarse.bounds_eq).pointAt 0) -
        (Paths.polynomial parameter).eval (coordinate site parameter 2 quarter (by decide +kernel) first) = 0 := by
      rewrite [(geometry.chord coarse.bounds coarse.bounds_eq).pointAt_zero]
      ring1
    rewrite [zero, Basic.Canonical.normSq_zero]
    exact cached.move.cached.preparedOwner.track.initial.clearance.positive
  let viewed := ContinuedNeighborhood.Point.castPatch cached.patch_eq.symm sample
  let compared := UniformPrimitiveSheetCompatibility.Bounds.PreparedSeed.pointEquivalent cached.seed count
    inside cached.move.prepared refines small viewed
  let sourceLink : NamedEquivalent reading.lift.value.name
      (cached.move.prepared.certificate cached.move.prepared.parameterNonzero).value.name :=
    sourceAgreement.symm.trans cached.move.joined.equivalent
  exact sourceLink.trans (NamedEquivalent.transport rfl
    (ContinuedNeighborhood.Point.castPatch_name cached.patch_eq.symm sample) compared)

/-- Build the source Point once and retain its computed original scalar-sheet relation beside it.

The supplied primitive target cache remains the parent of the same patch
and seed. Both actual endpoint Points therefore belong to one original
inverse-root neighborhood, with independently retained original scalar links.
-/
@[expose] def sourcePoint (cached : PrimitiveTarget bounds original count) :
    Σ sample : ContinuedNeighborhood.Point cached.patch
        (coordinate site parameter 2 quarter (by decide +kernel) first),
      NamedEquivalent reading.lift.value.name sample.certificate.value.name :=
  let sample := sourceSample bounds cached
  let related := sourceEquivalent bounds cached sample
  ⟨sample, related⟩

/-- The original source Point and its retained scalar-sheet relation on this same primitive patch. -/
@[expose] def SourcePoint (cached : PrimitiveTarget bounds original count) : Type :=
  Σ sample : ContinuedNeighborhood.Point cached.patch
      (coordinate site parameter 2 quarter (by decide +kernel) first),
    NamedEquivalent reading.lift.value.name sample.certificate.value.name

/-- The actual raw source-to-seed comparison at the same retained source reading's relative target. -/
@[expose] def SourceComparison (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) (reference : OwnerTail.Reading cached.move.joined.leftTail) : Type :=
  Gaussian.Equivalence.Comparison (ownerApproximation source) (ownerApproximation sourcePoint.1.owner)
    cached.move.joined.comparison.leftIndex 0 (reference.norm / 1024)

/-- Compare the actual supplied source Point with its original source owner using the stored signed relation.

Both original owners and the source Point remain inputs. The existing
raw-name conversion consumes the retained scalar-sheet relation; it does
not rebuild a source preparation, common seed, Point or isolation owner.
-/
@[expose] def sourceComparison (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) (reference : OwnerTail.Reading cached.move.joined.leftTail) :
    SourceComparison bounds cached sourcePoint reference := by
  let related := sourceAgreement.trans sourcePoint.2
  let raw := SquareRootTrackEquivalence.approximationEquivalent_of_rootEquivalent
    source.parameterNonzero source.track sourcePoint.1.owner.track related
  exact raw.compare cached.move.joined.comparison.leftIndex 0 (reference.norm / 1024)
    (Fraction.Order.Field.div_pos_direct
      (cached.move.joined.leftTail.lower_positive.trans_le reference.lower) (by decide +kernel))

section SourceScalarCell

open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Polynomial.Dense.Power (OddPowers)

namespace SourcePoint

/-- The exact retained source Point reindexed at an equal original chart time.

The subtype keeps the complete original Point.castPoint equation. Its
actual Point is the same original owner/cache, not an independently chosen
root at a matching coordinate.
-/
@[expose] def At (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (time : Fraction.Rational) (sameTime : time = first) : Type :=
  {actual : ContinuedNeighborhood.Point cached.patch
      (coordinate site parameter 2 quarter (by decide +kernel) time) //
    actual = ContinuedNeighborhood.Point.castPoint (patch := cached.patch)
      (congrArg (fun time => coordinate site parameter 2 quarter (by decide +kernel) time) sameTime) sourcePoint.1}

/-- Reindex the same whole cached source Point once, retaining its exact original factory equation. -/
def atTime (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (time : Fraction.Rational) (sameTime : time = first) : At bounds cached sourcePoint time sameTime :=
  ⟨ContinuedNeighborhood.Point.castPoint (patch := cached.patch)
    (congrArg (fun time => coordinate site parameter 2 quarter (by decide +kernel) time) sameTime) sourcePoint.1, rfl⟩

/-- Exact source-time reindexing retains the entire original Point, including its nominal owner and cached norm. -/
theorem atTime_heq (cached : PrimitiveTarget bounds original count) (sourcePoint : SourcePoint bounds cached)
    (time : Fraction.Rational) (sameTime : time = first) :
    HEq (atTime bounds cached sourcePoint time sameTime).val sourcePoint.1 := by
  cases sameTime
  rfl

end SourcePoint

/-- The original operational name relation from an actual scalar Reading to this exact retained source Point.

This ordinary type is exactly the existing NamedEquivalent object on the
supplied original owners. It compacts the source-parent projection type;
no Point, name, preparation or independent comparison is constructed.
-/
private def SourceReadingAgreement (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) {time : Fraction.Rational}
    {scalarInside : FixedRootBoxPath.Inside time} (scalarReading : Reading leg.actual time scalarInside) : Type :=
  NamedEquivalent scalarReading.lift.value.name sourcePoint.1.certificate.value.name

/-- Link another actual scalar reading of the same source time to the identical retained source Point.

The original prepared-quarter query equations identify the exact complete
numerical channel at that time. Only exact time equality reindexes the
original Point; its cached owner and already retained signed relation stay
unchanged, without any root comparison or source preparation.
-/
private def sourceReadingEquivalent (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) {span : Interval.Bounds}
    {scalarInside : FixedRootBoxPath.Inside span.lower}
    (scalarReading : Reading leg.actual span.lower scalarInside) (sameTime : span.lower = first) :
    SourceReadingAgreement bounds cached sourcePoint scalarReading := by
  cases sameTime
  have sameChannel := congrArg (fun channel : Gaussian.Name.Coherent.CoherentNamed => channel.name)
    (scalarReading.value_eq_other reading)
  exact NamedEquivalent.transport sameChannel.symm rfl sourcePoint.2

/-- Request the actual scalar coefficient on this retained primitive parent's genuine source endpoint.

The supplied source Point and scalar cell are completed original caches.
The original same-time query equations derive their signed link internally;
original source containment supplies the actual common-model domain. The
shared cell procedure requests and retains the same root/readModel/comparison
as its interior consumer, without rebuilding any source or primitive model.
-/
def sourceCoefficientRequest (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached)
    {cellRadicand : Purelib.Algebra.Quadratic.Pair.Polynomial.Coefficients}
    {cellDifferential : OddPowerDifferential cellRadicand}
    {cellData : WaistBounds site parameter cellDifferential}
    {span : Interval.Bounds} {scalarInside : FixedRootBoxPath.Inside span.lower}
    {scalarReading : Reading leg.actual span.lower scalarInside} {cellAccuracy : AccuracyRequest}
    (sameTime : span.lower = first)
    (retained : SourcePoint.At bounds cached sourcePoint span.lower sameTime)
    (cell : Model cellData scalarReading cellAccuracy)
    {numerator : InverseRootPolynomial.Polynomial} {pairCount : Nat}
    (pairs : cellDifferential.denominatorPairs = pairCount)
    (scale : ∀ location, numerator.eval location = cellDifferential.scale * cellDifferential.numerator.eval location)
    {stage : Nat} {inverse : InverseRootPolynomial.Model (Paths.polynomial parameter) cached.patch.base.box}
    (powers : OddPowers inverse.value) (sameModel : inverse = cached.patch.base.refine stage)
    (common : PrimitiveModel cached.patch stage numerator pairCount) :
    Model.CoefficientRequest
      (polynomial := Paths.polynomial parameter) (patch := cached.patch) (sample := retained.val)
      (powers := powers) cell sameModel common :=
  let sourceLink : SourceReadingAgreement bounds cached sourcePoint scalarReading :=
    sourceReadingEquivalent (span := span) (scalarInside := scalarInside)
      bounds cached sourcePoint scalarReading sameTime
  have sameName : retained.val.certificate.value.name = sourcePoint.1.certificate.value.name :=
    (congrArg (fun sample : ContinuedNeighborhood.Point cached.patch
        (coordinate site parameter 2 quarter (by decide +kernel) span.lower) => sample.certificate.value.name)
      retained.property).trans (ContinuedNeighborhood.Point.castPoint_name (patch := cached.patch) _ sourcePoint.1)
  let related : NamedEquivalent scalarReading.lift.value.name
      retained.val.certificate.value.name :=
    NamedEquivalent.transport rfl sameName.symm sourceLink
  Model.coefficientRequest
    (patch := cached.patch) (sample := retained.val) (powers := powers)
    cell related pairs scale sameModel common (by
      rewrite [sameTime]
      exact source_inside bounds cached)

end SourceScalarCell

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- The original source reading, actual paid source-to-seed comparison and its exact retained anchor.

This structure binds the complete original factory results. One reference is
shared by all Points and parent-prefix comparisons on the same supplied
primitive patch, with no alternative root or cache record.
-/
structure Reference (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) : Type where
  /-- The same cached original source reading without another approximation request. -/
  sourceReading : OwnerTail.Reading cached.move.joined.leftTail
  /-- The retained source reading is the complete original join-reading factory result. -/
  sourceReading_eq : sourceReading = cached.move.joined.leftReading
  /-- The actual retained source-to-seed comparison with its original requested start and target. -/
  comparison : SourceComparison bounds cached sourcePoint sourceReading
  /-- The retained comparison is the complete original computed procedure result. -/
  comparison_eq : comparison = sourceComparison bounds cached sourcePoint sourceReading
  /-- The original seed-owner sample cached at the actual selected comparison index. -/
  anchor : Canonical
  /-- The retained anchor is the exact selected raw sample of that same original source Point owner. -/
  anchor_eq : anchor = (ownerApproximation sourcePoint.1.owner).sample comparison.rightIndex

end

/-- Cache one actual source reading and computed seed alignment for the whole supplied primitive patch. -/
@[expose] def reference (cached : PrimitiveTarget bounds original count)
    (sourcePoint : SourcePoint bounds cached) : Reference bounds cached sourcePoint :=
  let retained := cached.move.joined.leftReading
  let compared := sourceComparison bounds cached sourcePoint retained
  let anchor := (ownerApproximation sourcePoint.1.owner).sample compared.rightIndex
  ⟨retained, rfl, compared, rfl, anchor, rfl⟩

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- One original primitive target together with its once-computed signed source Point and fixed source reference.

This structure retains complete original factory values and equations on the
supplied actual move. Both endpoint/root owners, the common seed and
neighborhood, source comparison, sampled anchor and all paid indices remain
in their original owners; no alternate root or comparison family is added.
-/
structure Anchored (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement)
    (count : Nat) : Type where
  /-- The complete original target/seed/neighborhood/Point cache retained on the same actual move. -/
  target : PrimitiveTarget bounds move count
  /-- The retained target cache is the entire original primitive factory result on the same actual move. -/
  target_eq : target = primitiveTarget bounds move count
  /-- The same complete original signed source Point retained on the stored primitive target. -/
  sourcePoint : SourcePoint bounds target
  /-- The signed source Point is the whole original source factory result on the same retained target. -/
  sourcePoint_eq : sourcePoint = PrimitiveTarget.sourcePoint bounds target
  /-- The same actual fixed source reading, paid alignment comparison and sampled anchor. -/
  reference : Reference bounds target sourcePoint
  /-- The source reference is the entire original factory result consuming the same retained target and source Point. -/
  reference_eq : reference = PrimitiveTarget.reference bounds target sourcePoint

end

/-- Prepare one original shared primitive target, signed source Point and actual source reference on the same paid move.

Each original factory runs once. The reference consumes the very same
retained target and source Point; all three complete cached values and
factory equations are returned for source/interior and spatial-parent reuse.
-/
def anchor (move : OwnerMove budget geometry data paid dataPaid source sourceAgreement) (count : Nat) :
    Anchored bounds move count :=
  let target := primitiveTarget bounds move count
  let first := sourcePoint bounds target
  let retained := reference bounds target first
  ⟨target, rfl, first, rfl, retained, rfl⟩

/-- The actual stored patch's seed box satisfies its own retained root-floor diameter bound. -/
theorem patch_diameter (cached : PrimitiveTarget bounds original count) :
    cached.patch.base.seed.owner.track.initial.box.diagonalSq ≤ cached.patch.rootLower / 256 :=
  Eq.mpr (congrArg (fun patch : ContinuedNeighborhood (Paths.polynomial parameter) count =>
    patch.base.seed.owner.track.initial.box.diagonalSq ≤ patch.rootLower / 256) cached.patch_eq)
    (cached.seed.neighborhood_diameter count)

variable {cached : PrimitiveTarget bounds original count} {sourcePoint : SourcePoint bounds cached}

namespace Reference

/-- The actual retained reference reading has positive squared norm. -/
theorem positive (value : Reference bounds cached sourcePoint) : 0 < value.sourceReading.norm :=
  cached.move.joined.leftTail.lower_positive.trans_le value.sourceReading.lower

/-- The actual selected seed anchor stays in this same original patch's retained seed box. -/
theorem anchor_inside (value : Reference bounds cached sourcePoint) :
    cached.patch.base.seed.owner.track.initial.box.Contains value.anchor := by
  rewrite [value.anchor_eq]
  exact sourcePoint.1.approximation_inside value.comparison.rightIndex

/-- The computed source-to-seed payment places its actual cached anchor near the same fixed source reading.

The source join already pays its sharper 256th-norm tail. Its retained
alignment pays the additional 1024th-norm distance, using the actual
selected indices rather than a successful-comparison premise.
-/
theorem near (value : Reference bounds cached sourcePoint) :
    normSq (value.anchor - value.sourceReading.value) ≤ value.sourceReading.norm / 64 := by
  have sourceNear := cached.move.joined.sample_near_leftReading value.comparison.leftIndex value.comparison.left_ge
  rewrite [← value.sourceReading_eq] at sourceNear
  have aligned := value.comparison.close (Nat.le_refl value.comparison.leftIndex)
    (Nat.le_refl value.comparison.rightIndex)
  rewrite [Norm.Basic.normSq_eq_canonical, ← value.anchor_eq] at aligned
  have reverse : normSq (value.anchor - (ownerApproximation source).sample value.comparison.leftIndex) =
      normSq ((ownerApproximation source).sample value.comparison.leftIndex - value.anchor) := by
    rewrite [show value.anchor - (ownerApproximation source).sample value.comparison.leftIndex =
      -((ownerApproximation source).sample value.comparison.leftIndex - value.anchor) by ring1,
      Basic.Canonical.normSq_neg]
    rfl
  have triangle := Norm.Bounds.normSq_sub_le_via value.anchor
    ((ownerApproximation source).sample value.comparison.leftIndex) value.sourceReading.value
  simp only [Norm.Basic.normSq_eq_canonical] at triangle
  rewrite [reverse] at triangle
  calc
    _ ≤ 2 * (normSq ((ownerApproximation source).sample value.comparison.leftIndex - value.anchor) +
        normSq ((ownerApproximation source).sample value.comparison.leftIndex - value.sourceReading.value)) := triangle
    _ ≤ 2 * (value.sourceReading.norm / 1024 + value.sourceReading.norm / 256) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct aligned.le sourceNear) (by decide +kernel)
    _ = (2 * ((1024 : Fraction.Rational)⁻¹ + (256 : Fraction.Rational)⁻¹)) * value.sourceReading.norm := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ (64 : Fraction.Rational)⁻¹ * value.sourceReading.norm :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) value.positive.le
    _ = value.sourceReading.norm / 64 := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Every actual Point sample on this same patch stays near the identical cached source reference. -/
theorem point_near (value : Reference bounds cached sourcePoint) {point : Canonical}
    (sample : ContinuedNeighborhood.Point cached.patch point) (index : Nat) :
    normSq ((ownerApproximation sample.owner).sample index - value.sourceReading.value) ≤
      value.sourceReading.norm / 16 :=
  sample.approximation_near_reference value.anchor value.sourceReading.value
    value.sourceReading.norm value.sourceReading.norm_eq
    value.positive.le value.anchor_inside value.near cached.patch_diameter index

/-- The same raw source samples stay near the unchanged original cached reading beyond their paid join floor. -/
theorem source_near (value : Reference bounds cached sourcePoint) (index : Nat)
    (later : cached.move.joined.comparison.leftIndex ≤ index) :
    normSq ((ownerApproximation source).sample index - value.sourceReading.value) ≤ value.sourceReading.norm / 16 := by
  have retained := cached.move.joined.sample_near_leftReading index later
  rewrite [← value.sourceReading_eq] at retained
  exact retained.trans (by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) value.positive.le)

/-- Compare an actual retained spatial-prefix owner with its same-point common primitive owner on the signed sheet.

The supplied original path and common Point remain unchanged. The original
path realization fixes the first tail, the retained seed alignment fixes
the second, and the shared numerical worker pays both actual root residuals.
-/
@[expose] def pathEquivalent (value : Reference bounds cached sourcePoint) {point : Canonical}
    {target : Owner ((Paths.polynomial parameter).eval point)}
    (path : OwnerPath (Paths.polynomial parameter)
      (coordinate site parameter 2 quarter (by decide +kernel) first) source point target)
    (movement : ∀ vertex ∈ path.vertices,
      normSq ((Paths.polynomial parameter).eval
          (coordinate site parameter 2 quarter (by decide +kernel) first) -
        (Paths.polynomial parameter).eval vertex) ≤ value.sourceReading.norm ^ 2 / 1024)
    (sample : ContinuedNeighborhood.Point cached.patch point) :
    Gaussian.Equivalence.Equivalent (ownerApproximation target) (ownerApproximation sample.owner) := by
  exact SquareRootTrackEquivalence.approximationEquivalent_of_near_reference
    (parameter := (Paths.polynomial parameter).eval point) target.track sample.owner.track
    value.sourceReading.value value.sourceReading.norm value.sourceReading.norm_eq value.positive
    (by
      unfold SquareRootTrackEquivalence.NearReference
      intro leftStart rightStart comparison index leftLater rightLater
      exact path.sample_near_reference value.sourceReading cached.move.joined.comparison.leftIndex
        (source_near bounds value) movement comparison index leftLater rightLater)
    (by
      unfold SquareRootTrackEquivalence.NearReference
      intro leftStart rightStart comparison index _ _
      exact (point_near bounds value sample index).trans (by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) value.positive.le))

end Reference

/-- The identical original prepared source retained at the scalar Reading's exact radicand presentation.

This subtype stores the same complete owner and its whole equality to the
parent's fixed prepared source. It is a cache view, not another root owner
or an independently prepared continuation. Constructors can consume its
actual owner variable without opening the parent's source transport.
-/
@[expose] def CurveSource (cached : PrimitiveTarget bounds original count) : Type :=
  {retained : Owner ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base) //
    retained = cached.move.prepared}

/-- Read the original fixed prepared owner once for all data of an interior continuation. -/
@[expose] def curveSource (cached : PrimitiveTarget bounds original count) : CurveSource bounds cached :=
  ⟨cached.move.prepared, rfl⟩

attribute [local irreducible] Paths.polynomial in
include original in
/-- The retained scalar source view has exactly the original preparation cache's root box. -/
theorem curveSource_box (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached) :
    prepared.val.track.initial.box = cached.move.cached.preparedOwner.track.initial.box :=
  (congrArg (fun owner : Owner ((Paths.polynomial parameter).eval
    (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base) =>
      owner.track.initial.box) prepared.property).trans (OwnerMove.prepared_box cached.move)

attribute [local irreducible] Paths.polynomial in
include original in
/-- The retained scalar source view has exactly the original preparation cache's clearance payment. -/
theorem curveSource_clearance (cached : PrimitiveTarget bounds original count)
    (prepared : CurveSource bounds cached) :
    prepared.val.track.initial.clearance.bound = cached.move.cached.preparedOwner.track.initial.clearance.bound :=
  (congrArg (fun owner : Owner ((Paths.polynomial parameter).eval
    (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base) =>
      owner.track.initial.clearance.bound) prepared.property).trans
    (OwnerMove.prepared_clearance_bound cached.move)

/-- The actual original source Reading agrees with the same retained source view through its stored original join. -/
@[expose] def curveSourceEquivalent (cached : PrimitiveTarget bounds original count)
    (prepared : CurveSource bounds cached) :
    NamedEquivalent reading.lift.value.name
      (prepared.val.certificate prepared.val.parameterNonzero).value.name := by
  let related := sourceAgreement.symm.trans (OwnerJoin.equivalent
    (parameter := (Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base) cached.move.joined)
  have equal := congrArg (fun retained : Owner ((Paths.polynomial parameter).eval
    (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base) =>
      (retained.certificate retained.parameterNonzero).value.name) prepared.property
  exact NamedEquivalent.transport rfl equal.symm related

attribute [local irreducible] Paths.polynomial criticalValue Point.base in
include original in
/-- The original movement payment fits the identical fixed prepared source at every actual interior coordinate. -/
theorem curve_small (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) (between : first ≤ time ∧ time ≤ last) :
    Norm.Basic.normSq ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base -
      (Paths.polynomial parameter).eval
        (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base) <
      prepared.val.track.initial.clearance.bound := by
  have movementPaid := leg.source.residualTimeRequest_pays_lt
    (OwnerBudget.accuracy leg budget.floor (some bounds.timeRequest)).val
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
    (first - time) (curve_paid bounds cached time between)
  have retained := (coarse.movement_endpoints first time).trans_lt movementPaid
  have lower : budget.floor.val ≤ cached.move.prepared.track.initial.clearance.bound :=
    budget.floor_le_prepared geometry source cached.move.cached
  have clearance := (curveSource_clearance bounds cached prepared).trans
    (OwnerMove.prepared_clearance_bound cached.move).symm
  exact retained.trans_le (budget.tolerance_le_floor.trans (lower.trans clearance.symm.le))

attribute [local irreducible] Paths.polynomial criticalValue in
include original in
/-- The same retained fixed-source diameter pays signed selection for every actual intermediate owner. -/
theorem curve_prepared_small (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) (between : first ≤ time ∧ time ≤ last)
    (target : Owner ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)) :
    prepared.val.track.initial.box.diagonalSq ≤
      (target.certificate target.parameterNonzero).apart.certificate.lowerSq / 16 := by
  let basePoint := (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base
  have inside : (box site parameter quarter first leg.regular).Contains basePoint :=
    interval_inside leg.regular payment time between
  have bound : cached.move.prepared.track.initial.box.diagonalSq ≤
      (target.certificate target.parameterNonzero).apart.certificate.lowerSq / 16 :=
    budget.prepared_small_on_box (source := source) geometry cached.move.cached (point := basePoint) inside target
  have boxEq := (curveSource_box bounds cached prepared).trans (OwnerMove.prepared_box cached.move).symm
  exact (congrArg Box.diagonalSq boxEq).trans_le bound

/-- The original time payment pays the source Reading's signed residual request at every actual intermediate owner. -/
theorem curve_pair_paid (cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    (between : first ≤ time ∧ time ≤ last)
    (target : Owner ((Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)) :
    (first - time) ^ 2 ≤ (reading.residualTimeRequest
      (reading.pairRequest leg.regular (Reading.ownerDistance target)) (leg.traceMovement coarse.bounds)
      (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)).tolerance :=
  (curve_paid bounds cached time between).le.trans (reading.residualTimeRequest_mono _ _
    (budget.tolerance_le_pair_on_box geometry (interval_inside leg.regular payment time between) target)
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq))

/-- The original actual move from the retained fixed source to one contained intermediate quarter point. -/
@[expose] def CurveTarget (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) (between : first ≤ time ∧ time ≤ last) : Type :=
  Target (targetParameter := (Paths.polynomial parameter).eval
    (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)
    prepared.val (curve_nonzero bounds cached time between) (curve_small bounds cached prepared time between)

/-- Move the same fixed prepared source once to the actual intermediate coordinate.

Nonvanishing and movement are derived from the retained quarter data and
payment. The original paid endpoint target is unchanged; this is a distinct
actual occurrence strictly inside that endpoint interval.
-/
@[expose] def curveTarget (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) (between : first ≤ time ∧ time ≤ last) :
    CurveTarget bounds cached prepared time between :=
  ⟨prepared.val.advance
    (source := (Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base)
    (target := (Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)
    (curve_nonzero bounds cached time between) (curve_small bounds cached prepared time between), rfl⟩

/-- The actual intermediate continuation refines the identical fixed prepared source of its retained parent. -/
theorem curve_refines (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) (between : first ≤ time ∧ time ≤ last)
    (target : CurveTarget bounds cached prepared time between) :
    target.val.track.initial.box.Refines prepared.val.track.initial.box :=
  Target.refines
    (sourceParameter := (Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter first) (by decide +kernel)).base)
    (targetParameter := (Paths.polynomial parameter).eval
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)
    (source := prepared.val) (nonzero := curve_nonzero bounds cached time between)
    (small := curve_small bounds cached prepared time between) target

/-- The exact original signed comparison cache on a supplied interior Reading and the actual retained continuation. -/
@[expose] def CurveCompared (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) {timeInside : FixedRootBoxPath.Inside time}
    (pointReading : Reading leg.actual time timeInside) (between : first ≤ time ∧ time ≤ last)
    (target : CurveTarget bounds cached prepared time between)
    (residuals : Reading.PairResiduals reading pointReading leg.regular
      (Reading.ownerDistance target.val) 0 0) : Type :=
  Compared reading pointReading leg.regular prepared.val target.val
    (curveSourceEquivalent bounds cached prepared).symm (curve_refines bounds cached prepared time between target)
    (curve_prepared_small bounds cached prepared time between target.val)
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
    (coarse.movement_endpoints first time) (curve_pair_paid bounds cached time between target.val) 0 0 residuals

/-- Compare the actual intermediate continuation with its original scalar Reading using the same residual cache. -/
@[expose] def curveCompared (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) {timeInside : FixedRootBoxPath.Inside time}
    (pointReading : Reading leg.actual time timeInside) (between : first ≤ time ∧ time ≤ last)
    (target : CurveTarget bounds cached prepared time between)
    (residuals : Reading.PairResiduals reading pointReading leg.regular (Reading.ownerDistance target.val) 0 0) :
    CurveCompared bounds cached prepared time pointReading between target residuals :=
  ⟨reading.ownerAgreementOfResiduals pointReading leg.regular prepared.val target.val
    (curveSourceEquivalent bounds cached prepared).symm (curve_refines bounds cached prepared time between target)
    (curve_prepared_small bounds cached prepared time between target.val)
    (leg.traceMovement coarse.bounds) (leg.traceMovement_nonnegative coarse.bounds coarse.bounds_eq)
    (coarse.movement_endpoints first time) (curve_pair_paid bounds cached time between target.val) 0 0 residuals, rfl⟩

namespace CurveCompared

/-- Read the original target-to-scalar relation from an actual retained interior comparison. -/
@[expose] def agrees (cached : PrimitiveTarget bounds original count) (prepared : CurveSource bounds cached)
    (time : Fraction.Rational) {timeInside : FixedRootBoxPath.Inside time}
    (pointReading : Reading leg.actual time timeInside) (between : first ≤ time ∧ time ≤ last)
    (target : CurveTarget bounds cached prepared time between)
    (residuals : Reading.PairResiduals reading pointReading leg.regular (Reading.ownerDistance target.val) 0 0)
    (value : CurveCompared bounds cached prepared time pointReading between target residuals) :
    NamedEquivalent (target.val.certificate target.val.parameterNonzero).value.name
      pointReading.lift.value.name :=
  Reading.OwnerAgreement.agrees reading pointReading leg.regular prepared.val target.val
    (curveSourceEquivalent bounds cached prepared).symm residuals value.val

end CurveCompared

/-- The actual intermediate continuation agrees with the original Point on the same retained primitive patch. -/
@[expose] def curveTargetEquivalent (cached : PrimitiveTarget bounds original count)
    (prepared : CurveSource bounds cached) (time : Fraction.Rational) (between : first ≤ time ∧ time ≤ last)
    (target : CurveTarget bounds cached prepared time between)
    (sample : ContinuedNeighborhood.Point cached.patch
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base) :
    NamedEquivalent (target.val.certificate target.val.parameterNonzero).value.name
      sample.certificate.value.name := by
  have refines := curve_refines bounds cached prepared time between target
  rewrite [curveSource_box bounds cached prepared] at refines
  have small := curve_small bounds cached prepared time between
  rewrite [curveSource_clearance bounds cached prepared, Norm.Basic.normSq_eq_canonical] at small
  have moved : normSq ((Paths.polynomial parameter).eval
      ((geometry.chord coarse.bounds coarse.bounds_eq).pointAt 0) -
      (Paths.polynomial parameter).eval
        (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base) <
      cached.move.cached.preparedOwner.track.initial.clearance.bound := by
    exact Eq.mpr (congrArg (fun start : Canonical =>
      normSq ((Paths.polynomial parameter).eval start -
        (Paths.polynomial parameter).eval
          (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base) <
            cached.move.cached.preparedOwner.track.initial.clearance.bound)
      (geometry.chord coarse.bounds coarse.bounds_eq).pointAt_zero) small
  have inside : (cached.seed.neighborhood count).box.Contains
      (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base :=
    Eq.mp (congrArg (fun patch : ContinuedNeighborhood (Paths.polynomial parameter) count =>
      patch.box.Contains (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base)
      cached.patch_eq)
      (curve_inside bounds cached time between)
  let viewed := ContinuedNeighborhood.Point.castPatch cached.patch_eq.symm sample
  let compared := UniformPrimitiveSheetCompatibility.Bounds.PreparedSeed.pointEquivalent cached.seed count
    inside target.val refines moved viewed
  exact NamedEquivalent.transport rfl
    (ContinuedNeighborhood.Point.castPatch_name cached.patch_eq.symm sample) compared

section

attribute [local irreducible] Paths.polynomial OwnerBudget.accuracy OwnerBudget.request
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.div

/-- The original parent and fixed source, scalar Reading, actual interior move and same-patch Point retained together.

This structure retains these original values together with their whole factory
equations. The supplied parent retains its unchanged endpoint target and
original source attachment.
-/
structure CurvePoint (cached : PrimitiveTarget bounds original count) (time : Fraction.Rational)
    {timeInside : FixedRootBoxPath.Inside time} (pointReading : Reading leg.actual time timeInside)
    (interior : first < time ∧ time < last) : Type 1 where
  /-- The whole original primitive parent, including its unchanged paid endpoint and fixed source caches. -/
  parent : PrimitiveTarget bounds original count
  /-- The interior cache retains the entire supplied original primitive parent. -/
  parent_eq : parent = cached
  /-- The original fixed prepared source actually consumed by this interior continuation. -/
  prepared : CurveSource bounds parent
  /-- The original interior scalar Reading with its unchanged cofactor and lift caches. -/
  scalarReading : Reading leg.actual time timeInside
  /-- The retained scalar Reading is the entire supplied original value. -/
  scalarReading_eq : scalarReading = pointReading
  /-- The actual intermediate continuation and its full original advance equation. -/
  target : CurveTarget bounds parent prepared time ⟨interior.1.le, interior.2.le⟩
  /-- Both actual original pair-residual comparisons at their unchanged zero starts. -/
  residuals : Residuals reading scalarReading leg.regular (Reading.ownerDistance target.val) 0 0
  /-- The actual signed owner comparison with its complete original producer equation. -/
  compared : CurveCompared bounds parent prepared time scalarReading ⟨interior.1.le, interior.2.le⟩
    target residuals.val
  /-- The actual Point stored once on its retained parent's primitive neighborhood. -/
  storedSample : ContinuedNeighborhood.Point parent.patch
    (point site parameter 2 (Waist.direction quarter time) (by decide +kernel)).base
  /-- The signed relation between the actual intermediate continuation and the stored parent Point. -/
  storedEquivalent : NamedEquivalent (target.val.certificate target.val.parameterNonzero).value.name
    storedSample.certificate.value.name

end

end PrimitiveTarget

end Primitive

end OwnerMove

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
