module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialCore

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Data.Rat (Interval)
open Jacobian.Boundary.PhysicalSources
namespace Programme

open Purelib.Geometry.Rational.Plane
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Field (zero_mul_direct)

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.List
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Only the two genuinely shifted original sides need new whole normalized programmes. -/
private abbrev shifted := Sides.Radial.shifted

/-- Read the same signed normalized radial source bank and all its original payloads. -/
public abbrev actual (entry : Fin 2) := Sides.Radial.sources.get entry

/-- Read the same retained normalized curve preparation without rebuilding derivatives. -/
public abbrev prepared (entry : Fin 2) := (actual entry).prepared

/-- The normalized source scanner retains its original whole unit interval. -/
private theorem interval_unit (entry : Fin 2) : (actual entry).comparison.interval = ⟨0, 1, by decide⟩ :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(actual entry).comparison.start_eq.trans (prepared entry).edge_start,
      (actual entry).comparison.stop_eq.trans (prepared entry).edge_stop⟩

/-- Retain the genuine strict leaf floors of each same normalized independent scan once. -/
private def floorLists : VectorData (List Rational) 2 := vectorOfFn fun entry =>
  (actual entry).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Every retained floor list has its same actual original scan leaves as parents. -/
private theorem floorList_original (entry : Fin 2) : floorLists.get entry =
    (actual entry).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) :=
  vectorOfFn_apply _ entry

/-- Aggregate only the missing genuine positive normalized whole-source floors once. -/
public def floors : VectorData Rational 2 := vectorOfFn fun entry =>
  Minimum.positiveMinimum (floorLists.get entry)

/-- Each saved floor is the exact positive-minimum procedure on the same retained list. -/
private theorem floor_original (entry : Fin 2) : floors.get entry =
    Minimum.positiveMinimum (floorLists.get entry) := vectorOfFn_apply _ entry

/-- The actual strict scan leaves derive positivity of the same cached whole-source floor. -/
private theorem floor_positive (entry : Fin 2) : 0 < floors.get entry :=
  ((actual entry).comparison.traversal.cover.leaves_floor_positive
    (floorLists.get entry) (floorList_original entry)).trans_eq (floor_original entry).symm

/-- The same retained leaf certificates pay the actual normalized whole-source norm bound. -/
private theorem norm_lower (entry : Fin 2) (time : Rational)
    (inside : Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get entry ≤ (Path.value (prepared entry).edge 1 time).norm := by
  have contained : (actual entry).comparison.interval.Contains time :=
    Eq.ndrec (motive := fun interval : Interval.Bounds => interval.Contains time) inside
      (interval_unit entry).symm
  exact (floor_original entry).trans_le ((actual entry).comparison.traversal.cover.norm_one_lower
    (floorLists.get entry) (floorList_original entry) contained)

/-- The exact scalar derivative family retains both original cleared-coordinate polynomial owners. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Cache only missing scalar derivative tables once before every programme and request. -/
private def partialRows : VectorData PartialBank 2 := vectorOfFn fun entry => (prepared entry).edge.derivatives

/-- Each derivative row reads the original formal polynomial procedure on its same retained edge. -/
private theorem partials_original (entry : Fin 2) : partialRows.get entry = (prepared entry).edge.derivatives :=
  vectorOfFn_apply _ entry

/-- Bound all four true scalar coordinate/derivative tables on the original whole interval. -/
private def boundRow (entry : Fin 2) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (prepared entry).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (prepared entry).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partialRows.get entry).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partialRows.get entry).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Retain the missing four-Horner tuples once in the same original side order. -/
public def boundRows : VectorData (VectorData Horner 4) 2 := vectorOfFn boundRow

/-- Each retained bound tuple is its exact original four-table procedure. -/
private theorem bounds_original (entry : Fin 2) : boundRows.get entry = boundRow entry := vectorOfFn_apply _ entry

/-- Construct only the missing normalized whole-source angular quotient from its saved tables. -/
public def rawRows : VectorData RationalPolynomial 2 := vectorOfFn fun entry =>
  (prepared entry).turningExpression (partialRows.get entry) 1

/-- Every actual quotient keeps its full original edge and derivative constructor inputs. -/
private theorem raw_original (entry : Fin 2) : rawRows.get entry =
    (prepared entry).turningExpression (partialRows.get entry) 1 := vectorOfFn_apply _ entry

/-- The genuine affine-source type retains its actual floor and all four scalar budget indices. -/
public abbrev Source (entry : Fin 2) := RefinementProgram.AffineSource (rawRows.get entry) ⟨0, 1⟩
  (floors.get entry) (((boundRows.get entry).get 0).value + ((boundRows.get entry).get 1).value)
  ((1 - 0 : Rational) ^ 2 *
    ((((boundRows.get entry).get 0).value + ((boundRows.get entry).get 1).value) *
      (((boundRows.get entry).get 2).value + ((boundRows.get entry).get 3).value)))

/-- Build only the missing whole angular programme from those same genuine saved bounds. -/
public def sourceRow (entry : Fin 2) : Source entry :=
  (prepared entry).horner_source ⟨0, 1, by decide⟩ (partialRows.get entry)
    ((boundRows.get entry).get 0) ((boundRows.get entry).get 1)
    ((boundRows.get entry).get 2) ((boundRows.get entry).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (floors.get entry) (floor_positive entry)
    (norm_lower entry) (rawRows.get entry) (raw_original entry)

/-- Cache each new complete affine source once outside all observations and requests. -/
@[expose] public def sources : DependentVector Source := .ofFn sourceRow

/-- The same normalized source curve has its genuine unit denominator domain. -/
private theorem defined (entry : Fin 2) (time : Rational) : (actual entry).curve.denominatorAt time ≠ 0 := by
  have same := (congrArg (fun curve => curve.denominatorAt time) (actual entry).curve_original).trans
    (Line.segment_denominator _ _ time)
  intro zero
  exact (by decide : (1 : Canonical) ≠ 0) (same.symm.trans zero)

/-- Derive the actual normalized whole-programme admission from its same retained formal tables and domain. -/
public theorem admitted (entry : Fin 2) :
    (sources.get entry).program.Admits ((prepared entry).turningCoefficient 1) :=
  (prepared entry).turningExpression_affineSource_admitted_of_domain
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (partialRows.get entry) (partials_original entry) (rawRows.get entry) (raw_original entry)
    _ _ _ (sources.get entry) (fun time _ _ => defined entry (0 + (1 - 0) * time))

/-- Materialize only the genuinely missing complete normalized whole-programme observations once. -/
@[expose] public def observations : DependentVector fun entry : Fin 2 =>
    RefinementProgram.Observation (sources.get entry).program :=
  .ofFn fun entry => RefinementProgram.Observation.prepare (sources.get entry).program

open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Polygon
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the complete saved physical-side observation without rebuilding any head, geometry or controller. -/
public abbrev originalObservation (entry : Fin 2) :=
  Relative.physicalObservations.get (shifted.get entry)

/-- Read the same native raw affine preparation, including its complete genuine derivative banks. -/
private abbrev originalPrepared (entry : Fin 2) := Sides.Radial.prepared entry

/-- The original physical programme already admits that exact native affine preparation. -/
private theorem original_admitted (entry : Fin 2) : (PhysicalSources.source false (shifted.get entry)).program.Admits
    ((originalPrepared entry).turningCoefficient 1) := NativeFrame.Source.admitted (shifted.get entry)

/-- The actual original stationary physical line has zero formal tangent in its retained derivative bank. -/
private theorem stationary_original_tangent (time : Rational) :
    (Side.prepared 2).differential.tangent time = 0 := by
  have actual := Line.segment_tangent (Side.endpoints.get 2).1 (Side.endpoints.get 2).2
    (Side.prepared 2).differential time
  have zero : (Side.endpoints.get 2).2 - (Side.endpoints.get 2).1 = 0 := by
    rewrite [Normalized.side_points]
    exact Basic.sub_self _
  exact actual.trans zero

/-- The same original stationary physical preparation has zero angular coefficient by its actual formal tangent. -/
public theorem stationary_original_zero (time : Rational) : (Side.prepared 2).turningCoefficient 1 time = 0 := by
  have radial : (Side.prepared 2).tangent 1 time = Pair.scale 0 ((Side.prepared 2).position 1 time) := by
    apply Pair.ext
    · change ((Side.prepared 2).differential.tangent time).re = 0 * _
      rewrite [stationary_original_tangent]
      exact (zero_mul_direct _).symm
    · change ((Side.prepared 2).differential.tangent time).im = 0 * _
      rewrite [stationary_original_tangent]
      exact (zero_mul_direct _).symm
  rewrite [(Side.prepared 2).turningCoefficient_unit, radial, Turn.Differential.radial]
  rfl

/-- The actual native constant-phase preparation retains that same zero coefficient without replacing its curve. -/
private theorem stationary_native_zero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (originalPrepared 0).turningCoefficient 1 time = 0 :=
  (NativeFrame.Source.coefficient 2 time lower upper).trans
    ((NativeFrame.Source.original_coefficient 2 time).trans (stationary_original_zero time))

/-- The actual stationary scan identifies the original normalized product with its own retained initial direction. -/
private theorem stationary_product : (Sides.Radial.segments.get 0).product =
    (Sides.Radial.scans.get 0).traversal.initial.direction :=
  (product_original 0).trans (Endpoints.stationary 2 (.inr rfl)).symm

/-- The normalized constant curve has zero formal tangent in its own actual retained derivative bank. -/
private theorem stationary_normalized_tangent (time : Rational) : (prepared 0).differential.tangent time = 0 := by
  have actual := ((prepared 0).differential.cast_tangent (actual 0).curve_original time).symm.trans
    (Line.segment_tangent _ _ ((prepared 0).differential.cast (actual 0).curve_original) time)
  have zero : Turning.point (Sides.Radial.segments.get 0).product -
      Turning.point (Sides.Radial.scans.get 0).traversal.initial.direction = 0 := by
    rewrite [stationary_product]
    exact Basic.sub_self _
  exact actual.trans zero

/-- The normalized stationary coefficient is zero by its own true formal tangent, without a count inference. -/
private theorem stationary_normalized_zero (time : Rational) : (prepared 0).turningCoefficient 1 time = 0 := by
  have radial : (prepared 0).tangent 1 time = Pair.scale 0 ((prepared 0).position 1 time) := by
    apply Pair.ext
    · change ((prepared 0).differential.tangent time).re = 0 * _
      rewrite [stationary_normalized_tangent]
      exact (zero_mul_direct _).symm
    · change ((prepared 0).differential.tangent time).im = 0 * _
      rewrite [stationary_normalized_tangent]
      exact (zero_mul_direct _).symm
  rewrite [(prepared 0).turningCoefficient_unit, radial, Turn.Differential.radial]
  rfl

/-- Both genuine zero-coefficient admissions compare the same saved stationary physical and normalized observations. -/
private def stationary_compared : NamedEquivalent
    (originalObservation 0).output.name (observations.get 0).output.name :=
  RefinementProgram.Admits.output_equivalent_ofObservations
    ((original_admitted 0).congr fun time lower upper => stationary_native_zero time lower upper)
    ((admitted 0).congr fun time _ _ => stationary_normalized_zero time)
    (originalObservation 0).output (observations.get 0).output
    (originalObservation 0).output_original (observations.get 0).output_original
    (originalObservation 0).geometric (observations.get 0).geometric
    (originalObservation 0).geometric_original (observations.get 0).geometric_original

/-- Adopt the actual moving native preparation under its complete original affine coefficient identity. -/
private def movingPrepared : CurvePrepared
    (Line.segment (endpoints.get 1).1 (endpoints.get 1).2) 0 1 :=
  (originalPrepared 1).cast moving_curve

/-- The same original moving physical programme admits the exact retained affine preparation view. -/
private theorem moving_admitted : (PhysicalSources.source false 3).program.Admits
    (movingPrepared.turningCoefficient 1) :=
  (original_admitted 1).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq moving_curve (originalPrepared 1) movingPrepared
      ((originalPrepared 1).cast_original _).symm 1 time

/-- Retain the moving side's two positive inverse sample lengths once, outside every source and request callback. -/
private def weights : Rational × Rational :=
  ((Sides.Radial.scans.get 1).traversal.initial.length⁻¹,
    (Sides.Radial.scans.get 1).traversal.terminal.length⁻¹)

/-- Both actual normalization weights are positive by their same retained independent sample certificates. -/
private theorem weights_positive : 0 < weights.1 ∧ 0 < weights.2 :=
  ⟨Field.inv_pos_direct (Sides.Radial.scans.get 1).traversal.initial.positive,
    Field.inv_pos_direct (Sides.Radial.scans.get 1).traversal.terminal.positive⟩

/-- The actual independent affine scan identifies both complete normalized endpoints with positive weighted rays. -/
private theorem weighted_endpoints :
    Turning.point (Sides.Radial.scans.get 1).traversal.initial.direction =
      (⟨weights.1 * (endpoints.get 1).1.re, weights.1 * (endpoints.get 1).1.im⟩ : Canonical) ∧
    Turning.point (Sides.Radial.segments.get 1).product =
      (⟨weights.2 * (endpoints.get 1).2.re, weights.2 * (endpoints.get 1).2.im⟩ : Canonical) := by
  have retained := Segment.ofAffineComparison_weighted_endpoints (Sides.Radial.scans.get 1)
    (endpoints.get 1).1 (endpoints.get 1).2 (real 1) (imaginary 1)
    (originalPrepared 1).edge_start (originalPrepared 1).edge_stop false (products 1)
  have product : (Sides.Radial.segments.get 1).product =
      (Segment.ofAffineComparison (Sides.Radial.scans.get 1) (endpoints.get 1).1 (endpoints.get 1).2
        (real 1) (imaginary 1) (originalPrepared 1).edge_start (originalPrepared 1).edge_stop
        false (products 1)).product := by
    dsimp only [Sides.Radial.segments]
    rewrite [DependentVector.ofFn_get]
    rfl
  exact ⟨retained.1, (congrArg Turning.point product).trans retained.2⟩

/-- The same normalized source curve is the complete positively weighted affine line. -/
private theorem weighted_curve : (actual 1).curve =
    Line.segment (⟨weights.1 * (endpoints.get 1).1.re, weights.1 * (endpoints.get 1).1.im⟩ : Canonical)
      (⟨weights.2 * (endpoints.get 1).2.re, weights.2 * (endpoints.get 1).2.im⟩ : Canonical) :=
  (actual 1).curve_original.trans (congrArg₂ Line.segment weighted_endpoints.1 weighted_endpoints.2)

/-- Retain the same completed normalized preparation under only its true weighted full-curve equation. -/
private def weightedPrepared : CurvePrepared
    (Line.segment (⟨weights.1 * (endpoints.get 1).1.re, weights.1 * (endpoints.get 1).1.im⟩ : Canonical)
      (⟨weights.2 * (endpoints.get 1).2.re, weights.2 * (endpoints.get 1).2.im⟩ : Canonical)) 0 1 :=
  (prepared 1).cast weighted_curve

/-- The genuine normalized programme admission transports through that exact complete preparation view. -/
private theorem weighted_admitted : (sources.get 1).program.Admits (weightedPrepared.turningCoefficient 1) :=
  (admitted 1).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq weighted_curve (prepared 1) weightedPrepared
      ((prepared 1).cast_original _).symm 1 time

/-- Retain the only missing endpoint-weight homography matrix once. -/
private def matrix : Matrix Rational := Parameter.endpointWeights weights.1 weights.2

/-- Retain the genuine whole homography denominator floor once from the same endpoint weights. -/
private def weightFloor : Rational := min weights.1 weights.2

/-- Compute only the missing actual tangent and remainder budgets on the same saved matrix and floor. -/
private def budgets : Rational × Rational :=
  (matrix.determinant ^ 2 / weightFloor ^ 4, (matrix.determinant * matrix.c) ^ 2 / weightFloor ^ 6)

/-- The actual moving line has genuine whole-interval zero exclusion from its own retained native scan. -/
private theorem moving_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    movingPrepared.position 1 time ≠ 0 := by
  have retained := (originalPrepared 1).point_nonzero_of_comparison 1 (Sides.Radial.scans.get 1) time
    ⟨(originalPrepared 1).edge_start.trans_le lower,
      upper.trans_eq (originalPrepared 1).edge_stop.symm⟩ (Scans.defined 3 time)
  intro zero
  have originalZero := ((originalPrepared 1).cast_position moving_curve 1 time).symm.trans zero
  exact retained (Canonical.ext (congrArg Pair.re originalZero) (congrArg Pair.im originalZero))

/-- Finite weighted parameter transport compares the same saved moving physical and normalized whole observations. -/
private def moving_compared : NamedEquivalent
    (originalObservation 1).output.name (observations.get 1).output.name :=
  Line.weighted_output_equivalent_ofObservations (endpoints.get 1).1 (endpoints.get 1).2
    weights.1 weights.2 movingPrepared weightedPrepared matrix rfl (by decide)
    weights_positive.1 weights_positive.2 weightFloor budgets.1 budgets.2 rfl rfl rfl
    (PhysicalSources.source false 3).program (sources.get 1).program moving_admitted weighted_admitted
    moving_nonzero (originalObservation 1).output (observations.get 1).output
    (originalObservation 1).geometric (observations.get 1).geometric
    (originalObservation 1).output_original (observations.get 1).output_original
    (originalObservation 1).geometric_original (observations.get 1).geometric_original

/-- Retain both original complete normalized observations beside their once-completed genuine controllers. -/
public def comparisons : DependentVector fun entry : Fin 2 =>
    RefinementProgram.Observation (sources.get entry).program ×
      NamedEquivalent (originalObservation entry).output.name (observations.get entry).output.name :=
  .cons (observations.get 0, stationary_compared) (.cons (observations.get 1, moving_compared) .nil)

/-- Read each completed physical-side-to-normalized whole-output comparison without rebuilding any observation. -/
@[expose] public def whole_meaning (entry : Fin 2) : NamedEquivalent
    (originalObservation entry).output.name (observations.get entry).output.name := (comparisons.get entry).2

end Programme

end Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
