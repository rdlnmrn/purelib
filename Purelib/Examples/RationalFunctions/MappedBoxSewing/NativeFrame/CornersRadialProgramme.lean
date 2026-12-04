module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput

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
public import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data.Rat (Interval)
open Jacobian.Boundary.PhysicalSources
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
namespace Programme

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.List
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Only the two genuinely shifted original corners need new whole normalized programmes. -/
@[expose] public def shifted : VectorData (Fin 4) 2 := .cons 2 (.cons 3 .nil)

/-- Read the same signed normalized radial source bank and all its original payloads. -/
public abbrev actual (entry : Fin 2) := Corners.Radial.sources.get (shifted.get entry)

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

/-- Retain the missing four-Horner tuples once in the same original corner order. -/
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
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the complete saved physical-corner observation without rebuilding any head, geometry or controller. -/
public abbrev originalObservation (entry : Fin 2) :=
  Relative.Corners.Output.originalObservation (shifted.get entry)

/-- Read the same native raw affine preparation, including its complete genuine derivative banks. -/
private abbrev originalPrepared (entry : Fin 2) := Corners.Radial.prepared (shifted.get entry)

/-- The original physical programme already admits that exact native affine preparation. -/
private theorem original_admitted (entry : Fin 2) : (PhysicalSources.source true (shifted.get entry)).program.Admits
    ((originalPrepared entry).turningCoefficient 1) := Corners.Radial.admitted (shifted.get entry)

/-- Actual scanner sample lengths provide the two missing positive normalization weights once. -/
private def weightRows : VectorData (Rational × Rational) 2 := vectorOfFn fun entry =>
  ((Corners.Radial.scans.get (shifted.get entry)).traversal.initial.length⁻¹,
    (Corners.Radial.scans.get (shifted.get entry)).traversal.terminal.length⁻¹)

/-- Each saved endpoint weight retains its original independent normalized sample parent. -/
private theorem weights_original (entry : Fin 2) : weightRows.get entry =
    ((Corners.Radial.scans.get (shifted.get entry)).traversal.initial.length⁻¹,
      (Corners.Radial.scans.get (shifted.get entry)).traversal.terminal.length⁻¹) := vectorOfFn_apply _ entry

/-- Both genuine endpoint weights are positive by their retained sample certificates. -/
private theorem weights_positive (entry : Fin 2) :
    0 < (weightRows.get entry).1 ∧ 0 < (weightRows.get entry).2 := by
  rewrite [weights_original]
  exact ⟨Field.inv_pos_direct (Corners.Radial.scans.get (shifted.get entry)).traversal.initial.positive,
    Field.inv_pos_direct (Corners.Radial.scans.get (shifted.get entry)).traversal.terminal.positive⟩

/-- The same shifted segment product keeps its complete original noncollinear normalization cache. -/
private theorem shifted_product (entry : Fin 2) :
    (Corners.Radial.segments.get (shifted.get entry)).product =
      (Corners.Radial.newSegment (shifted.get entry)).product := by
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.elim0 index) index) entry
  · exact congrArg Segment.product segment_two
  · exact congrArg Segment.product segment_three

/-- Actual sample lengths identify both complete normalized segment endpoints with their positive weighted rays. -/
private theorem weighted_endpoints (entry : Fin 2) :
    Turning.point (initial (shifted.get entry)) =
      (⟨(weightRows.get entry).1 * (endpoints.get (shifted.get entry)).1.re,
        (weightRows.get entry).1 * (endpoints.get (shifted.get entry)).1.im⟩ : Canonical) ∧
    Turning.point (Corners.Radial.segments.get (shifted.get entry)).product =
      (⟨(weightRows.get entry).2 * (endpoints.get (shifted.get entry)).2.re,
        (weightRows.get entry).2 * (endpoints.get (shifted.get entry)).2.im⟩ : Canonical) := by
  rewrite [weights_original]
  have actual := Segment.ofNoncollinearComparison_weighted_endpoints
    (Corners.Radial.scans.get (shifted.get entry)) (endpoints.get (shifted.get entry)).1
    (endpoints.get (shifted.get entry)).2
    (Line.segment_edge_real _ _ (originalPrepared entry))
    (Line.segment_edge_imaginary _ _ (originalPrepared entry))
    (originalPrepared entry).edge_start (originalPrepared entry).edge_stop (noncollinear (shifted.get entry))
  exact ⟨(congrArg Turning.point (initial_original (shifted.get entry))).trans
    actual.1, (congrArg Turning.point (shifted_product entry)).trans actual.2⟩

/-- The normalized source curve retains the whole genuinely weighted affine line, not only its endpoints. -/
private theorem weighted_curve (entry : Fin 2) : (actual entry).curve =
    Line.segment
      (⟨(weightRows.get entry).1 * ((endpoints.get (shifted.get entry)).1).re,
        (weightRows.get entry).1 * ((endpoints.get (shifted.get entry)).1).im⟩ : Canonical)
      (⟨(weightRows.get entry).2 * ((endpoints.get (shifted.get entry)).2).re,
        (weightRows.get entry).2 * ((endpoints.get (shifted.get entry)).2).im⟩ : Canonical) :=
  (actual entry).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints entry).1 (weighted_endpoints entry).2)

/-- Adopt the complete saved normalized preparation under only that true weighted-curve equation. -/
private def weightedPrepared (entry : Fin 2) : CurvePrepared
    (Line.segment
      (⟨(weightRows.get entry).1 * ((endpoints.get (shifted.get entry)).1).re,
        (weightRows.get entry).1 * ((endpoints.get (shifted.get entry)).1).im⟩ : Canonical)
      (⟨(weightRows.get entry).2 * ((endpoints.get (shifted.get entry)).2).re,
        (weightRows.get entry).2 * ((endpoints.get (shifted.get entry)).2).im⟩ : Canonical)) 0 1 :=
  (prepared entry).cast (weighted_curve entry)

/-- Genuine source admission transports through that same complete retained preparation view. -/
private theorem weighted_admitted (entry : Fin 2) : (sources.get entry).program.Admits
    ((weightedPrepared entry).turningCoefficient 1) :=
  (admitted entry).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq (weighted_curve entry) (prepared entry) (weightedPrepared entry)
      ((prepared entry).cast_original _).symm 1 time

/-- Retain each missing genuine endpoint-weight homography matrix outside all requests. -/
private def matrixRows : VectorData (Matrix Rational) 2 := vectorOfFn fun entry =>
  Parameter.endpointWeights (weightRows.get entry).1 (weightRows.get entry).2

/-- Every retained matrix is the exact original endpoint-weight constructor. -/
private theorem matrix_original (entry : Fin 2) : matrixRows.get entry =
    Parameter.endpointWeights (weightRows.get entry).1 (weightRows.get entry).2 := vectorOfFn_apply _ entry

/-- Save the genuine positive whole-parameter floor from those same two retained endpoint weights. -/
private def weightFloors : VectorData Rational 2 := vectorOfFn fun entry =>
  min (weightRows.get entry).1 (weightRows.get entry).2

/-- The cached homography denominator floor is the same actual endpoint minimum. -/
private theorem weightFloor_original (entry : Fin 2) : weightFloors.get entry =
    min (weightRows.get entry).1 (weightRows.get entry).2 := vectorOfFn_apply _ entry

/-- Compute only the missing genuine tangent and remainder bounds on each same retained matrix/floor. -/
private def budgetRows : VectorData (Rational × Rational) 2 := vectorOfFn fun entry =>
  let matrix := matrixRows.get entry
  let floor := weightFloors.get entry
  (matrix.determinant ^ 2 / floor ^ 4, (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)

/-- Both saved payments retain the exact original scalar expressions and their genuine parents. -/
private theorem budget_original (entry : Fin 2) :
    (budgetRows.get entry).1 = (matrixRows.get entry).determinant ^ 2 / (weightFloors.get entry) ^ 4 ∧
    (budgetRows.get entry).2 =
      ((matrixRows.get entry).determinant * (matrixRows.get entry).c) ^ 2 / (weightFloors.get entry) ^ 6 := by
  have same := vectorOfFn_apply (fun entry : Fin 2 =>
    let matrix := matrixRows.get entry
    let floor := weightFloors.get entry
    (matrix.determinant ^ 2 / floor ^ 4, (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)) entry
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- The same original affine preparation retains genuine whole-interval zero exclusion from its own raw scan. -/
private theorem original_nonzero (entry : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (originalPrepared entry).position 1 time ≠ 0 :=
  Corners.prepared_nonzero (originalPrepared entry) (Corners.Radial.scans.get (shifted.get entry)) time lower upper
    (Line.segment_defined (endpoints.get (shifted.get entry)).1 (endpoints.get (shifted.get entry)).2 time)

/-- Genuine finite endpoint weighting compares the SAME saved physical-corner and normalized whole observations. -/
private def compared (entry : Fin 2) : NamedEquivalent
    (originalObservation entry).output.name (observations.get entry).output.name :=
  Line.weighted_output_equivalent_ofObservations (endpoints.get (shifted.get entry)).1
    (endpoints.get (shifted.get entry)).2
    (weightRows.get entry).1 (weightRows.get entry).2 (originalPrepared entry) (weightedPrepared entry)
    (matrixRows.get entry) (matrix_original entry) (by decide)
    (weights_positive entry).1 (weights_positive entry).2
    (weightFloors.get entry) (budgetRows.get entry).1 (budgetRows.get entry).2
    (weightFloor_original entry) (budget_original entry).1 (budget_original entry).2
    (PhysicalSources.source true (shifted.get entry)).program (sources.get entry).program
    (original_admitted entry) (weighted_admitted entry) (original_nonzero entry)
    (originalObservation entry).output (observations.get entry).output
    (originalObservation entry).geometric (observations.get entry).geometric
    (originalObservation entry).output_original (observations.get entry).output_original
    (originalObservation entry).geometric_original (observations.get entry).geometric_original

/-- Keep the same complete normalized observation beside its once-completed weighted controller. -/
public def comparisons : DependentVector fun entry : Fin 2 =>
    RefinementProgram.Observation (sources.get entry).program ×
      NamedEquivalent (originalObservation entry).output.name (observations.get entry).output.name :=
  .ofFn fun entry => (observations.get entry, compared entry)

/-- The retained comparison row preserves that very original complete normalized observation. -/
private theorem comparison_observation (entry : Fin 2) :
    (comparisons.get entry).1 = observations.get entry := by
  dsimp only [comparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read the completed genuine physical-corner-to-normalized whole-output comparison without rebuilding any cache. -/
@[expose] public def whole_meaning (entry : Fin 2) : NamedEquivalent
    (originalObservation entry).output.name (observations.get entry).output.name := (comparisons.get entry).2

end Programme

end Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
