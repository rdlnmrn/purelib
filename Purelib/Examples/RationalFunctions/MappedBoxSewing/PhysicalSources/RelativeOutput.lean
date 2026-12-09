module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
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
namespace Jacobian.Boundary.PhysicalSources.Relative.Output

open Purelib.Data
open Purelib.Data.Rat.List
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Read the same signed normalized radial source bank and all its original payloads. -/
private abbrev actual (side : Fin 4) := Scans.sources.get side

/-- Read the same retained normalized curve preparation without rebuilding derivatives. -/
private abbrev prepared (side : Fin 4) := (actual side).prepared

/-- The normalized source scanner retains its original whole unit interval. -/
private theorem interval_unit (side : Fin 4) : (actual side).comparison.interval = ⟨0, 1, by decide⟩ :=
  (Rat.Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(actual side).comparison.start_eq.trans (prepared side).edge_start,
      (actual side).comparison.stop_eq.trans (prepared side).edge_stop⟩

/-- Retain the genuine strict leaf floors of each same normalized independent scan once. -/
private def floorLists : VectorData (List Rational) 4 := vectorOfFn fun side =>
  (actual side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Every retained floor list has its same actual original scan leaves as parents. -/
private theorem floorList_original (side : Fin 4) : floorLists.get side =
    (actual side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) :=
  vectorOfFn_apply _ side

/-- Aggregate only the missing genuine positive normalized whole-source floors once. -/
private def floors : VectorData Rational 4 := vectorOfFn fun side =>
  Minimum.positiveMinimum (floorLists.get side)

/-- Each saved floor is the exact positive-minimum procedure on the same retained list. -/
private theorem floor_original (side : Fin 4) : floors.get side =
    Minimum.positiveMinimum (floorLists.get side) := vectorOfFn_apply _ side

/-- The actual strict scan leaves derive positivity of the same cached whole-source floor. -/
private theorem floor_positive (side : Fin 4) : 0 < floors.get side :=
  ((actual side).comparison.traversal.cover.leaves_floor_positive
    (floorLists.get side) (floorList_original side)).trans_eq (floor_original side).symm

/-- The same retained leaf certificates pay the actual normalized whole-source norm bound. -/
private theorem norm_lower (side : Fin 4) (time : Rational)
    (inside : Rat.Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get side ≤ (Path.value (prepared side).edge 1 time).norm := by
  have contained : (actual side).comparison.interval.Contains time :=
    Eq.ndrec (motive := fun interval : Rat.Interval.Bounds => interval.Contains time) inside
      (interval_unit side).symm
  exact (floor_original side).trans_le ((actual side).comparison.traversal.cover.norm_one_lower
    (floorLists.get side) (floorList_original side) contained)

/-- The exact scalar derivative family retains both original cleared-coordinate polynomial owners. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Cache only missing scalar derivative tables once before every programme and request. -/
private def partialRows : VectorData PartialBank 4 := vectorOfFn fun side => (prepared side).edge.derivatives

/-- Each derivative row reads the original formal polynomial procedure on its same retained edge. -/
private theorem partials_original (side : Fin 4) : partialRows.get side = (prepared side).edge.derivatives :=
  vectorOfFn_apply _ side

/-- Bound all four true scalar coordinate/derivative tables on the original whole interval. -/
private def boundRow (side : Fin 4) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (prepared side).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (prepared side).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partialRows.get side).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partialRows.get side).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Retain the missing four-Horner tuples once in the same original side order. -/
private def boundRows : VectorData (VectorData Horner 4) 4 := vectorOfFn boundRow

/-- Each retained bound tuple is its exact original four-table procedure. -/
private theorem bounds_original (side : Fin 4) : boundRows.get side = boundRow side := vectorOfFn_apply _ side

/-- Construct only the missing normalized whole-source angular quotient from its saved tables. -/
private def rawRows : VectorData RationalPolynomial 4 := vectorOfFn fun side =>
  (prepared side).turningExpression (partialRows.get side) 1

/-- Every actual quotient keeps its full original edge and derivative constructor inputs. -/
private theorem raw_original (side : Fin 4) : rawRows.get side =
    (prepared side).turningExpression (partialRows.get side) 1 := vectorOfFn_apply _ side

/-- The genuine affine-source type retains its actual floor and all four scalar budget indices. -/
private abbrev Source (side : Fin 4) := RefinementProgram.AffineSource (rawRows.get side) ⟨0, 1⟩
  (floors.get side) (((boundRows.get side).get 0).value + ((boundRows.get side).get 1).value)
  ((1 - 0 : Rational) ^ 2 *
    ((((boundRows.get side).get 0).value + ((boundRows.get side).get 1).value) *
      (((boundRows.get side).get 2).value + ((boundRows.get side).get 3).value)))

/-- Build only the missing whole angular programme from those same genuine saved bounds. -/
private def sourceRow (side : Fin 4) : Source side :=
  (prepared side).horner_source ⟨0, 1, by decide⟩ (partialRows.get side)
    ((boundRows.get side).get 0) ((boundRows.get side).get 1)
    ((boundRows.get side).get 2) ((boundRows.get side).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (floors.get side) (floor_positive side)
    (norm_lower side) (rawRows.get side) (raw_original side)

/-- Cache each new complete affine source once outside all observations and requests. -/
private def sources : DependentVector Source := .ofFn sourceRow

/-- The same normalized source curve has its genuine unit denominator domain. -/
private theorem defined (side : Fin 4) (time : Rational) : (actual side).curve.denominatorAt time ≠ 0 := by
  have same := (congrArg (fun curve => curve.denominatorAt time) (actual side).curve_original).trans
    (Line.segment_denominator _ _ time)
  intro zero
  exact (by decide : (1 : Canonical) ≠ 0) (same.symm.trans zero)

/-- Derive the actual normalized whole-programme admission from its same retained formal tables and domain. -/
private theorem admitted (side : Fin 4) :
    (sources.get side).program.Admits ((prepared side).turningCoefficient 1) :=
  (prepared side).turningExpression_affineSource_admitted_of_domain
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (partialRows.get side) (partials_original side) (rawRows.get side) (raw_original side)
    _ _ _ (sources.get side) (fun time _ _ => defined side (0 + (1 - 0) * time))

/-- Materialize only the genuinely missing complete normalized whole-programme observations once. -/
private def observations : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (sources.get side).program :=
  .ofFn fun side => RefinementProgram.Observation.prepare (sources.get side).program

/-- Read each same complete already-retained Relative programme observation. -/
public abbrev originalObservation (side : Fin 4) :=
  Jacobian.Boundary.PhysicalSources.Relative.observations.get side

/-- Read the same independent raw reference line through its exact original curve equation. -/
private def originalPrepared (side : Fin 4) : CurvePrepared
    (Line.segment (Scans.starts.get side) (Scans.finishes.get side)) 0 1 :=
  (Scans.linePreparations.get side).cast (Scans.line_curve_original side)

/-- The true curve-index view admits the same retained Relative programme without another preparation. -/
private theorem original_admitted (side : Fin 4) : (programs.get side).Admits
    ((originalPrepared side).turningCoefficient 1) :=
  (Scans.line_admitted side).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq (Scans.line_curve_original side) (Scans.linePreparations.get side)
      (originalPrepared side) ((Scans.linePreparations.get side).cast_original _).symm 1 time

/-- Actual scanner sample lengths provide the two missing positive normalization weights once. -/
private def weightRows : VectorData (Rational × Rational) 4 := vectorOfFn fun side =>
  ((Scans.lineScans.get side).traversal.initial.length⁻¹, (Scans.lineScans.get side).traversal.terminal.length⁻¹)

/-- Each saved endpoint weight retains its original independent normalized sample parent. -/
private theorem weights_original (side : Fin 4) : weightRows.get side =
    ((Scans.lineScans.get side).traversal.initial.length⁻¹,
      (Scans.lineScans.get side).traversal.terminal.length⁻¹) := vectorOfFn_apply _ side

/-- Both genuine endpoint weights are positive by their retained sample certificates. -/
private theorem weights_positive (side : Fin 4) :
    0 < (weightRows.get side).1 ∧ 0 < (weightRows.get side).2 := by
  rewrite [weights_original]
  exact ⟨Field.inv_pos_direct (Scans.lineScans.get side).traversal.initial.positive,
    Field.inv_pos_direct (Scans.lineScans.get side).traversal.terminal.positive⟩

/-- The actual normalized endpoints are the same retained raw endpoints with those positive sample weights. -/
private theorem weighted_endpoints (side : Fin 4) :
    Purelib.Geometry.Rational.Polygon.Turning.point (Scans.lineScans.get side).traversal.initial.direction =
      (⟨(weightRows.get side).1 * (Scans.starts.get side).re,
        (weightRows.get side).1 * (Scans.starts.get side).im⟩ : Canonical) ∧
    Purelib.Geometry.Rational.Polygon.Turning.point (Scans.segments.get side).product =
      (⟨(weightRows.get side).2 * (Scans.finishes.get side).re,
        (weightRows.get side).2 * (Scans.finishes.get side).im⟩ : Canonical) := by
  rewrite [weights_original]
  dsimp only [Scans.segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofAffineComparison_weighted_endpoints (Scans.lineScans.get side)
    (Scans.starts.get side) (Scans.finishes.get side) (Scans.line_real side) (Scans.line_imaginary side)
    (Scans.linePreparations.get side).edge_start (Scans.linePreparations.get side).edge_stop
    (Scans.pivots.get side) (Scans.products side)

/-- The normalized source curve retains the whole genuinely weighted affine line, not only its endpoints. -/
private theorem weighted_curve (side : Fin 4) : (actual side).curve =
    Line.segment
      (⟨(weightRows.get side).1 * (Scans.starts.get side).re,
        (weightRows.get side).1 * (Scans.starts.get side).im⟩ : Canonical)
      (⟨(weightRows.get side).2 * (Scans.finishes.get side).re,
        (weightRows.get side).2 * (Scans.finishes.get side).im⟩ : Canonical) :=
  (actual side).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints side).1 (weighted_endpoints side).2)

/-- Adopt the complete saved normalized preparation under only that true weighted-curve equation. -/
private def weightedPrepared (side : Fin 4) : CurvePrepared
    (Line.segment
      (⟨(weightRows.get side).1 * (Scans.starts.get side).re,
        (weightRows.get side).1 * (Scans.starts.get side).im⟩ : Canonical)
      (⟨(weightRows.get side).2 * (Scans.finishes.get side).re,
        (weightRows.get side).2 * (Scans.finishes.get side).im⟩ : Canonical)) 0 1 :=
  (prepared side).cast (weighted_curve side)

/-- Genuine source admission transports through that same complete retained preparation view. -/
private theorem weighted_admitted (side : Fin 4) : (sources.get side).program.Admits
    ((weightedPrepared side).turningCoefficient 1) :=
  (admitted side).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq (weighted_curve side) (prepared side) (weightedPrepared side)
      ((prepared side).cast_original _).symm 1 time

/-- Retain each missing genuine endpoint-weight homography matrix outside all requests. -/
private def matrixRows : VectorData (Matrix2 Rational) 4 := vectorOfFn fun side =>
  Parameter.endpointWeights (weightRows.get side).1 (weightRows.get side).2

/-- Every retained matrix is the exact original endpoint-weight constructor. -/
private theorem matrix_original (side : Fin 4) : matrixRows.get side =
    Parameter.endpointWeights (weightRows.get side).1 (weightRows.get side).2 := vectorOfFn_apply _ side

/-- Save the genuine positive whole-parameter floor from those same two retained endpoint weights. -/
private def weightFloors : VectorData Rational 4 := vectorOfFn fun side =>
  min (weightRows.get side).1 (weightRows.get side).2

/-- The cached homography denominator floor is the same actual endpoint minimum. -/
private theorem weightFloor_original (side : Fin 4) : weightFloors.get side =
    min (weightRows.get side).1 (weightRows.get side).2 := vectorOfFn_apply _ side

/-- Compute only the missing genuine tangent and remainder bounds on each same retained matrix/floor. -/
private def budgetRows : VectorData (Rational × Rational) 4 := vectorOfFn fun side =>
  let matrix := matrixRows.get side
  let floor := weightFloors.get side
  (matrix.determinant ^ 2 / floor ^ 4, (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)

/-- Both saved payments retain the exact original scalar expressions and their genuine parents. -/
private theorem budget_original (side : Fin 4) :
    (budgetRows.get side).1 = (matrixRows.get side).determinant ^ 2 / (weightFloors.get side) ^ 4 ∧
    (budgetRows.get side).2 =
      ((matrixRows.get side).determinant * (matrixRows.get side).c) ^ 2 / (weightFloors.get side) ^ 6 := by
  have same := vectorOfFn_apply (fun side : Fin 4 =>
    let matrix := matrixRows.get side
    let floor := weightFloors.get side
    (matrix.determinant ^ 2 / floor ^ 4, (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)) side
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Genuine independent whole-line clearance excludes zero along the original raw preparation. -/
private theorem original_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (originalPrepared side).position 1 time ≠ 0 := by
  have inside : (Scans.lineScans.get side).interval.Contains time :=
    Eq.ndrec (motive := fun interval : Rat.Interval.Bounds => interval.Contains time) ⟨lower, upper⟩
      (Scans.line_scan_interval side).symm
  have nonzero := Path.value_ne_zero (Scans.lineScans.get side).traversal.cover 1 inside
  intro zero
  exact nonzero ((Scans.line_value side time).trans
    (((Scans.linePreparations.get side).cast_position (Scans.line_curve_original side) 1 time).symm.trans zero))

/-- Genuine finite endpoint weighting compares the SAME saved Relative and normalized whole observations. -/
private def compared (side : Fin 4) : NamedEquivalent
    (originalObservation side).output.name (observations.get side).output.name :=
  Line.weighted_output_equivalent_ofObservations (Scans.starts.get side) (Scans.finishes.get side)
    (weightRows.get side).1 (weightRows.get side).2 (originalPrepared side) (weightedPrepared side)
    (matrixRows.get side) (matrix_original side) (by decide)
    (weights_positive side).1 (weights_positive side).2
    (weightFloors.get side) (budgetRows.get side).1 (budgetRows.get side).2
    (weightFloor_original side) (budget_original side).1 (budget_original side).2
    (programs.get side) (sources.get side).program
    (original_admitted side) (weighted_admitted side) (original_nonzero side)
    (originalObservation side).output (observations.get side).output
    (originalObservation side).geometric (observations.get side).geometric
    (originalObservation side).output_original (observations.get side).output_original
    (originalObservation side).geometric_original (observations.get side).geometric_original

/-- Keep the same complete normalized observation beside its once-completed weighted controller. -/
private def comparisons : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (sources.get side).program ×
      NamedEquivalent (originalObservation side).output.name (observations.get side).output.name :=
  .ofFn fun side => (observations.get side, compared side)

/-- The retained comparison row preserves that very original complete normalized observation. -/
private theorem comparison_observation (side : Fin 4) :
    (comparisons.get side).1 = observations.get side := by
  dsimp only [comparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read the completed genuine Relative-to-normalized whole-output comparison without rebuilding any cache. -/
private def whole_meaning (side : Fin 4) : NamedEquivalent
    (originalObservation side).output.name (observations.get side).output.name := (comparisons.get side).2

/-- Read the same completed fourteen-table radial observation and its saved folds. -/
private abbrev observed (side : Fin 4) := Scans.radialObservations side

/-- Its sole whole-curve row is the same original supplied normalized source curve. -/
private theorem observed_curve (side : Fin 4) : (observed side).chords.curves 0 = (actual side).curve := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) (source : Segment.Sources segment) :
      Realization.Sources.curve
        (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
          segment (.nil segment.product))
          (show Realization.Sources (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift)
            base () [] segment (.nil segment.product)) from by
            dsimp only [Realization.Sources]
            exact ⟨source, PUnit.unit⟩) (0 : Fin 1) = source.curve := rfl
  exact ((observed side).chords.curves_eq 0).trans (clause (Scans.segments.get side) (actual side))

/-- The sole table preparation is the complete same supplied preparation under erased curve transport. -/
private theorem observed_prepared (side : Fin 4) : HEq ((observed side).chords.whole.get 0) (prepared side) := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) (source : Segment.Sources segment) :
      HEq (Realization.Sources.prepared
        (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
          segment (.nil segment.product))
          (show Realization.Sources (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift)
            base () [] segment (.nil segment.product)) from by
            dsimp only [Realization.Sources]
            exact ⟨source, PUnit.unit⟩) (0 : Fin 1)) source.prepared := HEq.rfl
  exact (heq_of_eq ((observed side).chords.whole_eq 0)).trans
    ((CurvePrepared.cast_original _ _).trans (clause (Scans.segments.get side) (actual side)))

/-- Actual source admission concerns that same retained table preparation, not another curve factory. -/
private theorem observed_admitted (side : Fin 4) : (sources.get side).program.Admits
    (((observed side).chords.whole.get 0).turningCoefficient 1) :=
  (admitted side).congr fun time _ _ =>
    (CurvePrepared.turningCoefficient_heq (observed_curve side) ((observed side).chords.whole.get 0)
      (prepared side) (observed_prepared side) 1 time).symm

/-- Only the missing one-row programme spine is built from the same already-retained cell programmes. -/
private def rowWords : VectorData (List RefinementProgram) 4 := vectorOfFn fun side =>
  List.ofFn ((observed side).programRows.programs.get 0)

/-- The row word retains the same actual cell programmes in original bounded order. -/
private theorem rowWord_original (side : Fin 4) : rowWords.get side =
    List.ofFn ((observed side).programRows.programs.get 0) := vectorOfFn_apply _ side

/-- The exact original radial cell-occurrence type retains the sole row and its genuine cell indices. -/
private abbrev Cell (side : Fin 4) := (entry : Fin 1) × Fin ((observed side).chords.partitions.get entry).count

/-- The original one-segment realization has exactly its sole bounded row occurrence. -/
private theorem positions (side : Fin 4) : (Scans.original side).positions = [0] :=
  (Scans.original side).positions_eq.trans rfl

/-- The same complete original radial word is exactly the retained sole row's cell word. -/
private theorem cell_word (side : Fin 4) :
    (observed side).summary.occurrences.map (fun cell => ((observed side).programRows.programs.get cell.1) cell.2) =
      rowWords.get side := by
  let rows (entry : Fin 1) : List (Cell side) := List.ofFn fun cell => ⟨entry, cell⟩
  let program (cell : Cell side) := ((observed side).programRows.programs.get cell.1) cell.2
  have cells : (observed side).summary.occurrences = (Scans.original side).positions.flatMap rows :=
    (observed side).summary.occurrences_eq.trans
      (Primitive.wordCells_eq (observed side).chords.partitions (Scans.original side).positions)
  have single {Item : Type} (row : Fin 1 → List Item) : ([0] : List (Fin 1)).flatMap row = row 0 := by
    change row 0 ++ [] = row 0
    exact List.append_nil _
  have ordered : (observed side).summary.occurrences = rows 0 := cells.trans
    ((congrArg (fun word : List (Fin 1) => word.flatMap rows) (positions side)).trans (single rows))
  exact (congrArg (List.map program) ordered).trans
    (Purelib.Data.List.OfFn.Basic.map_ofFn.trans (rowWord_original side).symm)

/-- The supplied whole radial output is that same row's actual programme fold. -/
private theorem radial_output_original (side : Fin 4) : (observed side).summary.folds.1 =
    RefinementProgram.outputSum (rowWords.get side) :=
  (observed side).summary.folds_output.trans
    (congrArg RefinementProgram.outputSum (cell_word side))

/-- The supplied whole radial geometry is the same row's actual geometric fold. -/
private theorem radial_geometric_original (side : Fin 4) : (observed side).summary.folds.2 =
    RefinementProgram.geometricSum (rowWords.get side) :=
  (observed side).summary.folds_geometric.trans
    (congrArg RefinementProgram.geometricSum (cell_word side))

/-- The genuine original partition telescope compares both supplied complete whole/radial observations. -/
private def rowCompared (side : Fin 4) : NamedEquivalent
    (observations.get side).output.name (observed side).summary.folds.1.name :=
  ((observed side).chords.whole.get 0).partition_output_equivalent_ofObservations 1
    ((observed side).chords.partitions.get 0)
    (Line.Radial.cellAt ((observed side).chords.partitions.get 0)) (fun _ => rfl)
    ((observed side).programRows.physical.get 0) (sources.get side).program (observed_admitted side)
    ((observed side).programRows.programs.get 0) (fun cell => (observed side).admitted 0 cell)
    (rowWords.get side) (rowWord_original side) ((observed side).programRows.heads.get 0)
    (fun cell => (observed side).heads_original 0 cell)
    (observations.get side).output (observed side).summary.folds.1
    (observations.get side).output_original (radial_output_original side)
    (observations.get side).geometric (observed side).summary.folds.2
    (observations.get side).geometric_original (radial_geometric_original side)

/-- Cache the same supplied target folds beside their once-completed partition controller. -/
private def rowComparisons : DependentVector fun side : Fin 4 =>
    (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed ×
      Purelib.Approximation.Gaussian.Geometric.GeometricApproximation) ×
      NamedEquivalent (observations.get side).output.name (observed side).summary.folds.1.name :=
  .ofFn fun side => ((observed side).summary.folds, rowCompared side)

/-- The exact anchored Relative reading retains both endpoint folds, period and independent scanner count. -/
public abbrev SourceReading (side : Fin 4) := Endpoint.Reading (originalObservation side).output
    (Scans.firstAnchors.get side).fold.1 (Scans.lastAnchor side).fold.1
    Traces.Sources.Chords.Anchors.canonicalFolds.1 (Scans.scans.get side).traversal.crossings

/-- The actual canonical endpoint-plus-period expression preserves all original anchor and count parents. -/
@[expose] public def relativeValue (side : Fin 4) : CoherentNamed :=
  CoherentNamed.add (subtractName (Scans.lastAnchor side).fold.1 (Scans.firstAnchors.get side).fold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((Scans.scans.get side).traversal.crossings : Canonical))
      Traces.Sources.Chords.Anchors.canonicalFolds.1)

/-- The physical reading keeps its actual frame-form output beside the whole anchored Relative term. -/
public abbrev PhysicalReading (side : Fin 4) := NamedEquivalent
    (Normalized.Output.physicalHead false side).name
    (CoherentNamed.add (angularObservations.get side) (relativeValue side)).name

/-- Complete both derived controllers once beside the SAME saved original Relative observation.

The physical split comes from the original full-vector angular admission
and its retained programme observations. Its Relative term is interpreted
through genuine endpoint weighting, the original partition telescope and
the SAME independent scan/anchor/period bank; no residual is discarded.
-/
public def sourceReadings : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (programs.get side) × (SourceReading side × PhysicalReading side) :=
  .ofFn fun side =>
    let relative : SourceReading side :=
      (whole_meaning side).trans ((rowComparisons.get side).2.trans (Scans.radial_reading side))
    let physical : PhysicalReading side :=
      (Jacobian.Boundary.PhysicalSources.Relative.source_meaning side).trans
        (Congruence.coherentAdd_respects (angularObservations.get side) (angularObservations.get side)
          (originalObservation side).output (relativeValue side)
          (NamedEquivalent.refl (angularObservations.get side).name) relative)
    (originalObservation side, (relative, physical))

/-- The completed result retains the same whole original Relative observation payload. -/
private theorem source_observation_original (side : Fin 4) :
    (sourceReadings.get side).1 = originalObservation side := by
  dsimp only [sourceReadings]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read the already-completed genuine source-to-independent-scanner canonical controller. -/
private def source_reading (side : Fin 4) : SourceReading side := (sourceReadings.get side).2.1

/-- Read the original physical source split with its full frame output and anchored Relative period term. -/
@[expose] public def physical_side_reading (side : Fin 4) : PhysicalReading side := (sourceReadings.get side).2.2

end Jacobian.Boundary.PhysicalSources.Relative.Output

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
