module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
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
namespace Jacobian.Boundary.PhysicalSources.Normalized.Output

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.List
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → TurningRealization
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the same complete normalized radial-source tuple at its actual original physical occurrence. -/
private abbrev actual (kind : Bool) (side : Fin 4) := Period.supplied (kind, side)
/-- Read only each retained normalized source preparation; no Gaussian or quotient table is reconstructed. -/
private abbrev prepared (kind : Bool) (side : Fin 4) := (actual kind side).prepared
/-- The same independent normalized source scan retains its original unit interval. -/
private theorem interval_unit (kind : Bool) (side : Fin 4) :
    (actual kind side).comparison.interval = ⟨0, 1, by decide⟩ :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(actual kind side).comparison.start_eq.trans (prepared kind side).edge_start,
      (actual kind side).comparison.stop_eq.trans (prepared kind side).edge_stop⟩
/-- Materialize only the missing whole-source lists of the actual normalized SOURCE scan's strict leaf floors. -/
private def floorLists : VectorData (List Rational × List Rational) 4 := vectorOfFn fun side =>
  ((actual false side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor),
    (actual true side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
/-- Read the same source-scan strict-floor inventory in its retained side/corner order. -/
private def floorList (kind : Bool) (side : Fin 4) : List Rational :=
  Bool.casesOn kind (floorLists.get side).1 (floorLists.get side).2
/-- Every floor list reads those same actual normalized source-cover leaves without another scan. -/
private theorem floorList_original (kind : Bool) (side : Fin 4) : floorList kind side =
    (actual kind side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) := by
  cases kind <;> dsimp only [floorList, floorLists] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Compute each genuinely missing whole-source floor aggregate once from its same retained source-scan inventory. -/
private def floors : VectorData (Rational × Rational) 4 := vectorOfFn fun side =>
  (Minimum.positiveMinimum (floorList false side), Minimum.positiveMinimum (floorList true side))
/-- Read the same whole-source floor before source-entry callbacks. -/
private def floor (kind : Bool) (side : Fin 4) : Rational := Bool.casesOn kind (floors.get side).1 (floors.get side).2
/-- Every whole-source aggregate belongs to its actual source-comparison leaf list. -/
private theorem floor_original (kind : Bool) (side : Fin 4) :
    floor kind side = Minimum.positiveMinimum (floorList kind side) := by
  cases kind <;> dsimp only [floor, floors] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Actual strict source-cover leaves prove the same cached whole-source norm floor positive. -/
private theorem floor_positive (kind : Bool) (side : Fin 4) : 0 < floor kind side :=
  ((actual kind side).comparison.traversal.cover.leaves_floor_positive
    (floorList kind side) (floorList_original kind side)).trans_eq (floor_original kind side).symm
/-- The retained whole source scan certifies its normalized preparation throughout the unit interval. -/
private theorem norm_lower (kind : Bool) (side : Fin 4) (time : Rational)
    (inside : Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floor kind side ≤ (Path.value (prepared kind side).edge 1 time).norm := by
  have contained : (actual kind side).comparison.interval.Contains time := by
    rewrite [interval_unit]
    exact inside
  exact (floor_original kind side).trans_le
    ((actual kind side).comparison.traversal.cover.norm_one_lower
      (floorList kind side) (floorList_original kind side) contained)
/-- The genuinely missing normalized whole-source derivative bank keeps both exact retained polynomial coordinates. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2
/-- Materialize the missing normalized whole-source formal derivatives once outside every program request. -/
private def partialRows : VectorData (PartialBank × PartialBank) 4 := vectorOfFn fun side =>
  ((prepared false side).edge.derivatives, (prepared true side).edge.derivatives)
/-- Read the same exact normalized whole-source partial bank. -/
private def partials (kind : Bool) (side : Fin 4) : PartialBank :=
  Bool.casesOn kind (partialRows.get side).1 (partialRows.get side).2
/-- Each retained normalized partial row is its original formal polynomial derivative. -/
private theorem partials_original (kind : Bool) (side : Fin 4) :
    partials kind side = (prepared kind side).edge.derivatives := by
  cases kind <;> dsimp only [partials, partialRows] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Construct the missing four scalar Horner bounds on the same original normalized source preparation. -/
private def boundRow (kind : Bool) (side : Fin 4) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (prepared kind side).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (prepared kind side).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partials kind side).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partials kind side).get 1) ⟨0, 1, by decide⟩) .nil)))
/-- Retain all missing normalized whole-source scalar bounds in the same original four occurrence rows. -/
private def boundRows : VectorData (VectorData Horner 4 × VectorData Horner 4) 4 :=
  vectorOfFn fun side => (boundRow false side, boundRow true side)
/-- Read the same scalar bound tuple before building a source program. -/
private def bounds (kind : Bool) (side : Fin 4) : VectorData Horner 4 :=
  Bool.casesOn kind (boundRows.get side).1 (boundRows.get side).2
/-- Each bound getter returns the exact same four-table producer tuple. -/
private theorem bounds_original (kind : Bool) (side : Fin 4) : bounds kind side = boundRow kind side := by
  cases kind <;> dsimp only [bounds, boundRows] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Materialize only the missing normalized whole-source angular quotient from its same original formal tables. -/
private def rawRows := vectorOfFn fun side : Fin 4 =>
  ((prepared false side).turningExpression (partials false side) 1,
    (prepared true side).turningExpression (partials true side) 1)
/-- Read the same retained normalized whole-source raw quotient. -/
private def raw (kind : Bool) (side : Fin 4) : RationalPolynomial :=
  Bool.casesOn kind (rawRows.get side).1 (rawRows.get side).2
/-- Each retained raw quotient has the exact same original angular-expression producer. -/
private theorem raw_original (kind : Bool) (side : Fin 4) :
    raw kind side = (prepared kind side).turningExpression (partials kind side) 1 := by
  cases kind <;> dsimp only [raw, rawRows] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- The same normalized source occurrence retains its true floor and scalar numerator budgets as indices. -/
private abbrev Source (kind : Bool) (side : Fin 4) := RefinementProgram.AffineSource
  (raw kind side) ⟨0, 1⟩ (floor kind side) (((bounds kind side).get 0).value + ((bounds kind side).get 1).value)
  ((1 - 0 : Rational) ^ 2 *
    ((((bounds kind side).get 0).value + ((bounds kind side).get 1).value) *
      (((bounds kind side).get 2).value + ((bounds kind side).get 3).value)))
/-- Construct only each missing normalized whole angular program from its genuine saved preparation and bounds. -/
private def sourceRow (kind : Bool) (side : Fin 4) : Source kind side :=
  (prepared kind side).horner_source ⟨0, 1, by decide⟩ (partials kind side)
    ((bounds kind side).get 0) ((bounds kind side).get 1)
    ((bounds kind side).get 2) ((bounds kind side).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (floor kind side) (floor_positive kind side)
    (norm_lower kind side) (raw kind side) (raw_original kind side)
/-- Keep the eight genuinely missing normalized whole sources outside all observation and request callbacks. -/
private def sourceRows : DependentVector fun side : Fin 4 => Source false side × Source true side :=
  .ofFn fun side => (sourceRow false side, sourceRow true side)
/-- Read the same normalized whole-source tuple with its original occurrence and exact budget indices. -/
private def source (kind : Bool) (side : Fin 4) : Source kind side :=
  Bool.casesOn (motive := fun kind => Source kind side) kind (sourceRows.get side).1 (sourceRows.get side).2
/-- The same actual normalized radial-source curve is genuinely defined at every retained physical time. -/
private theorem defined (kind : Bool) (side : Fin 4) (time : Rational) :
    (actual kind side).curve.denominatorAt time ≠ 0 := by
  rewrite [(actual kind side).curve_original]
  exact Purelib.RationalFunctions.Curve.Canonical.Line.segment_defined _ _ time
/-- The normalized whole program admits the SAME saved preparation's actual angular coefficient. -/
private theorem admitted (kind : Bool) (side : Fin 4) :
    (source kind side).program.Admits ((prepared kind side).turningCoefficient 1) :=
  (prepared kind side).turningExpression_affineSource_admitted_of_domain
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (partials kind side) (partials_original kind side) (raw kind side) (raw_original kind side)
    _ _ _ (source kind side) (fun time _ _ => defined kind side (0 + (1 - 0) * time))
/-- Materialize each missing original physical whole-program output head once without rebuilding its source. -/
public def physicalHeads : VectorData (CoherentNamed × CoherentNamed) 4 := vectorOfFn fun side =>
  ((PhysicalSources.source false side).program.output, (PhysicalSources.source true side).program.output)
/-- Retain both genuine physical whole-program geometries before their actual comparison is produced. -/
public def physicalGeometries : VectorData (GeometricApproximation × GeometricApproximation) 4 :=
  vectorOfFn fun side =>
    ((PhysicalSources.source false side).program.geometric, (PhysicalSources.source true side).program.geometric)
/-- Materialize each newly required normalized whole-source output head once. -/
private def normalizedHeads : VectorData (CoherentNamed × CoherentNamed) 4 := vectorOfFn fun side =>
  ((source false side).program.output, (source true side).program.output)
/-- Keep the same genuinely missing normalized whole-source geometries beside their actual heads. -/
private def normalizedGeometries : VectorData (GeometricApproximation × GeometricApproximation) 4 :=
  vectorOfFn fun side => ((source false side).program.geometric, (source true side).program.geometric)
/-- Read the same actual original physical side or corner line's retained endpoint tuple. -/
@[expose] public def rawEndpoints (kind : Bool) (side : Fin 4) : Canonical × Canonical :=
  Bool.casesOn kind (PhysicalSources.Side.endpoints.get side) (PhysicalSources.Affine.endpoints.get side)
/-- Read only the existing actual raw affine-line preparation, preserving its complete supplied cache. -/
@[expose] public def rawPrepared (kind : Bool) (side : Fin 4) :
    CurvePrepared (Line.segment (rawEndpoints kind side).1 (rawEndpoints kind side).2) 0 1 :=
  Bool.casesOn (motive := fun kind =>
    CurvePrepared (Line.segment (rawEndpoints kind side).1 (rawEndpoints kind side).2) 0 1)
    kind (PhysicalSources.Side.prepared side) (PhysicalSources.Affine.prepared side)
/-- Read the same retained original raw-line scanner used to construct each normalized Segment. -/
private def rawScan (kind : Bool) (side : Fin 4) : Comparison (rawPrepared kind side).edge (1 : Rational) :=
  Bool.casesOn (motive := fun kind => Comparison (rawPrepared kind side).edge (1 : Rational))
    kind (sides.get side) (corners.get side)
/-- Compute each missing pair of positive inverse weights once from those original raw endpoint samples. -/
private def weightRows : VectorData ((Rational × Rational) × (Rational × Rational)) 4 := vectorOfFn fun side =>
  (((rawScan false side).traversal.initial.length⁻¹, (rawScan false side).traversal.terminal.length⁻¹),
    ((rawScan true side).traversal.initial.length⁻¹, (rawScan true side).traversal.terminal.length⁻¹))
/-- Read the same positive endpoint-weight cache before any comparison or observation request. -/
private def weights (kind : Bool) (side : Fin 4) : Rational × Rational :=
  Bool.casesOn kind (weightRows.get side).1 (weightRows.get side).2
/-- Every retained weight pair belongs to the exact two original positive raw scan samples. -/
private theorem weights_original (kind : Bool) (side : Fin 4) : weights kind side =
    ((rawScan kind side).traversal.initial.length⁻¹, (rawScan kind side).traversal.terminal.length⁻¹) := by
  cases kind <;> dsimp only [weights, weightRows] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Both actual inverse sample lengths are genuinely positive. -/
private theorem weights_positive (kind : Bool) (side : Fin 4) :
    0 < (weights kind side).1 ∧ 0 < (weights kind side).2 := by
  rewrite [weights_original]
  exact ⟨Field.inv_pos_direct (rawScan kind side).traversal.initial.positive,
    Field.inv_pos_direct (rawScan kind side).traversal.terminal.positive⟩
/-- Genuine sample lengths identify BOTH actual normalized endpoints as the same positive-weighted raw endpoints. -/
private theorem weighted_endpoints (kind : Bool) (side : Fin 4) :
    Turning.point (Period.initial (kind, side)) =
      (⟨(weights kind side).1 * (rawEndpoints kind side).1.re,
        (weights kind side).1 * (rawEndpoints kind side).1.im⟩ : Canonical) ∧
    Turning.point (Period.segment (kind, side)).product =
      (⟨(weights kind side).2 * (rawEndpoints kind side).2.re,
        (weights kind side).2 * (rawEndpoints kind side).2.im⟩ : Canonical) := by
  rewrite [weights_original]
  cases kind
  · have original := Segment.ofAffineComparison_weighted_endpoints (sides.get side)
      (PhysicalSources.Side.endpoints.get side).1 (PhysicalSources.Side.endpoints.get side).2
      (Line.segment_edge_real _ _ (PhysicalSources.Side.prepared side))
      (Line.segment_edge_imaginary _ _ (PhysicalSources.Side.prepared side))
      (Line.segment_edge_start _ _ (PhysicalSources.Side.prepared side))
      (Line.segment_edge_stop _ _ (PhysicalSources.Side.prepared side)) (pivot side) (side_products side)
    rewrite [Segment.ofAffineComparison_product] at original
    exact ⟨original.1, (congrArg Turning.point (side_product side)).trans original.2⟩
  · have original := Segment.ofNoncollinearComparison_weighted_endpoints (corners.get side)
      (PhysicalSources.Affine.endpoints.get side).1 (PhysicalSources.Affine.endpoints.get side).2
      (Line.segment_edge_real _ _ (PhysicalSources.Affine.prepared side))
      (Line.segment_edge_imaginary _ _ (PhysicalSources.Affine.prepared side))
      (Line.segment_edge_start _ _ (PhysicalSources.Affine.prepared side))
      (Line.segment_edge_stop _ _ (PhysicalSources.Affine.prepared side)) (corner_noncollinear side)
    rewrite [Segment.ofNoncollinearComparison_product] at original
    exact ⟨original.1, (congrArg Turning.point (corner_product side)).trans original.2⟩
/-- The normalized source retains exactly the positive-weighted original affine line as its full rational curve. -/
private theorem weighted_curve (kind : Bool) (side : Fin 4) : (actual kind side).curve =
    Line.segment
      (⟨(weights kind side).1 * (rawEndpoints kind side).1.re,
        (weights kind side).1 * (rawEndpoints kind side).1.im⟩ : Canonical)
      (⟨(weights kind side).2 * (rawEndpoints kind side).2.re,
        (weights kind side).2 * (rawEndpoints kind side).2.im⟩ : Canonical) :=
  (actual kind side).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints kind side).1 (weighted_endpoints kind side).2)
/-- Adopt the same entire normalized preparation under only its true full weighted-curve equation. -/
private def weightedPrepared (kind : Bool) (side : Fin 4) : CurvePrepared
    (Line.segment
      (⟨(weights kind side).1 * (rawEndpoints kind side).1.re,
        (weights kind side).1 * (rawEndpoints kind side).1.im⟩ : Canonical)
      (⟨(weights kind side).2 * (rawEndpoints kind side).2.re,
        (weights kind side).2 * (rawEndpoints kind side).2.im⟩ : Canonical)) 0 1 :=
  (prepared kind side).cast (weighted_curve kind side)
/-- The retained normalized program genuinely admits its SAME weighted-curve preparation coefficient. -/
private theorem weighted_admitted (kind : Bool) (side : Fin 4) :
    (source kind side).program.Admits ((weightedPrepared kind side).turningCoefficient 1) := by
  apply (admitted kind side).congr
  intro time _ _
  dsimp only [weightedPrepared, CurvePrepared.turningCoefficient]
  rewrite [CurvePrepared.cast_position, CurvePrepared.cast_tangent]
  rfl
/-- Retain each missing endpoint-weight parameter matrix once outside all comparison requests. -/
private def matrixRows : VectorData (Matrix2 Rational × Matrix2 Rational) 4 := vectorOfFn fun side =>
  (Parameter.endpointWeights (weights false side).1 (weights false side).2,
    Parameter.endpointWeights (weights true side).1 (weights true side).2)
/-- Read the same actual endpoint-weight homography matrix at its retained original occurrence. -/
private def matrix (kind : Bool) (side : Fin 4) : Matrix2 Rational :=
  Bool.casesOn kind (matrixRows.get side).1 (matrixRows.get side).2
/-- Every saved matrix has the genuine same original endpoint-weight constructor equation. -/
private theorem matrix_original (kind : Bool) (side : Fin 4) :
    matrix kind side = Parameter.endpointWeights (weights kind side).1 (weights kind side).2 := by
  cases kind <;> dsimp only [matrix, matrixRows] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Compute each missing positive parameter denominator floor once from its actual retained endpoint weights. -/
private def weightFloorRows : VectorData (Rational × Rational) 4 := vectorOfFn fun side =>
  (min (weights false side).1 (weights false side).2, min (weights true side).1 (weights true side).2)
/-- Read the same genuine whole-parameter denominator floor. -/
private def weightFloor (kind : Bool) (side : Fin 4) : Rational :=
  Bool.casesOn kind (weightFloorRows.get side).1 (weightFloorRows.get side).2
/-- Each retained parameter floor has the exact original minimum equation. -/
private theorem weightFloor_original (kind : Bool) (side : Fin 4) :
    weightFloor kind side = min (weights kind side).1 (weights kind side).2 := by
  cases kind <;> dsimp only [weightFloor, weightFloorRows] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Compute only the missing genuine whole homography tangent and remainder payments from retained scalar factors. -/
private def budgetAt (kind : Bool) (side : Fin 4) : Rational × Rational :=
  let actual := matrix kind side
  let floor := weightFloor kind side
  (actual.determinant ^ 2 / floor ^ 4, (actual.determinant * actual.c) ^ 2 / floor ^ 6)
/-- Retain every actual homography payment once before the operational comparison callbacks. -/
private def budgetRows : VectorData ((Rational × Rational) × (Rational × Rational)) 4 := vectorOfFn fun side =>
  (budgetAt false side, budgetAt true side)
/-- Read the same retained homography payment pair at its original physical occurrence. -/
private def budget (kind : Bool) (side : Fin 4) : Rational × Rational :=
  Bool.casesOn kind (budgetRows.get side).1 (budgetRows.get side).2
/-- Both saved homography payment fields retain their exact genuine matrix and floor equations. -/
private theorem budget_original (kind : Bool) (side : Fin 4) :
    (budget kind side).1 = (matrix kind side).determinant ^ 2 / (weightFloor kind side) ^ 4 ∧
    (budget kind side).2 =
      ((matrix kind side).determinant * (matrix kind side).c) ^ 2 / (weightFloor kind side) ^ 6 := by
  have same : budget kind side = budgetAt kind side := by
    cases kind <;> dsimp only [budget, budgetRows] <;> rewrite [vectorOfFn_apply] <;> rfl
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
/-- The original physical angular program genuinely admits its SAME retained affine-line preparation coefficient. -/
private theorem raw_admitted (kind : Bool) (side : Fin 4) :
    (PhysicalSources.source kind side).program.Admits ((rawPrepared kind side).turningCoefficient 1) := by
  cases kind
  · exact PhysicalSources.Side.admitted side
  · exact PhysicalSources.Affine.line_admitted side
/-- Genuine whole raw-line zero exclusion follows its actual source geometry and independently retained scan. -/
public theorem raw_nonzero (kind : Bool) (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (rawPrepared kind side).position 1 time ≠ 0 := by
  cases kind
  · change (PhysicalSources.Side.prepared side).position 1 time ≠ 0
    rewrite [PhysicalSources.Side.position]
    exact PhysicalSources.Side.nonzero side time lower upper
  · change (PhysicalSources.Affine.prepared side).position 1 time ≠ 0
    rewrite [PhysicalSources.Affine.position]
    have contained : (corners.get side).interval.Contains time := by
      rewrite [corner_interval]
      exact ⟨lower, upper⟩
    exact Path.value_ne_zero (corners.get side).traversal.cover 1 contained
/-- Read the same already completed original physical whole-program head. -/
@[expose] public def physicalHead (kind : Bool) (side : Fin 4) : CoherentNamed :=
  Bool.casesOn kind (physicalHeads.get side).1 (physicalHeads.get side).2
/-- The physical head belongs to its same retained original program without replaying the output factory. -/
public theorem physicalHead_original (kind : Bool) (side : Fin 4) :
    physicalHead kind side = (PhysicalSources.source kind side).program.output := by
  cases kind <;> dsimp only [physicalHead, physicalHeads] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Read the same previously completed normalized whole-source output head. -/
public def normalizedHead (kind : Bool) (side : Fin 4) : CoherentNamed :=
  Bool.casesOn kind (normalizedHeads.get side).1 (normalizedHeads.get side).2
/-- Every normalized head keeps the actual original normalized whole-program provenance. -/
private theorem normalizedHead_original (kind : Bool) (side : Fin 4) :
    normalizedHead kind side = (source kind side).program.output := by
  cases kind <;> dsimp only [normalizedHead, normalizedHeads] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Read the same independently retained original physical whole geometry. -/
@[expose] public def physicalGeometric (kind : Bool) (side : Fin 4) : GeometricApproximation :=
  Bool.casesOn kind (physicalGeometries.get side).1 (physicalGeometries.get side).2
/-- The supplied physical whole geometry belongs to the same original source program. -/
public theorem physicalGeometric_original (kind : Bool) (side : Fin 4) :
    physicalGeometric kind side = (PhysicalSources.source kind side).program.geometric := by
  cases kind <;> dsimp only [physicalGeometric, physicalGeometries] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Read the same independently retained normalized whole-source geometry. -/
private def normalizedGeometric (kind : Bool) (side : Fin 4) : GeometricApproximation :=
  Bool.casesOn kind (normalizedGeometries.get side).1 (normalizedGeometries.get side).2
/-- Every supplied normalized whole geometry belongs to its same retained actual program. -/
private theorem normalizedGeometric_original (kind : Bool) (side : Fin 4) :
    normalizedGeometric kind side = (source kind side).program.geometric := by
  cases kind <;> dsimp only [normalizedGeometric, normalizedGeometries] <;> rewrite [vectorOfFn_apply] <;> rfl
/-- Genuine endpoint weighting and paid whole-curve geometry compare the SAME original physical and normalized heads. -/
private def compared (kind : Bool) (side : Fin 4) : NamedEquivalent
    (physicalHead kind side).name (normalizedHead kind side).name :=
  Line.weighted_output_equivalent_ofObservations (rawEndpoints kind side).1 (rawEndpoints kind side).2
    (weights kind side).1 (weights kind side).2 (rawPrepared kind side) (weightedPrepared kind side)
    (matrix kind side) (matrix_original kind side) (by decide)
    (weights_positive kind side).1 (weights_positive kind side).2
    (weightFloor kind side) (budget kind side).1 (budget kind side).2
    (weightFloor_original kind side) (budget_original kind side).1 (budget_original kind side).2
    (PhysicalSources.source kind side).program (source kind side).program
    (raw_admitted kind side) (weighted_admitted kind side) (raw_nonzero kind side)
    (physicalHead kind side) (normalizedHead kind side) (physicalGeometric kind side) (normalizedGeometric kind side)
    (physicalHead_original kind side) (normalizedHead_original kind side)
    (physicalGeometric_original kind side) (normalizedGeometric_original kind side)
/-- Retain all eight completed genuine physical-to-normalized whole-output controllers once. -/
public def comparisons : DependentVector fun side : Fin 4 =>
    NamedEquivalent (physicalHead false side).name (normalizedHead false side).name ×
    NamedEquivalent (physicalHead true side).name (normalizedHead true side).name :=
  .ofFn fun side => (compared false side, compared true side)
/-- Read the same complete fourteen-table radial observation without rebuilding its banks. -/
public abbrev observed := Period.observation
/-- Read the actual retained physical side/corner occurrence at its original word position. -/
@[expose] public def occurrence (entry : Fin Connectors.word.length) : Bool × Fin 4 :=
  Connectors.word[entry.val]'entry.isLt
/-- Every observed curve belongs to the same complete supplied normalized tuple. -/
private theorem observed_curve (entry : Fin Connectors.word.length) :
    observed.chords.curves entry = (actual (occurrence entry).1 (occurrence entry).2).curve :=
  (observed.chords.curves_eq entry).trans (TurningRealization.Sources.ofSegments_curve (by decide) Period.turns
    Period.initial Period.segment Period.supplied Connectors.word Period.path entry)
/-- The observed whole preparation is the same original supplied payload across erased curve transports. -/
private theorem observed_prepared (entry : Fin Connectors.word.length) :
    HEq (observed.chords.whole.get entry) (prepared (occurrence entry).1 (occurrence entry).2) :=
  (heq_of_eq (observed.chords.whole_eq entry)).trans
    ((CurvePrepared.cast_original _ _).trans
      (TurningRealization.Sources.ofSegments_prepared (by decide) Period.turns Period.initial Period.segment
        Period.supplied Connectors.word Period.path entry))
/-- The genuine whole-source admission concerns this same saved fourteen-table preparation. -/
private theorem observed_admitted (entry : Fin Connectors.word.length) :
    (source (occurrence entry).1 (occurrence entry).2).program.Admits
      ((observed.chords.whole.get entry).turningCoefficient 1) :=
  (admitted (occurrence entry).1 (occurrence entry).2).congr
    (fun time _ _ => (CurvePrepared.turningCoefficient_heq (observed_curve entry) (observed.chords.whole.get entry)
      (prepared (occurrence entry).1 (occurrence entry).2) (observed_prepared entry) 1 time).symm)
/-- Build only missing row-word spines from the same retained source-program table. -/
@[expose] public def rowWords : VectorData (List RefinementProgram) Connectors.word.length :=
  vectorOfFn fun entry => List.ofFn (observed.programRows.programs.get entry)
/-- Each row spine keeps its original bounded source order. -/
private theorem rowWord_original (entry : Fin Connectors.word.length) :
    rowWords.get entry = List.ofFn (observed.programRows.programs.get entry) := vectorOfFn_apply _ entry
/-- Materialize only missing row output folds from the already saved original radial heads. -/
@[expose] public def rowOutputs : VectorData CoherentNamed Connectors.word.length := vectorOfFn fun entry =>
  Purelib.Approximation.Gaussian.Coherent.Additive.Sum.sumList (List.ofFn (observed.programRows.heads.get entry))
/-- Retained head provenance identifies the newly materialized row output fold. -/
public theorem rowOutput_original (entry : Fin Connectors.word.length) :
    rowOutputs entry = RefinementProgram.outputSum (rowWords.get entry) :=
  (vectorOfFn_apply _ entry).trans
    ((RefinementProgram.outputSum_ofFn_heads (observed.programRows.programs.get entry)
      (observed.programRows.heads.get entry)
      (fun cell => observed.heads_original entry cell)).trans
        (congrArg RefinementProgram.outputSum (rowWord_original entry)).symm)
/-- Materialize only missing row geometric folds; the original complete radial fold stays supplied. -/
@[expose] public def rowGeometries : VectorData GeometricApproximation Connectors.word.length := vectorOfFn fun entry =>
  RefinementProgram.geometricSum (rowWords.get entry)
/-- Every row geometry has its exact retained word provenance. -/
public theorem rowGeometric_original (entry : Fin Connectors.word.length) :
    rowGeometries entry = RefinementProgram.geometricSum (rowWords.get entry) := vectorOfFn_apply _ entry
/-- The genuine partition telescope compares both saved whole observations to this same radial cell row. -/
private def rowCompared (entry : Fin Connectors.word.length) :
    NamedEquivalent (normalizedHead (occurrence entry).1 (occurrence entry).2).name (rowOutputs entry).name :=
  (observed.chords.whole.get entry).partition_output_equivalent_ofObservations 1 (observed.chords.partitions.get entry)
    (Line.Radial.cellAt (observed.chords.partitions.get entry)) (fun _ => rfl)
    (observed.programRows.physical.get entry) (source (occurrence entry).1 (occurrence entry).2).program
    (observed_admitted entry) (observed.programRows.programs.get entry) (fun cell => observed.admitted entry cell)
    (rowWords.get entry) (rowWord_original entry) (observed.programRows.heads.get entry)
    (fun cell => observed.heads_original entry cell)
    (normalizedHead (occurrence entry).1 (occurrence entry).2) (rowOutputs entry)
    (normalizedHead_original (occurrence entry).1 (occurrence entry).2) (rowOutput_original entry)
    (normalizedGeometric (occurrence entry).1 (occurrence entry).2) (rowGeometries entry)
    (normalizedGeometric_original (occurrence entry).1 (occurrence entry).2) (rowGeometric_original entry)
/-- The exact original bounded radial occurrence keeps its same source-row and cell indices. -/
public abbrev Cell := (entry : Fin Connectors.word.length) × Fin (observed.chords.partitions.get entry).count
/-- Materialize only missing per-row occurrence spines over the same retained fourteen-table cells. -/
@[expose] public def cellRows : VectorData (List Cell) Connectors.word.length := vectorOfFn fun entry =>
  List.ofFn fun cell : Fin (observed.chords.partitions.get entry).count => ⟨entry, cell⟩
/-- Every row occurrence spine keeps the actual bounded original cell order. -/
public theorem cellRow_original (entry : Fin Connectors.word.length) : cellRows entry =
    List.ofFn (fun cell : Fin (observed.chords.partitions.get entry).count => (⟨entry, cell⟩ : Cell)) :=
  vectorOfFn_apply _ entry
/-- Read the same original radial program pointer at its actual row and cell occurrence. -/
@[expose] public def cellProgram (cell : Cell) : RefinementProgram := (observed.programRows.programs.get cell.1) cell.2
/-- Read the same saved completed radial head without a program-output factory. -/
public def cellHead (cell : Cell) : CoherentNamed := (observed.programRows.heads.get cell.1) cell.2
/-- Every displayed radial head belongs to that exact original retained program. -/
public theorem cellHead_original (cell : Cell) : cellHead cell = (cellProgram cell).output :=
  observed.heads_original cell.1 cell.2
/-- Row flattening uses exactly the source-program spine already paid by its original partition comparison. -/
public theorem cellPrograms_original (entry : Fin Connectors.word.length) :
    (cellRows entry).map cellProgram = rowWords entry :=
  (congrArg (List.map cellProgram) (cellRow_original entry)).trans
    (Purelib.Data.List.OfFn.Basic.map_ofFn.trans (rowWord_original entry).symm)
/-- The supplied complete radial occurrence word is precisely these same cached rows in original path order. -/
private theorem cells_original : observed.summary.occurrences = Period.original.positions.flatMap cellRows := by
  have aligned (word : List (Fin Connectors.word.length)) :
      word.flatMap (fun entry => List.ofFn fun cell : Fin (observed.chords.partitions.get entry).count =>
        (⟨entry, cell⟩ : Cell)) = word.flatMap cellRows := by
    induction word with
    | nil => rfl
    | cons entry remaining retained =>
      exact congrArg₂ List.append (cellRow_original entry).symm retained
  exact observed.summary.occurrences_eq.trans
    ((Line.Radial.Diamond.Source.Primitive.wordCells_eq observed.chords.partitions Period.original.positions).trans
      (aligned Period.original.positions))
/-- Read the original physical whole-source program at its actual retained side/corner word occurrence. -/
public def physicalProgram (entry : Fin Connectors.word.length) : RefinementProgram :=
  (PhysicalSources.source (occurrence entry).1 (occurrence entry).2).program
/-- Read only the actual physical whole-source head already materialized once outside comparisons. -/
@[expose] public def physicalHeadAt (entry : Fin Connectors.word.length) : CoherentNamed :=
  physicalHead (occurrence entry).1 (occurrence entry).2
/-- Exact original whole-program provenance accompanies every saved physical head. -/
public theorem physicalHeadAt_original (entry : Fin Connectors.word.length) :
    physicalHeadAt entry = (physicalProgram entry).output :=
  physicalHead_original (occurrence entry).1 (occurrence entry).2
/-- Materialize only the genuinely missing whole physical output fold from its retained ordered head bank. -/
@[expose] public def physicalOutput : CoherentNamed :=
  Purelib.Approximation.Gaussian.Coherent.Additive.Sum.sumList (Period.original.positions.map physicalHeadAt)
/-- The physical whole fold follows the same original finite path word and actual source programs. -/
public theorem physicalOutput_original : physicalOutput =
    RefinementProgram.outputSum (Period.original.positions.map physicalProgram) :=
  (congrArg Purelib.Approximation.Gaussian.Coherent.Additive.Sum.sumList
    ((Purelib.Data.List.Map.map_congr_left (fun entry _ => physicalHeadAt_original entry)).trans
      (Purelib.Data.List.Map.map_map (fun program : RefinementProgram => program.output)
        physicalProgram Period.original.positions).symm)).trans
    (RefinementProgram.outputSum_eq_sumList _).symm
/-- Cache the eight genuine normalized-whole to radial-row controllers once beside those same original rows. -/
public def rowComparisons : DependentVector fun entry : Fin Connectors.word.length =>
    NamedEquivalent (normalizedHead (occurrence entry).1 (occurrence entry).2).name (rowOutputs entry).name :=
  .ofFn rowCompared
/-- Both retained local controllers derive each original physical head's relation to its true saved radial row. -/
@[expose] public def physicalRowCompared (entry : Fin Connectors.word.length) :
    NamedEquivalent (physicalHeadAt entry).name (rowOutputs entry).name :=
  let before : NamedEquivalent (physicalHeadAt entry).name
      (normalizedHead (occurrence entry).1 (occurrence entry).2).name :=
    Bool.casesOn (motive := fun kind => NamedEquivalent (physicalHead kind (occurrence entry).2).name
      (normalizedHead kind (occurrence entry).2).name) (occurrence entry).1
      (comparisons.get (occurrence entry).2).1 (comparisons.get (occurrence entry).2).2
  before.trans (rowComparisons.get entry)
/-- Genuine whole-fold provenance keeps the already retained complete radial output as the comparison target. -/
public theorem radialOutput_original : observed.summary.folds.1 =
    RefinementProgram.outputSum ((Period.original.positions.flatMap cellRows).map cellProgram) :=
  observed.summary.folds_output.trans
    (congrArg (fun word => RefinementProgram.outputSum (word.map cellProgram)) cells_original)
/-- Compare the actual whole physical source fold with its same saved complete radial cell fold.

Genuine weighted-curve comparisons and original partition telescopes supply
all local controllers. The exact source/target heads, signed word, fourteen
radial tables and retained complete fold remain the execution parents.
-/
@[expose] public def wholeComparison := RefinementProgram.outputSum_flatMap_compare_ofObservations
  physicalProgram cellRows cellProgram physicalHeadAt cellHead physicalHeadAt_original cellHead_original
  rowOutputs (fun entry => (rowOutput_original entry).trans
    (congrArg RefinementProgram.outputSum (cellPrograms_original entry)).symm)
  physicalRowCompared Period.original.positions physicalOutput observed.summary.folds.1 physicalOutput_original
  radialOutput_original
/-- The original finite comparison retains both supplied whole output objects exactly. -/
public theorem wholeComparison_original : wholeComparison.first = physicalOutput ∧
    wholeComparison.last = observed.summary.folds.1 :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    physicalProgram cellRows cellProgram physicalHeadAt cellHead physicalHeadAt_original cellHead_original
    rowOutputs (fun entry => (rowOutput_original entry).trans
      (congrArg RefinementProgram.outputSum (cellPrograms_original entry)).symm)
    physicalRowCompared Period.original.positions physicalOutput observed.summary.folds.1 physicalOutput_original
    radialOutput_original
/-- Physical whole-source outputs have their independent Euler-period reading at the same shared anchor. -/
private def physical_period_reading :=
  (wholeComparison.onOutputs physicalOutput observed.summary.folds.1 wholeComparison_original.1
    wholeComparison_original.2).trans Period.radial_period_reading
end Jacobian.Boundary.PhysicalSources.Normalized.Output

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
