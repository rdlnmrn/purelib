module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsSlope
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsWhole

import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Coefficients
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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
namespace Traces
namespace Sources
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Geometric
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
namespace Chords
namespace Radial
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.Data.List.OfFn.Basic (ofFn_congr map_ofFn)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.List
open Purelib.Integration
/-- The same original chord preparation is adopted at its actual affine curve presentation. -/
private def views (root : Fin 4) (index : Fin (leaves.get root).length) :
    Prepared (Line.segment ((geometry.get root).first index) ((geometry.get root).last index)) 0 1 :=
  ((geometry.get root).preparations.get index).cast ((geometry.get root).curves_original index)
/-- Affine curve adoption preserves the complete original cleared edge. -/
private theorem views_edge (root : Fin 4) (index : Fin (leaves.get root).length) :
    (views root index).edge = ((geometry.get root).preparations.get index).edge :=
  ((geometry.get root).preparations.get index).cast_edge ((geometry.get root).curves_original index)
/-- Each saved chord has its true affine real-coordinate expression at every parameter. -/
public theorem real (root : Fin 4) (index : Fin (leaves.get root).length) (time : Rational) :
    ((geometry.get root).preparations.get index).edge.realPart.eval time =
      ((geometry.get root).first index).re + time *
        (((geometry.get root).last index).re - ((geometry.get root).first index).re) :=
  (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) (views_edge root index)).symm.trans
    (Line.segment_edge_real _ _ (views root index) time)
/-- The same actual chord has its genuine affine imaginary-coordinate expression. -/
public theorem imaginary (root : Fin 4) (index : Fin (leaves.get root).length) (time : Rational) :
    ((geometry.get root).preparations.get index).edge.imagPart.eval time =
      ((geometry.get root).first index).im + time *
        (((geometry.get root).last index).im - ((geometry.get root).first index).im) :=
  (congrArg (fun edge : PolynomialEdge => edge.imagPart.eval time) (views_edge root index)).symm.trans
    (Line.segment_edge_imaginary _ _ (views root index) time)
/-- The original strict physical leaf certifies the same chosen endpoint coordinate product. -/
private theorem sameSign (root : Fin 4) (index : Fin (leaves.get root).length) :
    0 < (if ((geometry.get root).cell index).axis then ((geometry.get root).first index).im else
        ((geometry.get root).first index).re) *
      (if ((geometry.get root).cell index).axis then ((geometry.get root).last index).im else
        ((geometry.get root).last index).re) :=
  (((geometry.get root).source index).segment_endpoint_floor
    ((geometry.get root).cell index).axis ((geometry.get root).cell index).pivot
    ((geometry.get root).cell index).pivot_axis ((geometry.get root).cell index).pivotCertificate
    ((geometry.get root).first index) ((geometry.get root).last index)
    ((geometry.get root).first_point index) ((geometry.get root).last_point index)
    (domain root _) (domain root _) ((geometry.get root).minima index)
    ((geometry.get root).minima_source index)).2.2.2
/-- The same independent raw scan retains its strict whole-interval coordinate products. -/
public theorem products (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((geometry.get root).comparisons.get index).CoordinateProducts ((geometry.get root).cell index).axis := by
  let compared := ((geometry.get root).comparisons.get index).cast (views_edge root index).symm
  have actual := (views root index).segment_coordinate_products
    ((geometry.get root).first index) ((geometry.get root).last index)
    compared ((geometry.get root).cell index).axis (sameSign root index)
  intro time inside
  have insideView : compared.interval.Contains time := by
    dsimp only [compared]
    rewrite [Comparison.cast_interval]
    exact inside
  have retained := actual time insideView
  dsimp only [compared] at retained
  rewrite [Comparison.cast_interval, views_edge root index] at retained
  exact retained
/-- Construct only missing normalized segments from the same independently scanned raw chord rows.
Each original comparison, strict leaf and cached physical endpoint remains
the source owner. The original normalization constructs its genuine edge
and independent comparison once, with the full signed turn retained.
-/
@[expose] public def segments : DependentVector (fun root : Fin 4 => DependentVector
    (fun index : Fin (leaves.get root).length => Segment
      ((geometry.get root).comparisons.get index).traversal.initial.direction
      ((geometry.get root).comparisons.get index).traversal.turn)) := .ofFn fun root => .ofFn fun index =>
  Segment.ofAffineComparison ((geometry.get root).comparisons.get index)
    ((geometry.get root).first index) ((geometry.get root).last index)
    (real root index) (imaginary root index)
    ((geometry.get root).preparations.get index).edge_start
    ((geometry.get root).preparations.get index).edge_stop
    ((geometry.get root).cell index).axis (products root index)
/-- Each retained normalized row has its same original raw-comparison constructor provenance. -/
public theorem segments_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (segments.get root).get index = Segment.ofAffineComparison ((geometry.get root).comparisons.get index)
      ((geometry.get root).first index) ((geometry.get root).last index)
      (real root index) (imaginary root index)
      ((geometry.get root).preparations.get index).edge_start
      ((geometry.get root).preparations.get index).edge_stop
      ((geometry.get root).cell index).axis (products root index) := by
  have first : segments.get root = DependentVector.ofFn (fun index : Fin (leaves.get root).length =>
      Segment.ofAffineComparison ((geometry.get root).comparisons.get index)
        ((geometry.get root).first index) ((geometry.get root).last index)
        (real root index) (imaginary root index)
        ((geometry.get root).preparations.get index).edge_start
        ((geometry.get root).preparations.get index).edge_stop
        ((geometry.get root).cell index).axis (products root index)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun entries => entries.get index) first).trans (DependentVector.ofFn_get _ index)
/-- Only the missing admitted radial programs and heads are constructed on the saved normalized segments. -/
@[expose] public def sourceRows : DependentVector (fun root : Fin 4 => DependentVector
    (fun index : Fin (leaves.get root).length => Segment.Sources ((segments.get root).get index))) :=
  .ofFn fun root => .ofFn fun index => Segment.sources ((segments.get root).get index)
/-- Read each same saved normalized partition without reconstructing its geometry or program bank. -/
@[expose] public def partition (root : Fin 4) (index : Fin (leaves.get root).length) :=
  ((sourceRows.get root).get index).partition
/-- Save both true inverse endpoint weights from the same raw scan's original positive sample lengths. -/
private def weights := DependentVector.ofFn fun root : Fin 4 => vectorOfFn fun index : Fin (leaves.get root).length =>
  (((geometry.get root).comparisons.get index).traversal.initial.length⁻¹,
    ((geometry.get root).comparisons.get index).traversal.terminal.length⁻¹)
/-- Both cached inverse sample lengths are positive by the original two retained samples. -/
private theorem weights_positive (root : Fin 4) (index : Fin (leaves.get root).length) :
    0 < ((weights.get root) index).1 ∧ 0 < ((weights.get root) index).2 := by
  dsimp only [weights]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  exact ⟨Field.inv_pos_direct ((geometry.get root).comparisons.get index).traversal.initial.positive,
    Field.inv_pos_direct ((geometry.get root).comparisons.get index).traversal.terminal.positive⟩
/-- Retain the genuine endpoint-weight matrix once for each same raw chord outside all radial cell callbacks. -/
private def matrices := DependentVector.ofFn fun root : Fin 4 => vectorOfFn fun index : Fin (leaves.get root).length =>
  Parameter.endpointWeights ((weights.get root) index).1 ((weights.get root) index).2
/-- Each cached matrix retains its original same-weight constructor identity. -/
private theorem matrix_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (matrices.get root) index =
      Parameter.endpointWeights ((weights.get root) index).1 ((weights.get root) index).2 := by
  dsimp only [matrices]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Every stored inverse weight belongs to its same retained original raw endpoint sample. -/
private theorem weights_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (weights.get root) index =
      (((geometry.get root).comparisons.get index).traversal.initial.length⁻¹,
        ((geometry.get root).comparisons.get index).traversal.terminal.length⁻¹) := by
  dsimp only [weights]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- The normalized endpoints are the genuine positive inverse-length images of the same raw endpoints. -/
private theorem weighted_endpoints (root : Fin 4) (index : Fin (leaves.get root).length) :
    Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction =
        (⟨((weights.get root) index).1 * ((geometry.get root).first index).re,
          ((weights.get root) index).1 * ((geometry.get root).first index).im⟩ : Canonical) ∧
      Turning.point ((segments.get root).get index).product =
        (⟨((weights.get root) index).2 * ((geometry.get root).last index).re,
          ((weights.get root) index).2 * ((geometry.get root).last index).im⟩ : Canonical) := by
  have actual := Segment.ofAffineComparison_weighted_endpoints ((geometry.get root).comparisons.get index)
    ((geometry.get root).first index) ((geometry.get root).last index)
    (real root index) (imaginary root index)
    ((geometry.get root).preparations.get index).edge_start
    ((geometry.get root).preparations.get index).edge_stop
    ((geometry.get root).cell index).axis (products root index)
  have product := congrArg (fun segment : Segment
      ((geometry.get root).comparisons.get index).traversal.initial.direction
      ((geometry.get root).comparisons.get index).traversal.turn => Turning.point segment.product)
    (segments_original root index)
  exact ⟨actual.1.trans (congrArg (fun weight : Rational × Rational =>
      (⟨weight.1 * ((geometry.get root).first index).re,
        weight.1 * ((geometry.get root).first index).im⟩ : Canonical)) (weights_original root index).symm),
    product.trans (actual.2.trans (congrArg (fun weight : Rational × Rational =>
      (⟨weight.2 * ((geometry.get root).last index).re,
        weight.2 * ((geometry.get root).last index).im⟩ : Canonical)) (weights_original root index).symm))⟩
/-- The same chord positions read the original raw program word without identifying unrelated stage views. -/
private theorem rawWord_original (root : Fin 4) : Slope.targetWord.get root =
    (Slope.positions.get root).map (chordSources.get root).programs := by
  have target : Slope.targetWord.get root = List.ofFn (chordSources.get root).programs := vectorOfFn_apply _ root
  have positions : Slope.positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) :=
    DependentVector.ofFn_get _ root
  have mapped := map_ofFn (function := fun index : Fin (leaves.get root).length => index)
    (transform := (chordSources.get root).programs)
  exact target.trans (mapped.symm.trans (congrArg (fun values => values.map (chordSources.get root).programs)
    positions.symm))
/-- The actual normalized cell count determines the same original raw interval row type. -/
private abbrev IntervalRow (root : Fin 4) (index : Fin (leaves.get root).length) : Type :=
  VectorData Partition.Interval (partition root index).count
/-- The same original physical leaf indices retain their genuine unequal radial row dimensions. -/
private def IntervalRows (root : Fin 4) : Type 1 :=
  DependentVector (IntervalRow root)
/-- Build one missing raw image row from its same cached homography and original radial cells. -/
private def physicalIntervalRow (root : Fin 4) (index : Fin (leaves.get root).length) : IntervalRow root index :=
  let actual := partition root index
  let matrix := (matrices.get root) index
  vectorOfFn fun cell : Fin actual.count =>
    (⟨Parameter.value matrix (Line.Radial.cellAt actual cell).lower,
      Parameter.value matrix (Line.Radial.cellAt actual cell).upper⟩ : Partition.Interval)
/-- Build one whole original physical leaf bank of raw image rows without recomputing any normalized source. -/
private def physicalIntervalRows (root : Fin 4) : IntervalRows root := .ofFn (physicalIntervalRow root)
/-- Retain every actual inverse-weight image interval before source construction or request callbacks. -/
private def physicalIntervals : DependentVector IntervalRows := .ofFn physicalIntervalRows
/-- Each retained interval reads its same scalar homography and actual original normalized endpoints. -/
private theorem physicalInterval_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((physicalIntervals.get root).get index) cell =
      (⟨Parameter.value ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).lower,
        Parameter.value ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).upper⟩ :
        Partition.Interval) := by
  have first : physicalIntervals.get root = physicalIntervalRows root := DependentVector.ofFn_get _ root
  have last : (physicalIntervalRows root).get index = physicalIntervalRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : IntervalRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : IntervalRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- True positive endpoint weights place every actual radial image interval inside the same raw chord. -/
private theorem physicalInterval_within (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : (((physicalIntervals.get root).get index) cell).Within 0 1 := by
  have bounds := (partition root index).interval_bounds (Line.Radial.cellAt_mem (partition root index) cell)
  have ordered := (Line.Radial.cellAt (partition root index) cell).ordered
  have firstInside := And.intro bounds.1 (ordered.le.trans bounds.2)
  have lastInside := And.intro (bounds.1.trans ordered.le) bounds.2
  have positive := weights_positive root index
  have first := Parameter.endpointWeights_inside ((weights.get root) index).1 ((weights.get root) index).2 _
    positive.1 positive.2 firstInside
  have last := Parameter.endpointWeights_inside ((weights.get root) index).1 ((weights.get root) index).2 _
    positive.1 positive.2 lastInside
  have increasing := Parameter.endpointWeights_increasing
    ((weights.get root) index).1 ((weights.get root) index).2 _ _
    positive.1 positive.2 firstInside lastInside ordered
  have initial := (congrArg Partition.Interval.start (physicalInterval_original root index cell)).trans
    (congrArg (fun matrix => Parameter.value matrix (Line.Radial.cellAt (partition root index) cell).lower)
      (matrix_original root index))
  have terminal := (congrArg Partition.Interval.finish (physicalInterval_original root index cell)).trans
    (congrArg (fun matrix => Parameter.value matrix (Line.Radial.cellAt (partition root index) cell).upper)
      (matrix_original root index))
  exact ⟨first.1.trans_eq initial.symm,
    initial.trans_le (increasing.le.trans_eq terminal.symm), terminal.trans_le last.2⟩
/-- Genuine whole raw bounds and each actual interval determine the original retained affine-source row. -/
private def IntervalSourceRow (root : Fin 4) (index : Fin (leaves.get root).length) : Type 1 :=
  DependentVector fun cell : Fin (partition root index).count =>
    let span := ((physicalIntervals.get root).get index) cell
    RefinementProgram.AffineSource ((coefficients.get root).expressions index) span
      ((geometry.get root).minima index) ((coefficients.get root).ceilings index)
      (((span.finish - span.start) * (span.finish - span.start)) * ((coefficients.get root).numeratorBounds index))
/-- Same original physical leaf indices retain every actual source row and its unequal cell count. -/
private def IntervalSourceRows (root : Fin 4) : Type 2 := DependentVector (IntervalSourceRow root)
/-- Construct one missing interval source row with the same retained whole reciprocal and contraction block. -/
private def intervalSourceRow (root : Fin 4) (index : Fin (leaves.get root).length) : IntervalSourceRow root index :=
  ((chordSources.get root).sources.get index).intervalSources
    ((physicalIntervals.get root).get index) (physicalInterval_within root index)
/-- Construct each same original physical bank's missing interval source rows once. -/
private def intervalSourceRows (root : Fin 4) : IntervalSourceRows root := .ofFn (intervalSourceRow root)
/-- Retain all actual interval sources before program, head or comparison callbacks read them. -/
private def intervalSources : DependentVector IntervalSourceRows := .ofFn intervalSourceRows
/-- Every stored source row retains its exact original shared-cache whole-source constructor. -/
private theorem intervalSourceRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (intervalSources.get root).get index =
      ((chordSources.get root).sources.get index).intervalSources
        ((physicalIntervals.get root).get index) (physicalInterval_within root index) := by
  have first : intervalSources.get root = intervalSourceRows root := DependentVector.ofFn_get _ root
  have last : (intervalSourceRows root).get index = intervalSourceRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : IntervalSourceRows root => rows.get index) first).trans last
/-- The same actual radial images form the genuine complete raw endpoint chain. -/
private theorem intervalChain (root : Fin 4) (index : Fin (leaves.get root).length) :
    Partition.Interval.Chain 0 1 (List.ofFn ((physicalIntervals.get root).get index)) :=
  Line.weighted_partition_chain ((weights.get root) index).1 ((weights.get root) index).2
    ((matrices.get root) index) (matrix_original root index)
    (weights_positive root index).1 (weights_positive root index).2 (partition root index)
    (Line.Radial.cellAt (partition root index)) (fun _ => rfl)
    ((physicalIntervals.get root).get index) (physicalInterval_original root index)
/-- Same original radial counts determine each retained interval-program vector type. -/
private abbrev ProgramRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData RefinementProgram (partition root index).count
/-- The same physical leaf family retains its exact original heterogeneous program row dimensions. -/
private def ProgramRows (root : Fin 4) : Type 1 := DependentVector (ProgramRow root)
/-- Read one missing program row from only the same actually retained affine-source entries. -/
private def intervalProgramRow (root : Fin 4) (index : Fin (leaves.get root).length) : ProgramRow root index :=
  let actual := (intervalSources.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count => (actual.get cell).program
/-- Construct one original physical bank of saved interval program pointers without source-factory replay. -/
private def intervalProgramRows (root : Fin 4) : ProgramRows root := .ofFn (intervalProgramRow root)
/-- Retain every actual interval program pointer before output or request callbacks. -/
private def intervalPrograms : DependentVector ProgramRows := .ofFn intervalProgramRows
/-- The saved scalar interval program belongs to its same actual original source cache. -/
private theorem intervalProgram_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((intervalPrograms.get root).get index) cell =
      (((intervalSources.get root).get index).get cell).program := by
  have first : intervalPrograms.get root = intervalProgramRows root := DependentVector.ofFn_get _ root
  have last : (intervalProgramRows root).get index = intervalProgramRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : ProgramRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : ProgramRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Retain each original row word once, with the same actual radial-cell multiplicities. -/
private def intervalRows := DependentVector.ofFn fun root : Fin 4 => vectorOfFn
  fun index : Fin (leaves.get root).length => List.ofFn ((intervalPrograms.get root).get index)
/-- Every retained row is the original finite enumeration of its same interval programs. -/
private theorem intervalRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (intervalRows.get root) index = List.ofFn ((intervalPrograms.get root).get index) := by
  have original : intervalRows.get root = vectorOfFn
      (fun index : Fin (leaves.get root).length => List.ofFn ((intervalPrograms.get root).get index)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData (List RefinementProgram) (leaves.get root).length => row index)
    original).trans (vectorOfFn_apply _ index)
/-- The original finite primitive row payment has its exact retained scalar program/word proposition. -/
private def RowPayment (program : RefinementProgram) (word : List RefinementProgram) (stage : Nat) : Prop :=
  Norm.Basic.normSq ((program.model stage).integralSample -
    (RefinementProgram.geometricSum word).sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale program.errorScale word) stage
/-- Actual saved interval admissions and the inverse-weight chain pay each genuine whole-raw primitive row. -/
private theorem interval_row_samples (root : Fin 4) (stage : Nat) (index : Fin (leaves.get root).length) :
    RowPayment ((chordSources.get root).programs index) ((intervalRows.get root) index) stage := by
  have paid := RefinementProgram.RationalSource.interval_sample_le ((chordSources.get root).sources.get index)
    ((physicalIntervals.get root).get index) (physicalInterval_within root index) (intervalChain root index)
    ((intervalSources.get root).get index) stage
  have table : List.ofFn (fun cell : Fin (partition root index).count =>
      (((intervalSources.get root).get index).get cell).program) = (intervalRows.get root) index :=
    (ofFn_congr fun cell => (intervalProgram_original root index cell).symm).trans
      (intervalRow_original root index).symm
  have program := congrArg (fun actual : RefinementProgram => RowPayment actual
      (List.ofFn (fun cell : Fin (partition root index).count =>
        (((intervalSources.get root).get index).get cell).program)) stage)
    ((chordSources.get root).source_program index)
  exact Eq.mp (congrArg (fun word => RowPayment ((chordSources.get root).programs index) word stage) table)
    (Eq.mp program paid)
/-- Original radial counts determine the same exact saved interval head vector type. -/
public abbrev HeadRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData CoherentNamed (partition root index).count
/-- The same physical leaf family retains every unequal original head row dimension. -/
@[expose] public def HeadRows (root : Fin 4) : Type 2 := DependentVector (HeadRow root)
/-- Construct one missing head row from only the same actually retained interval program pointers. -/
private def intervalHeadRow (root : Fin 4) (index : Fin (leaves.get root).length) : HeadRow root index :=
  let actual := (intervalPrograms.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count => (actual cell).output
/-- Construct the same original physical bank's missing output head rows once. -/
private def intervalHeadRows (root : Fin 4) : HeadRows root := .ofFn (intervalHeadRow root)
/-- Retain every original interval head before whole folds and request callbacks consume it. -/
public def intervalHeads : DependentVector HeadRows := .ofFn intervalHeadRows
/-- Each saved head belongs to its same actually retained interval program. -/
private theorem intervalHead_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((intervalHeads.get root).get index) cell =
      (((intervalPrograms.get root).get index) cell).output := by
  have first : intervalHeads.get root = intervalHeadRows root := DependentVector.ofFn_get _ root
  have last : (intervalHeadRows root).get index = intervalHeadRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : HeadRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : HeadRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Retain complete original chord order and every actual bounded radial interval occurrence. -/
@[expose] public def intervalOccurrences := DependentVector.ofFn fun root : Fin 4 =>
  (Slope.positions.get root).flatMap fun index => List.ofFn fun cell : Fin (partition root index).count =>
    (⟨index, cell⟩ : (index : Fin (leaves.get root).length) × Fin (partition root index).count)
/-- Read the same saved raw interval programs in their actual flattened source occurrence order. -/
private def intervalWord := vectorOfFn fun root : Fin 4 => (intervalOccurrences.get root).map
  fun entry => ((intervalPrograms.get root).get entry.1) entry.2
/-- The saved interval word reads the same exact flattened original program occurrence list. -/
private theorem intervalWord_mapping (root : Fin 4) : intervalWord root =
    (intervalOccurrences.get root).map (fun entry => ((intervalPrograms.get root).get entry.1) entry.2) :=
  vectorOfFn_apply _ root
/-- The retained complete interval word is exactly the ordered concatenation of those same saved rows. -/
private theorem intervalWord_original (root : Fin 4) : intervalWord root =
    (Slope.positions.get root).flatMap fun index => (intervalRows.get root) index := by
  rewrite [show intervalWord root = (intervalOccurrences.get root).map
    (fun entry => ((intervalPrograms.get root).get entry.1) entry.2) from vectorOfFn_apply _ root]
  exact Prepared.partition_word_inventory (fun index => (partition root index).count)
    (intervalPrograms.get root) (intervalRows.get root) (intervalRow_original root)
    (Slope.positions.get root) (intervalOccurrences.get root) (DependentVector.ofFn_get _ root)
/-- Fold the missing complete interval observation once from the same saved original output heads. -/
@[expose] public def intervalOutput := vectorOfFn fun root : Fin 4 => Sum.sumList ((intervalOccurrences.get root).map
  fun entry => ((intervalHeads.get root).get entry.1) entry.2)
/-- The saved whole interval output belongs to exactly that same complete original interval word. -/
private theorem intervalOutput_original (root : Fin 4) : intervalOutput root =
    RefinementProgram.outputSum (intervalWord root) := by
  let programs := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2
  let heads := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalHeads.get root).get entry.1) entry.2
  have same : (intervalOccurrences.get root).map heads =
      (intervalOccurrences.get root).map (fun entry => (programs entry).output) :=
    Map.map_congr_left fun entry _ => intervalHead_original root entry.1 entry.2
  exact (show intervalOutput root = Sum.sumList ((intervalOccurrences.get root).map heads) from
    vectorOfFn_apply _ root).trans ((congrArg Sum.sumList same).trans
      ((congrArg Sum.sumList (Map.map_map (fun program : RefinementProgram => program.output)
        programs (intervalOccurrences.get root)).symm).trans
          ((RefinementProgram.outputSum_eq_sumList _).symm.trans
            (congrArg RefinementProgram.outputSum (intervalWord_mapping root).symm))))
/-- Retain only the missing complete interval geometric fold on the same original saved program word. -/
private def intervalGeometric := vectorOfFn fun root : Fin 4 => RefinementProgram.geometricSum (intervalWord root)
/-- The original finite primitive bound compares both saved whole words and genuine interval rows. -/
private def intervalComparisonAt (root : Fin 4) := Prepared.partition_word_compare_ofBounds
  (chordSources.get root).programs (intervalRows.get root) (Slope.positions.get root)
  (fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2)
  (intervalOccurrences.get root) ((intervalWord_mapping root).symm.trans (intervalWord_original root))
  (chordSources.get root).heads (fun entry => ((intervalHeads.get root).get entry.1) entry.2)
  (chordSources.get root).head_original (fun entry => intervalHead_original root entry.1 entry.2)
  (Slope.targetOutput.get root) (intervalOutput root) (Slope.targetGeometric.get root) (intervalGeometric root)
  ((Slope.targetOutput_original root).trans (congrArg RefinementProgram.outputSum (rawWord_original root)))
  ((intervalOutput_original root).trans (congrArg RefinementProgram.outputSum (intervalWord_mapping root)))
  ((show Slope.targetGeometric.get root = RefinementProgram.geometricSum (Slope.targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (rawWord_original root)))
  ((show intervalGeometric root = RefinementProgram.geometricSum (intervalWord root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (intervalWord_mapping root)))
  (interval_row_samples root)
/-- Retain all four genuinely derived raw-word/interval-word comparisons before later request callbacks. -/
private def intervalComparisons := DependentVector.ofFn intervalComparisonAt
/-- The actual whole-fold adopter consumes the same two saved outputs and completed comparison. -/
public def intervalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  let actual := intervalComparisons.get root
  actual.onOutputs (Slope.targetOutput.get root) (intervalOutput root)
    (actual.source_eq.trans ((Slope.targetOutput_original root).trans
      (congrArg RefinementProgram.outputSum (rawWord_original root))).symm)
    (actual.target_eq.trans ((intervalOutput_original root).trans
      (congrArg RefinementProgram.outputSum (intervalWord_mapping root))).symm)
/-- The same original physical angular output reaches the actual complete inverse-weight interval source fold. -/
@[expose] public def physicalIntervalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  (Whole.meanings.get root).trans (intervalMeanings.get root)
/-- The same saved normalized source curve is the actual positive endpoint-weighted raw chord. -/
private theorem weighted_curve (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((sourceRows.get root).get index).curve = Line.segment
      ⟨((weights.get root) index).1 * ((geometry.get root).first index).re,
        ((weights.get root) index).1 * ((geometry.get root).first index).im⟩
      ⟨((weights.get root) index).2 * ((geometry.get root).last index).re,
        ((weights.get root) index).2 * ((geometry.get root).last index).im⟩ :=
  ((sourceRows.get root).get index).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints root index).1 (weighted_endpoints root index).2)
/-- The same complete normalized preparation is adopted at its genuine weighted-curve presentation. -/
private def weightedWhole (root : Fin 4) (index : Fin (leaves.get root).length) :=
  ((sourceRows.get root).get index).prepared.cast (weighted_curve root index)
/-- The same saved radial cell preparation is adopted at that exact weighted whole-curve index. -/
private def weightedCell (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :=
  (CellPrograms.physical ((sourceRows.get root).get index).cells cell).cast (weighted_curve root index)
/-- Each actual normalized radial program admits its same transported physical coefficient. -/
private theorem weighted_admitted (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (CellPrograms.program ((sourceRows.get root).get index).cells cell).Admits
      ((weightedCell root index cell).turningCoefficient 1) :=
  (((sourceRows.get root).get index).admitted cell).congr fun time _ _ =>
    (CellPrograms.physical ((sourceRows.get root).get index).cells cell).turningCoefficient_congr
      (weightedCell root index cell) (weighted_curve root index) rfl rfl 1 time
/-- The original saved raw program admits the same preparation at its genuine affine presentation. -/
private theorem raw_admitted (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((chordSources.get root).programs index).Admits ((views root index).turningCoefficient 1) :=
  (admitted root index).congr fun time _ _ =>
    ((geometry.get root).preparations.get index).turningCoefficient_congr
      (views root index) ((geometry.get root).curves_original index) rfl rfl 1 time
/-- Nonzero readback of a canonical point also excludes zero in its same parameter-one pair. -/
private theorem pair_ne_zero_of_point_ne_zero {point : Canonical} (nonzero : point ≠ 0) :
    (⟨point.re, point.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have re := congrArg (fun value : Pair Rational 1 => value.re) zero
  have im := congrArg (fun value : Pair Rational 1 => value.im) zero
  exact nonzero (Canonical.ext re im)

/-- A saved comparison of an affine chord excludes zero in the original prepared coordinates. -/
private theorem chord_position_nonzero {first last : Canonical}
    (prepared : Prepared (Line.segment first last) 0 1)
    (comparison : Comparison prepared.edge 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : prepared.position 1 time ≠ 0 := by
  have domain : (Line.segment first last).denominatorAt time ≠ 0 := by
    rewrite [Line.segment_denominator]
    exact one_ne_zero
  have inside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact ⟨lower, upper⟩
  have point : (Line.segment first last).point time ≠ 0 :=
    prepared.point_nonzero_of_comparison 1 comparison time inside domain
  exact pair_ne_zero_of_point_ne_zero point

/-- The actual independent raw comparison excludes zero on every same whole-chord parameter. -/
private theorem raw_nonzero (root : Fin 4) (index : Fin (leaves.get root).length)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : (views root index).position 1 time ≠ 0 :=
  chord_position_nonzero (views root index)
    (((geometry.get root).comparisons.get index).cast (views_edge root index).symm) time lower upper
/-- Read each same raw image interval as a restriction of its original whole preparation. -/
private def rawInterval (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :=
  (views root index).restrict (((physicalIntervals.get root).get index) cell).start
    (((physicalIntervals.get root).get index) cell).finish
/-- Each same saved interval program admits its genuine original restricted raw coefficient. -/
private theorem raw_interval_admitted (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (((intervalPrograms.get root).get index) cell).Admits ((rawInterval root index cell).turningCoefficient 1) := by
  have supplied := RefinementProgram.RationalSource.intervalSources_admitted
    ((chordSources.get root).sources.get index) ((physicalIntervals.get root).get index)
    (physicalInterval_within root index) cell
  have sourceProgram := congrArg (fun row : IntervalSourceRow root index => (row.get cell).program)
    (intervalSourceRow_original root index)
  have programOriginal := (intervalProgram_original root index cell).trans sourceProgram
  have admitted : (((intervalPrograms.get root).get index) cell).Admits (fun time =>
      let physical := ((physicalIntervals.get root).get index) cell
      (⟨physical.finish - physical.start, 0⟩ : Canonical) *
        ((coefficients.get root).expressions index).eval ⟨Partition.Affine.sourceParameter physical time, 0⟩) :=
    Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits (fun time =>
      let physical := ((physicalIntervals.get root).get index) cell
      (⟨physical.finish - physical.start, 0⟩ : Canonical) *
        ((coefficients.get root).expressions index).eval ⟨Partition.Affine.sourceParameter physical time, 0⟩))
      programOriginal) supplied
  apply admitted.congr
  intro time lower upper
  let physical := ((physicalIntervals.get root).get index) cell
  let actual := Partition.Affine.sourceParameter physical time
  have inside := (physicalInterval_within root index cell).sourceParameter_bounds time lower upper
  have unit (value : Rational) : (0 : Rational) + (1 - 0) * value = value := by ring1
  have nonzero : ((views root index).position 1 (0 + (1 - 0) * actual)).norm ≠ 0 := by
    rewrite [unit]
    exact (Pair.norm_pos (by decide) _ (raw_nonzero root index actual
      ((physicalInterval_within root index cell).1.trans inside.1)
      (inside.2.trans (physicalInterval_within root index cell).2.2))).ne'
  have coefficient := Line.turningExpression_coefficient
    (Line.segment ((geometry.get root).first index) ((geometry.get root).last index))
      ((geometry.get root).first index) ((geometry.get root).last index) rfl (views root index) 1
      ((coefficients.get root).expressions index) ((coefficients.get root).expression_original index)
      actual nonzero
  have restricted := (views root index).turningCoefficient_restrict physical.start physical.finish 1 time
  rewrite [unit, unit] at restricted
  change (⟨physical.finish - physical.start, 0⟩ : Canonical) *
    ((coefficients.get root).expressions index).eval ⟨actual, 0⟩ = _
  exact (congrArg (fun value : Canonical => (⟨physical.finish - physical.start, 0⟩ : Canonical) * value)
    coefficient).trans ((Canonical.mul_comm _ _).trans restricted.symm)
/-- Retain the true positive endpoint-weight denominator floor once per same original chord. -/
private def weightFloors := DependentVector.ofFn fun root : Fin 4 =>
  let actual := weights.get root
  vectorOfFn fun index : Fin (leaves.get root).length => min (actual index).1 (actual index).2
/-- Share both actual floor powers outside every radial cell and future request callback. -/
private def weightFloorPowers := DependentVector.ofFn fun root : Fin 4 =>
  let actual := weightFloors.get root
  vectorOfFn fun index : Fin (leaves.get root).length => ((actual index) ^ 4, (actual index) ^ 6)
/-- Original radial counts determine the same retained matrix restriction vector type. -/
private abbrev RestrictionRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData (Matrix Rational) (partition root index).count
/-- The same physical leaf indices retain every original heterogeneous matrix row dimension. -/
private def RestrictionRows (root : Fin 4) : Type 1 := DependentVector (RestrictionRow root)
/-- Construct each missing matrix row from only its same original saved endpoint weights and radial cells. -/
private def restrictionRow (root : Fin 4) (index : Fin (leaves.get root).length) : RestrictionRow root index :=
  let matrix := (matrices.get root) index
  vectorOfFn fun cell : Fin (partition root index).count =>
    Parameter.restrict matrix (Line.Radial.cellAt (partition root index) cell).lower
      (Line.Radial.cellAt (partition root index) cell).upper
/-- Construct the original physical bank of matrix restrictions without recreating endpoint weights. -/
private def restrictionRows (root : Fin 4) : RestrictionRows root := .ofFn (restrictionRow root)
/-- Retain every same original matrix restriction before derivative-bound or request callbacks. -/
private def weightedRestrictions : DependentVector RestrictionRows := .ofFn restrictionRows
/-- Every stored restricted matrix belongs to its same actual normalized interval and endpoint weights. -/
private theorem weightedRestriction_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((weightedRestrictions.get root).get index) cell =
      Parameter.restrict ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).lower
        (Line.Radial.cellAt (partition root index) cell).upper := by
  have first : weightedRestrictions.get root = restrictionRows root := DependentVector.ofFn_get _ root
  have last : (restrictionRows root).get index = restrictionRow root index := DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : RestrictionRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : RestrictionRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Each saved pair contains the genuine original fourth and sixth floor powers. -/
private theorem weightFloorPowers_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (weightFloorPowers.get root) index = (((weightFloors.get root) index) ^ 4,
      ((weightFloors.get root) index) ^ 6) := by
  have original : weightFloorPowers.get root = vectorOfFn (fun index : Fin (leaves.get root).length =>
      (((weightFloors.get root) index) ^ 4, ((weightFloors.get root) index) ^ 6)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData (Rational × Rational) (leaves.get root).length => row index) original).trans
    (vectorOfFn_apply _ index)
/-- Original radial dimensions retain each separate tangent and remainder allowance pair. -/
private abbrev BudgetRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData (Rational × Rational) (partition root index).count
/-- The actual physical leaf family retains the same original heterogeneous budget row dimensions. -/
private def BudgetRows (root : Fin 4) : Type 1 := DependentVector (BudgetRow root)
/-- Compute one missing derivative allowance row from only its retained restrictions and shared floor powers. -/
private def weightedBoundRow (root : Fin 4) (index : Fin (leaves.get root).length) : BudgetRow root index :=
  let powers := (weightFloorPowers.get root) index
  let restricted := (weightedRestrictions.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count =>
    let matrix := restricted cell
    (matrix.determinant ^ 2 / powers.1, (matrix.determinant * matrix.c) ^ 2 / powers.2)
/-- Compute the same original physical bank's missing paid derivative rows once. -/
private def weightedBoundRows (root : Fin 4) : BudgetRows root := .ofFn (weightedBoundRow root)
/-- Retain every actual tangent and remainder payment before the comparison callbacks. -/
private def weightedBounds : DependentVector BudgetRows := .ofFn weightedBoundRows
/-- Each stored pair reads its same restricted matrix and original genuine floor powers. -/
private theorem weightedBound_value (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((weightedBounds.get root).get index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 / ((weightFloors.get root) index) ^ 4,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 / ((weightFloors.get root) index) ^ 6) := by
  have first : weightedBounds.get root = weightedBoundRows root := DependentVector.ofFn_get _ root
  have last : (weightedBoundRows root).get index = weightedBoundRow root index := DependentVector.ofFn_get _ index
  have entry : (weightedBoundRow root index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 /
          ((weightFloorPowers.get root) index).1,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 /
            ((weightFloorPowers.get root) index).2) := vectorOfFn_apply _ cell
  have scalar : ((weightedBounds.get root).get index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 /
          ((weightFloorPowers.get root) index).1,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 /
            ((weightFloorPowers.get root) index).2) :=
    (congrArg (fun rows : BudgetRows root => (rows.get index) cell) first).trans
      ((congrArg (fun row : BudgetRow root index => row cell) last).trans entry)
  have transport (left right : Rational) (before after : Rational × Rational) (same : before = after) :
      (left / before.1, right / before.2) = (left / after.1, right / after.2) :=
    congrArg (fun powers : Rational × Rational => (left / powers.1, right / powers.2)) same
  exact scalar.trans (transport
    ((((weightedRestrictions.get root).get index) cell).determinant ^ 2)
    (((((weightedRestrictions.get root).get index) cell).determinant *
      (((weightedRestrictions.get root).get index) cell).c) ^ 2)
    ((weightFloorPowers.get root) index)
    (((weightFloors.get root) index) ^ 4, ((weightFloors.get root) index) ^ 6)
    (weightFloorPowers_original root index))
/-- Both separate derivative allowances have their same true original matrix/floor equations. -/
private theorem weightedBound_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (((weightedBounds.get root).get index) cell).1 =
        (((weightedRestrictions.get root).get index) cell).determinant ^ 2 / ((weightFloors.get root) index) ^ 4 ∧
      (((weightedBounds.get root).get index) cell).2 =
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 / ((weightFloors.get root) index) ^ 6 := by
  have separate {first last : Rational × Rational} (same : first = last) :
      first.1 = last.1 ∧ first.2 = last.2 :=
    ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
  exact separate (weightedBound_value root index cell)
/-- True inverse-weight geometry derives comparison of both same saved interval and normalized radial heads. -/
private def interval_radial_compared (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : Equivalence.NamedEquivalent
    (((intervalHeads.get root).get index) cell).name
      (CellPrograms.head ((sourceRows.get root).get index).cells cell).name := by
  have bounds := (partition root index).interval_bounds (Line.Radial.cellAt_mem (partition root index) cell)
  have ordered := (Line.Radial.cellAt (partition root index) cell).ordered
  have floorOriginal : (weightFloors.get root) index =
      min ((weights.get root) index).1 ((weights.get root) index).2 := by
    have original : weightFloors.get root = vectorOfFn (fun index : Fin (leaves.get root).length =>
        min ((weights.get root) index).1 ((weights.get root) index).2) := DependentVector.ofFn_get _ root
    exact (congrArg (fun row : VectorData Rational (leaves.get root).length => row index) original).trans
      (vectorOfFn_apply _ index)
  exact Line.weighted_interval_output_equivalent
    ((geometry.get root).first index) ((geometry.get root).last index)
    ((weights.get root) index).1 ((weights.get root) index).2 (views root index) (weightedWhole root index)
    ((matrices.get root) index) (matrix_original root index) (by decide)
    (weights_positive root index).1 (weights_positive root index).2
    ((weightFloors.get root) index) floorOriginal ((chordSources.get root).programs index)
    (CellPrograms.program ((sourceRows.get root).get index).cells cell)
    (Line.Radial.cellAt (partition root index) cell).lower (Line.Radial.cellAt (partition root index) cell).upper
    ⟨bounds.1, ordered.le.trans bounds.2⟩ ⟨bounds.1.trans ordered.le, bounds.2⟩
    (((physicalIntervals.get root).get index) cell).start (((physicalIntervals.get root).get index) cell).finish
    (congrArg Partition.Interval.start (physicalInterval_original root index cell))
    (congrArg Partition.Interval.finish (physicalInterval_original root index cell))
    (rawInterval root index cell) (weightedCell root index cell)
    (((weightedRestrictions.get root).get index) cell) (weightedRestriction_original root index cell)
    (((weightedBounds.get root).get index) cell).1 (((weightedBounds.get root).get index) cell).2
    (weightedBound_original root index cell).1 (weightedBound_original root index cell).2
    (((intervalPrograms.get root).get index) cell) (raw_admitted root index) (raw_interval_admitted root index cell)
    (weighted_admitted root index cell) (raw_nonzero root index)
    (((intervalHeads.get root).get index) cell) (CellPrograms.head ((sourceRows.get root).get index).cells cell)
    (intervalHead_original root index cell) (CellPrograms.head_original _ _)
/-- Read the same stored normalized radial programs in their exact original flattened occurrence order. -/
@[expose] public def normalizedWord := vectorOfFn fun root : Fin 4 => (intervalOccurrences.get root).map
  fun entry => CellPrograms.program ((sourceRows.get root).get entry.1).cells entry.2
/-- Fold the missing complete normalized radial observation once from the same already retained heads. -/
@[expose] public def normalizedOutput := vectorOfFn fun root : Fin 4 => Sum.sumList ((intervalOccurrences.get root).map
  fun entry => CellPrograms.head ((sourceRows.get root).get entry.1).cells entry.2)
/-- The retained normalized word reads exactly its original radial program occurrence mapping. -/
public theorem normalizedWord_mapping (root : Fin 4) : normalizedWord root =
    (intervalOccurrences.get root).map
      (fun entry => CellPrograms.program ((sourceRows.get root).get entry.1).cells entry.2) :=
  vectorOfFn_apply _ root
/-- The new saved complete normalized output belongs to the exact same original radial program word. -/
public theorem normalizedOutput_original (root : Fin 4) : normalizedOutput root =
    RefinementProgram.outputSum (normalizedWord root) := by
  let programs := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    CellPrograms.program ((sourceRows.get root).get entry.1).cells entry.2
  let heads := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    CellPrograms.head ((sourceRows.get root).get entry.1).cells entry.2
  have same : (intervalOccurrences.get root).map heads =
      (intervalOccurrences.get root).map (fun entry => (programs entry).output) :=
    Map.map_congr_left fun _ _ => CellPrograms.head_original _ _
  exact (show normalizedOutput root = Sum.sumList ((intervalOccurrences.get root).map heads) from
    vectorOfFn_apply _ root).trans ((congrArg Sum.sumList same).trans
      ((congrArg Sum.sumList (Map.map_map (fun program : RefinementProgram => program.output)
        programs (intervalOccurrences.get root)).symm).trans
          ((RefinementProgram.outputSum_eq_sumList _).symm.trans
            (congrArg RefinementProgram.outputSum (normalizedWord_mapping root).symm))))
/-- Genuine per-cell admissions and paid homographies derive the same ordered whole normalized comparison. -/
private def intervalRadialComparisonAt (root : Fin 4) := RefinementProgram.outputSum_map_compare_ofObservations
  (fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2)
  (fun entry => CellPrograms.program ((sourceRows.get root).get entry.1).cells entry.2)
  (fun entry => ((intervalHeads.get root).get entry.1) entry.2)
  (fun entry => CellPrograms.head ((sourceRows.get root).get entry.1).cells entry.2)
  (fun entry => intervalHead_original root entry.1 entry.2)
  (fun _ => CellPrograms.head_original _ _)
  (fun entry => interval_radial_compared root entry.1 entry.2)
  (intervalOccurrences.get root) (intervalOutput root) (normalizedOutput root)
  ((intervalOutput_original root).trans (congrArg RefinementProgram.outputSum (intervalWord_mapping root)))
  ((normalizedOutput_original root).trans (congrArg RefinementProgram.outputSum (normalizedWord_mapping root)))
/-- Retain all four actual interval/radial whole comparisons before operational observations read them. -/
private def intervalRadialComparisons := DependentVector.ofFn intervalRadialComparisonAt
/-- Both same saved whole outputs are adopted through the completed original comparison. -/
public def normalizedMeanings := DependentVector.ofFn fun root : Fin 4 =>
  let actual := intervalRadialComparisons.get root
  actual.onOutputs (intervalOutput root) (normalizedOutput root)
    (actual.source_eq.trans ((intervalOutput_original root).trans
      (congrArg RefinementProgram.outputSum (intervalWord_mapping root))).symm)
    (actual.target_eq.trans ((normalizedOutput_original root).trans
      (congrArg RefinementProgram.outputSum (normalizedWord_mapping root))).symm)
/-- The same original nonconstant frame Trace output reaches its genuine normalized radial source word. -/
@[expose] public def physicalNormalizedMeanings := DependentVector.ofFn fun root : Fin 4 =>
  (physicalIntervalMeanings.get root).trans (normalizedMeanings.get root)
end Radial

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
