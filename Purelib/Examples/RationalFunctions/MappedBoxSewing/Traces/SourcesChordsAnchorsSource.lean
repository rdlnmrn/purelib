module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsSlope
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsRadial
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsObservations

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Word
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Order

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
namespace Traces.Sources.Chords.Anchors.Source

open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords

/-- The original physical-cut list remains the exact supplied ordered finite occurrence word. -/
private theorem positions_original (root : Fin 4) : Slope.positions.get root =
    List.ofFn (fun index : Fin (Traces.Sources.leaves.get root).length => index) := DependentVector.ofFn_get _ root

/-- The same retained cut enumeration determines its actual original finite dimension. -/
private theorem positions_length (root : Fin 4) :
    (Slope.positions.get root).length = (Traces.Sources.leaves.get root).length :=
  (congrArg List.length (positions_original root)).trans length_ofFn

/-- Reading the same finite occurrence keeps its actual old bounded cut index. -/
private theorem position_get (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    (Slope.positions.get root)[index.val]'index.isLt = Fin.cast (positions_length root) index :=
  (getElem_congr (positions_original root) (Eq.refl index.val) index.isLt).trans
    (getElem_ofFn (fun index : Fin (Traces.Sources.leaves.get root).length => index)
      (Fin.cast (positions_length root) index) _)

/-- Adopt the actual original signed segments with their genuine retained endpoint path. -/
private def original (root : Fin 4) := Realization.ofSegments (by decide : (0 : Rational) < 1)
  (fun index => ((geometry.get root).comparisons.get index).traversal.turn)
  (fun index => ((geometry.get root).comparisons.get index).traversal.initial.direction)
  (fun index => (Radial.segments.get root).get index) (Slope.positions.get root) (Anchors.normalizedPath root)

/-- The original recursive source family adopts the same supplied full normalized segment cache per occurrence. -/
private def sources (root : Fin 4) : Realization.Sources (original root) :=
  Realization.Sources.ofSegments (by decide : (0 : Rational) < 1)
    (fun index => ((geometry.get root).comparisons.get index).traversal.turn)
    (fun index => ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (fun index => (Radial.segments.get root).get index)
    (fun index => (Radial.sourceRows.get root).get index) (Slope.positions.get root) (Anchors.normalizedPath root)

/-- The complete original comparison payload remains at that exact actual finite occurrence. -/
private theorem comparison_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq (Realization.Sources.comparison (original root) (sources root) index)
      ((Radial.sourceRows.get root).get ((Slope.positions.get root)[index.val]'index.isLt)).comparison :=
  Realization.Sources.ofSegments_comparison (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index

/-- Each recursive source starts at the actual retained independent raw chord ray. -/
private theorem initial_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    Realization.Sources.initial (original root) (sources root) index =
      ((geometry.get root).comparisons.get
        ((Slope.positions.get root)[index.val]'index.isLt)).traversal.initial.direction :=
  Realization.Sources.ofSegments_initial (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index

/-- Each recursive source finishes at the actual same retained normalized segment product. -/
private theorem terminal_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    Realization.Sources.terminal (original root) (sources root) index =
      ((Radial.segments.get root).get ((Slope.positions.get root)[index.val]'index.isLt)).product :=
  Realization.Sources.ofSegments_terminal (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index

/-- The entire original partition is preserved at the actual supplied source occurrence. -/
private theorem partition_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq (Realization.Sources.partition (original root) (sources root) index)
      ((Radial.sourceRows.get root).get ((Slope.positions.get root)[index.val]'index.isLt)).partition :=
  Realization.Sources.ofSegments_partition (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index

/-- Every original cell program, head, floor and derivative cache remains in its complete supplied tuple. -/
private theorem cells_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq (Realization.Sources.cells (original root) (sources root) index)
      ((Radial.sourceRows.get root).get ((Slope.positions.get root)[index.val]'index.isLt)).cells :=
  Realization.Sources.ofSegments_cells (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index

/-- Exact dimension transport reads the same original stored constant-family vector entry. -/
private theorem vector_cast_get {Value : Type} {size target : Nat} (same : size = target)
    (values : VectorData Value size) (index : Fin target) :
    (Eq.ndrec (motive := fun size => VectorData Value size) values same) index =
      values (Fin.cast same.symm index) := by
  cases same
  rfl

universe u

/-- A scalar index equality transports only the selected dependent cache value. -/
private theorem selected_heq {Index : Type} {family : Index → Type u}
    (read : ∀ index, family index) {first last : Index} (same : first = last) :
    HEq (read first) (read last) := by
  cases same
  exact HEq.rfl

/-- Retain the same normalized curve table with only its true physical-cut dimension transported. -/
private def curves (root : Fin 4) : VectorData RationalCurve (Slope.positions.get root).length :=
  Eq.ndrec (motive := fun size => VectorData RationalCurve size)
    (Anchors.normalizedCurves.get root) (positions_length root).symm

/-- Each transported table reads the same original physical-cut source curve. -/
private theorem curves_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    curves root index = Realization.Sources.curve (original root) (sources root) index := by
  have actual := Realization.Sources.ofSegments_curve (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index
  exact (vector_cast_get (positions_length root).symm (Anchors.normalizedCurves.get root) index).trans
    ((Anchors.normalizedCurve_original root (Fin.cast (positions_length root) index)).trans
      ((congrArg (fun entry : Fin (Traces.Sources.leaves.get root).length =>
        ((Radial.sourceRows.get root).get entry).curve) (position_get root index).symm).trans actual.symm))

/-- Each original whole preparation is the same supplied complete cache beneath its exact old curve transport. -/
private theorem old_prepared (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq ((Anchors.normalizedWhole.get root).get index) ((Radial.sourceRows.get root).get index).prepared := by
  have row := congrArg (fun values : Anchors.WholeRows root => values.get index)
    (DependentVector.ofFn_get Anchors.normalizedWholeRows root)
  have entry := Segment.Sources.preparationRows_get (segments := Radial.segments.get root)
    (Radial.sourceRows.get root) (Anchors.normalizedCurves.get root)
    (Anchors.normalizedCurve_original root) index
  exact (heq_of_eq (row.trans entry)).trans (Prepared.cast_original _ _)

/-- The same original recursive source preparation retains that same supplied complete physical-cut cache. -/
private theorem recursive_prepared (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq ((Realization.Sources.prepared (original root) (sources root) index).cast
      (curves_original root index).symm)
      ((Radial.sourceRows.get root).get (Fin.cast (positions_length root) index)).prepared := by
  have actual := Realization.Sources.ofSegments_prepared (by decide : (0 : Rational) < 1)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.turn)
    (fun entry => ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (fun entry => (Radial.segments.get root).get entry)
    (fun entry => (Radial.sourceRows.get root).get entry) (Slope.positions.get root)
    (Anchors.normalizedPath root) index
  have selected := selected_heq
    (fun entry : Fin (Traces.Sources.leaves.get root).length =>
      ((Radial.sourceRows.get root).get entry).prepared) (position_get root index)
  exact (Prepared.cast_original _ _).trans (actual.trans selected)

/-- The old complete preparation type is the required observer type at the exact physical-cut position. -/
private theorem preparation_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    Prepared ((Anchors.normalizedCurves.get root) index) 0 1 =
      Prepared (curves root (Fin.cast (positions_length root).symm index)) 0 1 := by
  have retained := (old_prepared root index).trans
    (recursive_prepared root (Fin.cast (positions_length root).symm index)).symm
  exact type_eq_of_heq retained

/-- Build only typed pointer views of the same already retained complete whole preparations. -/
private def whole (root : Fin 4) : DependentVector fun index => Prepared (curves root index) 0 1 :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedWhole.get root) (preparation_type root)

/-- Every typed whole pointer is the complete same original recursive source preparation. -/
private theorem whole_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    (whole root).get index = (Realization.Sources.prepared (original root) (sources root) index).cast
      (curves_original root index).symm :=
  eq_of_heq ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedWhole.get root)
    (preparation_type root) index).trans
      ((old_prepared root (Fin.cast (positions_length root) index)).trans
        (recursive_prepared root index).symm))

/-- The old independent scan remains the same complete supplied comparison payload. -/
private theorem old_comparison (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq ((Anchors.normalizedScans.get root).get index) ((Radial.sourceRows.get root).get index).comparison :=
  (heq_of_eq (Anchors.normalizedScan_original root index)).trans (Comparison.cast_original _ _)

/-- The original table specification selects that same independent scan at the exact supplied occurrence. -/
private theorem recursive_comparison (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq ((Realization.Sources.comparisonTable (original root) (sources root)
      (Traces.Sources.leaves.get root).length (positions_length root).symm
      (curves root) (curves_original root) (whole root) (whole_original root)).get index)
      ((Radial.sourceRows.get root).get (Fin.cast (positions_length root) index)).comparison :=
  (Realization.Sources.comparisonTable_original (original root) (sources root)
    (Traces.Sources.leaves.get root).length (positions_length root).symm
    (curves root) (curves_original root) (whole root) (whole_original root) index).trans
    ((comparison_original root index).trans (selected_heq
      (fun entry : Fin (Traces.Sources.leaves.get root).length =>
        ((Radial.sourceRows.get root).get entry).comparison) (position_get root index)))

/-- The saved scan type is exactly the required observer comparison type at its true transported position. -/
private theorem comparison_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    Comparison ((Anchors.normalizedWhole.get root).get index).edge 1 =
      Comparison ((whole root).get (Fin.cast (positions_length root).symm index)).edge 1 :=
  type_eq_of_heq ((old_comparison root index).trans
    (recursive_comparison root (Fin.cast (positions_length root).symm index)).symm)

/-- Retain typed views of the same independently computed scans without scanning again. -/
private def comparisons (root : Fin 4) :
    DependentVector fun index => Comparison ((whole root).get index).edge 1 :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedScans.get root) (comparison_type root)

/-- Structural same-family extensionality proves the exact original comparison-table constructor equation. -/
private theorem comparisons_original (root : Fin 4) : comparisons root =
    Realization.Sources.comparisonTable (original root) (sources root)
      (Traces.Sources.leaves.get root).length (positions_length root).symm
      (curves root) (curves_original root) (whole root) (whole_original root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedScans.get root)
      (comparison_type root) index).trans
      ((old_comparison root (Fin.cast (positions_length root) index)).trans
        (recursive_comparison root index).symm))

/-- The saved partition and all its cuts remain the actual original source-row partition. -/
private theorem old_partition (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq ((Anchors.normalizedPartitions.get root).get index) ((Radial.sourceRows.get root).get index).partition :=
  heq_of_eq (Anchors.normalizedPartition_original root index)

/-- The recursive source partition retains the same physical-cut payload at its true index. -/
private theorem recursive_partition (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq (Realization.Sources.partition (original root) (sources root) index)
      ((Radial.sourceRows.get root).get (Fin.cast (positions_length root) index)).partition :=
  (partition_original root index).trans (selected_heq
    (fun entry : Fin (Traces.Sources.leaves.get root).length =>
      ((Radial.sourceRows.get root).get entry).partition) (position_get root index))

/-- The required partition family is indexed by the genuine original source endpoints. -/
private def PartitionAt (root : Fin 4) (index : Fin (Slope.positions.get root).length) :=
  AxisPartition 0 1 (cuts (Turning.point (Realization.Sources.initial (original root) (sources root) index))
    (Turning.point (Realization.Sources.terminal (original root) (sources root) index)))

/-- Exact endpoint provenance supplies the required partition type without a function-family equality. -/
private theorem partition_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    AxisPartition 0 1 (cuts
      (Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction)
      (Turning.point ((Radial.segments.get root).get index).product)) =
      PartitionAt root (Fin.cast (positions_length root).symm index) :=
  type_eq_of_heq ((old_partition root index).trans
      (recursive_partition root (Fin.cast (positions_length root).symm index)).symm)

/-- Retain only typed pointer views of the same saved original axis partitions. -/
private def partitions (root : Fin 4) : DependentVector (PartitionAt root) :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedPartitions.get root) (partition_type root)

/-- Each saved partition pointer is the actual recursive source partition under its genuine endpoint indices. -/
private theorem partitions_original (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    (partitions root).get index = Realization.Sources.partition (original root) (sources root) index :=
  eq_of_heq ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedPartitions.get root)
    (partition_type root) index).trans
      ((old_partition root (Fin.cast (positions_length root) index)).trans
        (recursive_partition root index).symm))

/-- The old cell row keeps its complete original matrices, floors, programs and completed heads. -/
private theorem old_cells (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq ((Anchors.normalizedCells.get root).get index) ((Radial.sourceRows.get root).get index).cells :=
  (heq_of_eq (Anchors.normalizedCell_original root index)).trans
    (Realization.Sources.cellsInTable_original _ _ _)

/-- The required source-table specification selects that same complete supplied cell row. -/
private theorem recursive_cells (root : Fin 4) (index : Fin (Slope.positions.get root).length) :
    HEq ((Realization.Sources.cellTable (original root) (sources root)
      (Traces.Sources.leaves.get root).length (positions_length root).symm
      (curves root) (curves_original root) (partitions root) (partitions_original root)).get index)
      ((Radial.sourceRows.get root).get (Fin.cast (positions_length root) index)).cells :=
  (Realization.Sources.cellTable_original (original root) (sources root)
    (Traces.Sources.leaves.get root).length (positions_length root).symm
    (curves root) (curves_original root) (partitions root) (partitions_original root) index).trans
    ((cells_original root index).trans (selected_heq
      (fun entry : Fin (Traces.Sources.leaves.get root).length =>
        ((Radial.sourceRows.get root).get entry).cells) (position_get root index)))

/-- The required cell family keeps the actual supplied curve, endpoints and partition indices. -/
private def CellAt (root : Fin 4) (index : Fin (Slope.positions.get root).length) :=
  CellPrograms (curves root index) (Turning.point (Realization.Sources.initial (original root) (sources root) index))
    (Turning.point (Realization.Sources.terminal (original root) (sources root) index)) 1 ((partitions root).get index)

/-- Complete retained cell payloads determine the exact required observer cell type. -/
private theorem cell_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    CellPrograms ((Anchors.normalizedCurves.get root) index)
      (Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction)
      (Turning.point ((Radial.segments.get root).get index).product) 1
      ((Anchors.normalizedPartitions.get root).get index) =
      CellAt root (Fin.cast (positions_length root).symm index) :=
  type_eq_of_heq ((old_cells root index).trans
      (recursive_cells root (Fin.cast (positions_length root).symm index)).symm)

/-- Retain typed views of the same complete stored cell rows without constructing programs or heads. -/
private def cells (root : Fin 4) : DependentVector (CellAt root) :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedCells.get root) (cell_type root)

/-- The supplied full cell table satisfies the exact original factory equation by structural extensionality. -/
private theorem cells_original_table (root : Fin 4) : cells root =
    Realization.Sources.cellTable (original root) (sources root)
      (Traces.Sources.leaves.get root).length (positions_length root).symm
      (curves root) (curves_original root) (partitions root) (partitions_original root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedCells.get root)
      (cell_type root) index).trans
      ((old_cells root (Fin.cast (positions_length root) index)).trans
        (recursive_cells root index).symm))

/-- The same original curve is retained at the inverse finite dimension transport. -/
private theorem curve_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedCurves.get root) index = curves root (Fin.cast (positions_length root).symm index) :=
  (vector_cast_get (positions_length root).symm (Anchors.normalizedCurves.get root)
    (Fin.cast (positions_length root).symm index)).symm

/-- The recursive source starts at the same actual independently scanned raw ray. -/
private theorem initial_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    ((geometry.get root).comparisons.get index).traversal.initial.direction =
      Realization.Sources.initial (original root) (sources root) (Fin.cast (positions_length root).symm index) :=
  ((congrArg (fun entry : Fin (Traces.Sources.leaves.get root).length =>
    ((geometry.get root).comparisons.get entry).traversal.initial.direction)
    (position_get root (Fin.cast (positions_length root).symm index))).symm.trans
      (initial_original root (Fin.cast (positions_length root).symm index)).symm)

/-- The recursive source finishes at the same actual retained normalized endpoint product. -/
private theorem terminal_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    ((Radial.segments.get root).get index).product =
      Realization.Sources.terminal (original root) (sources root) (Fin.cast (positions_length root).symm index) :=
  ((congrArg (fun entry : Fin (Traces.Sources.leaves.get root).length =>
    ((Radial.segments.get root).get entry).product)
    (position_get root (Fin.cast (positions_length root).symm index))).symm.trans
      (terminal_original root (Fin.cast (positions_length root).symm index)).symm)

/-- The new typed partition pointer is the complete same already stored partition. -/
private theorem partition_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq ((Anchors.normalizedPartitions.get root).get index)
      ((partitions root).get (Fin.cast (positions_length root).symm index)) :=
  (DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedPartitions.get root)
    (partition_type root) (Fin.cast (positions_length root).symm index)).symm

/-- The new typed cell pointer is the complete same already stored cell tuple. -/
private theorem cell_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq ((Anchors.normalizedCells.get root).get index)
      ((cells root).get (Fin.cast (positions_length root).symm index)) :=
  (DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedCells.get root)
    (cell_type root) (Fin.cast (positions_length root).symm index)).symm

/-- Exact scalar index equalities transport all five saved nondependent cell-row readings together. -/
private theorem cell_readings {source target : RationalCurve} {first last initial terminal : Canonical}
    {oldPartition : AxisPartition 0 1 (cuts first last)}
    {newPartition : AxisPartition 0 1 (cuts initial terminal)}
    (old : CellPrograms source first last 1 oldPartition)
    (new : CellPrograms target initial terminal 1 newPartition)
    (curveEqual : source = target) (firstEqual : first = initial) (lastEqual : last = terminal)
    (partitionEqual : HEq oldPartition newPartition) (cellEqual : HEq old new) :
    HEq (CellPrograms.matrices old) (CellPrograms.matrices new) ∧
    HEq (CellPrograms.restrictions old) (CellPrograms.restrictions new) ∧
    HEq (CellPrograms.minima old) (CellPrograms.minima new) ∧
    HEq (CellPrograms.programs old) (CellPrograms.programs new) ∧
    HEq (CellPrograms.heads old) (CellPrograms.heads new) := by
  subst target
  subst initial
  subst terminal
  have partitionSame := eq_of_heq partitionEqual
  cases partitionSame
  have cellsSame := eq_of_heq cellEqual
  cases cellsSame
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- All five supplied scalar row views select the exact same retained original complete cell tuple. -/
private theorem reading_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq (CellPrograms.matrices ((Anchors.normalizedCells.get root).get index))
      (CellPrograms.matrices ((cells root).get (Fin.cast (positions_length root).symm index))) ∧
    HEq (CellPrograms.restrictions ((Anchors.normalizedCells.get root).get index))
      (CellPrograms.restrictions ((cells root).get (Fin.cast (positions_length root).symm index))) ∧
    HEq (CellPrograms.minima ((Anchors.normalizedCells.get root).get index))
      (CellPrograms.minima ((cells root).get (Fin.cast (positions_length root).symm index))) ∧
    HEq (CellPrograms.programs ((Anchors.normalizedCells.get root).get index))
      (CellPrograms.programs ((cells root).get (Fin.cast (positions_length root).symm index))) ∧
    HEq (CellPrograms.heads ((Anchors.normalizedCells.get root).get index))
      (CellPrograms.heads ((cells root).get (Fin.cast (positions_length root).symm index))) :=
  cell_readings ((Anchors.normalizedCells.get root).get index)
    ((cells root).get (Fin.cast (positions_length root).symm index))
    (curve_alignment root index) (congrArg Turning.point (initial_alignment root index))
    (congrArg Turning.point (terminal_alignment root index))
    (partition_alignment root index) (cell_alignment root index)

/-- Exact matrix view types follow from the same complete original cell payload. -/
private theorem matrix_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    VectorData (Matrix Rational) ((Anchors.normalizedPartitions.get root).get index).count =
      VectorData (Matrix Rational) ((partitions root).get (Fin.cast (positions_length root).symm index)).count :=
  type_eq_of_heq (reading_alignment root index).1

/-- Adopt typed views of the same already retained radial matrix rows. -/
private def matrices (root : Fin 4) :
    DependentVector fun index => VectorData (Matrix Rational) ((partitions root).get index).count :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedMatrices.get root) (matrix_type root)

/-- Each original saved matrix row is the complete same old cell-row reading. -/
private theorem old_matrices (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedMatrices.get root).get index = CellPrograms.matrices
      ((Anchors.normalizedCells.get root).get index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 =>
      CellPrograms.matrixRows (Anchors.normalizedCells.get root)) root)).trans
        (CellPrograms.matrixRows_get (Anchors.normalizedCells.get root) index)

/-- The adopted saved matrices satisfy the original exact matrix-row constructor equation. -/
private theorem matrices_original (root : Fin 4) : matrices root = CellPrograms.matrixRows (cells root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedMatrices.get root)
      (matrix_type root) index).trans
      ((heq_of_eq (old_matrices root (Fin.cast (positions_length root) index))).trans
        ((reading_alignment root (Fin.cast (positions_length root) index)).1.trans
          (heq_of_eq (CellPrograms.matrixRows_get (cells root) index)).symm)))

/-- The same original cell payload determines the exact required restricted vector type. -/
private theorem restricted_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    VectorData (Matrix Rational) ((Anchors.normalizedPartitions.get root).get index).count =
      VectorData (Matrix Rational) ((partitions root).get (Fin.cast (positions_length root).symm index)).count :=
  type_eq_of_heq (reading_alignment root index).2.1

/-- Adopt typed views of the same already retained restricted rows. -/
private def restricted (root : Fin 4) :
    DependentVector fun index => VectorData (Matrix Rational) ((partitions root).get index).count :=
  DependentVector.castEntries (positions_length root).symm
    (Anchors.normalizedRestricted.get root) (restricted_type root)

/-- Each saved restricted row remains the same reading of its original complete cell tuple. -/
private theorem old_restricted (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedRestricted.get root).get index = CellPrograms.restrictions
      ((Anchors.normalizedCells.get root).get index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 =>
      CellPrograms.restrictionRows (Anchors.normalizedCells.get root)) root)).trans
        (CellPrograms.restrictionRows_get (Anchors.normalizedCells.get root) index)

/-- Structural extensionality establishes the original restricted factory equation from the supplied saved rows. -/
private theorem restricted_original (root : Fin 4) : restricted root = CellPrograms.restrictionRows (cells root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedRestricted.get root)
      (restricted_type root) index).trans
      ((heq_of_eq (old_restricted root (Fin.cast (positions_length root) index))).trans
        ((reading_alignment root (Fin.cast (positions_length root) index)).2.1.trans
          (heq_of_eq (CellPrograms.restrictionRows_get (cells root) index)).symm)))

/-- The same original cell payload determines the exact required minimum vector type. -/
private theorem minimum_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    VectorData (Rational) ((Anchors.normalizedPartitions.get root).get index).count =
      VectorData (Rational) ((partitions root).get (Fin.cast (positions_length root).symm index)).count :=
  type_eq_of_heq (reading_alignment root index).2.2.1

/-- Adopt typed views of the same already retained minimum rows. -/
private def minimum (root : Fin 4) :
    DependentVector fun index => VectorData (Rational) ((partitions root).get index).count :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedMinima.get root) (minimum_type root)

/-- Each saved minimum row remains the same reading of its original complete cell tuple. -/
private theorem old_minimum (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedMinima.get root).get index = CellPrograms.minima
      ((Anchors.normalizedCells.get root).get index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 =>
      CellPrograms.minimumRows (Anchors.normalizedCells.get root)) root)).trans
        (CellPrograms.minimumRows_get (Anchors.normalizedCells.get root) index)

/-- Structural extensionality establishes the original minimum factory equation from the supplied saved rows. -/
private theorem minimum_original (root : Fin 4) : minimum root = CellPrograms.minimumRows (cells root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedMinima.get root)
      (minimum_type root) index).trans
      ((heq_of_eq (old_minimum root (Fin.cast (positions_length root) index))).trans
        ((reading_alignment root (Fin.cast (positions_length root) index)).2.2.1.trans
          (heq_of_eq (CellPrograms.minimumRows_get (cells root) index)).symm)))

/-- The same original cell payload determines the exact required programs vector type. -/
private theorem programs_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    VectorData (RefinementProgram) ((Anchors.normalizedPartitions.get root).get index).count =
      VectorData (RefinementProgram) ((partitions root).get (Fin.cast (positions_length root).symm index)).count :=
  type_eq_of_heq (reading_alignment root index).2.2.2.1

/-- Adopt typed views of the same already retained programs rows. -/
private def programs (root : Fin 4) :
    DependentVector fun index => VectorData (RefinementProgram) ((partitions root).get index).count :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedPrograms.get root) (programs_type root)

/-- Each saved programs row remains the same reading of its original complete cell tuple. -/
private theorem old_programs (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedPrograms.get root).get index = CellPrograms.programs
      ((Anchors.normalizedCells.get root).get index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 =>
      CellPrograms.programRows (Anchors.normalizedCells.get root)) root)).trans
        (CellPrograms.programRows_get (Anchors.normalizedCells.get root) index)

/-- Structural extensionality establishes the original programs factory equation from the supplied saved rows. -/
private theorem programs_original (root : Fin 4) : programs root = CellPrograms.programRows (cells root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedPrograms.get root)
      (programs_type root) index).trans
      ((heq_of_eq (old_programs root (Fin.cast (positions_length root) index))).trans
        ((reading_alignment root (Fin.cast (positions_length root) index)).2.2.2.1.trans
          (heq_of_eq (CellPrograms.programRows_get (cells root) index)).symm)))

/-- The same original cell payload determines the exact required heads vector type. -/
private theorem heads_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    VectorData (CoherentNamed) ((Anchors.normalizedPartitions.get root).get index).count =
      VectorData (CoherentNamed) ((partitions root).get (Fin.cast (positions_length root).symm index)).count :=
  type_eq_of_heq (reading_alignment root index).2.2.2.2

/-- Adopt typed views of the same already retained heads rows. -/
private def heads (root : Fin 4) :
    DependentVector fun index => VectorData (CoherentNamed) ((partitions root).get index).count :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedHeads.get root) (heads_type root)

/-- Each saved heads row remains the same reading of its original complete cell tuple. -/
private theorem old_heads (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedHeads.get root).get index = CellPrograms.heads
      ((Anchors.normalizedCells.get root).get index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 =>
      CellPrograms.headRows (Anchors.normalizedCells.get root)) root)).trans
        (CellPrograms.headRows_get (Anchors.normalizedCells.get root) index)

/-- Structural extensionality establishes the original heads factory equation from the supplied saved rows. -/
private theorem heads_original (root : Fin 4) : heads root = CellPrograms.headRows (cells root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedHeads.get root)
      (heads_type root) index).trans
      ((heq_of_eq (old_heads root (Fin.cast (positions_length root) index))).trans
        ((reading_alignment root (Fin.cast (positions_length root) index)).2.2.2.2.trans
          (heq_of_eq (CellPrograms.headRows_get (cells root) index)).symm)))

/-- Exact scalar parent and cell equalities preserve the entire stored physical-preparation spine. -/
private theorem physical_reading {source target : RationalCurve} {first last initial terminal : Canonical}
    {oldPartition : AxisPartition 0 1 (cuts first last)}
    {newPartition : AxisPartition 0 1 (cuts initial terminal)}
    (old : CellPrograms source first last 1 oldPartition)
    (new : CellPrograms target initial terminal 1 newPartition)
    (curveEqual : source = target) (firstEqual : first = initial) (lastEqual : last = terminal)
    (partitionEqual : HEq oldPartition newPartition) (cellEqual : HEq old new) :
    HEq (CellPrograms.physicals old) (CellPrograms.physicals new) := by
  subst target
  subst initial
  subst terminal
  cases eq_of_heq partitionEqual
  cases eq_of_heq cellEqual
  exact HEq.rfl

/-- The same complete cell tuple supplies every stored physical preparation at its true cell interval. -/
private theorem physical_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq (CellPrograms.physicals ((Anchors.normalizedCells.get root).get index))
      (CellPrograms.physicals ((cells root).get (Fin.cast (positions_length root).symm index))) :=
  physical_reading ((Anchors.normalizedCells.get root).get index)
    ((cells root).get (Fin.cast (positions_length root).symm index))
    (curve_alignment root index) (congrArg Turning.point (initial_alignment root index))
    (congrArg Turning.point (terminal_alignment root index))
    (partition_alignment root index) (cell_alignment root index)

/-- The required physical-preparation family keeps the supplied source curve and actual retained cell intervals. -/
private def PhysicalAt (root : Fin 4) (index : Fin (Slope.positions.get root).length) :=
  DependentVector fun cell : Fin ((partitions root).get index).count =>
    Prepared (curves root index) (cellAt ((partitions root).get index) cell).lower
      (cellAt ((partitions root).get index) cell).upper

/-- The stored physical-preparation family changes only by genuine scalar parent and interval equalities. -/
private theorem physical_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (DependentVector fun cell : Fin ((Anchors.normalizedPartitions.get root).get index).count =>
      Prepared ((Anchors.normalizedCurves.get root) index)
        (cellAt ((Anchors.normalizedPartitions.get root).get index) cell).lower
        (cellAt ((Anchors.normalizedPartitions.get root).get index) cell).upper) =
      PhysicalAt root (Fin.cast (positions_length root).symm index) :=
  type_eq_of_heq (physical_alignment root index)

/-- Adopt typed views of the same retained physical-preparation rows without restriction or differentiation replay. -/
private def physical (root : Fin 4) : DependentVector (PhysicalAt root) :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedPhysical.get root) (physical_type root)

/-- Each stored physical row remains exactly its original complete cell-row view. -/
private theorem old_physical (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedPhysical.get root).get index = CellPrograms.physicals
      ((Anchors.normalizedCells.get root).get index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 =>
      CellPrograms.physicalRows (Anchors.normalizedCells.get root)) root)).trans
        (CellPrograms.physicalRows_get (Anchors.normalizedCells.get root) index)

/-- The saved physical preparation views satisfy the exact original row constructor equation. -/
private theorem physical_original (root : Fin 4) : physical root = CellPrograms.physicalRows (cells root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedPhysical.get root)
      (physical_type root) index).trans
      ((heq_of_eq (old_physical root (Fin.cast (positions_length root) index))).trans
        ((physical_alignment root (Fin.cast (positions_length root) index)).trans
          (heq_of_eq (CellPrograms.physicalRows_get (cells root) index)).symm)))

/-- The adopted matrix row reads the same matrix in its original stored admitted cell tuple. -/
private theorem matrix_original (root : Fin 4) (index : Fin (Slope.positions.get root).length)
    (cell : Fin ((partitions root).get index).count) :
    ((matrices root).get index) cell = CellPrograms.matrix ((cells root).get index) cell :=
  (congrArg (fun row => row cell) ((congrArg (fun rows => rows.get index) (matrices_original root)).trans
    (CellPrograms.matrixRows_get (cells root) index))).trans (CellPrograms.matrices_get _ cell)

/-- All original projected preparation payloads survive exact parent, cell and supplied-matrix transport. -/
private theorem projected_reading {source target : RationalCurve} {first last initial terminal : Canonical}
    {oldPartition : AxisPartition 0 1 (cuts first last)}
    {newPartition : AxisPartition 0 1 (cuts initial terminal)}
    (old : CellPrograms source first last 1 oldPartition)
    (new : CellPrograms target initial terminal 1 newPartition)
    (oldMatrices : VectorData (Matrix Rational) oldPartition.count)
    (newMatrices : VectorData (Matrix Rational) newPartition.count)
    (oldOriginal : ∀ cell, oldMatrices cell = CellPrograms.matrix old cell)
    (newOriginal : ∀ cell, newMatrices cell = CellPrograms.matrix new cell)
    (curveEqual : source = target) (firstEqual : first = initial) (lastEqual : last = terminal)
    (partitionEqual : HEq oldPartition newPartition) (cellEqual : HEq old new)
    (matrixEqual : HEq oldMatrices newMatrices) :
    HEq (CellPrograms.projections old oldMatrices oldOriginal)
      (CellPrograms.projections new newMatrices newOriginal) := by
  subst target
  subst initial
  subst terminal
  cases eq_of_heq partitionEqual
  cases eq_of_heq cellEqual
  cases eq_of_heq matrixEqual
  exact HEq.rfl

/-- The actual old projected rows use exactly the same retained matrix and complete cell payloads. -/
private theorem projected_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    HEq (CellPrograms.projections ((Anchors.normalizedCells.get root).get index)
      ((Anchors.normalizedMatrices.get root).get index) (Anchors.normalizedMatrix_original root index))
      (CellPrograms.projections ((cells root).get (Fin.cast (positions_length root).symm index))
        ((matrices root).get (Fin.cast (positions_length root).symm index))
        (matrix_original root (Fin.cast (positions_length root).symm index))) :=
  projected_reading ((Anchors.normalizedCells.get root).get index)
    ((cells root).get (Fin.cast (positions_length root).symm index))
    ((Anchors.normalizedMatrices.get root).get index)
    ((matrices root).get (Fin.cast (positions_length root).symm index))
    (Anchors.normalizedMatrix_original root index)
    (matrix_original root (Fin.cast (positions_length root).symm index))
    (curve_alignment root index) (congrArg Turning.point (initial_alignment root index))
    (congrArg Turning.point (terminal_alignment root index))
    (partition_alignment root index) (cell_alignment root index)
    (DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedMatrices.get root)
      (matrix_type root) (Fin.cast (positions_length root).symm index)).symm

/-- The required projected family retains the actual supplied matrices and original cell intervals. -/
private def ProjectedAt (root : Fin 4) (index : Fin (Slope.positions.get root).length) :=
  DependentVector fun cell : Fin ((partitions root).get index).count =>
    Prepared (project (curves root index) (((matrices root).get index) cell))
      (cellAt ((partitions root).get index) cell).lower (cellAt ((partitions root).get index) cell).upper

/-- True scalar parent identities determine the exact type of each supplied projected-preparation row. -/
private theorem projected_type (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (DependentVector fun cell : Fin ((Anchors.normalizedPartitions.get root).get index).count =>
      Prepared (project ((Anchors.normalizedCurves.get root) index)
        (((Anchors.normalizedMatrices.get root).get index) cell))
        (cellAt ((Anchors.normalizedPartitions.get root).get index) cell).lower
        (cellAt ((Anchors.normalizedPartitions.get root).get index) cell).upper) =
      ProjectedAt root (Fin.cast (positions_length root).symm index) :=
  type_eq_of_heq (projected_alignment root index)

/-- Adopt typed views of the same stored projected preparations without projection or derivative replay. -/
private def projected (root : Fin 4) : DependentVector (ProjectedAt root) :=
  DependentVector.castEntries (positions_length root).symm (Anchors.normalizedProjected.get root) (projected_type root)

/-- Every retained projected row remains the same original supplied-matrix view of its cell tuple. -/
private theorem old_projected (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    (Anchors.normalizedProjected.get root).get index = CellPrograms.projections
      ((Anchors.normalizedCells.get root).get index) ((Anchors.normalizedMatrices.get root).get index)
      (Anchors.normalizedMatrix_original root index) :=
  (congrArg (fun rows => rows.get index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.projectionRows
      (Anchors.normalizedCells.get root) (Anchors.normalizedMatrices.get root)
      (Anchors.normalizedMatrix_original root)) root)).trans
        (CellPrograms.projectionRows_get (Anchors.normalizedCells.get root)
          (Anchors.normalizedMatrices.get root) (Anchors.normalizedMatrix_original root) index)

/-- The saved projected pointers satisfy the original exact projected-row constructor equation. -/
private theorem projected_original (root : Fin 4) : projected root =
    CellPrograms.projectionRows (cells root) (matrices root) (matrix_original root) :=
  DependentVector.ext _ _ fun index => eq_of_heq
    ((DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedProjected.get root)
      (projected_type root) index).trans
      ((heq_of_eq (old_projected root (Fin.cast (positions_length root) index))).trans
        ((projected_alignment root (Fin.cast (positions_length root) index)).trans
          (heq_of_eq (CellPrograms.projectionRows_get (cells root)
            (matrices root) (matrix_original root) index)).symm)))

/-- Exact endpoint and partition identities retain the same original bounded cell count. -/
private theorem partition_count {first last initial terminal : Canonical}
    (old : AxisPartition 0 1 (cuts first last)) (new : AxisPartition 0 1 (cuts initial terminal))
    (firstEqual : first = initial) (lastEqual : last = terminal) (same : HEq old new) : old.count = new.count := by
  subst initial
  subst terminal
  cases eq_of_heq same
  rfl

/-- Each true physical-cut index has the same actual retained partition count in its typed source view. -/
private theorem count_alignment (root : Fin 4) (index : Fin (Traces.Sources.leaves.get root).length) :
    ((Anchors.normalizedPartitions.get root).get index).count =
      ((partitions root).get (Fin.cast (positions_length root).symm index)).count :=
  partition_count _ _ (congrArg Turning.point (initial_alignment root index))
    (congrArg Turning.point (terminal_alignment root index)) (partition_alignment root index)

/-- Transport only the bounded outer and cell indices of an already retained occurrence. -/
private def occurrenceAt (root : Fin 4)
    (entry : Primitive.CellOccurrence (point := Turning.point)
      (starts := fun index => ((geometry.get root).comparisons.get index).traversal.initial.direction)
      (finishes := fun index => ((Radial.segments.get root).get index).product)
      (Anchors.normalizedPartitions.get root)) :
    Primitive.CellOccurrence (point := Turning.point)
      (starts := Realization.Sources.initial (original root) (sources root))
      (finishes := Realization.Sources.terminal (original root) (sources root)) (partitions root) :=
  ⟨Fin.cast (positions_length root).symm entry.1, Fin.cast (count_alignment root entry.1) entry.2⟩

/-- True outer and per-row dimensions preserve the complete ordered bounded-cell enumeration. -/
private theorem occurrence_word {size target : Nat} (dimension : size = target)
    (oldCount : Fin size → Nat) (newCount : Fin target → Nat)
    (same : ∀ index, oldCount index = newCount (Fin.cast dimension index)) (word : List (Fin size)) :
    ((word.flatMap fun index => List.ofFn fun cell : Fin (oldCount index) =>
      (⟨index, cell⟩ : (entry : Fin size) × Fin (oldCount entry))).map
        (fun entry => (⟨Fin.cast dimension entry.1, Fin.cast (same entry.1) entry.2⟩ :
          (entry : Fin target) × Fin (newCount entry)))) =
      (word.map (Fin.cast dimension)).flatMap (fun index => List.ofFn fun cell : Fin (newCount index) =>
        (⟨index, cell⟩ : (entry : Fin target) × Fin (newCount entry))) := by
  cases dimension
  induction word with
  | nil => rfl
  | cons head tail retained =>
    have row :
        (List.ofFn fun cell : Fin (oldCount head) =>
          (⟨head, cell⟩ : (entry : Fin size) × Fin (oldCount entry))).map
          (fun entry => (⟨Fin.cast rfl entry.1, Fin.cast (same entry.1) entry.2⟩ :
            (entry : Fin size) × Fin (newCount entry))) =
        List.ofFn fun cell : Fin (newCount (Fin.cast rfl head)) =>
          (⟨Fin.cast rfl head, cell⟩ : (entry : Fin size) × Fin (newCount entry)) := by
      rewrite [map_ofFn]
      exact ofFn_congr_size (same head) _ _ fun first last equal =>
        congrArg (fun cell : Fin (newCount (Fin.cast rfl head)) =>
          (⟨Fin.cast rfl head, cell⟩ : (entry : Fin size) × Fin (newCount entry))) (Fin.eq_of_val_eq equal)
    change ((List.ofFn fun cell : Fin (oldCount head) =>
      (⟨head, cell⟩ : (entry : Fin size) × Fin (oldCount entry))) ++ _).map _ = _ ++ _
    rewrite [Map.map_append, row]
    exact congrArg (List.append (List.ofFn fun cell : Fin (newCount (Fin.cast rfl head)) =>
      (⟨Fin.cast rfl head, cell⟩ : (entry : Fin size) × Fin (newCount entry)))) retained

/-- The original realization positions retain the same complete old physical-cut word under the true size cast. -/
private theorem positions_alignment (root : Fin 4) :
    (Slope.positions.get root).map (Fin.cast (positions_length root).symm) = (original root).positions :=
  (congrArg (List.map (Fin.cast (positions_length root).symm)) (positions_original root)).trans
    (map_ofFn.trans ((ofFn_cast (positions_length root).symm id).trans (Realization.positions_eq _).symm))

/-- Adopt the already retained occurrence list with only its genuine bounded index transports. -/
private def occurrences (root : Fin 4) := (Anchors.normalizedOccurrences.get root).map (occurrenceAt root)

/-- The adopted occurrence list is exactly the original source word's complete retained partition enumeration. -/
private theorem occurrences_original (root : Fin 4) : occurrences root =
    Primitive.wordCells (partitions root) (original root).positions := by
  have old := (DependentVector.ofFn_get (fun root : Fin 4 => Primitive.wordCells
    (Anchors.normalizedPartitions.get root) (Slope.positions.get root)) root).trans
      (Primitive.wordCells_eq (Anchors.normalizedPartitions.get root) (Slope.positions.get root))
  have mapped := occurrence_word (positions_length root).symm
    (fun index => ((Anchors.normalizedPartitions.get root).get index).count)
    (fun index => ((partitions root).get index).count) (count_alignment root) (Slope.positions.get root)
  exact (congrArg (List.map (occurrenceAt root)) old).trans (mapped.trans
    ((congrArg (fun word => word.flatMap fun index => List.ofFn fun cell =>
      (⟨index, cell⟩ : Primitive.CellOccurrence (partitions root))) (positions_alignment root)).trans
        (Primitive.wordCells_eq (partitions root) (original root).positions).symm))

/-- A retained scalar vector reads the same original value after only its true finite dimension transport. -/
private theorem vector_read {Value : Type} {size target : Nat} (dimension : size = target)
    (old : VectorData Value size) (new : VectorData Value target) (same : HEq old new) (index : Fin size) :
    new (Fin.cast dimension index) = old index := by
  cases dimension
  cases eq_of_heq same
  rfl

/-- Each adopted occurrence selects the same already stored original program pointer. -/
private theorem occurrence_program (root : Fin 4) (entry : Primitive.CellOccurrence
    (point := Turning.point)
    (starts := fun index => ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (finishes := fun index => ((Radial.segments.get root).get index).product)
    (Anchors.normalizedPartitions.get root)) :
    ((programs root).get (occurrenceAt root entry).1) (occurrenceAt root entry).2 =
      ((Anchors.normalizedPrograms.get root).get entry.1) entry.2 :=
  vector_read (count_alignment root entry.1) _ _
    (DependentVector.castEntries_get (positions_length root).symm (Anchors.normalizedPrograms.get root)
      (programs_type root) (Fin.cast (positions_length root).symm entry.1)).symm entry.2

/-- The adopted source word remains exactly the saved normalized program word in its original occurrence order. -/
private theorem word_original (root : Fin 4) :
    (occurrences root).map (fun entry => ((programs root).get entry.1) entry.2) = Radial.normalizedWord root :=
  (Map.map_map _ _ _).trans ((Map.map_congr_left (fun entry _ => occurrence_program root entry)).trans
    (Anchors.normalizedWord_table root))

/-- The actual supplied completed output is the same original source word's output fold. -/
private theorem output_original (root : Fin 4) : Radial.normalizedOutput root = RefinementProgram.outputSum
    ((occurrences root).map fun entry => ((programs root).get entry.1) entry.2) :=
  (Radial.normalizedOutput_original root).trans (congrArg RefinementProgram.outputSum (word_original root)).symm

/-- The actual retained geometric fold uses exactly the same ordered original program pointers. -/
private theorem geometric_original (root : Fin 4) : Anchors.normalizedGeometric root =
    RefinementProgram.geometricSum
      ((occurrences root).map fun entry => ((programs root).get entry.1) entry.2) :=
  (vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (word_original root)).symm

/-- Adopt all fourteen actual saved source tables and both original whole observations into their original owner. -/
private def observation (root : Fin 4) : Realization.Sources.Observation (original root) (sources root)
    (Traces.Sources.leaves.get root).length (positions_length root).symm :=
  Realization.Sources.Observation.ofCaches
    ⟨curves root, curves_original root⟩ ⟨whole root, whole_original root⟩
    ⟨comparisons root, comparisons_original root⟩ ⟨partitions root, partitions_original root⟩
    ⟨cells root, cells_original_table root⟩ ⟨matrices root, matrices_original root⟩
    ⟨restricted root, restricted_original root⟩ ⟨minimum root, minimum_original root⟩
    ⟨physical root, physical_original root⟩ ⟨projected root, projected_original root⟩
    ⟨programs root, programs_original root⟩ ⟨heads root, heads_original root⟩
    ⟨occurrences root, occurrences_original root⟩
    ⟨(Radial.normalizedOutput root, Anchors.normalizedGeometric root), output_original root, geometric_original root⟩

/-- The genuine retained endpoint path fixes the original assembled source realization's terminal phase. -/
private theorem terminal_phase (root : Fin 4) : (original root).terminal = Anchors.lastPhases root :=
  Realization.ofSegments_terminal (by decide : (0 : Rational) < 1)
    (fun index => ((geometry.get root).comparisons.get index).traversal.turn)
    (fun index => ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (fun index => (Radial.segments.get root).get index) (Slope.positions.get root) (Anchors.normalizedPath root)

/-- Adopt the same complete fourteen-table source observation as an actual original forward source leaf. -/
private def originalForward (root : Fin 4) : Realization.Refinement.Sources.Original false (original root) :=
  Realization.Refinement.Sources.Original.forward (sources root)
    ⟨(Traces.Sources.leaves.get root).length, (positions_length root).symm⟩ (observation root)

/-- Retain the four complete original source leaves and their fourteen-table observations once. -/
private def forwardCaches : DependentVector fun root : Fin 4 =>
    Realization.Refinement.Sources.Original false (original root) := .ofFn originalForward

/-- Every retained source leaf is the exact original forward constructor over the same saved source tables. -/
private theorem forwardCaches_original (root : Fin 4) : forwardCaches.get root =
    Realization.Refinement.Sources.Original.forward (sources root)
      ⟨(Traces.Sources.leaves.get root).length, (positions_length root).symm⟩ (observation root) :=
  DependentVector.ofFn_get _ root

/-- The actual terminal anchor changes only its genuine original terminal phase index. -/
private def terminalAnchor (root : Fin 4) :
    Endpoint.Observation Anchors.canonical Anchors.canonicalFolds (original root).terminal :=
  (Anchors.Observations.terminals.get root).cast (terminal_phase root).symm

/-- The original forward refinement keeps the actual complete supplied geometric source realization and vertices. -/
private def refinement (root : Fin 4) :=
  Realization.Refinement.forward (original root) (original root).points rfl

/-- Adopt the same source cache leaf and both original complete typed anchors at the original refinement owner. -/
private def refinementSources (root : Fin 4) :
    Realization.Refinement.Sources Anchors.canonical Anchors.canonicalFolds false (refinement root)
      (Anchors.Observations.initials.get root) (terminalAnchor root) :=
  Realization.Refinement.Sources.ofForward (original root) (original root).points rfl
    (Anchors.Observations.initials.get root) (terminalAnchor root) (forwardCaches.get root)

/-- The actual retained terminal anchor still reads its same independently supplied original endpoint folds. -/
private theorem terminalAnchor_fold (root : Fin 4) :
    (terminalAnchor root).fold = Anchors.lastEndpoints root :=
  (Endpoint.Observation.cast_fold (terminal_phase root).symm (Anchors.Observations.terminals.get root)).trans
    (Anchors.Observations.terminal_fold root)

/-- The original refinement family retains each actual assembled path and its genuine endpoint indices. -/
private def PathAt (root : Fin 4) := Realization.Refinement (by decide : (0 : Rational) < 1)
  (Anchors.firstPhases root) (original root).terminal (original root).points

/-- Retain the four actual original refinements once, with their already supplied segment and endpoint caches. -/
private def paths : DependentVector PathAt := .ofFn refinement

/-- Each retained path is the exact original forward refinement of that same assembled source realization. -/
private theorem paths_original (root : Fin 4) : paths.get root = refinement root :=
  DependentVector.ofFn_get _ root

/-- The source family keeps the exact retained refinement and both complete original typed endpoint observations. -/
private def SourceAt (root : Fin 4) :=
  Realization.Refinement.Sources Anchors.canonical Anchors.canonicalFolds false (paths.get root)
    (Anchors.Observations.initials.get root) (terminalAnchor root)

/-- Adopt the same original source leaf along only its exact retained forward-path equality. -/
private def sourceAt (root : Fin 4) : SourceAt root :=
  Eq.ndrec (motive := fun path : PathAt root =>
    Realization.Refinement.Sources Anchors.canonical Anchors.canonicalFolds false path
      (Anchors.Observations.initials.get root) (terminalAnchor root))
    (refinementSources root) (paths_original root).symm

/-- The path-index transport retains the entire same supplied original source payload. -/
private theorem sourceAt_original (root : Fin 4) : HEq (sourceAt root) (refinementSources root) := by
  have transport (first last : PathAt root) (same : first = last)
      (value : Realization.Refinement.Sources Anchors.canonical Anchors.canonicalFolds false first
        (Anchors.Observations.initials.get root) (terminalAnchor root)) :
      HEq (Eq.ndrec (motive := fun path : PathAt root =>
        Realization.Refinement.Sources Anchors.canonical Anchors.canonicalFolds false path
          (Anchors.Observations.initials.get root) (terminalAnchor root)) value same) value := by
    cases same
    rfl
  exact transport _ _ (paths_original root).symm (refinementSources root)

/-- Retain the four complete original refinement-source payloads without replaying their source or output factories. -/
private def retainedSources : DependentVector SourceAt := .ofFn sourceAt

/-- Every stored refinement source reads the same complete adopted original source leaf. -/
private theorem retainedSources_original (root : Fin 4) : retainedSources.get root = sourceAt root :=
  DependentVector.ofFn_get _ root

end Traces.Sources.Chords.Anchors.Source

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
