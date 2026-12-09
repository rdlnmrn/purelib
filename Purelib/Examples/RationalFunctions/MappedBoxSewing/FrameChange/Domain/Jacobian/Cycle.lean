module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Topology.Surface.Triangulation.Edge
public import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Approximation.Gaussian.Equivalence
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
namespace Jacobian.Cycle

open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Traces.Sources.Chords.Anchors

/-- An exact view of each same retained preparation, with its canonical certificate kept in the original bank. -/
public abbrev grid (side : Fin 4) := (Jacobian.prepared.get side).val

/-- The original unit parameter box has both genuine strictly positive coordinate spans. -/
public theorem proper : Box.unit.Proper := ⟨by decide, by decide⟩

/-- Fill each missing original coordinate grid once from its same saved preparation. -/
@[expose] public def fillings : DependentVector (fun side => Grid.Filled (grid side)) :=
  .ofFn fun side => Grid.fill (grid side) proper

/-- Retain each actual original grid's complete side decomposition once. -/
@[expose]
public def decompositions :
    DependentVector (fun side => PreparedBoxPartitions.SideDecomposition (grid side).actualDepth) :=
  .ofFn fun side => PreparedBoxPartitions.decomposeSides (grid side).actualDepth

/-- The side decomposition is the same original parent's actual constructor. -/
public theorem decomposition_original (side : Fin 4) :
    decompositions.get side = PreparedBoxPartitions.decomposeSides (grid side).actualDepth :=
  DependentVector.ofFn_get _ side

/-- Adopt each same retained decomposition's four true original boundary-code words once. -/
@[expose] public def codes : DependentVector (fun side => VectorData (List (Fin (grid side).leaves.length)) 4) :=
  .ofFn fun side => Grid.sideIndices (grid side) (decompositions.get side)

/-- Every cached side-code bank keeps its exact original adopter. -/
public theorem codes_original (side : Fin 4) :
    codes.get side = Grid.sideIndices (grid side) (decompositions.get side) :=
  DependentVector.ofFn_get _ side

/-- A cached boundary word is the same original ordered geometric side at its exact leaf bound. -/
public theorem code_boundary (side boundary : Fin 4) :
    codes.get side boundary = Grid.boundaryIndices (grid side) boundary :=
  (congrArg (fun actual : VectorData (List (Fin (grid side).leaves.length)) 4 => actual boundary)
    (codes_original side)).trans
      (Grid.sideIndices_original (grid side) (decompositions.get side) (decomposition_original side) boundary)

/-- Exact boundary-word types retain the same original filled triangulation and its bounded slot index. -/
public abbrev BoundaryWords (side : Fin 4) : Type :=
  VectorData (List (Fin (fillings.get side).realization.mesh.triangulation.boundary.length)) 4

/-- The retained incidence proposition concerns exactly the same original grid, code and slot banks. -/
@[expose] public def Selection (side boundary : Fin 4) (actual : BoundaryWords side) : Prop :=
  List.Forall₂ (fun code slot =>
    (fillings.get side).realization.incidence.slot
      (Grid.boundaryCorner (grid side) (fillings.get side).realization.mesh code boundary) = .boundary slot)
    (codes.get side boundary) (actual boundary)

/-- Each cached slot bank uses the same filled grid and original code word without another leaf or mesh construction. -/
@[expose] public def slots : DependentVector BoundaryWords :=
  .ofFn fun side => Grid.boundarySlots (grid side) (fillings.get side).realization.mesh
    (fillings.get side).realization.incidence proper (Jacobian.prepared.get side).property
    (codes.get side) (code_boundary side)

/-- The actual slot vector keeps the exact original incidence-adopter constructor. -/
public theorem slots_original (side : Fin 4) : slots.get side =
    Grid.boundarySlots (grid side) (fillings.get side).realization.mesh
      (fillings.get side).realization.incidence proper (Jacobian.prepared.get side).property
      (codes.get side) (code_boundary side) :=
  DependentVector.ofFn_get _ side

/-- The same code/slot banks retain their original checked incidence at every actual boundary occurrence. -/
public theorem slots_selected (side boundary : Fin 4) : Selection side boundary (slots.get side) := by
  have retained : Selection side boundary
      (Grid.boundarySlots (grid side) (fillings.get side).realization.mesh
        (fillings.get side).realization.incidence proper (Jacobian.prepared.get side).property
        (codes.get side) (code_boundary side)) :=
    Grid.boundarySlots_retained (grid side) (fillings.get side).realization.mesh
      (fillings.get side).realization.incidence proper (Jacobian.prepared.get side).property
      (codes.get side) (code_boundary side) boundary
  exact Eq.mpr (congrArg (Selection side boundary) (slots_original side)) retained

/-- Read each same original retained contraction coordinate bank without a new polynomial factory. -/
public abbrev coordinates (side : Fin 4) := (Jacobian.contractions.get side).coordinates

/-- Construct only the missing original first restriction from each same saved coordinate pair. -/
@[expose] public def firstEdges : VectorData PolynomialEdge 4 := vectorOfFn fun side =>
  let actual := coordinates side
  Grid.segment (actual 0) (actual 1) ⟨0, 0⟩ ⟨1, 0⟩

/-- The same retained first restriction has its exact original coordinate constructor. -/
public theorem first_original (side : Fin 4) : firstEdges.get side =
    Grid.segment (coordinates side 0) (coordinates side 1) ⟨0, 0⟩ ⟨1, 0⟩ := vectorOfFn_apply _ side

/-- The actual first restriction has its original unit source parameters. -/
public theorem first_unit (side : Fin 4) :
    (firstEdges.get side).start = 0 ∧ (firstEdges.get side).stop = 1 := by
  rewrite [first_original]
  exact Grid.segment_unit _ _ _ _

/-- The same first source interval is genuinely proper. -/
public theorem first_proper (side : Fin 4) :
    (firstEdges.get side).start < (firstEdges.get side).stop := by
  rewrite [(first_unit side).1, (first_unit side).2]
  decide

/-- The retained whole-grid image floor certifies this same missing first restriction. -/
public def firstClearance (side : Fin 4) : Certificate (firstEdges.get side).realPart
    (firstEdges.get side).imagPart
    ⟨(firstEdges.get side).start, (firstEdges.get side).stop, (first_proper side).le⟩ :=
  Grid.segment_clearance (coordinates side 0) (coordinates side 1) Box.unit ⟨0, 0⟩ ⟨1, 0⟩
    (firstEdges.get side) (first_original side) (first_proper side) (by decide) (by decide)
    Jacobian.floor Jacobian.floor_positive (Jacobian.field_floor side)

/-- Scan each genuinely missing original first restriction once, retaining its actual whole-path cover. -/
@[expose] public def firstScans : DependentVector (fun side => Comparison (firstEdges.get side) 1) :=
  .ofFn fun side => Comparison.ofClearance (firstEdges.get side) (by decide)
    (first_proper side) (firstClearance side)

/-- Construct only the missing original top restriction from each same saved coordinate pair. -/
@[expose] public def topEdges : VectorData PolynomialEdge 4 := vectorOfFn fun side =>
  let actual := coordinates side
  Grid.segment (actual 0) (actual 1) ⟨1, 1⟩ ⟨0, 1⟩

/-- The same retained top restriction has its exact original coordinate constructor. -/
public theorem top_original (side : Fin 4) : topEdges.get side =
    Grid.segment (coordinates side 0) (coordinates side 1) ⟨1, 1⟩ ⟨0, 1⟩ := vectorOfFn_apply _ side

/-- The actual top restriction has its original unit source parameters. -/
public theorem top_unit (side : Fin 4) :
    (topEdges.get side).start = 0 ∧ (topEdges.get side).stop = 1 := by
  rewrite [top_original]
  exact Grid.segment_unit _ _ _ _

/-- The same top source interval is genuinely proper. -/
public theorem top_proper (side : Fin 4) :
    (topEdges.get side).start < (topEdges.get side).stop := by
  rewrite [(top_unit side).1, (top_unit side).2]
  decide

/-- The retained whole-grid image floor certifies this same missing top restriction. -/
public def topClearance (side : Fin 4) : Certificate (topEdges.get side).realPart
    (topEdges.get side).imagPart
    ⟨(topEdges.get side).start, (topEdges.get side).stop, (top_proper side).le⟩ :=
  Grid.segment_clearance (coordinates side 0) (coordinates side 1) Box.unit ⟨1, 1⟩ ⟨0, 1⟩
    (topEdges.get side) (top_original side) (top_proper side) (by decide) (by decide)
    Jacobian.floor Jacobian.floor_positive (Jacobian.field_floor side)

/-- Scan each genuinely missing original top restriction once, retaining its actual whole-path cover. -/
@[expose] public def topScans : DependentVector (fun side => Comparison (topEdges.get side) 1) :=
  .ofFn fun side => Comparison.ofClearance (topEdges.get side) (by decide)
    (top_proper side) (topClearance side)

/-- Construct only the missing original raw restriction from each same saved coordinate pair. -/
@[expose] public def rawEdges : VectorData PolynomialEdge 4 := vectorOfFn fun side =>
  let actual := coordinates side
  Grid.segment (actual 0) (actual 1) ⟨0, 0⟩ ⟨0, 1⟩

/-- The same retained raw restriction has its exact original coordinate constructor. -/
public theorem raw_original (side : Fin 4) : rawEdges.get side =
    Grid.segment (coordinates side 0) (coordinates side 1) ⟨0, 0⟩ ⟨0, 1⟩ := vectorOfFn_apply _ side

/-- The actual raw restriction has its original unit source parameters. -/
public theorem raw_unit (side : Fin 4) :
    (rawEdges.get side).start = 0 ∧ (rawEdges.get side).stop = 1 := by
  rewrite [raw_original]
  exact Grid.segment_unit _ _ _ _

/-- The same raw source interval is genuinely proper. -/
public theorem raw_proper (side : Fin 4) :
    (rawEdges.get side).start < (rawEdges.get side).stop := by
  rewrite [(raw_unit side).1, (raw_unit side).2]
  decide

/-- The retained whole-grid image floor certifies this same missing raw restriction. -/
public def rawClearance (side : Fin 4) : Certificate (rawEdges.get side).realPart
    (rawEdges.get side).imagPart
    ⟨(rawEdges.get side).start, (rawEdges.get side).stop, (raw_proper side).le⟩ :=
  Grid.segment_clearance (coordinates side 0) (coordinates side 1) Box.unit ⟨0, 0⟩ ⟨0, 1⟩
    (rawEdges.get side) (raw_original side) (raw_proper side) (by decide) (by decide)
    Jacobian.floor Jacobian.floor_positive (Jacobian.field_floor side)

/-- Scan each genuinely missing original raw restriction once, retaining its actual whole-path cover. -/
@[expose] public def rawScans : DependentVector (fun side => Comparison (rawEdges.get side) 1) :=
  .ofFn fun side => Comparison.ofClearance (rawEdges.get side) (by decide)
    (raw_proper side) (rawClearance side)

/-- Retain the actual original reversal of each same forward base-side comparison once. -/
@[expose] public def backward : DependentVector (fun side => Reversal (rawEdges.get side).reverse 1) :=
  .ofFn fun side => Reversal.ofComparison (rawScans.get side)

/-- Every stored descending base side keeps its same original forward comparison parent. -/
public theorem backward_original (side : Fin 4) :
    backward.get side = Reversal.ofComparison (rawScans.get side) := DependentVector.ofFn_get _ side

/-- The actual first restriction reads the same full original bottom-side image. -/
public theorem first_value (side : Fin 4) (time : Rational) :
    Path.value (firstEdges.get side) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 0)
        (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
      let actual := Grid.image (coordinates side 0) (coordinates side 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  rewrite [first_original side, Grid.segment_value]
  rfl

/-- The already retained terminal restriction reads the same full original right-side image. -/
public theorem right_value (side : Fin 4) (time : Rational) :
    Path.value (Jacobian.terminalEdges.get side) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 1)
        (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time
      let actual := Grid.image (coordinates side 0) (coordinates side 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  rewrite [Jacobian.terminal_original side, Grid.segment_value]
  rfl

/-- The actual top restriction reads the same full original top-side image. -/
public theorem top_value (side : Fin 4) (time : Rational) :
    Path.value (topEdges.get side) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 2)
        (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time
      let actual := Grid.image (coordinates side 0) (coordinates side 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  rewrite [top_original side, Grid.segment_value]
  rfl

/-- The original reversed base restriction reads the genuine descending left side at its reversed parameter. -/
public theorem left_value (side : Fin 4) (time : Rational) :
    Path.value (rawEdges.get side).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
      let actual := Grid.image (coordinates side 0) (coordinates side 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  change Path.value (rawEdges.get side) (1 : Rational) time = _
  rewrite [raw_original side, Grid.segment_value]
  exact congrArg (fun point =>
    let actual := Grid.image (coordinates side 0) (coordinates side 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time)

/-- Each original cleared coordinate pair retains its own genuine positive denominator square. -/
@[expose] public def square (side : Fin 4) (parameters : Canonical) : Rational :=
  (Jacobian.contractions.get side).source.denominator.eval
    (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2

/-- The original global denominator payment makes every retained clearing square strictly positive. -/
public theorem square_positive (side : Fin 4) (parameters : Canonical) : 0 < square side parameters :=
  Arithmetic.exact_rational_sq_pos
    (((by decide : (0 : Rational) < 1).trans_le (Jacobian.denominator_lower side parameters)).ne')

/-- The actual parameter point belongs to the same original affine domain-contraction constructor. -/
private def sourcePoint (side : Fin 4) (parameters : Canonical) : Canonical :=
  RationalMap.Contraction.point ⟨0, 0⟩ (Jacobian.starts.get side) (Jacobian.finishes.get side) parameters

/-- The retained Jacobian first column is read at the genuine contracted source point. -/
@[expose] public def columnAt (point : Canonical) : Pair Rational 1 := ⟨1 - point.im ^ 2, 2 * point.im⟩

/-- Both same original clearing factors and map tables read the full contracted first-axis image. -/
private theorem image_value (side : Fin 4) (parameters : Canonical) :
    (let actual := Grid.image (coordinates side 0) (coordinates side 1) parameters;
      (⟨actual.x, actual.y⟩ : Pair Rational 1)) =
      Pair.scale (square side parameters) (columnAt (sourcePoint side parameters)) := by
  have actual := Grid.Jacobian.image_value slopeExpressions (⟨0, 0⟩ : Canonical)
    (Jacobian.starts.get side) (Jacobian.finishes.get side) Jacobian.axis
    (Jacobian.contractions.get side).direction (Jacobian.contractions.get side).points
    (Jacobian.contractions.get side).composition.1
    (Jacobian.contractions.get side).direction_original (Jacobian.contractions.get side).points_original
    (Jacobian.contractions.get side).parameterSource (Jacobian.contractions.get side).composition.2
    (Jacobian.contractions.get side).source (coordinates side)
    (Jacobian.contractions.get side).coordinates_original parameters (slope_defined (sourcePoint side parameters))
  rewrite [Jacobian.column] at actual
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual

/-- The original cyclic physical source points identify the same saved contraction endpoints. -/
private theorem source_meets (side : Fin 4) :
    Jacobian.finishes.get side = Jacobian.starts.get (Sewing.following side) := by
  have last := (Jacobian.source_affine side 1).trans
    (Affine.line_one (Jacobian.starts.get side) (Jacobian.finishes.get side))
  have first := (Jacobian.source_affine (Sewing.following side) 0).trans
    (Affine.line_zero (Jacobian.starts.get (Sewing.following side))
      (Jacobian.finishes.get (Sewing.following side) - Jacobian.starts.get (Sewing.following side)))
  exact last.symm.trans ((congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Canonical)) (Sewing.source_meets side)).trans first)

/-- The original bottom unit-side parameter is the actual radial time at its first endpoint. -/
public theorem bottom_parameter (time : Rational) :
    Affine.line (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨0, 0⟩) time = ⟨time, 0⟩ := by
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The same reversed top parameter is the actual radial time at the original last endpoint. -/
public theorem reflected_top_parameter (time : Rational) :
    Affine.line (⟨1, 1⟩ : Canonical) (⟨0, 1⟩ - ⟨1, 1⟩) (1 - time) = ⟨time, 1⟩ := by
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The actual raw unit-side parameter has zero radial time throughout its complete ray parameter. -/
public theorem raw_parameter (time : Rational) :
    Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The complete first-side image uses its own clearing square and the actual initial endpoint connector. -/
public theorem first_scaled (side : Fin 4) (time : Rational) :
    Path.value (firstEdges.get side) (1 : Rational) time =
      Pair.scale (square side ⟨time, 0⟩)
        (columnAt (Affine.line ⟨0, 0⟩ (Jacobian.starts.get side - ⟨0, 0⟩) time)) := by
  rewrite [first_original side, Grid.segment_value, bottom_parameter, image_value]
  exact congrArg (fun point => Pair.scale (square side ⟨time, 0⟩) (columnAt point))
    (RationalMap.Contraction.point_start ⟨0, 0⟩ (Jacobian.starts.get side) (Jacobian.finishes.get side) time)

/-- The complete reflected top image uses its own clearing square and the actual terminal endpoint connector. -/
public theorem top_scaled (side : Fin 4) (time : Rational) :
    Path.value (topEdges.get side) (1 : Rational) (1 - time) =
      Pair.scale (square side ⟨time, 1⟩)
        (columnAt (Affine.line ⟨0, 0⟩ (Jacobian.finishes.get side - ⟨0, 0⟩) time)) := by
  rewrite [top_original side, Grid.segment_value, reflected_top_parameter, image_value]
  exact congrArg (fun point => Pair.scale (square side ⟨time, 1⟩) (columnAt point))
    (RationalMap.Contraction.point_finish ⟨0, 0⟩ (Jacobian.starts.get side) (Jacobian.finishes.get side) time)

/-- The actual retained chart has the original positive real first column at the true common base point. -/
private theorem base_column : columnAt ⟨0, 0⟩ = (⟨1, 0⟩ : Pair Rational 1) := by
  apply Pair.ext <;> decide

/-- The entire original raw side stays on the one base ray with its own strictly positive clearing square. -/
private theorem raw_scaled (side : Fin 4) (time : Rational) :
    Path.value (rawEdges.get side) (1 : Rational) time =
      Pair.scale (square side ⟨0, time⟩) (⟨1, 0⟩ : Pair Rational 1) := by
  rewrite [raw_original side, Grid.segment_value, raw_parameter, image_value]
  have actual := RationalMap.Contraction.initial (⟨0, 0⟩ : Canonical)
    (Jacobian.starts.get side) (Jacobian.finishes.get side) time
  exact congrArg (fun point => Pair.scale (square side ⟨0, time⟩) (columnAt point)) actual |>.trans
    (congrArg (Pair.scale (square side ⟨0, time⟩)) base_column)

/-- The true reflected connector scale retains both independent original clearing squares. -/
private def connectorRatio (side : Fin 4) (time : Rational) : Rational :=
  square (Sewing.following side) ⟨time, 0⟩ / square side ⟨time, 1⟩

/-- Both genuine original denominator payments make the full reflected connector ratio positive. -/
private theorem ratio_positive (side : Fin 4) (time : Rational) : 0 < connectorRatio side time :=
  Field.div_pos_direct (square_positive (Sewing.following side) ⟨time, 0⟩)
    (square_positive side ⟨time, 1⟩)

/-- Genuine source incidence identifies the complete reflected connectors with their actual positive ratio. -/
private theorem reflected_geometry (side : Fin 4) (time : Rational) :
    Path.value (firstEdges.get (Sewing.following side)) (1 : Rational) time =
      Pair.scale (connectorRatio side time) (Path.value (topEdges.get side) (1 : Rational) (1 - time)) := by
  rewrite [first_scaled, top_scaled, source_meets, Pair.scale_scale]
  dsimp only [connectorRatio]
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (square_positive side ⟨time, 1⟩).ne']
  rfl

/-- The original first and top scans retain the genuine reflected source endpoints. -/
private theorem reflected_initial (side : Fin 4) :
    1 - (firstScans.get (Sewing.following side)).interval.lower = (topScans.get side).interval.upper := by
  rewrite [(firstScans.get (Sewing.following side)).start_eq, (first_unit (Sewing.following side)).1,
    (topScans.get side).stop_eq, (top_unit side).2]
  decide

/-- The original first and top scans retain the genuine reflected target endpoints. -/
private theorem reflected_terminal (side : Fin 4) :
    1 - (firstScans.get (Sewing.following side)).interval.upper = (topScans.get side).interval.lower := by
  rewrite [(firstScans.get (Sewing.following side)).stop_eq, (first_unit (Sewing.following side)).2,
    (topScans.get side).start_eq, (top_unit side).1]
  decide

/-- The original physical side occurrences are retained in their complete oriented boundary order. -/
@[expose] public def word : List (Fin 4) := [0, 1, 2, 3]

/-- The actual geometric successor permutes those same four original occurrences. -/
private theorem following_order : List.Perm (word.map Sewing.following) word := by
  change List.Perm [1, 2, 3, (0 : Fin 4)] [0, 1, 2, 3]
  exact .trans (.cons 1 (.cons 2 (.swap 0 3 [])))
    (.trans (.cons 1 (.swap 0 2 [3])) (.swap 0 1 [2, 3]))

/-- The same four actual filled grids cancel their complete connector bank against their independent base-ray scans. -/
private theorem terminal_turns :
    Lifted.sum (by decide) (fun side => (Jacobian.terminalScans.get side).traversal.turn) word =
      Lifted.sum (by decide) (fun side => (rawScans.get side).traversal.turn) word := by
  have actual := Grid.Filled.closed_connector_sum (by decide) word (fun _ => Box.unit)
    (fun side => coordinates side 0) (fun side => coordinates side 1)
    (fun side => (Jacobian.contractions.get side).horizontalBounds)
    (fun side => (Jacobian.contractions.get side).verticalBounds) (fun _ => Jacobian.floor)
    grid fillings.get (fun side => (fillings.get side).originalComparisons) (fun _ => proper)
      (fun side => (Jacobian.prepared.get side).property)
    decompositions.get decomposition_original codes.get codes_original slots.get slots_selected
    firstEdges.get Jacobian.terminalEdges.get topEdges.get rawEdges.get
    firstScans.get Jacobian.terminalScans.get topScans.get rawScans.get backward.get
    first_unit Jacobian.terminal_unit top_unit raw_unit first_value right_value top_value left_value backward_original
    Sewing.following following_order (fun _ => 1) connectorRatio reflected_initial reflected_terminal
    (fun side time _ => ratio_positive side time) (fun side time _ => reflected_geometry side time)
  exact actual.1

/-- The genuine original whole-path base-ray geometry makes every same retained raw scan's complete turn zero. -/
public theorem raw_turn_zero (side : Fin 4) :
    (rawScans.get side).traversal.turn = Lifted.zero (by decide) :=
  (rawScans.get side).turn_of_positive_ray ⟨1, 0⟩ (fun time => square side ⟨0, time⟩)
    (fun time _ => square_positive side ⟨0, time⟩) (fun time _ => raw_scaled side time)

/-- The original independent terminal-grid turns cancel through their retained whole-cycle fillings. -/
private theorem terminal_turn_zero :
    Lifted.sum (by decide) (fun side => (Jacobian.terminalScans.get side).traversal.turn) word =
      Lifted.zero (by decide) :=
  terminal_turns.trans ((Lifted.sum_congr (by decide) word
    (fun side => (rawScans.get side).traversal.turn) (fun _ => Lifted.zero (by decide))
    (fun side _ => raw_turn_zero side)).trans (Lifted.sum_zero (by decide) word))

/-- The same original physical Trace scans inherit complete turn cancellation from the actual terminal-grid fillings. -/
private theorem trace_turn_zero :
    Lifted.sum (by decide) (fun side => (Traces.Sources.scans.get side).traversal.turn) word =
      Lifted.zero (by decide) :=
  (Lifted.sum_congr (by decide) word
    (fun side => (Traces.Sources.scans.get side).traversal.turn)
    (fun side => (Jacobian.terminalScans.get side).traversal.turn)
    (fun side _ => (Jacobian.terminal_readings side).2.2.1)).trans terminal_turn_zero

/-- Genuine cyclic physical incidence gives the same independently retained endpoint-direction permutation. -/
public theorem endpoint_order : List.Perm
    (word.map (fun side => (Traces.Sources.scans.get side).traversal.initial.direction))
    (word.map (fun side => (Traces.Sources.scans.get side).traversal.terminal.direction)) := by
  have shifted := Permutation.map
    (fun side => (Traces.Sources.scans.get side).traversal.initial.direction) following_order
  change List.Perm
    [(Traces.Sources.scans.get 1).traversal.initial.direction,
      (Traces.Sources.scans.get 2).traversal.initial.direction,
      (Traces.Sources.scans.get 3).traversal.initial.direction,
      (Traces.Sources.scans.get 0).traversal.initial.direction]
    [(Traces.Sources.scans.get 0).traversal.initial.direction,
      (Traces.Sources.scans.get 1).traversal.initial.direction,
      (Traces.Sources.scans.get 2).traversal.initial.direction,
      (Traces.Sources.scans.get 3).traversal.initial.direction] at shifted
  have first : (Traces.Sources.scans.get 0).traversal.terminal.direction =
      (Traces.Sources.scans.get 1).traversal.initial.direction := Sewing.scan_meets 0
  have second : (Traces.Sources.scans.get 1).traversal.terminal.direction =
      (Traces.Sources.scans.get 2).traversal.initial.direction := Sewing.scan_meets 1
  have third : (Traces.Sources.scans.get 2).traversal.terminal.direction =
      (Traces.Sources.scans.get 3).traversal.initial.direction := Sewing.scan_meets 2
  have last : (Traces.Sources.scans.get 3).traversal.terminal.direction =
      (Traces.Sources.scans.get 0).traversal.initial.direction := Sewing.scan_meets 3
  change List.Perm
    [(Traces.Sources.scans.get 0).traversal.initial.direction,
      (Traces.Sources.scans.get 1).traversal.initial.direction,
      (Traces.Sources.scans.get 2).traversal.initial.direction,
      (Traces.Sources.scans.get 3).traversal.initial.direction]
    [(Traces.Sources.scans.get 0).traversal.terminal.direction,
      (Traces.Sources.scans.get 1).traversal.terminal.direction,
      (Traces.Sources.scans.get 2).traversal.terminal.direction,
      (Traces.Sources.scans.get 3).traversal.terminal.direction]
  rewrite [first, second, third, last]
  exact Permutation.symm shifted

/-- The retained original signed crossing fold uses every same ordered physical Trace scan occurrence. -/
@[expose] public def crossingSum : Int :=
  (word.map (fun side => (Traces.Sources.scans.get side).traversal.crossings)).foldl Int.add 0

/-- Actual same-grid fillings and genuine endpoint incidence derive the original full signed crossing sum zero. -/
private theorem crossings_zero : crossingSum = 0 := by
  have actual := Comparison.sum_turns_of_endpoints Traces.Sources.scans.get (by decide) word endpoint_order
  have complete : Lifted.integerTurns (parameter := (1 : Rational)) (by decide) crossingSum =
      Lifted.zero (parameter := (1 : Rational)) (by decide) :=
    actual.symm.trans trace_turn_zero
  have reading := congrArg (fun turn : Lifted (1 : Rational) => turn.winding) complete
  change crossingSum = 0 at reading
  exact reading

/-- The same original scanner fold is the already retained signed coefficient in the physical source sewing. -/
public theorem crossing_sum_reading : crossingSum = Sewing.signedCount := by
  change (((0 + (Traces.Sources.scans.get 0).traversal.crossings) +
    (Traces.Sources.scans.get 1).traversal.crossings) +
    (Traces.Sources.scans.get 2).traversal.crossings) +
    (Traces.Sources.scans.get 3).traversal.crossings = _
  rewrite [Int.zero_add, Int.add_assoc, Int.add_assoc]
  rfl

/-- The actual retained physical source coefficient vanishes through its constructed Jacobian-domain fillings. -/
public theorem signed_count_zero : Sewing.signedCount = 0 :=
  crossing_sum_reading.symm.trans crossings_zero

/-- The same saved first-axis output has zero reading through its actual source and filling geometry. -/
private def source_zero : NamedEquivalent angularOutput.name (CoherentNamed.Coherence.exact 0).name := by
  have target := congrArg (fun count : Int => CoherentNamed.mul
    (CoherentNamed.Coherence.exact (count : Canonical)) canonicalFolds.1) signed_count_zero
  have retained : NamedEquivalent angularOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (0 : Canonical)) canonicalFolds.1).name :=
    Eq.mp (congrArg (fun actual : CoherentNamed => NamedEquivalent angularOutput.name actual.name) target)
      Sewing.source_meaning
  exact retained.trans (Mul.coherentMul_zero_left canonicalFolds.1)

end Jacobian.Cycle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
