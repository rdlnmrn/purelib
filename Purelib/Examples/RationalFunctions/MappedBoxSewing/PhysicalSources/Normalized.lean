module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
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
namespace Jacobian.Boundary.PhysicalSources.Normalized

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

/-- The retained actual vertex Jacobians give these exact two physical corner rays. -/
public theorem corner_points (side : Fin 4) : PhysicalSources.Affine.endpoints.get side =
    ((.cons ((⟨1, 0⟩ : Canonical), (⟨0, 4⟩ : Canonical))
      (.cons (⟨-4, 4⟩, ⟨0, -2⟩) (.cons (⟨0, -2⟩, ⟨2, -2⟩)
        (.cons (⟨0, -2⟩, ⟨1, 0⟩) .nil)))) : VectorData (Canonical × Canonical) 4).get side := by
  rewrite [PhysicalSources.Affine.endpoints_original]
  dsimp only [PhysicalSources.Affine.endpointsAt]
  rewrite [Jacobian.jacobian_value, source_point]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide
/-- The actual physical side endpoints reuse the same consecutive retained corner ray owners. -/
public theorem side_points (side : Fin 4) : PhysicalSources.Side.endpoints.get side =
    ((.cons ((⟨1, 0⟩ : Canonical), (⟨1, 0⟩ : Canonical))
      (.cons (⟨0, 4⟩, ⟨-4, 4⟩) (.cons (⟨0, -2⟩, ⟨0, -2⟩)
        (.cons (⟨2, -2⟩, ⟨0, -2⟩) .nil)))) : VectorData (Canonical × Canonical) 4).get side := by
  rewrite [PhysicalSources.Side.endpoints_original, corner_points, corner_points]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide
/-- True endpoint determinants exclude collinearity in every actual physical corner. -/
public theorem corner_noncollinear (side : Fin 4) :
    (PhysicalSources.Affine.endpoints.get side).1.re * (PhysicalSources.Affine.endpoints.get side).2.im -
      (PhysicalSources.Affine.endpoints.get side).1.im * (PhysicalSources.Affine.endpoints.get side).2.re ≠ 0 := by
  rewrite [corner_points]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide
/-- The same first side uses its real pivot and the other actual sides use their imaginary pivot. -/
@[expose] public def pivot (side : Fin 4) : Bool := if side.val = 0 then false else true
/-- Both actual endpoint pivots pay the genuine shared squared floor one. -/
public theorem pivot_bounds (side : Fin 4) :
    1 ≤ (if pivot side then (PhysicalSources.Side.endpoints.get side).1.im
      else (PhysicalSources.Side.endpoints.get side).1.re) ^ 2 ∧
    1 ≤ (if pivot side then (PhysicalSources.Side.endpoints.get side).2.im
      else (PhysicalSources.Side.endpoints.get side).2.re) ^ 2 ∧
    0 ≤ (if pivot side then (PhysicalSources.Side.endpoints.get side).1.im
      else (PhysicalSources.Side.endpoints.get side).1.re) *
      (if pivot side then (PhysicalSources.Side.endpoints.get side).2.im
        else (PhysicalSources.Side.endpoints.get side).2.re) := by
  rewrite [side_points]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide
/-- Construct only the missing independent original comparisons of the same actual corner line preparations. -/
@[expose] public def corners : DependentVector fun side : Fin 4 => Comparison (PhysicalSources.Affine.edge side) 1 :=
  .ofFn fun side => Comparison.ofAffine (PhysicalSources.Affine.edge side) (by decide)
    (PhysicalSources.Affine.endpoints.get side).1 (PhysicalSources.Affine.endpoints.get side).2
    (Line.segment_edge_real _ _ (PhysicalSources.Affine.prepared side))
    (Line.segment_edge_imaginary _ _ (PhysicalSources.Affine.prepared side))
    (Line.segment_edge_start _ _ (PhysicalSources.Affine.prepared side))
    (Line.segment_edge_stop _ _ (PhysicalSources.Affine.prepared side)) (corner_noncollinear side)
/-- Construct only the missing side-line comparisons from their genuine original pivot bounds. -/
@[expose] public def sides : DependentVector fun side : Fin 4 => Comparison (PhysicalSources.Side.edge side) 1 :=
  .ofFn fun side => Comparison.ofAffinePivot (PhysicalSources.Side.edge side) (by decide)
    (PhysicalSources.Side.endpoints.get side).1 (PhysicalSources.Side.endpoints.get side).2
    (Line.segment_edge_real _ _ (PhysicalSources.Side.prepared side))
    (Line.segment_edge_imaginary _ _ (PhysicalSources.Side.prepared side))
    (Line.segment_edge_start _ _ (PhysicalSources.Side.prepared side))
    (Line.segment_edge_stop _ _ (PhysicalSources.Side.prepared side)) (pivot side) 1 (by decide)
    (pivot_bounds side).1 (pivot_bounds side).2.1 (pivot_bounds side).2.2
/-- Every actual corner line scan keeps its genuine original unit interval. -/
public theorem corner_interval (side : Fin 4) : (corners.get side).interval = ⟨0, 1, by decide⟩ := by
  change (Interval.Bounds.mk (corners.get side).interval.lower (corners.get side).interval.upper _) = _
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(corners.get side).start_eq.trans (Line.segment_edge_start _ _ (PhysicalSources.Affine.prepared side)),
      (corners.get side).stop_eq.trans (Line.segment_edge_stop _ _ (PhysicalSources.Affine.prepared side))⟩
/-- Every actual side scan retains the unit interval of its same affine-pivot construction. -/
public theorem side_interval (side : Fin 4) : (sides.get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [sides]
  rewrite [DependentVector.ofFn_get]
  exact Comparison.ofAffinePivot_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _
/-- Positive whole-path clearing identifies each SAME physical side scan's full turn, crossings and raw count. -/
public theorem side_readings (side : Fin 4) :
    ((Connectors.whole false side).comparisons.get 1).traversal.crossings =
      (sides.get side).traversal.crossings ∧
    ((Connectors.whole false side).comparisons.get 1).traversal.turn =
      (sides.get side).traversal.turn ∧
    (PhysicalSources.edge false side).doubledWinding = (PhysicalSources.Side.edge side).doubledWinding := by
  have interval : (sides.get side).interval =
      ((Connectors.whole false side).comparisons.get 1).interval := by
    change (Interval.Bounds.mk (sides.get side).interval.lower (sides.get side).interval.upper _) =
      Interval.Bounds.mk _ _ _
    exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨(congrArg Interval.Bounds.lower (side_interval side)).trans
          (Connectors.interval_unit false side 1).1.symm,
        (congrArg Interval.Bounds.upper (side_interval side)).trans
          (Connectors.interval_unit false side 1).2.symm⟩
  have positive (time : Rational) (_inside : (sides.get side).interval.Contains time) :
      0 < (PhysicalSources.Side.factors.get side).eval time := PhysicalSources.Side.factor_positive side time
  have values (time : Rational) (_inside : (sides.get side).interval.Contains time) :=
    PhysicalSources.Side.values side time
  exact ⟨(sides.get side).crossings_eq_of_positive_scale _ interval _ positive values,
    (sides.get side).turn_eq_of_positive_scale _ interval _ positive values,
    (sides.get side).raw_eq_of_positive_scale _ interval _ positive values⟩
/-- The SAME original physical corner scans retain their whole signed affine-line readings. -/
public theorem corner_readings (side : Fin 4) :
    ((Connectors.whole true side).comparisons.get 1).traversal.crossings =
      (corners.get side).traversal.crossings ∧
    ((Connectors.whole true side).comparisons.get 1).traversal.turn =
      (corners.get side).traversal.turn ∧
    (PhysicalSources.edge true side).doubledWinding = (PhysicalSources.Affine.edge side).doubledWinding := by
  have interval : (corners.get side).interval =
      ((Connectors.whole true side).comparisons.get 1).interval := by
    change (Interval.Bounds.mk (corners.get side).interval.lower (corners.get side).interval.upper _) =
      Interval.Bounds.mk _ _ _
    exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨(congrArg Interval.Bounds.lower (corner_interval side)).trans
          (Connectors.interval_unit true side 1).1.symm,
        (congrArg Interval.Bounds.upper (corner_interval side)).trans
          (Connectors.interval_unit true side 1).2.symm⟩
  have positive (time : Rational) (_inside : (corners.get side).interval.Contains time) : (0 : Rational) < 1 :=
    by decide
  have values (time : Rational) (_inside : (corners.get side).interval.Contains time) :
      Path.value (PhysicalSources.edge true side) (1 : Rational) time =
        Pair.scale 1 (Path.value (PhysicalSources.Affine.edge side) 1 time) := by
    have actual := PhysicalSources.Affine.corner_values side time
    rewrite [Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_constant] at actual
    exact actual
  exact ⟨(corners.get side).crossings_eq_of_positive_scale _ interval _ positive values,
    (corners.get side).turn_eq_of_positive_scale _ interval _ positive values,
    (corners.get side).raw_eq_of_positive_scale _ interval _ positive values⟩
/-- Every actual side retains its strict whole selected-coordinate product, including stationary paths. -/
public theorem side_products (side : Fin 4) : (sides.get side).CoordinateProducts (pivot side) := by
  intro time inside
  have first := (sides.get side).start_eq.trans
    (Line.segment_edge_start _ _ (PhysicalSources.Side.prepared side))
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [pivot]
    change 0 < _
    rewrite [first]
  · change 0 < (PhysicalSources.Side.edge 0).realPart.eval 0 * (PhysicalSources.Side.edge 0).realPart.eval time
    rewrite [Line.segment_edge_real, Line.segment_edge_real, side_points]
    have actual : (1 + 0 * (1 - 1) : Rational) * (1 + time * (1 - 1)) = 1 := by ring1
    exact (show (0 : Rational) < 1 by decide).trans_eq actual.symm
  · change 0 < (PhysicalSources.Side.edge 1).imagPart.eval 0 * (PhysicalSources.Side.edge 1).imagPart.eval time
    rewrite [Line.segment_edge_imaginary, Line.segment_edge_imaginary, side_points]
    have actual : (4 + 0 * (4 - 4) : Rational) * (4 + time * (4 - 4)) = 16 := by ring1
    exact (show (0 : Rational) < 16 by decide).trans_eq actual.symm
  · change 0 < (PhysicalSources.Side.edge 2).imagPart.eval 0 * (PhysicalSources.Side.edge 2).imagPart.eval time
    rewrite [Line.segment_edge_imaginary, Line.segment_edge_imaginary, side_points]
    have actual : (-2 + 0 * (-2 - -2) : Rational) * (-2 + time * (-2 - -2)) = 4 := by ring1
    exact (show (0 : Rational) < 4 by decide).trans_eq actual.symm
  · change 0 < (PhysicalSources.Side.edge 3).imagPart.eval 0 * (PhysicalSources.Side.edge 3).imagPart.eval time
    rewrite [Line.segment_edge_imaginary, Line.segment_edge_imaginary, side_points]
    have actual : (-2 + 0 * (-2 - -2) : Rational) * (-2 + time * (-2 - -2)) = 4 := by ring1
    exact (show (0 : Rational) < 4 by decide).trans_eq actual.symm
/-- Construct the missing normalized actual corner segments using the general noncollinear affine scan branch. -/
@[expose] public def cornerSegments : DependentVector fun side : Fin 4 =>
    Segment (corners.get side).traversal.initial.direction (corners.get side).traversal.turn :=
  .ofFn fun side => Segment.ofNoncollinearComparison (corners.get side)
    (PhysicalSources.Affine.endpoints.get side).1 (PhysicalSources.Affine.endpoints.get side).2
    (Line.segment_edge_real _ _ (PhysicalSources.Affine.prepared side))
    (Line.segment_edge_imaginary _ _ (PhysicalSources.Affine.prepared side))
    (Line.segment_edge_start _ _ (PhysicalSources.Affine.prepared side))
    (Line.segment_edge_stop _ _ (PhysicalSources.Affine.prepared side)) (corner_noncollinear side)
/-- Construct normalized side segments from the SAME original signed and stationary line comparisons. -/
@[expose] public def sideSegments : DependentVector fun side : Fin 4 =>
    Segment (sides.get side).traversal.initial.direction (sides.get side).traversal.turn :=
  .ofFn fun side => Segment.ofAffineComparison (sides.get side)
    (PhysicalSources.Side.endpoints.get side).1 (PhysicalSources.Side.endpoints.get side).2
    (Line.segment_edge_real _ _ (PhysicalSources.Side.prepared side))
    (Line.segment_edge_imaginary _ _ (PhysicalSources.Side.prepared side))
    (Line.segment_edge_start _ _ (PhysicalSources.Side.prepared side))
    (Line.segment_edge_stop _ _ (PhysicalSources.Side.prepared side)) (pivot side) (side_products side)
/-- Retain every missing original normalized corner radial source bank exactly once. -/
@[expose] public def cornerSources : DependentVector fun side : Fin 4 => Segment.Sources (cornerSegments.get side) :=
  .ofFn fun side => Segment.sources (cornerSegments.get side)
/-- Retain every missing original normalized side radial source bank exactly once. -/
@[expose] public def sideSources : DependentVector fun side : Fin 4 => Segment.Sources (sideSegments.get side) :=
  .ofFn fun side => Segment.sources (sideSegments.get side)
/-- Each normalized corner retains the actual terminal ray of its independently scanned original line. -/
public theorem corner_product (side : Fin 4) : (cornerSegments.get side).product =
    (corners.get side).traversal.terminal.direction := by
  dsimp only [cornerSegments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_product _ _ _ _ _ _ _ _
/-- Each normalized corner's one new edge uses the actual two original sample directions. -/
private theorem corner_edge (side : Fin 4) : (cornerSegments.get side).edge =
    Gaussian.Path.Segment.segment coordinatePolynomial
      (Turning.point (corners.get side).traversal.initial.direction)
      (Turning.point (corners.get side).traversal.terminal.direction) := by
  dsimp only [cornerSegments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_edge _ _ _ _ _ _ _ _
/-- Each actual corner normalization preserves the complete original raw-four reading. -/
private theorem corner_raw (side : Fin 4) : (cornerSegments.get side).edge.doubledWinding =
    (PhysicalSources.Affine.edge side).doubledWinding := by
  dsimp only [cornerSegments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_raw _ _ _ _ _ _ _ _
/-- Each normalized side keeps the actual retained original terminal direction. -/
public theorem side_product (side : Fin 4) : (sideSegments.get side).product =
    (sides.get side).traversal.terminal.direction := by
  dsimp only [sideSegments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofAffineComparison_product _ _ _ _ _ _ _ _ _
/-- The actual signed and stationary side normalization retains its complete raw-four reading. -/
private theorem side_raw (side : Fin 4) : (sideSegments.get side).edge.doubledWinding =
    (PhysicalSources.Side.edge side).doubledWinding := by
  dsimp only [sideSegments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofAffineComparison_raw _ _ _ _ _ _ _ _ _
/-- The radial corner source scan keeps the same original physical crossing, turn and raw reading. -/
private theorem corner_source_readings (side : Fin 4) :
    (cornerSources.get side).comparison.traversal.crossings =
      ((Connectors.whole true side).comparisons.get 1).traversal.crossings ∧
    (cornerSources.get side).comparison.traversal.turn =
      ((Connectors.whole true side).comparisons.get 1).traversal.turn ∧
    (cornerSources.get side).raw = (PhysicalSources.edge true side).doubledWinding := by
  exact ⟨(Segment.Sources.crossings_eq (corners.get side) (cornerSegments.get side) (cornerSources.get side)).trans
      (corner_readings side).1.symm,
    ((cornerSources.get side).readings.2.1.trans (cornerSegments.get side).turn_eq).trans
      (corner_readings side).2.1.symm,
    (((cornerSources.get side).raw_original.trans (cornerSources.get side).readings.2.2).trans
      (corner_raw side)).trans (corner_readings side).2.2.symm⟩
/-- The independently retained radial side source scan keeps the SAME actual signed physical reading. -/
private theorem side_source_readings (side : Fin 4) :
    (sideSources.get side).comparison.traversal.crossings =
      ((Connectors.whole false side).comparisons.get 1).traversal.crossings ∧
    (sideSources.get side).comparison.traversal.turn =
      ((Connectors.whole false side).comparisons.get 1).traversal.turn ∧
    (sideSources.get side).raw = (PhysicalSources.edge false side).doubledWinding := by
  exact ⟨(Segment.Sources.crossings_eq (sides.get side) (sideSegments.get side) (sideSources.get side)).trans
      (side_readings side).1.symm,
    ((sideSources.get side).readings.2.1.trans (sideSegments.get side).turn_eq).trans
      (side_readings side).2.1.symm,
    (((sideSources.get side).raw_original.trans (sideSources.get side).readings.2.2).trans
      (side_raw side)).trans (side_readings side).2.2.symm⟩

end Jacobian.Boundary.PhysicalSources.Normalized

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
