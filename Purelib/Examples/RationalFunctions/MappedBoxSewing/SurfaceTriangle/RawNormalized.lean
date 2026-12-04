module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.Gaussian.Basic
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

namespace Jacobian.Boundary.SurfaceReference.Triangle
namespace Raw.Normalized

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

open Purelib.Data.Rat.Fraction

/-- Read the actual base-frame affine ray chord at the original corner position and time. -/
@[expose] public def rayPoint (position : Fin 3) (time : Rational) : Point Rational :=
  let first := Point.Vector.transform baseMatrix
    (JacobianTriangle.ray (realization := reference.realization) 1 position)
  let last := Point.Vector.transform baseMatrix
    (JacobianTriangle.ray (realization := reference.realization) 1 (Corner.nextPosition position))
  ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩

/-- Each original raw corner has an explicit endpoint with nonzero reading in either coordinate. -/
private theorem coordinate_witness (position : Fin 3) (axis : Fin 2) :
    ∃ time : Rational, Point.environment (rayPoint position time) axis ≠ 0 := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) position
  · refine Fin.cases ⟨0, ?_⟩ (fun rest => Fin.cases ⟨1, ?_⟩ (fun empty => Fin.elim0 empty) rest) axis
    all_goals
      dsimp only [rayPoint]
      rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide, ray_zero, ray_one, base_matrix_value]
      decide
  · change ∃ time : Rational, Point.environment (rayPoint (1 : Fin 3) time) axis ≠ 0
    refine Fin.cases ⟨1, ?_⟩ (fun rest => Fin.cases ⟨0, ?_⟩ (fun empty => Fin.elim0 empty) rest) axis
    all_goals
      dsimp only [rayPoint]
      rewrite [show Corner.nextPosition (1 : Fin 3) = 2 by decide, ray_one, ray_two, base_matrix_value]
      decide
  · change ∃ time : Rational, Point.environment (rayPoint (2 : Fin 3) time) axis ≠ 0
    refine Fin.cases ⟨0, ?_⟩ (fun rest => Fin.cases ⟨0, ?_⟩ (fun empty => Fin.elim0 empty) rest) axis
    all_goals
      dsimp only [rayPoint]
      rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide, ray_two, ray_zero, base_matrix_value]
      decide

/-- Each original polynomial image coordinate is the corresponding retained sparse scalar reading. -/
private theorem image_coordinate (coordinates : VectorData (Sparse Rational 2) 2) (point : Canonical) (axis : Fin 2) :
    Point.environment (Grid.image (coordinates.get 0) (coordinates.get 1) point) axis =
      (coordinates.get axis).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  refine Fin.cases rfl (fun rest => Fin.cases rfl (fun empty => Fin.elim0 empty) rest) axis

/-- Both retained sparse coordinate tables of every actual raw corner have nonempty original term banks. -/
private theorem coordinates_nonempty (position : Fin 3) (axis : Fin 2) :
    ((corners.get position).coordinates.get axis).terms ≠ [] := by
  obtain ⟨time, componentNonzero⟩ := coordinate_witness position axis
  let actual := corners.get position
  have point : actual.points.eval (⟨0, time⟩ : Point Rational) = (⟨0, 0⟩ : Point Rational) := by
    rewrite [actual.points_original]
    have evaluated := Point.RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical)
      (JacobianTriangle.point (inputs := reference.inputs) 1 (Corner.nextPosition position))
      (JacobianTriangle.point (inputs := reference.inputs) 1 (Corner.nextPosition position))
      (⟨0, time⟩ : Canonical)
    rewrite [Point.RationalMap.Contraction.initial] at evaluated
    exact evaluated
  have positive := actual.denominator_positive (⟨0, time⟩ : Canonical) (by
    rewrite [point]
    exact slope_defined ⟨0, 0⟩)
  have value := actual.initial_image baseMatrix rfl (slope_defined ⟨0, 0⟩) time
  have scaledCoordinate : Point.environment
      (Point.Vector.scale
        (actual.source.denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2)
        (rayPoint position time)) axis =
      actual.source.denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2 *
        Point.environment (rayPoint position time) axis := by
    refine Fin.cases rfl (fun rest => Fin.cases rfl (fun empty => Fin.elim0 empty) rest) axis
  have coordinate := (image_coordinate actual.coordinates (⟨0, time⟩ : Canonical) axis).symm.trans
    ((congrArg (fun point : Point Rational => Point.environment point axis) value).trans scaledCoordinate)
  intro empty
  have zero : (actual.coordinates.get axis).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
    change Terms.eval _ (actual.coordinates.get axis).terms = 0
    rewrite [empty]
    rfl
  exact (Field.mul_ne_zero_direct positive.ne' componentNonzero)
    (coordinate.symm.trans zero)

/-- The same retained raw-corner source edge is its actual original grid restriction. -/
public theorem restriction (index : Fin 3) : Corners.edges.get index =
    Grid.segment ((corners.get index).coordinates 0) ((corners.get index).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) index
  · exact (Corners.edge_original 0).trans ((whole.get 1).original 3)
  · exact (Corners.edge_original 1).trans ((whole.get 3).original 3)
  · exact (Corners.edge_original 2).trans ((whole.get 5).original 3)

/-- True nonempty sparse tables prove that both original raw coordinate displays are already normalized. -/
private theorem coordinates_normalized (index : Fin 3) :
    (Corners.edges.get index).realPart.normalize = (Corners.edges.get index).realPart ∧
    (Corners.edges.get index).imagPart.normalize = (Corners.edges.get index).imagPart := by
  have original := restriction index
  have normalized := Grid.segment_normalized_of_nonempty
    ((corners.get index).coordinates 0) ((corners.get index).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩
    (coordinates_nonempty index 0) (coordinates_nonempty index 1)
  constructor
  · exact (congrArg (fun edge : PolynomialEdge => edge.realPart.normalize) original).trans
      (normalized.1.trans (congrArg PolynomialEdge.realPart original.symm))
  · exact (congrArg (fun edge : PolynomialEdge => edge.imagPart.normalize) original).trans
      (normalized.2.trans (congrArg PolynomialEdge.imagPart original.symm))

/-- The saved polynomial source preparation has the complete identical original raw edge, including both parameters. -/
public theorem prepared_edge (index : Fin 3) : (Corners.preparations.get index).edge = Corners.edges.get index := by
  have original := CurvePrepared.polynomialCurve_edge_of_normalized (Corners.edges.get index)
    ((Corners.preparations.get index).cast (Corners.curve_original index))
    (coordinates_normalized index).1 (coordinates_normalized index).2
    (Corners.edge_unit index).1.symm (Corners.edge_unit index).2.symm
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The source-preparation edge is the complete original raw side operand in its actual six-occurrence bank. -/
public theorem original_edge (index : Fin 3) : (Corners.preparations.get index).edge =
    (whole.get (Corners.codes.get index)).edges 3 :=
  (prepared_edge index).trans (Corners.edge_original index)

/-- Adopt the same three original independent raw comparisons through exact complete-edge equality.

The original resolutions, covers, endpoint lengths, ray normalizations,
crossings and raw Cauchy reading are retained. The proof-only casts run
no scan, source, curve, preparation or controller constructor.
-/
@[expose] public def scans : DependentVector fun index : Fin 3 => Comparison (Corners.preparations.get index).edge 1 :=
  .ofFn fun index => ((whole.get (Corners.codes.get index)).comparisons.get 3).cast (original_edge index).symm

/-- Each source scan keeps the exact original factory equation over its retained raw comparison. -/
public theorem scan_original (index : Fin 3) : scans.get index =
    ((whole.get (Corners.codes.get index)).comparisons.get 3).cast (original_edge index).symm :=
  DependentVector.ofFn_get _ index

/-- Every complete adopted comparison is the identical retained original raw record under its exact edge index. -/
private theorem scan_retained (index : Fin 3) :
    HEq (scans.get index) ((whole.get (Corners.codes.get index)).comparisons.get 3) :=
  (heq_of_eq (scan_original index)).trans (Comparison.cast_original _ _)

end Raw.Normalized

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
