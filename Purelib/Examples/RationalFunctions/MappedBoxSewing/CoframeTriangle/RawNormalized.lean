module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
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

namespace Coframe.Triangle

namespace Raw.Normalized

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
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
open Jacobian.Boundary

/-- Read the same original affine ray chord from its unchanged coframe occurrence index. -/
@[expose] public def rayPoint (position : Fin 3) (time : Rational) : Point Rational :=
  inputRay (Corners.codes.get position) time

/-- The coframe corner code retains its actual geometric local position. -/
private theorem selected (position : Fin 3) : order (Corners.codes.get position) = (true, position) := by
  rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl <;> rfl

/-- The original ray field is its genuine ordered affine chord at every time. -/
public theorem rayPoint_original (position : Fin 3) (time : Rational) : rayPoint position time =
    ⟨(1 - time) * (sourceRay position).x + time * (sourceRay (Corner.nextPosition position)).x,
      (1 - time) * (sourceRay position).y + time * (sourceRay (Corner.nextPosition position)).y⟩ := by
  dsimp only [rayPoint, inputRay]
  rewrite [selected]
  rfl

/-- Each coordinate has a genuine nonzero endpoint witness from the original local triangle geometry. -/
private theorem coordinate_witness (position : Fin 3) (axis : Fin 2) :
    ∃ time : Rational, Point.environment (rayPoint position time) axis ≠ 0 := by
  have first : sourceRay 0 = (⟨1, 0⟩ : Point Rational) := SurfaceReference.Triangle.ray_zero.trans rfl
  have second : sourceRay 1 = (⟨0, 1⟩ : Point Rational) := SurfaceReference.Triangle.ray_one.trans rfl
  have third : sourceRay 2 = (⟨-1, -1⟩ : Point Rational) := SurfaceReference.Triangle.ray_two
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) position
  · refine Fin.cases ⟨0, ?_⟩ (fun rest => Fin.cases ⟨1, ?_⟩ (fun empty => Fin.elim0 empty) rest) axis
    all_goals
      rewrite [rayPoint_original, show Corner.nextPosition (0 : Fin 3) = 1 by decide, first, second]
      decide
  · change ∃ time : Rational, Point.environment (rayPoint (1 : Fin 3) time) axis ≠ 0
    refine Fin.cases ⟨1, ?_⟩ (fun rest => Fin.cases ⟨0, ?_⟩ (fun empty => Fin.elim0 empty) rest) axis
    all_goals
      rewrite [rayPoint_original, show Corner.nextPosition (1 : Fin 3) = 2 by decide, second, third]
      decide
  · change ∃ time : Rational, Point.environment (rayPoint (2 : Fin 3) time) axis ≠ 0
    refine Fin.cases ⟨0, ?_⟩ (fun rest => Fin.cases ⟨0, ?_⟩ (fun empty => Fin.elim0 empty) rest) axis
    all_goals
      rewrite [rayPoint_original, show Corner.nextPosition (2 : Fin 3) = 0 by decide, third, first]
      decide

/-- Each original polynomial image coordinate is the corresponding retained sparse scalar reading. -/
private theorem image_coordinate (coordinates : VectorData (Sparse Rational 2) 2) (point : Canonical) (axis : Fin 2) :
    Point.environment (Grid.image (coordinates.get 0) (coordinates.get 1) point) axis =
      (coordinates.get axis).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  refine Fin.cases rfl (fun rest => Fin.cases rfl (fun empty => Fin.elim0 empty) rest) axis

/-- Both original coframe coordinate tables have nonempty term banks, witnessed on their genuine raw edge. -/
private theorem coordinates_nonempty (position : Fin 3) (axis : Fin 2) :
    (coordinates (Corners.codes.get position) axis).terms ≠ [] := by
  obtain ⟨time, componentNonzero⟩ := coordinate_witness position axis
  have field := field_value (Corners.codes.get position) (⟨0, time⟩ : Canonical)
  rewrite [Matrix.identityInterpolation_zero, Point.Vector.transform_identity] at field
  have coordinate := (image_coordinate (coordinates (Corners.codes.get position)) ⟨0, time⟩ axis).symm.trans
    (congrArg (fun point : Point Rational => Point.environment point axis) field)
  intro empty
  have zero : (coordinates (Corners.codes.get position) axis).eval
      (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
    change Terms.eval _ (coordinates (Corners.codes.get position) axis).terms = 0
    rewrite [empty]
    rfl
  exact componentNonzero (coordinate.symm.trans zero)

/-- The same retained raw-corner source edge is its actual original grid restriction. -/
private theorem restriction (index : Fin 3) : Corners.edges.get index =
    Grid.segment (coordinates (Corners.codes.get index) 0) (coordinates (Corners.codes.get index) 1) ⟨0, 0⟩ ⟨0, 1⟩ := by
  exact (Corners.edge_original index).trans ((whole (Corners.codes.get index)).original 3)

/-- True nonempty sparse tables prove that both original raw coordinate displays are already normalized. -/
private theorem coordinates_normalized (index : Fin 3) :
    (Corners.edges.get index).realPart.normalize = (Corners.edges.get index).realPart ∧
    (Corners.edges.get index).imagPart.normalize = (Corners.edges.get index).imagPart := by
  have original := restriction index
  have normalized := Grid.segment_normalized_of_nonempty
    (coordinates (Corners.codes.get index) 0) (coordinates (Corners.codes.get index) 1) ⟨0, 0⟩ ⟨0, 1⟩
    (coordinates_nonempty index 0) (coordinates_nonempty index 1)
  constructor
  · exact (congrArg (fun edge : PolynomialEdge => edge.realPart.normalize) original).trans
      (normalized.1.trans (congrArg PolynomialEdge.realPart original.symm))
  · exact (congrArg (fun edge : PolynomialEdge => edge.imagPart.normalize) original).trans
      (normalized.2.trans (congrArg PolynomialEdge.imagPart original.symm))

/-- The saved polynomial source preparation has the complete identical original raw edge, including both parameters. -/
private theorem prepared_edge (index : Fin 3) : (Corners.preparations.get index).edge = Corners.edges.get index := by
  have original := CurvePrepared.polynomialCurve_edge_of_normalized (Corners.edges.get index)
    ((Corners.preparations.get index).cast (Corners.curve_original index))
    (coordinates_normalized index).1 (coordinates_normalized index).2
    (Corners.edge_unit index).1.symm (Corners.edge_unit index).2.symm
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The source-preparation edge is the complete original raw side operand in its actual six-occurrence bank. -/
public theorem original_edge (index : Fin 3) : (Corners.preparations.get index).edge =
    (whole (Corners.codes.get index)).edges 3 :=
  (prepared_edge index).trans (Corners.edge_original index)

/-- Adopt the same three original independent raw comparisons through exact complete-edge equality.

The original resolutions, covers, endpoint lengths, ray normalizations,
crossings and raw Cauchy reading are retained. The proof-only casts run
no scan, source, curve, preparation or controller constructor.
-/
@[expose] public def scans : DependentVector fun index : Fin 3 => Comparison (Corners.preparations.get index).edge 1 :=
  .ofFn fun index => ((whole (Corners.codes.get index)).comparisons.get 3).cast (original_edge index).symm

/-- Each source scan keeps the exact original factory equation over its retained raw comparison. -/
public theorem scan_original (index : Fin 3) : scans.get index =
    ((whole (Corners.codes.get index)).comparisons.get 3).cast (original_edge index).symm :=
  DependentVector.ofFn_get _ index

/-- Every complete adopted comparison is the identical retained original raw record under its exact edge index. -/
public theorem scan_retained (index : Fin 3) :
    HEq (scans.get index) ((whole (Corners.codes.get index)).comparisons.get 3) :=
  (heq_of_eq (scan_original index)).trans (Comparison.cast_original _ _)

end Raw.Normalized

end Coframe.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
