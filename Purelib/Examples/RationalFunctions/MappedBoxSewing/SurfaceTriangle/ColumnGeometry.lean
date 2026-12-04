module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Column

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Curvature

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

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

section

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Coframe.Triangle.Angular
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Chain
open Purelib.Geometry.Rational.Plane.Turn.Path (Sample)

namespace Column

open Traces.Sources.Chords

attribute [local irreducible] Jacobian.contractions Jacobian.prepared Jacobian.Cycle.fillings
  Traces.Sources.scans Traces.retained

/-- The original coframe point-map getter keeps the same actual native point for each retained occurrence. -/
public abbrev nativePoint (index : Fin 6) (time : Rational) : Point Rational :=
  (Coframe.Triangle.pointMaps index).eval (⟨1, time⟩ : Point Rational)

/-- The unchanged coframe terminal curve is its actual pointwise metric matrix applied to the original retained ray. -/
public theorem coframe_value (index : Fin 6) (time : Rational) :
    let point := nativePoint index time
    Path.value ((Coframe.Triangle.whole index).edges 1) 1 time =
      (⟨(Point.Vector.transform
        (⟨(1 + point.y ^ 2) ^ 2, 2 * (1 + point.x) * point.y * (1 + point.y ^ 2),
          0, 2 * (1 + point.x) * (1 + point.y ^ 2)⟩ : Matrix Rational)
        (Coframe.Triangle.inputRay index time)).x,
        (Point.Vector.transform
        (⟨(1 + point.y ^ 2) ^ 2, 2 * (1 + point.x) * point.y * (1 + point.y ^ 2),
          0, 2 * (1 + point.x) * (1 + point.y ^ 2)⟩ : Matrix Rational)
        (Coframe.Triangle.inputRay index time)).y⟩ : Pair Rational 1) := by
  have original := Coframe.Triangle.field_value index (⟨1, time⟩ : Canonical)
  rewrite [Matrix.identityInterpolation_one,
    CornerSources.coframe_matrix] at original
  have edge := (Coframe.Triangle.whole index).value 1 time
  rewrite [DiagonalSources.terminal_parameter] at edge
  exact edge.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) original)

/-- The original three side occurrences retain their alternating positions in the same six-corner word. -/
private abbrev sideCode (position : Fin 3) : Fin 6 :=
  (VectorData.cons 0 (.cons 2 (.cons 4 .nil))).get position

/-- The same original side point maps read their actual native affine edges, including the adopted north cache. -/
private theorem side_point (position : Fin 3) (time : Rational) :
    nativePoint (sideCode position) time =
      (⟨(Affine.line (Coframe.Triangle.vertex position)
          (Coframe.Triangle.vertex (Corner.nextPosition position) -
            Coframe.Triangle.vertex position) time).re,
        (Affine.line (Coframe.Triangle.vertex position)
          (Coframe.Triangle.vertex (Corner.nextPosition position) -
            Coframe.Triangle.vertex position) time).im⟩ : Point Rational) := by
  dsimp only [nativePoint]
  rewrite [Coframe.Triangle.pointMaps_original]
  have actual := RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical)
    (Coframe.Triangle.firstVertex (sideCode position)) (Coframe.Triangle.lastVertex (sideCode position))
    (⟨1, time⟩ : Canonical)
  rewrite [RationalMap.Contraction.terminal] at actual
  apply actual.trans
  refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
    (fun empty => Fin.elim0 empty) last) next) position

/-- Each actual physical side retains its own original source denominator square. -/
public abbrev sideSquare (position : Fin 3) (time : Rational) : Rational :=
  (sides.get position).source.denominator.eval
    (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2

/-- Original source-domain evidence makes each same physical side clearing square strictly positive. -/
private theorem side_square_positive (position : Fin 3) (time : Rational) : 0 < sideSquare position time := by
  apply (sides.get position).scale_positive (⟨1, time⟩ : Canonical)
  rewrite [RationalMap.Contraction.terminal]
  exact slope_defined _

/-- The original physical side curve is its genuine Jacobian action with the same retained positive clearing square. -/
private theorem side_value (position : Fin 3) (time : Rational) :
    let point := nativePoint (sideCode position) time
    Path.value ((whole.get (sideCode position)).edges 1) 1 time =
      Pair.scale (sideSquare position time)
        (⟨(Point.Vector.transform
          (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y),
            2 * point.y, 2 * (1 + point.x)⟩ : Matrix Rational)
          (Coframe.Triangle.inputRay (sideCode position) time)).x,
          (Point.Vector.transform
          (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y),
            2 * point.y, 2 * (1 + point.x)⟩ : Matrix Rational)
          (Coframe.Triangle.inputRay (sideCode position) time)).y⟩ : Pair Rational 1) := by
  have original := (sides.get position).terminal_image time (slope_defined _)
  change Grid.image ((sides.get position).coordinates 0) ((sides.get position).coordinates 1) ⟨1, time⟩ =
    Point.Vector.scale (sideSquare position time)
      (Point.Vector.transform (Matrix.RationalFunctions.eval
        (Point.environment (⟨(Affine.line (Coframe.Triangle.vertex position)
          (Coframe.Triangle.vertex (Corner.nextPosition position) -
            Coframe.Triangle.vertex position) time).re,
          (Affine.line (Coframe.Triangle.vertex position)
          (Coframe.Triangle.vertex (Corner.nextPosition position) -
            Coframe.Triangle.vertex position) time).im⟩ : Point Rational)) slopeExpressions.jacobian)
        (Coframe.Triangle.sourceRay position)) at original
  rewrite [← side_point, Jacobian.jacobian_value] at original
  have ray : Coframe.Triangle.sourceRay position = Coframe.Triangle.inputRay (sideCode position) time := by
    refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
      (fun empty => Fin.elim0 empty) last) next) position
  rewrite [ray] at original
  have edge := (whole.get (sideCode position)).value 1 time
  rewrite [DiagonalSources.terminal_parameter] at edge
  apply edge.trans
  have value := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) original
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
    rfl | rfl | rfl
  all_goals exact value

/-- Each retained exterior point map stays at its own original vertex for the whole ray interpolation. -/
private theorem corner_point (position : Fin 3) (time : Rational) :
    nativePoint (CornerSources.codes.get position) time =
      (⟨(Coframe.Triangle.vertex (Corner.nextPosition position)).re,
        (Coframe.Triangle.vertex (Corner.nextPosition position)).im⟩ :
        Point Rational) := by
  have actual := CornerSources.corner_point position time
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
    rfl | rfl | rfl
  all_goals exact actual

/-- The old Trace phase selection has the same actual ordinate as each original side or fixed corner point.

The diagonal source and the old left-side Trace remain distinct maps;
only their displayed ordinates agree in this first-column readback.
-/
private theorem phase_ordinate (index : Fin 6) (time : Rational) :
    ((sourcePoints time).get (phaseIndex index)).y = (nativePoint index time).y := by
  rcases (by decide : ∀ selected : Fin 6,
    selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · have original := congrArg Point.y (side_point 0 time)
    rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide,
      CornerSources.vertex_values.1,
      CornerSources.vertex_values.2.1] at original
    change (0 : Rational) = _
    exact original.trans (by change 0 + (time * (0 - 0) + 0 * (1 - 0)) = 0; ring1) |>.symm
  · have original := congrArg Point.y (corner_point 0 time)
    rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide,
      CornerSources.vertex_values.2.1] at original
    exact original.symm
  · have original := congrArg Point.y (side_point 1 time)
    rewrite [show Corner.nextPosition (1 : Fin 3) = 2 by decide,
      CornerSources.vertex_values.2.1,
      CornerSources.vertex_values.2.2] at original
    change time = _
    exact original.trans (by change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time; ring1) |>.symm
  · have original := congrArg Point.y (corner_point 1 time)
    rewrite [show Corner.nextPosition (1 : Fin 3) = 2 by decide,
      CornerSources.vertex_values.2.2] at original
    exact original.symm
  · have original := congrArg Point.y (side_point 2 time)
    rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide,
      CornerSources.vertex_values.2.2,
      CornerSources.vertex_values.1] at original
    change 1 - time = _
    exact original.trans (by change 1 + (time * (0 - 1) + 0 * (0 - 1)) = 1 - time; ring1) |>.symm
  · have original := congrArg Point.y (corner_point 2 time)
    rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide,
      CornerSources.vertex_values.1] at original
    exact original.symm

/-- Each selected phase edge reads the true first Jacobian column at its original native occurrence point. -/
public theorem phase_value (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Traces.retained.get (phaseIndex index)).outputPrepared.edge 1 time =
      (⟨1 - (nativePoint index time).y ^ 2, 2 * (nativePoint index time).y⟩ : Pair Rational 1) := by
  have point := congrArg (fun curve => curve.point time) (Traces.output_curve_original (phaseIndex index))
  have actual := (PhysicalSources.Relative.frame_scan_value (phaseIndex index) time lower upper).trans
    (congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (point.trans (Traces.point_value (phaseIndex index) time lower upper)))
  rewrite [phase_ordinate index time] at actual
  exact actual

/-- The original corner curve is the genuine same-vertex Jacobian image of its unchanged retained affine ray. -/
private theorem corner_value (position : Fin 3) (time : Rational) :
    let index := CornerSources.codes.get position
    let point := nativePoint index time
    Path.value ((whole.get index).edges 1) 1 time =
      Pair.scale 1
        (⟨(Point.Vector.transform
          (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y),
            2 * point.y, 2 * (1 + point.x)⟩ : Matrix Rational)
          (Coframe.Triangle.inputRay index time)).x,
          (Point.Vector.transform
          (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y),
            2 * point.y, 2 * (1 + point.x)⟩ : Matrix Rational)
          (Coframe.Triangle.inputRay index time)).y⟩ : Pair Rational 1) := by
  have original := CornerSources.original_image position time
  rewrite [← corner_point position time, Jacobian.jacobian_value] at original
  have edge := (whole.get (CornerSources.codes.get position)).value 1 time
  dsimp only
  rewrite [Pair.scale_one]
  rewrite [DiagonalSources.terminal_parameter] at edge
  apply edge.trans
  have value := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) original
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
    rfl | rfl | rfl
  all_goals exact value

/-- Each geometric occurrence keeps its actual original physical clearing square or the proved unit corner clearing. -/
public abbrev clearing (index : Fin 6) (time : Rational) : Rational :=
  (VectorData.cons (sideSquare 0 time) (.cons 1 (.cons (sideSquare 1 time)
    (.cons 1 (.cons (sideSquare 2 time) (.cons 1 .nil)))))).get index

/-- All retained occurrence clearings are positive from their original actual denominator-domain certificates. -/
public theorem clearing_positive (index : Fin 6) (time : Rational) : 0 < clearing index time := by
  rcases (by decide : ∀ selected : Fin 6,
    selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact side_square_positive 0 time
  · change (0 : Rational) < 1; decide
  · exact side_square_positive 1 time
  · change (0 : Rational) < 1; decide
  · exact side_square_positive 2 time
  · change (0 : Rational) < 1; decide

/-- Every unchanged physical terminal edge reads the original Jacobian action at the same native point and ray. -/
public theorem physical_value (index : Fin 6) (time : Rational) :
    let point := nativePoint index time
    Path.value ((whole.get index).edges 1) 1 time =
      Pair.scale (clearing index time)
        (⟨(Point.Vector.transform
          (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y),
            2 * point.y, 2 * (1 + point.x)⟩ : Matrix Rational)
          (Coframe.Triangle.inputRay index time)).x,
          (Point.Vector.transform
          (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y),
            2 * point.y, 2 * (1 + point.x)⟩ : Matrix Rational)
          (Coframe.Triangle.inputRay index time)).y⟩ : Pair Rational 1) := by
  rcases (by decide : ∀ selected : Fin 6,
    selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact side_value 0 time
  · exact corner_value 0 time
  · exact side_value 1 time
  · exact corner_value 1 time
  · exact side_value 2 time
  · exact corner_value 2 time


end Column

end

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
