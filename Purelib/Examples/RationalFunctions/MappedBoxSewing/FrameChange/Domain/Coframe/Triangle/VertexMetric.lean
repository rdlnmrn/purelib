module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Coframe
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
public import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Triangles.Metric
public import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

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

namespace Coframe.Triangle.VertexMetric

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)
open Jacobian.Boundary
open Jacobian.Boundary.PhysicalSources.Relative

/-- The three exterior occurrences select the already-retained differentials at their actual following vertices. -/
@[expose] public def slots : VectorData (Fin 4) 3 := .cons 0 (.cons 1 (.cons 3 .nil))

/-- Retain only the missing turns of the original three corners in their actual vertex metric forms. -/
@[expose] public def corners :=
  (Metric.Corner.reform (Corners.data.get 0).form original.triangle.second,
    Metric.Corner.reform (Corners.data.get 1).form original.triangle.third,
      Metric.Corner.reform (Corners.data.get 3).form original.triangle.first)

/-- The new tuple preserves all three original corner operands and uses each same retained vertex differential. -/
private theorem corners_original : corners =
    (Metric.Corner.reform (Corners.data.get 0).form original.triangle.second,
      Metric.Corner.reform (Corners.data.get 1).form original.triangle.third,
        Metric.Corner.reform (Corners.data.get 3).form original.triangle.first) := by rfl

/-- The actual vertex frame retains its genuinely positive signed density factor. -/
public theorem frame_positive (side : Fin 4) :
    0 < (localFactor.parameterMap (Corners.data.get side)
      (source_domain side 1 (by decide) (by decide))).factor := by
  rewrite [localFactor.parameterMap_factor]
  exact localFactor.density_positive (Corners.vertex side)
    (unitSourceAdmitted side 1 (by decide) (by decide)) (source_domain side 1 (by decide) (by decide))

/-- The exterior point map and the old differential bank read the same true vertex throughout the whole side. -/
private theorem point_original (position : Fin 3) (time : Rational) :
    (pointMaps (Angular.CornerSources.codes.get position)).eval (⟨1, time⟩ : Point Rational) =
      Corners.vertex (slots.get position) := by
  have saved : Corners.vertex 0 = (⟨1, 0⟩ : Point Rational) ∧
      Corners.vertex 1 = (⟨1, 1⟩ : Point Rational) ∧
      Corners.vertex 3 = (⟨0, 0⟩ : Point Rational) := by
    constructor
    · dsimp only [Corners.vertex]
      rewrite [source_point]
      decide
    constructor
    · dsimp only [Corners.vertex]
      rewrite [source_point]
      decide
    · dsimp only [Corners.vertex]
      rewrite [source_point]
      decide
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
    rfl | rfl | rfl
  · exact (Angular.CornerSources.corner_point 0 time).trans
      ((congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
        Angular.CornerSources.vertex_values.2.1).trans saved.1.symm)
  · exact (Angular.CornerSources.corner_point 1 time).trans
      ((congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
        Angular.CornerSources.vertex_values.2.2).trans saved.2.1.symm)
  · exact (Angular.CornerSources.corner_point 2 time).trans
      ((congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
        Angular.CornerSources.vertex_values.1).trans saved.2.2.symm)

/-- The differential bank is evaluated at the same original following face point, rather than at its base. -/
private theorem vertex_original (position : Fin 3) : Corners.vertex (slots.get position) =
    (SurfaceReference.reference.inputs 1).points (Corner.nextPosition position) := by
  have selection :
      (pointMaps (Angular.CornerSources.codes.get position)).eval (⟨1, 0⟩ : Point Rational) =
        (SurfaceReference.Triangle.corners.get position).points.eval (⟨1, 0⟩ : Point Rational) := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl <;> rfl
  exact (point_original position 0).symm.trans
    ((selection.trans (Angular.CornerSources.corner_point position 0)).trans (by rfl))

/-- The same stored differential reads the actual metric at that original vertex, independently of FaceData.form. -/
private theorem form_original (position : Fin 3) : (Corners.data.get (slots.get position)).form =
    sourceMetric.formAt ((SurfaceReference.reference.inputs 1).points (Corner.nextPosition position)) :=
  (Corners.data.get (slots.get position)).form_eq.trans (congrArg sourceMetric.formAt (vertex_original position))

/-- The exterior affine multiplier is the same retained coframe's actual denominator square at its fixed vertex. -/
@[expose] public def clearing (position : Fin 3) : Rational :=
  Coframe.retained.1.eval
    (Point.environment (Corners.vertex (slots.get position))) ^ 2

/-- The saved metric differential, density and frame certify the positive clearing and exact matrix reading.

The coframe is evaluated at the actual retained vertex. Its coefficient
readback and the same first-axis frame determine the scalar matrix law;
no equality of the vertex form and the original face form is required.
-/
public theorem matrix_original (position : Fin 3) :
    0 < clearing position ∧
      Matrix.map (fun table => table.eval
        (Point.environment (Corners.vertex (slots.get position)))) Coframe.retained.2 =
        Matrix.scalarScale (clearing position)
          (Corners.frames.get (slots.get position)).map.matrix := by
  let point := Corners.vertex (slots.get position)
  have actual := Coframe.matrix_value point
  have reading : Matrix.RationalFunctions.eval (Point.environment point) Coframe.expressions =
      (Corners.frames.get (slots.get position)).map.matrix := by
    rewrite [(Corners.frames.get (slots.get position)).first_axis_matrix]
    apply Matrix.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a)
        (Corners.data.get (slots.get position)).form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b)
        (Corners.data.get (slots.get position)).form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · exact (localFactor.parameterMap_factor (Corners.data.get (slots.get position))
        (source_domain (slots.get position) 1 (by decide) (by decide))).symm
  exact ⟨actual.1, actual.2.trans (congrArg (Matrix.scalarScale (clearing position)) reading)⟩

/-- Every original terminal comparison reads the framed affine rays with its positive retained clearing.

The constant point map fixes the actual vertex along the whole terminal
edge. The saved coframe matrix law then identifies its two endpoint rays
and their affine interpolation without rebuilding the original scan.
-/
public theorem value (position : Fin 3) (time : Rational) :
    Path.value ((whole (Angular.CornerSources.codes.get position)).edges 1) 1 time =
      let frame := Corners.frames.get (slots.get position)
      let first := transform frame.map.matrix (sourceRay position)
      let last := transform frame.map.matrix (sourceRay (Corner.nextPosition position))
      Pair.scale (clearing position)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
  have pointReading : pointMaps (Angular.CornerSources.codes.get position) =
      Point.RationalMap.Contraction.map (⟨0, 0⟩ : Canonical)
        (⟨((SurfaceReference.reference.inputs 1).points (Corner.nextPosition position)).x,
          ((SurfaceReference.reference.inputs 1).points (Corner.nextPosition position)).y⟩ : Canonical)
        (⟨((SurfaceReference.reference.inputs 1).points (Corner.nextPosition position)).x,
          ((SurfaceReference.reference.inputs 1).points (Corner.nextPosition position)).y⟩ : Canonical) := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    · exact pointMaps_original 1
    · exact pointMaps_original 3
    · exact pointMaps_original 5
  have matrixReading := fun parameters : Canonical =>
    (matrix_value (Angular.CornerSources.codes.get position) parameters).2.trans
      (Coframe.matrix_value ((pointMaps (Angular.CornerSources.codes.get position)).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm
  have rayReading (amount : Rational) :
      (⟨(rays (Angular.CornerSources.codes.get position)).x.eval
          (Point.environment (⟨1, amount⟩ : Point Rational)),
        (rays (Angular.CornerSources.codes.get position)).y.eval
          (Point.environment (⟨1, amount⟩ : Point Rational))⟩ : Point Rational) =
      let first := original.triangle.edgeVectorAt (Corner.previousPosition (Corner.nextPosition position))
      let last := original.triangle.edgeVectorAt (Corner.nextPosition position)
      ⟨(1 - amount) * first.x + amount * last.x, (1 - amount) * first.y + amount * last.y⟩ := by
    have actual := rays_original (Angular.CornerSources.codes.get position) (⟨1, amount⟩ : Canonical)
    rewrite [Corner.previous_next_position]
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl <;> exact actual
  have matrixAt : Matrix.map (fun table => table.eval (Point.environment
        ((SurfaceReference.reference.inputs 1).points (Corner.nextPosition position)))) Coframe.retained.2 =
      Matrix.scalarScale (clearing position) (Corners.frames.get (slots.get position)).map.matrix := by
    rewrite [← vertex_original position]
    exact (matrix_original position).2
  have reading := original.coframe_corner_value (Corner.nextPosition position) (⟨0, 0⟩ : Canonical)
    (pointMaps (Angular.CornerSources.codes.get position)) pointReading
    Coframe.retained.2 (matrices (Angular.CornerSources.codes.get position))
    (rays (Angular.CornerSources.codes.get position)) (coordinates (Angular.CornerSources.codes.get position))
    (realized (Angular.CornerSources.codes.get position)) matrixReading rayReading
    (whole (Angular.CornerSources.codes.get position)) (Corners.frames.get (slots.get position))
    (clearing position) matrixAt time
  rewrite [Corner.previous_next_position] at reading
  exact reading

/-- The first new corner retains the original following outgoing ray and the opposite preceding ray. -/
private theorem first_fields : corners.1.left = sourceRay 1 ∧ Point.Vector.opposite corners.1.right = sourceRay 0 := by
  have kept := Metric.Corner.reform_fields (Corners.data.get 0).form
    original.triangle.second
  have incoming := original.next_rightVector (0 : Fin 3)
  change original.triangle.second.right = Point.Vector.opposite (sourceRay 0) at incoming
  constructor
  · exact kept.1
  · exact (congrArg Point.Vector.opposite kept.2.1).trans
      ((congrArg Point.Vector.opposite incoming).trans (Point.Vector.opposite_opposite _))

/-- The second new corner keeps the same two original face rays in its own retained vertex metric. -/
private theorem second_fields :
    corners.2.1.left = sourceRay 2 ∧ Point.Vector.opposite corners.2.1.right = sourceRay 1 := by
  have kept := Metric.Corner.reform_fields (Corners.data.get 1).form
    original.triangle.third
  have incoming := original.next_rightVector (1 : Fin 3)
  change original.triangle.third.right = Point.Vector.opposite (sourceRay 1) at incoming
  constructor
  · exact kept.1
  · exact (congrArg Point.Vector.opposite kept.2.1).trans
      ((congrArg Point.Vector.opposite incoming).trans (Point.Vector.opposite_opposite _))

/-- The final new corner preserves the genuine cyclic last-to-first ray pair at the original origin. -/
private theorem third_fields :
    corners.2.2.left = sourceRay 0 ∧ Point.Vector.opposite corners.2.2.right = sourceRay 2 := by
  have kept := Metric.Corner.reform_fields (Corners.data.get 3).form
    original.triangle.first
  have incoming := original.next_rightVector (2 : Fin 3)
  change original.triangle.first.right = Point.Vector.opposite (sourceRay 2) at incoming
  constructor
  · exact kept.1
  · exact (congrArg Point.Vector.opposite kept.2.1).trans
      ((congrArg Point.Vector.opposite incoming).trans (Point.Vector.opposite_opposite _))

/-- The first original odd scan complements its same reformed corner in the actual vertex frame parameter. -/
public theorem first_turn : ((whole 1).comparisons.get 1).traversal.turn =
    Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (Lifted.transport
        (localFactor.parameterMap (Corners.data.get 0)
          (source_domain 0 1 (by decide) (by decide)))
        (frame_positive 0) (by decide)
        (corners.1.lifted (Corners.data.get 0).positive)).inverse := by
  apply Metric.Corner.exterior_scan_turn (Corners.data.get 0).positive
    (by decide) (frame_positive 0) (Corners.frames.get 0)
    corners.1 (clearing 0) (matrix_original 0).1 ((whole 1).comparisons.get 1)
    ((whole 1).unit 1).1 ((whole 1).unit 1).2
  intro time
  rewrite [first_fields.1, first_fields.2]
  exact value 0 time

/-- The middle original odd scan uses the genuine nonbase vertex metric and its own original cut-carry lift. -/
public theorem second_turn : ((whole 3).comparisons.get 1).traversal.turn =
    Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (Lifted.transport
        (localFactor.parameterMap (Corners.data.get 1)
          (source_domain 1 1 (by decide) (by decide)))
        (frame_positive 1) (by decide)
        (corners.2.1.lifted (Corners.data.get 1).positive)).inverse := by
  apply Metric.Corner.exterior_scan_turn (Corners.data.get 1).positive
    (by decide) (frame_positive 1) (Corners.frames.get 1)
    corners.2.1 (clearing 1) (matrix_original 1).1 ((whole 3).comparisons.get 1)
    ((whole 3).unit 1).1 ((whole 3).unit 1).2
  intro time
  rewrite [second_fields.1, second_fields.2]
  exact value 1 time

/-- The last original odd scan retains its origin frame and complete cyclic exterior complement. -/
public theorem third_turn : ((whole 5).comparisons.get 1).traversal.turn =
    Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (Lifted.transport
        (localFactor.parameterMap (Corners.data.get 3)
          (source_domain 3 1 (by decide) (by decide)))
        (frame_positive 3) (by decide)
        (corners.2.2.lifted (Corners.data.get 3).positive)).inverse := by
  apply Metric.Corner.exterior_scan_turn (Corners.data.get 3).positive
    (by decide) (frame_positive 3) (Corners.frames.get 3)
    corners.2.2 (clearing 2) (matrix_original 2).1 ((whole 5).comparisons.get 1)
    ((whole 5).unit 1).1 ((whole 5).unit 1).2
  intro time
  rewrite [third_fields.1, third_fields.2]
  exact value 2 time

end Coframe.Triangle.VertexMetric

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
