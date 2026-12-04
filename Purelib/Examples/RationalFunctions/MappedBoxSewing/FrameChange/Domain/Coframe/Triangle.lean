module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScansFrameComparison

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

public import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Coframe
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Polynomial.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Plane.Point.Determinant
public import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Direction
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic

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

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Jacobian.Boundary

/-- The original local face remains the owner of all three vertices and outgoing source rays. -/
public abbrev original := SurfaceReference.reference.realization.face 1

/-- Retain the existing alternating side/exterior order independently of any winding value. -/
public abbrev order := JacobianTriangle.order

/-- Read the original local vertex without constructing another face or metric realization. -/
@[expose] public def vertex (position : Fin 3) : Canonical :=
  let value := (SurfaceReference.reference.inputs 1).points position
  ⟨value.x, value.y⟩

/-- Read the same original outgoing local ray. -/
@[expose] public def sourceRay (position : Fin 3) : Point Rational := original.triangle.edgeVectorAt position

/-- Retain the six original point maps, selecting the north cache literally at its side occurrence. -/
@[expose] public def pointMaps : VectorData RationalMap 6 :=
  .cons (SurfaceReference.Triangle.sides.get 0).points
    (.cons (SurfaceReference.Triangle.corners.get 0).points
      (.cons North.occurrence.points
        (.cons (SurfaceReference.Triangle.corners.get 1).points
          (.cons (SurfaceReference.Triangle.sides.get 2).points
            (.cons (SurfaceReference.Triangle.corners.get 2).points .nil)))))

/-- Adopt all saved side point Sources and construct only the absent corner-point clearing caches. -/
@[expose] public def pointSources :
    DependentVector (fun index : Fin 6 => Source (Point.environment (pointMaps index))) :=
  .cons (SurfaceReference.Triangle.sides.get 0).parameterSource
    (.cons (Source.ofCoordinates (Point.environment (pointMaps 1)))
      (.cons North.occurrence.parameterSource
        (.cons (Source.ofCoordinates (Point.environment (pointMaps 3)))
          (.cons (SurfaceReference.Triangle.sides.get 2).parameterSource
            (.cons (Source.ofCoordinates (Point.environment (pointMaps 5))) .nil)))))

/-- Read the same point-source cross numerators as polynomial coordinates. -/
@[expose] public def pointCoordinates (index : Fin 6) : VectorData (Sparse Rational 2) 2 :=
  .cons (pointSources.get index).first (.cons (pointSources.get index).second .nil)

/-- Compose each genuinely missing coframe matrix while retaining the old north matrix itself. -/
@[expose] public def matrices : VectorData (Matrix (Sparse Rational 2)) 6 := vectorOfFn fun index =>
  if index = 2 then North.matrix else
    Matrix.map (fun table => table.compose (pointCoordinates index).get) Coframe.retained.2

/-- The selected north matrix is exactly its original retained object. -/
private theorem north_matrix : matrices 2 = North.matrix := by
  rewrite [matrices, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Every composed matrix has the original shared coframe and exact selected point Source as parents. -/
private theorem matrices_original (index : Fin 6) : matrices index =
    Matrix.map (fun table => table.compose (pointCoordinates index).get) Coframe.retained.2 := by
  rewrite [matrices, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Original corner-ray polynomial numerators preserve the same retained rational ray map. -/
public def cornerRay (position : Fin 3) : Point (Sparse Rational 2) :=
  let retained := (SurfaceReference.Triangle.corners.get position).vectors
  ⟨retained.x.numerator, retained.y.numerator⟩

/-- Retain the old first/north ray tables and materialize only the missing diagonal and exterior tables. -/
@[expose] public def rays : VectorData (Point (Sparse Rational 2)) 6 :=
  .cons Coframe.ray (.cons (cornerRay 0) (.cons North.ray (.cons (cornerRay 1)
    (.cons ⟨Sparse.constant (sourceRay 2).x, Sparse.constant (sourceRay 2).y⟩
      (.cons (cornerRay 2) .nil)))))

/-- Every absent coordinate pair uses the original interpolation factory on its retained matrix and ray. -/
@[expose] public def coordinates : VectorData (VectorData (Sparse Rational 2) 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.coordinates else Grid.Matrix.coefficients (matrices index) (rays index)

/-- The old north coordinate tuple is selected without executing its factory again. -/
public theorem north_coordinates : coordinates 2 = North.coordinates := by
  rewrite [coordinates, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Every coordinate pair keeps the same original matrix/ray factory equation. -/
public theorem coordinates_original (index : Fin 6) :
    coordinates index = Grid.Matrix.coefficients (matrices index) (rays index) := by
  rewrite [coordinates, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_matrix]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Each side uses its actual first vertex while each exterior contracts its same following vertex. -/
@[expose] public def firstVertex (index : Fin 6) : Canonical :=
  if (order index).1 then vertex (Corner.nextPosition (order index).2) else vertex (order index).2

/-- Every occurrence ends at the same actual following source vertex. -/
@[expose] public def lastVertex (index : Fin 6) : Canonical := vertex (Corner.nextPosition (order index).2)

/-- Both selected north endpoints retain the original local face's actual point provenance. -/
private theorem north_vertices : vertex 1 = Jacobian.starts.get 1 ∧ vertex 2 = Jacobian.finishes.get 1 := by
  constructor
  · exact SurfaceReference.Triangle.point_one.trans (by apply Canonical.ext <;> decide)
  · exact SurfaceReference.Triangle.point_two

/-- Every retained point-map cache is the genuine same-vertex or same-side contraction of the local face. -/
public theorem pointMaps_original (index : Fin 6) :
    pointMaps index = RationalMap.Contraction.map (⟨0, 0⟩ : Canonical) (firstVertex index) (lastVertex index) := by
  rcases (by decide : ∀ selected : Fin 6,
    selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact (SurfaceReference.Triangle.sides.get 0).points_original
  · exact (SurfaceReference.Triangle.corners.get 0).points_original
  · exact North.occurrence.points_original.trans
      (congrArg₂ (RationalMap.Contraction.map (⟨0, 0⟩ : Canonical)) north_vertices.1.symm north_vertices.2.symm)
  · exact (SurfaceReference.Triangle.corners.get 1).points_original
  · exact (SurfaceReference.Triangle.sides.get 2).points_original
  · exact (SurfaceReference.Triangle.corners.get 2).points_original

/-- The retained unit-denominator point Sources preserve their actual polynomial-coordinate meaning. -/
private theorem point_denominator (index : Fin 6) (parameters : Canonical) :
    (pointSources.get index).denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) = 1 := by
  rewrite [(pointSources.get index).denominator_eq, Sparse.eval_mul, pointMaps_original]
  rewrite [RationalMap.Contraction.denominator, RationalMap.Contraction.denominator]
  decide

/-- The original three local vertices stay inside the same source chart box. -/
private theorem vertex_inside (position : Fin 3) : Box.unit.Contains (vertex position) :=
  SurfaceReference.Triangle.vertices_inside position

/-- Each selected contraction retains the genuine source chart domain on the whole unit parameter box. -/
private theorem source_inside (index : Fin 6) (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    let point := (pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)
    0 ≤ point.x ∧ point.x ≤ 1 ∧ 0 ≤ point.y ∧ point.y ≤ 1 := by
  have firstInside : Box.unit.Contains (firstVertex index) := by
    cases corner : (order index).1 with
    | false => exact Eq.mpr (congrArg (fun point => Box.unit.Contains point)
        (show firstVertex index = vertex (order index).2 by rewrite [firstVertex, corner]; rfl)) (vertex_inside _)
    | true => exact Eq.mpr (congrArg (fun point => Box.unit.Contains point)
        (show firstVertex index = vertex (Corner.nextPosition (order index).2) by
          rewrite [firstVertex, corner]; rfl)) (vertex_inside _)
  have actual := RationalMap.Contraction.inside Box.unit (⟨0, 0⟩ : Canonical)
    (firstVertex index) (lastVertex index) (by decide) firstInside (vertex_inside _) parameters inside
  have reading : (pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational) =
      (⟨(RationalMap.Contraction.point (⟨0, 0⟩ : Canonical) (firstVertex index) (lastVertex index) parameters).re,
        (RationalMap.Contraction.point (⟨0, 0⟩ : Canonical) (firstVertex index) (lastVertex index) parameters).im⟩ :
        Point Rational) := by
    rewrite [pointMaps_original]
    exact RationalMap.Contraction.eval _ _ _ _
  exact Eq.mpr (congrArg (fun point : Point Rational =>
    0 ≤ point.x ∧ point.x ≤ 1 ∧ 0 ≤ point.y ∧ point.y ≤ 1) reading) actual

/-- The supplied original coframe, row Sources and point caches derive each actual composed matrix value. -/
public theorem matrix_value (index : Fin 6) (parameters : Canonical) :
    let point := (pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)
    0 < Coframe.retained.1.eval (Point.environment point) ^ 2 ∧
      Matrix.map (fun table => table.eval
        (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) (matrices index) =
      Matrix.scalarScale (Coframe.retained.1.eval (Point.environment point) ^ 2)
        (Matrix.RationalFunctions.eval (Point.environment point) Coframe.expressions) :=
  Matrix.RationalFunctions.squareCoefficients_compose_value Coframe.expressions
    Coframe.first Coframe.last Coframe.retained rfl (pointSources.get index) (matrices index)
    (matrices_original index) (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))
    (Point.environment ((pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)))
    (point_denominator index parameters) (fun axis => ((pointMaps index).coordinate_eval _ axis).symm)
    (Coframe.defined _)

/-- Every composed original coframe has the true positive diagonal floors throughout its actual source box. -/
public theorem diagonal_lower (index : Fin 6) (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    let value := Matrix.map (fun table => table.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) (matrices index)
    1 ≤ value.a ∧ 1 ≤ value.d ∧ value.b * value.c ≤ 0 := by
  let point := (pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)
  have scalar := PhysicalSources.Relative.Scans.frame_scalar_bounds point.x point.y
    (source_inside index parameters inside)
  have actual := Matrix.RationalFunctions.squareCoefficients_diagonal_lower Coframe.expressions
    Coframe.first Coframe.last (Point.environment point) (Coframe.defined point) 1 1 2
    (by decide) (by decide) (by decide) (North.clearing_lower point)
    (scalar.1.trans_eq (PhysicalSources.Relative.first_value point).symm)
    (scalar.2.1.trans_eq (PhysicalSources.Relative.density_value point).symm)
    (RationalFunction.eval_constant _ _)
  have retained := (matrix_value index parameters).2.trans (Coframe.matrix_value point).2.symm
  rewrite [retained]
  exact ⟨actual.1, (show (1 : Rational) ≤ 2 by decide).trans actual.2.1, actual.2.2.2⟩

/-- The original corner vector map's literal polynomial numerators read its same ordered affine rays. -/
private theorem cornerRay_value (position : Fin 3) (parameters : Canonical) :
    (⟨(cornerRay position).x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
      (cornerRay position).y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ :
      Point Rational) =
    ⟨(1 - parameters.im) * (sourceRay position).x + parameters.im * (sourceRay (Corner.nextPosition position)).x,
      (1 - parameters.im) * (sourceRay position).y + parameters.im * (sourceRay (Corner.nextPosition position)).y⟩ := by
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  let vectors := (SurfaceReference.Triangle.corners.get position).vectors
  have retained := (SurfaceReference.Triangle.corners.get position).vectors_original
  have defined : vectors.Defined input := by
    dsimp only [vectors]
    rewrite [retained]
    exact RationalMap.Contraction.rays_defined _ _ _
  have first : vectors.x.denominator.eval (Point.environment input) = 1 := by
    dsimp only [vectors]
    rewrite [retained]
    exact RationalMap.Contraction.rays_denominator _ _ _ 0
  have last : vectors.y.denominator.eval (Point.environment input) = 1 := by
    dsimp only [vectors]
    rewrite [retained]
    exact RationalMap.Contraction.rays_denominator _ _ _ 1
  have actual := (congrArg (fun map : RationalMap => map.eval input) retained).trans
    (RationalMap.Contraction.rays_eval _ _ input)
  apply Point.ext
  · have value := RationalFunction.numerator_eval vectors.x (Point.environment input) defined.1
    rewrite [first] at value
    exact value.trans ((Fraction.Field.mul_one_direct _).trans (congrArg Point.x actual))
  · have value := RationalFunction.numerator_eval vectors.y (Point.environment input) defined.2
    rewrite [last] at value
    exact value.trans ((Fraction.Field.mul_one_direct _).trans (congrArg Point.y actual))

/-- Each occurrence keeps its actual constant outgoing ray or affine consecutive exterior rays. -/
@[expose] public def inputRay (index : Fin 6) (time : Rational) : Point Rational :=
  let position := (order index).2
  if (order index).1 then
    ⟨(1 - time) * (sourceRay position).x + time * (sourceRay (Corner.nextPosition position)).x,
      (1 - time) * (sourceRay position).y + time * (sourceRay (Corner.nextPosition position)).y⟩
  else sourceRay position

/-- The same saved ray tables read the actual original local face geometry at every parameter point. -/
public theorem rays_original (index : Fin 6) (parameters : Canonical) :
    (⟨(rays index).x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
      (rays index).y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
      inputRay index parameters.im := by
  rcases (by decide : ∀ selected : Fin 6,
    selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · have value : (⟨(rays 0).x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
        (rays 0).y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
        sourceVelocities.get 0 := by apply Point.ext <;> exact Sparse.eval_constant _ _
    exact value.trans SurfaceReference.Triangle.ray_zero.symm
  · exact cornerRay_value 0 parameters
  · have value : (⟨(rays 2).x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
        (rays 2).y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
        sourceVelocities.get 1 := by apply Point.ext <;> exact Sparse.eval_constant _ _
    exact value.trans SurfaceReference.Triangle.ray_one.symm
  · exact cornerRay_value 1 parameters
  · apply Point.ext <;> exact Sparse.eval_constant _ _
  · exact cornerRay_value 2 parameters

/-- Consecutive original local face rays remain noncollinear by their actual triangle orientation. -/
private theorem ray_independent (position : Fin 3) :
    (sourceRay position).x * (sourceRay (Corner.nextPosition position)).y -
      (sourceRay position).y * (sourceRay (Corner.nextPosition position)).x ≠ 0 := by
  have oriented := original.triangle.edge_orientation (Corner.nextPosition position)
  rewrite [original.next_rightVector position] at oriented
  have reading : Determinant.positionDeterminant
      (sourceRay (Corner.nextPosition position)) (Point.Vector.opposite (sourceRay position)) =
      (sourceRay position).x * (sourceRay (Corner.nextPosition position)).y -
        (sourceRay position).y * (sourceRay (Corner.nextPosition position)).x := by
    dsimp only [Determinant.positionDeterminant, Point.Vector.opposite]
    ring1
  exact fun zero => oriented.ne' (reading.trans zero)

/-- Each original side or exterior ray field retains its own exact geometric squared-norm floor. -/
public def vectorFloor (index : Fin 6) : Rational :=
  let position := (order index).2
  if (order index).1 then Point.Vector.affineNormSqFloor
    (sourceRay position) (sourceRay (Corner.nextPosition position))
  else (sourceRay position).x ^ 2 + (sourceRay position).y ^ 2

/-- Genuine local face orientation makes every selected vector floor strictly positive. -/
private theorem vectorFloor_positive (index : Fin 6) : 0 < vectorFloor index := by
  have positive := Point.Vector.affineNormSqFloor_pos (sourceRay (order index).2)
    (sourceRay (Corner.nextPosition (order index).2)) (ray_independent (order index).2)
  cases corner : (order index).1 with
  | true =>
    change 0 < (if (order index).1 then _ else _)
    rewrite [corner]
    exact positive
  | false =>
    have lower := Point.Vector.affine_normSq_lower (sourceRay (order index).2)
      (sourceRay (Corner.nextPosition (order index).2)) 0
    have first : (1 - 0) * (sourceRay (order index).2).x +
        0 * (sourceRay (Corner.nextPosition (order index).2)).x = (sourceRay (order index).2).x := by ring1
    have last : (1 - 0) * (sourceRay (order index).2).y +
        0 * (sourceRay (Corner.nextPosition (order index).2)).y = (sourceRay (order index).2).y := by ring1
    rewrite [first, last] at lower
    change 0 < (if (order index).1 then _ else _)
    rewrite [corner]
    exact positive.trans_le lower

/-- The retained ray tables satisfy their actual side or affine exterior floor throughout the parameter box. -/
private theorem ray_floor (index : Fin 6) (parameters : Canonical) :
    vectorFloor index ≤
      ((rays index).x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) ^ 2 +
      ((rays index).y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) ^ 2 := by
  have first : (rays index).x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) =
      (inputRay index parameters.im).x := congrArg Point.x (rays_original index parameters)
  have last : (rays index).y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) =
      (inputRay index parameters.im).y := congrArg Point.y (rays_original index parameters)
  rewrite [first, last]
  cases corner : (order index).1 with
  | false =>
    dsimp only [vectorFloor, inputRay]
    rewrite [corner]
    exact Basic.le_refl _
  | true =>
    dsimp only [vectorFloor, inputRay]
    rewrite [corner]
    exact Point.Vector.affine_normSq_lower _ _ _

/-- Each absent coefficient budget is computed once while the saved north matrix budgets remain unchanged. -/
public def budgets : VectorData (Matrix Horner) 6 := vectorOfFn fun index =>
  if index = 2 then North.budgets else
    Matrix.map (fun table => Sparse.Bounds.bounds table Box.unit.normSqBound) (matrices index)

/-- Every matrix-entry bound retains its complete original polynomial-bound constructor equation. -/
private theorem budgets_original (index : Fin 6) : budgets index =
    Matrix.map (fun table => Sparse.Bounds.bounds table Box.unit.normSqBound) (matrices index) := by
  rewrite [budgets, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_matrix]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Each occurrence keeps its own sum of the four retained squared-entry budgets. -/
@[expose] public def upper (index : Fin 6) : Rational :=
  (budgets index).a.value + (budgets index).b.value + (budgets index).c.value + (budgets index).d.value

/-- The actual composed matrix coefficients satisfy their independently retained whole-unit-box ceiling. -/
public theorem entry_upper (index : Fin 6) (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    let actual := Matrix.map (fun table => table.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) (matrices index)
    actual.a ^ 2 + actual.b ^ 2 + actual.c ^ 2 + actual.d ^ 2 ≤ upper index := by
  have bound (table : Sparse Rational 2) := Sparse.Bounds.value_sq_le table Box.unit.normSqBound
    Box.unit.normSqBound_nonneg (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))
    (North.parameter_bounds parameters inside)
  change _ ≤ (budgets index).a.value + (budgets index).b.value + (budgets index).c.value + (budgets index).d.value
  rewrite [budgets_original]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (bound (matrices index).a)
      (bound (matrices index).b)) (bound (matrices index).c)) (bound (matrices index).d)

/-- The same four original coefficient budgets have a nonnegative sum at every occurrence. -/
public theorem upper_nonnegative (index : Fin 6) : 0 ≤ upper index := by
  have bound (table : Sparse Rational 2) :=
    (Sparse.Bounds.nonnegative table Box.unit.normSqBound Box.unit.normSqBound_nonneg).1
  change 0 ≤ (budgets index).a.value + (budgets index).b.value + (budgets index).c.value + (budgets index).d.value
  rewrite [budgets_original]
  exact add_nonneg (add_nonneg (add_nonneg (bound (matrices index).a) (bound (matrices index).b))
    (bound (matrices index).c)) (bound (matrices index).d)

/-- Original coframe positivity and genuine local-ray geometry supply all existing interpolation-builder inputs. -/
private theorem bounds (index : Fin 6) : Grid.Matrix.Bounds Box.unit (matrices index) (rays index)
    1 1 (vectorFloor index) (upper index) := by
  intro parameters inside
  have diagonal := diagonal_lower index parameters inside
  exact ⟨diagonal.1, diagonal.2.1, diagonal.2.2, ray_floor index parameters, entry_upper index parameters inside⟩

/-- Every coordinate tuple realizes its same original polynomial matrix interpolation. -/
public theorem realized (index : Fin 6) :
    Grid.Matrix.Realization (matrices index) (rays index) (coordinates index) := by
  rewrite [coordinates_original]
  exact Grid.Matrix.coefficients_value _ _

/-- Coordinate bounds are materialized once, preserving both original north Horner caches literally. -/
public def coordinateBounds : VectorData (Horner × Horner) 6 := vectorOfFn fun index =>
  if index = 2 then (North.Mesh.horizontal, North.Mesh.vertical) else
    (Sparse.Bounds.bounds (coordinates index 0) Box.unit.normSqBound,
      Sparse.Bounds.bounds (coordinates index 1) Box.unit.normSqBound)

/-- Read the same retained first coordinate budget. -/
@[expose] public def horizontal (index : Fin 6) : Horner := (coordinateBounds index).1

/-- Read the same retained final coordinate budget. -/
@[expose] public def vertical (index : Fin 6) : Horner := (coordinateBounds index).2

/-- The first coordinate budget has its exact same-table Horner construction equation. -/
private theorem horizontal_original (index : Fin 6) :
    horizontal index = Sparse.Bounds.bounds (coordinates index 0) Box.unit.normSqBound := by
  change (coordinateBounds index).1 = _
  rewrite [coordinateBounds, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_coordinates]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- The final coordinate budget has its exact same-table Horner construction equation. -/
private theorem vertical_original (index : Fin 6) :
    vertical index = Sparse.Bounds.bounds (coordinates index 1) Box.unit.normSqBound := by
  change (coordinateBounds index).2 = _
  rewrite [coordinateBounds, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_coordinates]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Each occurrence retains its own derived uniform image floor and actual numerical matrix ceiling. -/
@[expose] public def floor (index : Fin 6) : Rational :=
  (1 * 1 : Rational) ^ 2 * vectorFloor index / (2 + upper index)

/-- Every actual same-field interpolation has its true positive derived floor. -/
public theorem floor_positive (index : Fin 6) : 0 < floor index :=
  Grid.Matrix.floor_positive 1 1 (vectorFloor index) (upper index)
    (by decide) (by decide) (vectorFloor_positive index) (upper_nonnegative index)

/-- The original polynomial field and finite coefficient/ray bounds prove each whole-box image-floor predicate. -/
public theorem image_floor (index : Fin 6) :
    Grid.ImageFloor (coordinates index 0) (coordinates index 1) Box.unit (floor index) :=
  Grid.Matrix.image_floor Box.unit (matrices index) (rays index) (coordinates index) (realized index)
    1 1 (vectorFloor index) (upper index) (by decide) (by decide) (by decide) (by decide)
    (vectorFloor_positive index).le (by decide) (by decide) (bounds index)

/-- The saved north ray retains its original unit geometric floor. -/
private theorem north_vectorFloor : vectorFloor 2 = 1 := by
  change (sourceRay 1).x ^ 2 + (sourceRay 1).y ^ 2 = 1
  have original : sourceRay 1 = sourceVelocities.get 1 := SurfaceReference.Triangle.ray_one
  rewrite [original]
  exact Jacobian.Tangent.vector_squared 1

/-- The saved north squared-coefficient ceiling is the same original scalar cache. -/
private theorem north_upper : upper 2 = North.upper := by
  change (budgets 2).a.value + (budgets 2).b.value + (budgets 2).c.value + (budgets 2).d.value = _
  rewrite [budgets, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- The adopted north image floor keeps its exact old numerical expression. -/
private theorem north_floor : floor 2 = North.Mesh.floor := by
  change (1 * 1 : Rational) ^ 2 * vectorFloor 2 / (2 + upper 2) = _
  rewrite [north_vectorFloor, north_upper]
  rfl

/-- One preparation retains the same selected coordinates, both Horner caches and actual occurrence floor. -/
@[expose] public def Preparation (index : Fin 6) : Type 2 :=
  {actual : Grid.Prepared Box.unit (coordinates index 0) (coordinates index 1)
      (horizontal index) (vertical index) (floor index) // Grid.CanonicalVertices actual}

/-- Every coherent occurrence retains its same canonical preparation and original filled-boundary container. -/
@[expose] public def Entry (index : Fin 6) : Type _ :=
  (prepared : Preparation index) × Grid.FilledBoundary prepared.val North.Mesh.proper prepared.property

/-- Complete only the absent boundary stages of the old north filling at its unchanged original preparation. -/
private def northBoundary :
    Grid.FilledBoundary North.Mesh.prepared North.Mesh.proper North.Mesh.canonical :=
  Grid.FilledBoundary.prepare North.Mesh.prepared North.Mesh.proper North.Mesh.canonical
    none (some North.Mesh.filling) none (fun _ => none) (fun _ _ _ => none) none
    North.nonzero_floor.1 North.nonzero_floor.2

/-- The completed north boundary returns the same previously retained original filling. -/
private theorem northBoundary_filling_original : northBoundary.1 = North.Mesh.filling := by
  have original := Grid.FilledBoundary.prepare_none North.Mesh.prepared North.Mesh.proper North.Mesh.canonical
    (some North.Mesh.filling) none (fun _ => none) (fun _ _ _ => none) none
    North.nonzero_floor.1 North.nonzero_floor.2
  exact congrArg (fun boundary :
    Grid.FilledBoundary North.Mesh.prepared North.Mesh.proper North.Mesh.canonical => boundary.1) original

/-- The old preparation and newly completed boundary are coupled at the original unchanged north indices. -/
private def OriginalNorthEntry : Type _ :=
  (prepared : {actual : North.Mesh.Preparation // Grid.CanonicalVertices actual}) ×
    Grid.FilledBoundary prepared.val North.Mesh.proper prepared.property

/-- Retain that complete same-parent north tuple before its proof-only index transport. -/
private def originalNorthEntry : OriginalNorthEntry := ⟨North.Mesh.preparation, northBoundary⟩

/-- Reindex the entire north tuple once without reconstructing any preparation, filling or comparison. -/
public def northEntry : Entry 2 := by
  let shape (value : Rational) : Type _ :=
    (prepared : {actual : Grid.Prepared Box.unit (North.coordinates 0) (North.coordinates 1)
      North.Mesh.horizontal North.Mesh.vertical value // Grid.CanonicalVertices actual}) ×
      Grid.FilledBoundary prepared.val North.Mesh.proper prepared.property
  change shape (floor 2)
  exact Eq.mpr (congrArg shape north_floor) originalNorthEntry

/-- The index transport preserves the complete old north preparation and its same filled-boundary tuple. -/
private theorem northEntry_original : HEq northEntry originalNorthEntry := by
  dsimp only [northEntry]
  exact SurfaceReference.Triangle.reindex_original _ _

/-- Adopt a complete retained occurrence or construct only its genuinely missing preparation and boundary stages. -/
public def completeEntry (index : Fin 6) (saved : Option (Entry index)) : Entry index :=
  match saved with
  | some retained => retained
  | none =>
    let prepared : Preparation index := Grid.Matrix.prepare Box.unit
      (matrices index) (rays index) (coordinates index) (realized index)
      (horizontal index) (vertical index) (horizontal_original index) (vertical_original index)
      1 1 (vectorFloor index) (upper index) (by decide) (by decide) (vectorFloor_positive index)
      (upper_nonnegative index) (by decide) (by decide) (by decide) (by decide) (bounds index)
    ⟨prepared, Grid.FilledBoundary.prepare prepared.val North.Mesh.proper prepared.property
      none none none (fun _ => none) (fun _ _ _ => none) none (floor_positive index) (image_floor index)⟩

/-- A complete supplied occurrence is returned before any missing-stage constructor is evaluated. -/
private theorem completeEntry_some (index : Fin 6) (saved : Entry index) :
    completeEntry index (some saved) = saved := by rfl

/-- A missing occurrence has the exact original grid and filled-boundary construction on its retained caches. -/
private theorem completeEntry_none (index : Fin 6) : completeEntry index none =
    let prepared : Preparation index := Grid.Matrix.prepare Box.unit
      (matrices index) (rays index) (coordinates index) (realized index)
      (horizontal index) (vertical index) (horizontal_original index) (vertical_original index)
      1 1 (vectorFloor index) (upper index) (by decide) (by decide) (vectorFloor_positive index)
      (upper_nonnegative index) (by decide) (by decide) (by decide) (by decide) (bounds index)
    (⟨prepared, Grid.FilledBoundary.prepare prepared.val North.Mesh.proper prepared.property
      none none none (fun _ => none) (fun _ _ _ => none) none (floor_positive index) (image_floor index)⟩ :
      Entry index) := by rfl

/-- Retain the old north occurrence and construct the other five actual local coframe entries once. -/
@[expose] public def entries : DependentVector Entry := DependentVector.ofFn fun index =>
  if same : index = 2 then
    completeEntry index (some (Eq.mpr (congrArg Entry same) northEntry))
  else completeEntry index none

/-- Every selected occurrence keeps its exact original adopting or missing-stage factory equation. -/
private theorem entries_original (index : Fin 6) : entries.get index =
    if same : index = 2 then completeEntry index (some (Eq.mpr (congrArg Entry same) northEntry))
    else completeEntry index none :=
  DependentVector.ofFn_get _ index

/-- The north selection is exactly the retained original complete tuple after its checked scalar-index transport. -/
private theorem entries_north : entries.get 2 = northEntry := by
  rewrite [entries_original, dite_eq_left rfl, completeEntry_some]
  rfl

/-- Every whole interpolation value uses the same cleared coframe at its actual retained contraction point. -/
public theorem field_value (index : Fin 6) (parameters : Canonical) :
    Grid.image (coordinates index 0) (coordinates index 1) parameters =
      Point.Vector.transform
        (Matrix.identityInterpolation
          (Matrix.map (fun table => table.eval (Point.environment
            ((pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) Coframe.retained.2)
          parameters.re)
        (inputRay index parameters.im) :=
  (Grid.Matrix.composed_value Coframe.expressions Coframe.first Coframe.last Coframe.retained rfl
    (pointSources.get index) (matrices index) (matrices_original index)
    (rays index) (coordinates index) (realized index) parameters
    ((pointMaps index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)) (inputRay index parameters.im)
    (point_denominator index parameters) (fun axis => ((pointMaps index).coordinate_eval _ axis).symm)
    (rays_original index parameters) (Coframe.defined _)).2

/-- The same retained global clearing gives exact whole radial connector actions for each genuine local occurrence. -/
public theorem field_reflected (index : Fin 6) (time : Rational) :
    Grid.image (coordinates (JacobianTriangle.successor index) 0)
        (coordinates (JacobianTriangle.successor index) 1) ⟨time, 0⟩ =
      Grid.image (coordinates index 0) (coordinates index 1) ⟨time, 1⟩ :=
  original.coframe_reflected (⟨0, 0⟩ : Canonical) pointMaps (fun selected => pointMaps_original selected)
    Coframe.retained.2 matrices rays coordinates realized
    (fun selected parameters => (matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    rays_original index time

/-- Read each whole-side bank from its same retained original filled-boundary tuple. -/
public abbrev whole (index : Fin 6) := (entries.get index).2.whole

/-- The original unit bottom has its actual forward radial parameter. -/
public theorem bottom_parameter (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 0)
      (Grid.WholeSides.finish Box.unit 0 - Grid.WholeSides.start Box.unit 0) time = ⟨time, 0⟩ := by
  apply Canonical.ext
  · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1

/-- The original unit top keeps its genuine reversed radial parameter. -/
public theorem top_parameter (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 2)
      (Grid.WholeSides.finish Box.unit 2 - Grid.WholeSides.start Box.unit 2) (1 - time) = ⟨time, 1⟩ := by
  apply Canonical.ext
  · change (1 : Rational) + ((1 - time) * (0 - 1) - 0 * (1 - 1)) = time
    ring1
  · change (1 : Rational) + ((1 - time) * (1 - 1) + 0 * (0 - 1)) = 1
    ring1

/-- The original whole-side polynomial edges have exact reflected values from true local coframe incidence. -/
public theorem reflected (index : Fin 6) (time : Rational) :
    Path.value ((whole (JacobianTriangle.successor index)).edges 0) (1 : Rational) time =
      Path.value ((whole index).edges 2) (1 : Rational) (1 - time) := by
  have first := (whole (JacobianTriangle.successor index)).value 0 time
  have last := (whole index).value 2 (1 - time)
  rewrite [bottom_parameter] at first
  rewrite [top_parameter] at last
  have actual := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (field_reflected index time)
  exact first.trans (actual.trans last.symm)

end Coframe.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
