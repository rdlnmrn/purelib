module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceLeft

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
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

namespace Coframe.Triangle.Angular.Source.Stationary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Jacobian.Boundary

/-- The original two starting occurrences retain their bounded six-word positions. -/
@[expose] public def code (index : Fin 2) : Fin 6 := ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩

/-- The first original outgoing ray retains its actual east coordinate, independently of every scan. -/
private theorem east : sourceRay 0 = (⟨1, 0⟩ : Point Rational) :=
  SurfaceReference.Triangle.ray_zero.trans rfl

/-- The first two bottom occurrences use the same original east ray at their actual starting ray parameters. -/
private theorem bottom_ray (index : Fin 2) : inputRay (code index) 0 = (⟨1, 0⟩ : Point Rational) := by
  refine Fin.cases ?_ (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) index
  · exact east
  · change (⟨(1 - 0) * (sourceRay 0).x + 0 * (sourceRay 1).x,
      (1 - 0) * (sourceRay 0).y + 0 * (sourceRay 1).y⟩ : Point Rational) = _
    rewrite [east]
    apply Point.ext <;> ring1

/-- Both original starting vertices have zero chart height throughout the bottom contraction. -/
private theorem bottom_height (index : Fin 2) (time : Rational) :
    ((pointMaps (code index)).eval (⟨time, 0⟩ : Point Rational)).y = 0 := by
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index with rfl | rfl
  · have original := congrArg (fun value : RationalMap => value.eval (⟨time, 0⟩ : Point Rational))
      (pointMaps_original 0)
    have actual := original.trans (RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical) (vertex 0) (vertex 1) ⟨time, 0⟩)
    rewrite [RationalMap.Contraction.point_start, CornerSources.vertex_values.1] at actual
    exact (congrArg Point.y actual).trans (by
      change (0 : Rational) + (time * (0 - 0) + 0 * (0 - 0)) = 0
      ring1)
  · have original := congrArg (fun value : RationalMap => value.eval (⟨time, 0⟩ : Point Rational))
      (pointMaps_original 1)
    have actual := original.trans (RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical) (vertex 1) (vertex 1) ⟨time, 0⟩)
    rewrite [RationalMap.Contraction.point_start, CornerSources.vertex_values.2.1] at actual
    exact (congrArg Point.y actual).trans (by
      change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
      ring1)

/-- The same retained matrix interpolation fixes its actual east ray at chart height zero. -/
private theorem east_action (point : Point Rational) (height : point.y = 0) (time : Rational) :
    Point.Vector.transform
      (Matrix.identityInterpolation (Matrix.map (fun table => table.eval (Point.environment point))
        Coframe.retained.2) time) (⟨1, 0⟩ : Point Rational) = ⟨1, 0⟩ := by
  rewrite [CornerSources.coframe_matrix, height]
  apply Point.ext
  all_goals
    dsimp only [Point.Vector.transform, Matrix.identityInterpolation, Matrix.scalarScale, Matrix.add, Matrix.identity]
  all_goals ring1

/-- Genuine whole coordinate geometry makes both first bottom polynomial paths the same constant east value. -/
public theorem bottom_value (index : Fin 2) (time : Rational) :
    Path.value ((whole (code index)).edges 0) 1 time = (⟨1, 0⟩ : Pair Rational 1) := by
  have original := (whole (code index)).value 0 time
  rewrite [bottom_parameter] at original
  have field := field_value (code index) (⟨time, 0⟩ : Canonical)
  rewrite [bottom_ray index] at field
  exact original.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (field.trans (east_action _ (bottom_height index time) time)))

/-- The original first side point map stays on the chart's bottom line throughout its terminal boundary. -/
private theorem right_height (time : Rational) : ((pointMaps 0).eval (⟨1, time⟩ : Point Rational)).y = 0 := by
  have original := congrArg (fun value : RationalMap => value.eval (⟨1, time⟩ : Point Rational))
    (pointMaps_original 0)
  have actual := original.trans (RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical) (vertex 0) (vertex 1) ⟨1, time⟩)
  rewrite [RationalMap.Contraction.terminal, CornerSources.vertex_values.1, CornerSources.vertex_values.2.1] at actual
  exact (congrArg Point.y actual).trans (by
    change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1)

/-- The first original terminal path is constant east by its actual coframe action and original source ray. -/
private theorem right_value (time : Rational) :
    Path.value ((whole 0).edges 1) 1 time = (⟨1, 0⟩ : Pair Rational 1) := by
  have original := (whole 0).value 1 time
  have parameter : Affine.line (Grid.WholeSides.start Box.unit 1)
      (Grid.WholeSides.finish Box.unit 1 - Grid.WholeSides.start Box.unit 1) time = (⟨1, time⟩ : Canonical) := by
    have bounds := Grid.WholeSides.unit_parameters
    rewrite [bounds.2.2.1, bounds.2.2.2.1]
    apply Canonical.ext
    · change (1 : Rational) + (time * (1 - 1) - 0 * (1 - 0)) = 1
      ring1
    · change (0 : Rational) + (time * (1 - 0) + 0 * (1 - 1)) = time
      ring1
  rewrite [parameter] at original
  have field := field_value 0 (⟨1, time⟩ : Canonical)
  change Grid.image _ _ _ = Point.Vector.transform _ (sourceRay 0) at field
  rewrite [east] at field
  exact original.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (field.trans (east_action _ (right_height time) 1)))

/-- An actual whole constant polynomial value has zero angular coefficient by its original formal jets. -/
public theorem coefficient_zero (index : Fin 6) (side : Fin 4)
    (values : ∀ time : Rational, Path.value ((whole index).edges side) 1 time = (⟨1, 0⟩ : Pair Rational 1))
    (time : Rational) : Path.turning ((whole index).edges side) ((whole index).edges side).derivatives 1 time = 0 := by
  have nonzero (amount : Rational) : Path.value ((whole index).edges side) 1 amount ≠ 0 := by
    rewrite [values]
    decide
  have actual := Path.turning_affine_of_cross_scaled_values ((whole index).edges side) ((whole index).edges side)
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) _ _ rfl rfl 1 (by decide)
    0 0 0 1 (by decide)
    (fun amount _ _ => by rewrite [values, values]; rfl) time (nonzero _) (nonzero _)
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  exact actual.trans (by ring1)

/-- The shared programme is the actual retained old stationary physical side source. -/
public abbrev program := North.Angular.Source.Left.program

/-- Its complete original observation and controller are selected without an observer factory. -/
public abbrev observation : program.Observation := North.Angular.Source.Left.observation

/-- Actual original stationary jets admit the shared programme to the exact constant zero coefficient. -/
public theorem admitted : program.Admits (fun _ => (0 : Canonical)) := North.Angular.Source.Left.stationary_admitted

/-- Actual first-bottom coordinate and formal-jet geometry admits the saved stationary programme. -/
public theorem bottom_admitted (index : Fin 2) : program.Admits (fun time =>
    (⟨Path.turning ((whole (code index)).edges 0) ((whole (code index)).edges 0).derivatives 1 time, 0⟩ : Canonical)) :=
  admitted.congr (fun time _ _ => by
    rewrite [coefficient_zero _ _ (bottom_value index) time]
    rfl)

/-- Actual first terminal coordinate and formal-jet geometry admits the same saved stationary programme. -/
public theorem right_admitted : program.Admits (fun time =>
    (⟨Path.turning ((whole 0).edges 1) ((whole 0).edges 1).derivatives 1 time, 0⟩ : Canonical)) :=
  admitted.congr (fun time _ _ => by
    rewrite [coefficient_zero 0 1 right_value time]
    rfl)

end Coframe.Triangle.Angular.Source.Stationary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
