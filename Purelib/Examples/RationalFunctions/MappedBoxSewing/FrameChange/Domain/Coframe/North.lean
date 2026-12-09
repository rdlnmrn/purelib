module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Curvature
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScansFrameComparison

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Interpolation
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Polynomial.Bounds.Horner
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Polynomial.Multivariate.Composition
public import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Algebra.Quadratic.Pair.Basic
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

namespace Coframe.North

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Jacobian.Boundary.PhysicalSources

/-- Read the same original north-side contraction, including its retained points and parameter-source caches. -/
public abbrev occurrence := Jacobian.Tangent.contractions.get 1

/-- Reuse the original two retained cross numerators as the actual polynomial source-point coordinates. -/
@[expose] public def pointCoordinates : VectorData (Sparse Rational 2) 2 :=
  .cons occurrence.parameterSource.first (.cons occurrence.parameterSource.second .nil)

/-- The same original contraction has its genuine unit shared denominator at every original parameter point. -/
private theorem point_denominator (parameters : Canonical) :
    occurrence.parameterSource.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) = 1 := by
  rewrite [occurrence.parameterSource.denominator_eq, Sparse.eval_mul, occurrence.points_original]
  rewrite [RationalMap.Contraction.denominator, RationalMap.Contraction.denominator]
  decide

/-- Compose only the absent original polynomial coframe entries with those same retained point coordinates. -/
@[expose] public def matrix : Matrix (Sparse Rational 2) :=
  Matrix.map (fun table => table.compose pointCoordinates.get) Coframe.retained.2

/-- The actual polynomial matrix reads the SAME already cleared coframe at the original source-point map. -/
public theorem matrix_original (parameters : Canonical) :
    Matrix.map (fun table => table.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) matrix =
      Matrix.map (fun table => table.eval
        (Point.environment (occurrence.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))))
        Coframe.retained.2 := by
  let point : Point Rational := ⟨parameters.re, parameters.im⟩
  have actual := Matrix.RationalFunctions.squareCoefficients_compose_value Coframe.expressions
    Coframe.first Coframe.last Coframe.retained rfl occurrence.parameterSource matrix rfl
    (Point.environment point) (Point.environment (occurrence.points.eval point))
    (point_denominator parameters) (fun axis => (occurrence.points.coordinate_eval point axis).symm)
    (Coframe.defined (occurrence.points.eval point))
  exact actual.2.trans (Matrix.RationalFunctions.squareCoefficients_value Coframe.expressions
    Coframe.first Coframe.last (Point.environment (occurrence.points.eval point))
    (Coframe.defined (occurrence.points.eval point))).symm

/-- The same original parameter square maps into the actual source unit box by retained contraction geometry. -/
private theorem source_inside (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    let point := occurrence.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)
    0 ≤ point.x ∧ point.x ≤ 1 ∧ 0 ≤ point.y ∧ point.y ≤ 1 := by
  have actual := RationalMap.Contraction.inside Box.unit (⟨0, 0⟩ : Canonical)
    (Jacobian.starts.get 1) (Jacobian.finishes.get 1) (by decide) (by decide) (by decide) parameters inside
  have original := occurrence.points_original
  have reading : occurrence.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational) =
      (⟨(RationalMap.Contraction.point (⟨0, 0⟩ : Canonical) (Jacobian.starts.get 1)
        (Jacobian.finishes.get 1) parameters).re,
        (RationalMap.Contraction.point (⟨0, 0⟩ : Canonical) (Jacobian.starts.get 1)
        (Jacobian.finishes.get 1) parameters).im⟩ : Point Rational) := by
    rewrite [original]
    exact RationalMap.Contraction.eval _ _ _ _
  exact Eq.mpr (congrArg (fun point : Point Rational =>
    0 ≤ point.x ∧ point.x ≤ 1 ∧ 0 ≤ point.y ∧ point.y ≤ 1) reading) actual

/-- The original first row denominator is genuinely one because both retained metric coordinates are polynomial. -/
public theorem first_denominator (point : Point Rational) : Coframe.first.denominator.eval
      (Point.environment point) = 1 := by
  rewrite [Coframe.first.denominator_eq]
  change (Sparse.mul sourceMetric.xx.denominator sourceMetric.xy.denominator).eval (Point.environment point) = 1
  rewrite [source_first, source_mixed]
  change ((Sparse.constant 1).mul (Sparse.constant 1)).eval (Point.environment point) = 1
  rewrite [Sparse.eval_mul, Sparse.eval_constant]
  decide

/-- The same original final row retains its zero entry and polynomial density with unit denominator. -/
public theorem last_denominator (point : Point Rational) : Coframe.last.denominator.eval
      (Point.environment point) = 1 := by
  rewrite [Coframe.last.denominator_eq]
  change (Sparse.mul (RationalFunction.constant 0).denominator
    sourceDensity.denominator).eval (Point.environment point) = 1
  rewrite [source_density]
  change ((Sparse.constant 1).mul (Sparse.constant 1)).eval (Point.environment point) = 1
  rewrite [Sparse.eval_mul, Sparse.eval_constant]
  decide

/-- The same original row denominators give a numerical unit floor for the actual coframe clearing everywhere. -/
public theorem clearing_lower (point : Point Rational) :
    1 ≤ Coframe.retained.1.eval (Point.environment point) ^ 2 :=
  Matrix.RationalFunctions.squareCoefficients_denominator_lower Coframe.expressions
    Coframe.first Coframe.last (Point.environment point) 1 1 (by decide) (by decide)
    (by rewrite [first_denominator]; decide) (by rewrite [last_denominator]; decide)

/-- Real original denominator and metric bounds give the composed coframe's strict uniform triangular diagonals. -/
private theorem diagonal_lower (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    let value := Matrix.map
      (fun table => table.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) matrix
    1 ≤ value.a ∧ 1 ≤ value.d ∧ value.b * value.c ≤ 0 := by
  let point := occurrence.points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)
  have qLower := clearing_lower point
  have scalar := Relative.Scans.frame_scalar_bounds point.x point.y
    (source_inside parameters inside)
  have firstLower := scalar.1.trans_eq (Relative.first_value point).symm
  have lastLower := scalar.2.1.trans_eq (Relative.density_value point).symm
  have actual := Matrix.RationalFunctions.squareCoefficients_diagonal_lower Coframe.expressions
    Coframe.first Coframe.last (Point.environment point) (Coframe.defined point)
    1 1 2 (by decide) (by decide) (by decide) qLower firstLower lastLower
    (RationalFunction.eval_constant _ _)
  rewrite [matrix_original]
  exact ⟨actual.1, (show (1 : Rational) ≤ 2 by decide).trans actual.2.1, actual.2.2.2⟩

/-- Cache exactly the four new polynomial-entry Horner bounds outside all value callbacks. -/
@[expose] public def budgets : Matrix Horner :=
  Matrix.map (fun table => Sparse.Bounds.bounds table Box.unit.normSqBound) matrix

/-- Add the same four retained squared-entry budgets without recomputing their polynomial bounds. -/
@[expose] public def upper : Rational := budgets.a.value + budgets.b.value + budgets.c.value + budgets.d.value

/-- Each original unit-box coordinate lies within the same endpoint-derived squared-radius cache. -/
public theorem parameter_bounds (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    ∀ axis, (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational) axis) ^ 2 ≤
      Box.unit.normSqBound := by
  have total := Box.normSq_le_normSqBound inside
  intro axis
  rcases (by decide : ∀ axis : Fin 2, axis = 0 ∨ axis = 1) axis with rfl | rfl
  · exact ((show parameters.re ^ 2 = parameters.re ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct parameters.im))).trans total
  · exact ((show parameters.im ^ 2 = 0 + parameters.im ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct parameters.re) (Basic.le_refl _))).trans total

/-- The retained Horner budgets supply the actual squared coefficient ceiling on the original unit box. -/
private theorem entry_upper (parameters : Canonical) (inside : Box.unit.Contains parameters) :
    let actual := Matrix.map (fun table => table.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) matrix
    actual.a ^ 2 + actual.b ^ 2 + actual.c ^ 2 + actual.d ^ 2 ≤ upper := by
  have bound (table : Sparse Rational 2) := Sparse.Bounds.value_sq_le table Box.unit.normSqBound
    Box.unit.normSqBound_nonneg (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))
    (parameter_bounds parameters inside)
  exact Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (bound matrix.a) (bound matrix.b))
      (bound matrix.c)) (bound matrix.d)

/-- The same finite Horner coefficient caches have a nonnegative total budget. -/
public theorem upper_nonnegative : 0 ≤ upper := by
  have bound (table : Sparse Rational 2) :=
    (Sparse.Bounds.nonnegative table Box.unit.normSqBound Box.unit.normSqBound_nonneg).1
  exact add_nonneg (add_nonneg (add_nonneg (bound matrix.a) (bound matrix.b)) (bound matrix.c))
    (bound matrix.d)

/-- Reuse the original north-side differential rather than a replacement canonical input ray. -/
@[expose] public def ray : Point (Sparse Rational 2) :=
  ⟨Sparse.constant (sourceVelocities.get 1).x, Sparse.constant (sourceVelocities.get 1).y⟩

/-- The original north-side differential retains its exact nonzero unit squared norm at every grid parameter. -/
private theorem ray_squared (parameters : Canonical) :
    (ray.x.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) ^ 2 +
      (ray.y.eval (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational))) ^ 2 = 1 := by
  change (Sparse.constant (sourceVelocities.get 1).x).eval _ ^ 2 +
    (Sparse.constant (sourceVelocities.get 1).y).eval _ ^ 2 = 1
  repeat rewrite [Sparse.eval_constant]
  exact Jacobian.Tangent.vector_squared 1

/-- Construct only the missing interpolation coordinates from the retained composed matrix and original north ray. -/
@[expose] public def coordinates := Grid.Matrix.coefficients matrix ray

/-- Actual metric positivity, original ray norm and retained coefficient budgets supply every grid-floor input. -/
public theorem bounds : Grid.Matrix.Bounds Box.unit matrix ray 1 1 1 upper := by
  intro parameters inside
  have diagonal := diagonal_lower parameters inside
  exact ⟨diagonal.1, diagonal.2.1, diagonal.2.2, (ray_squared parameters).ge, entry_upper parameters inside⟩

/-- The actual varying triangular coframe interpolation has its derived positive uniform finite-grid floor. -/
public theorem nonzero_floor :
    0 < (1 * 1 : Rational) ^ 2 * 1 / (2 + upper) ∧
      Grid.ImageFloor (coordinates 0) (coordinates 1) Box.unit
        ((1 * 1 : Rational) ^ 2 * 1 / (2 + upper)) :=
  ⟨Grid.Matrix.floor_positive 1 1 1 upper (by decide) (by decide) (by decide) upper_nonnegative,
    Grid.Matrix.image_floor Box.unit matrix ray coordinates (Grid.Matrix.coefficients_value matrix ray)
      1 1 1 upper (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) bounds⟩

/-- The terminal spatial parameter is exactly the same original north-side source-point occurrence. -/
private theorem point_terminal (time : Rational) :
    occurrence.points.eval (⟨1, time⟩ : Point Rational) = (sourcePoints time).get 1 := by
  have actual := occurrence.points_original
  have retained := RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical)
    (Jacobian.starts.get 1) (Jacobian.finishes.get 1) ⟨1, time⟩
  rewrite [RationalMap.Contraction.terminal] at retained
  have source := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
    (Jacobian.source_affine 1 time)
  exact (congrArg (fun map : RationalMap => map.eval (⟨1, time⟩ : Point Rational)) actual).trans
    (retained.trans source.symm)

/-- The original cleared denominator keeps its actual positive square at the same physical occurrence. -/
private theorem terminal_clearing_positive (time : Rational) :
    0 < Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2 :=
  (Coframe.matrix_value ((sourcePoints time).get 1)).1

/-- The same original coframe action reads the original independently retained relative preparation. -/
private theorem frame_action (time : Rational) (lower : 0 ≤ time) (beforeOne : time ≤ 1) :
    Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment ((sourcePoints time).get 1)) Coframe.expressions)
        (sourceVelocities.get 1) =
      (⟨(Relative.retained.get 1).preparation.position 1 time |>.re,
        (Relative.retained.get 1).preparation.position 1 time |>.im⟩ :
          Point Rational) := by
  have retained := Relative.relative_position 1 time lower beforeOne
  apply Point.ext
  · change sourceMetric.xx.eval _ * (sourceVelocities.get 1).x +
      sourceMetric.xy.eval _ * (sourceVelocities.get 1).y = _
    rewrite [retained, Relative.first_value,
      Relative.mixed_value]
    ring1
  · change (RationalFunction.constant 0).eval _ *
      (sourceVelocities.get 1).x + sourceDensity.eval _ * (sourceVelocities.get 1).y = _
    rewrite [retained, RationalFunction.eval_constant,
      Relative.density_value]
    ring1

/-- Read the same terminal interpolation boundary as a parameter-one pair without constructing an edge or scan. -/
@[expose] public def terminal (time : Rational) : Pair Rational 1 :=
  let value := Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩
  ⟨value.x, value.y⟩

/-- The whole terminal boundary is the original relative preparation with its actual positive denominator square. -/
public theorem terminal_relative (time : Rational) (lower : 0 ≤ time) (beforeOne : time ≤ 1) :
    terminal time = Pair.scale
      (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2)
      ((Relative.retained.get 1).preparation.position 1 time) := by
  have actual := Grid.Matrix.coefficients_value matrix ray (⟨1, time⟩ : Canonical)
  change Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩ =
    Point.Vector.transform (Matrix.identityInterpolation
      (Matrix.map (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational))) matrix) 1)
      (⟨ray.x.eval (Point.environment (⟨1, time⟩ : Point Rational)),
        ray.y.eval (Point.environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) at actual
  have rayValue : (⟨ray.x.eval (Point.environment (⟨1, time⟩ : Point Rational)),
      ray.y.eval (Point.environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) = sourceVelocities.get 1 := by
    apply Point.ext <;> exact Sparse.eval_constant _ _
  rewrite [Matrix.identityInterpolation_one, rayValue, matrix_original (⟨1, time⟩ : Canonical),
    point_terminal time] at actual
  have cleared := Coframe.matrix_value ((sourcePoints time).get 1)
  rewrite [cleared.2] at actual
  have scaled : Point.Vector.transform
      (Matrix.scalarScale (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2)
        (Matrix.RationalFunctions.eval (Point.environment ((sourcePoints time).get 1)) Coframe.expressions))
      (sourceVelocities.get 1) =
    Point.Vector.scale (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2)
      (Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment ((sourcePoints time).get 1)) Coframe.expressions)
        (sourceVelocities.get 1)) := by
    apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.scalarScale, Point.Vector.scale] <;> ring1
  have reading := actual.trans (scaled.trans (congrArg (Point.Vector.scale
    (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2))
      (frame_action time lower beforeOne)))
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) reading

/-- The actual physical boundary correspondence retains its original varying frame phase and positive metric factor. -/
public theorem physical_boundary (time : Rational) (lower : 0 ≤ time) (beforeOne : time ≤ 1) :
    (Traces.retained.get 1).output.outputPrepared.position 1 time * terminal time =
      Pair.scale
        (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2 *
          ((1 + ((sourcePoints time).get 1).y ^ 2) ^ 2))
        ((Side.prepared 1).position 1 time) := by
  have changed := congrArg (fun value : Pair Rational 1 =>
    (Traces.retained.get 1).output.outputPrepared.position 1 time * value)
    (terminal_relative time lower beforeOne)
  have scale := Pair.mul_scale
    (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2)
    ((Traces.retained.get 1).output.outputPrepared.position 1 time)
    ((Relative.retained.get 1).preparation.position 1 time)
  have physical := congrArg (Pair.scale
    (Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2))
    (Relative.physical_frame_product 1 time lower beforeOne)
  exact changed.trans (scale.trans (physical.trans (Pair.scale_scale _ _ _)))

/-- The exact physical boundary product retains a strictly positive original clearing and metric coefficient. -/
public theorem physical_scale_positive (time : Rational) :
    0 < Coframe.retained.1.eval (Point.environment ((sourcePoints time).get 1)) ^ 2 *
      ((1 + ((sourcePoints time).get 1).y ^ 2) ^ 2) :=
  Arithmetic.mul_pos_direct (terminal_clearing_positive time)
    (Arithmetic.exact_rational_sq_pos (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (show (0 : Rational) < 1 by decide) (Arithmetic.sq_nonneg_direct _)).ne')

end Coframe.North

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
