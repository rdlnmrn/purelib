module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontal

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Polynomial.Dense.Derivative
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Restriction
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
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

namespace Coframe.North.Angular.Source.Bottom

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.Quadratic (Pair)
open Jacobian.Boundary

/-- The original horizontal restriction retains the actual scalar value of the same sparse coefficient table. -/
private theorem horizontal_value (table : Sparse Rational 2) (time : Rational) :
    (Dense.toDense (Sparse.horizontal 0 table)).eval time =
      table.eval (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  rewrite [Dense.eval]
  have actual := congrArg Basic.re (Sparse.horizontal_eval 0 time table)
  change (GaussianEvaluation.eval (Sparse.horizontal 0 table)
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The same original horizontal table's formal derivative reads its genuine transverse sparse partial. -/
private theorem horizontal_partial (table : Sparse Rational 2) (time : Rational) :
    (Purelib.Polynomial.Dense.Derivative.derivative (Dense.toDense (Sparse.horizontal 0 table))).eval time =
      (table.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  rewrite [Dense.derivative_eval]
  have actual := congrArg Basic.re (Sparse.horizontal_derivative_eval 0 time table)
  change (GaussianEvaluation.eval (Derivative.derivative (Sparse.horizontal 0 table))
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- Two original horizontal restrictions read the same whole coordinate curve, independently of all scans. -/
private theorem horizontal_position (horizontal vertical : Sparse Rational 2) (edge : PolynomialEdge)
    (original : edge = ⟨Dense.toDense (Sparse.horizontal 0 horizontal),
      Dense.toDense (Sparse.horizontal 0 vertical), 0, 1⟩) (time : Rational) :
    Path.value edge 1 time =
      (⟨horizontal.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        vertical.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Pair Rational 1) := by
  rewrite [original]
  apply Pair.ext <;> exact horizontal_value _ _

/-- Original coordinate derivative laws give the true angular quotient on the whole horizontal restriction. -/
private theorem horizontal_turning (horizontal vertical : Sparse Rational 2) (edge : PolynomialEdge)
    (original : edge = ⟨Dense.toDense (Sparse.horizontal 0 horizontal),
      Dense.toDense (Sparse.horizontal 0 vertical), 0, 1⟩) (time : Rational) :
    Path.turning edge edge.derivatives 1 time =
      (horizontal.eval (Point.environment (⟨time, 0⟩ : Point Rational)) *
          (vertical.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) -
        vertical.eval (Point.environment (⟨time, 0⟩ : Point Rational)) *
          (horizontal.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))) /
      (horizontal.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 +
        vertical.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) := by
  dsimp only [Path.turning]
  rewrite [PolynomialEdge.tangent_readback edge edge.derivatives rfl, original]
  dsimp only [Differential.eta, Path.value, Pair.norm]
  rewrite [horizontal_value, horizontal_value, horizontal_partial, horizontal_partial]
  apply congrArg (fun denominator : Rational =>
    (horizontal.eval (Point.environment (⟨time, 0⟩ : Point Rational)) *
      (vertical.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) -
    vertical.eval (Point.environment (⟨time, 0⟩ : Point Rational)) *
      (horizontal.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))) / denominator)
  ring1

/-- The actual bottom source point is the same retained radial segment ending at the original north initial point. -/
private theorem point_bottom (time : Rational) :
    occurrence.points.eval (⟨time, 0⟩ : Point Rational) = (⟨time, 0⟩ : Point Rational) := by
  have actual := (congrArg (fun map : RationalMap => map.eval (⟨time, 0⟩ : Point Rational))
    occurrence.points_original).trans
      (RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical) (Jacobian.starts.get 1) (Jacobian.finishes.get 1) ⟨time, 0⟩)
  have endpoint := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
    (RationalMap.Contraction.point_start (⟨0, 0⟩ : Canonical)
      (Jacobian.starts.get 1) (Jacobian.finishes.get 1) time)
  exact actual.trans (endpoint.trans (by
    apply Point.ext
    · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
      ring1
    · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
      ring1))

/-- The genuine old mixed coframe coordinate vanishes on those same actual bottom source points. -/
private theorem mixed_zero (time : Rational) : sourceMetric.xy.eval
    (Point.environment (occurrence.points.eval (⟨time, 0⟩ : Point Rational))) = 0 := by
  let point := occurrence.points.eval (⟨time, 0⟩ : Point Rational)
  have original := PhysicalSources.Relative.mixed_value point
  have zero : point.y = 0 := congrArg Point.y (point_bottom time)
  exact original.trans ((congrArg (fun value : Rational => 2 * (1 + point.x) * (value * (1 + value ^ 2)))
    zero).trans (by ring1))

/-- Exact original matrix clearing preserves the true zero mixed coefficient along the whole bottom parameter line. -/
private theorem matrix_mixed_zero (time : Rational) :
    matrix.b.eval (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 := by
  let point := occurrence.points.eval (⟨time, 0⟩ : Point Rational)
  have actual := (congrArg Matrix.b (matrix_original (⟨time, 0⟩ : Canonical))).trans
    (congrArg Matrix.b (Coframe.matrix_value point).2)
  change matrix.b.eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    Coframe.retained.1.eval (Point.environment point) ^ 2 * sourceMetric.xy.eval (Point.environment point) at actual
  exact actual.trans ((congrArg (fun value : Rational => Coframe.retained.1.eval
    (Point.environment point) ^ 2 * value) (mixed_zero time)).trans (by ring1))

/-- The old constant north ray has zero horizontal coordinate on every original parameter point. -/
private theorem ray_horizontal_zero (time : Rational) :
    ray.x.eval (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 := by
  change (Sparse.constant (sourceVelocities.get 1).x).eval _ = 0
  rewrite [Sparse.eval_constant]
  rfl

/-- The actual retained interpolation has a whole zero real coordinate, derived from its genuine mixed entry and ray. -/
private theorem horizontal_zero (time : Rational) :
    (coordinates 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 := by
  have actual := congrArg Point.x (Grid.Matrix.coefficients_value matrix ray (⟨time, 0⟩ : Canonical))
  change (coordinates 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    ((1 - time) * 1 + time * matrix.a.eval (Point.environment (⟨time, 0⟩ : Point Rational))) *
      ray.x.eval (Point.environment (⟨time, 0⟩ : Point Rational)) +
    ((1 - time) * 0 + time * matrix.b.eval (Point.environment (⟨time, 0⟩ : Point Rational))) *
      ray.y.eval (Point.environment (⟨time, 0⟩ : Point Rational)) at actual
  exact actual.trans (by rewrite [ray_horizontal_zero, matrix_mixed_zero]; ring1)

/-- The same original source preparation reads the actual initial imaginary value of this bottom polynomial curve. -/
private theorem initial_imaginary : (coordinates 1).eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 1 :=
  congrArg Point.y ((Mesh.initial_source 0).trans (source_tangent 1 0))

/-- A retained positive squared floor excludes zero of the SAME original coordinate pair. -/
private theorem pair_nonzero (floor horizontal vertical : Rational) (positive : 0 < floor)
    (lower : floor ≤ horizontal ^ 2 + vertical ^ 2) : (⟨horizontal, vertical⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have actual := congrArg (fun value : Pair Rational 1 => value.re ^ 2 + value.im ^ 2) zero
  change horizontal ^ 2 + vertical ^ 2 = (0 : Rational) ^ 2 + 0 ^ 2 at actual
  exact (positive.trans_le lower).ne' (actual.trans (by ring1))

/-- Whole vertical-ray polynomial values give actual zero turning through the original finite signed jet law. -/
private theorem ray_turning_zero (edge : PolynomialEdge) (realZero : ∀ time, edge.realPart.eval time = 0)
    (initial : edge.imagPart.eval 0 = 1) (time : Rational) (nonzero : Path.value edge 1 time ≠ 0) :
    Path.turning edge edge.derivatives 1 time = 0 := by
  have cross (amount : Rational) (_lower : 0 < amount) (_upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount) (Path.value edge 1 amount) =
        Pair.scale (edge.imagPart.eval amount) (Path.value edge 1 (0 + 0 * amount)) := by
    rewrite [DensePolynomial.eval_constant, show (0 : Rational) + 0 * amount = 0 by ring1]
    apply Pair.ext
    · change 1 * edge.realPart.eval amount = edge.imagPart.eval amount * edge.realPart.eval 0
      rewrite [realZero amount, realZero 0]
      ring1
    · change 1 * edge.imagPart.eval amount = edge.imagPart.eval amount * edge.imagPart.eval 0
      rewrite [initial]
      ring1
  have sourceNonzero : Path.value edge 1 (0 + 0 * time) ≠ 0 := by
    intro zero
    have actual := congrArg Pair.im zero
    change edge.imagPart.eval (0 + 0 * time) = 0 at actual
    rewrite [show (0 : Rational) + 0 * time = 0 by ring1, initial] at actual
    exact (by decide : (1 : Rational) ≠ 0) actual
  have factorNonzero : edge.imagPart.eval time ≠ 0 := by
    intro zero
    apply nonzero
    apply Pair.ext
    · exact realZero time
    · exact zero
  have actual := Path.turning_affine_of_cross_scaled_values edge edge edge.imagPart (DensePolynomial.constant 1)
    _ _ rfl rfl 1 (by decide) 0 0 0 1 (by decide) cross time sourceNonzero nonzero factorNonzero
    (by rewrite [DensePolynomial.eval_constant]; decide)
  exact actual.trans (by ring1)

/-- The actual original horizontal first jets read those same retained coordinate-table partials. -/
private theorem first_horizontal (time : Rational) (axis : Fin 2) :
    ((first.get 0).get axis).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      ((coordinates axis).derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  rewrite [first_equations 0 axis]
  rcases (by decide : ∀ axis : Fin 2, axis = 0 ∨ axis = 1) axis with rfl | rfl
  · rewrite [Point.environment_zero]
    dsimp only [image]
    exact RationalFunction.derivative_eval_ofPolynomial _ _ _
  · rewrite [Point.environment_one]
    dsimp only [image]
    exact RationalFunction.derivative_eval_ofPolynomial _ _ _

/-- The genuine same form, finite image floor and whole polynomial/jet geometry give the bottom coefficient zero. -/
private theorem form_zero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (forms.get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 := by
  let edge : PolynomialEdge := ⟨Dense.toDense (Sparse.horizontal 0 (coordinates 0)),
    Dense.toDense (Sparse.horizontal 0 (coordinates 1)), 0, 1⟩
  have position := horizontal_position (coordinates 0) (coordinates 1) edge rfl time
  have realZero (amount : Rational) : edge.realPart.eval amount = 0 :=
    (horizontal_value (coordinates 0) amount).trans (horizontal_zero amount)
  have initial : edge.imagPart.eval 0 = 1 := (horizontal_value (coordinates 1) 0).trans initial_imaginary
  have inside : Box.unit.Contains (⟨time, 0⟩ : Canonical) :=
    ⟨lower, upper, (show (0 : Rational) ≤ 0 by decide), (show (0 : Rational) ≤ 1 by decide)⟩
  have nonzero : Path.value edge 1 time ≠ 0 := by
    intro zero
    exact pair_nonzero Mesh.floor _ _ floor_positive (nonzero_floor.2 _ inside)
      (position.symm.trans zero)
  have turning := (horizontal_turning (coordinates 0) (coordinates 1) edge rfl time).symm.trans
    (ray_turning_zero edge realZero initial time nonzero)
  have form := FrameChange.formOfFirst_eval image first first_equations norm (⟨time, 0⟩ : Point Rational)
    (image_defined _) (norm_defined _) (norm_nonzero _ inside) 0
  rewrite [← form_original 0, first_horizontal time 0, first_horizontal time 1, norm_value] at form
  dsimp only [image, RationalMap.eval] at form
  rewrite [RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial] at form
  exact form.trans ((congrArg (fun denominator : Rational =>
    ((coordinates 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) *
      ((coordinates 1).derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) -
    (coordinates 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) *
      ((coordinates 0).derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))) / denominator)
    (by ring1)).trans turning)

/-- The saved increasing bottom source retains its true zero coefficient on the whole original unit parameter. -/
public theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.bottomCoefficient Box.unit (forms.get 0) time = (0 : Canonical) := by
  have scalar := form_zero time lower upper
  dsimp only [Box.bottomCoefficient, Box.unit]
  rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
  change (⟨((1 : Rational) - 0) * (forms.get 0).eval
    (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) = 0
  rewrite [scalar]
  apply Basic.ext <;> change (0 : Rational) = 0 <;> rfl

/-- Genuine whole polynomial ray geometry admits the SAME saved bottom source programme to actual zero. -/
public theorem admitted : (Horizontal.sources.get 0).program.Admits (fun _ => (0 : Canonical)) :=
  Horizontal.bottom_admitted.congr (fun time lower upper => coefficient time lower upper)

end Coframe.North.Angular.Source.Bottom

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
