module

import Purelib.Data.Nat.Order
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian

import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Polynomial.Multivariate.Evaluation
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

namespace Coframe

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Point.Vector (transform scale)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling

/-- Retain the actual original varying source metric and signed local-density expression as the coframe parents. -/
@[expose] public def expressions := DeterminantFactor.frameExpressions sourceMetric sourceDensity

/-- Construct only the absent first-row common clearing from those same original metric entries. -/
@[expose] public def first : Source (Matrix.RationalFunctions.row expressions false) :=
  Source.ofCoordinates (Matrix.RationalFunctions.row expressions false)

/-- Construct only the absent final-row common clearing, retaining the genuine zero and old signed density. -/
@[expose] public def last : Source (Matrix.RationalFunctions.row expressions true) :=
  Source.ofCoordinates (Matrix.RationalFunctions.row expressions true)

/-- Retain the common denominator and all four polynomial entries once, outside any occurrence callback. -/
@[expose] public def retained := Matrix.RationalFunctions.squareCoefficients expressions first last

/-- The actual cached local parameter map and frame identify the same polynomial coframe without a global factor. -/
private theorem frame_original :
    0 < retained.1.eval (Point.environment point) ^ 2 ∧
      Matrix.map (fun table => table.eval (Point.environment point)) retained.2 =
        Matrix.scalarScale (retained.1.eval (Point.environment point) ^ 2) frame.map.matrix :=
  localFactor.frame_square_matrix first last data inside densityReading rfl frame

/-- The original first physical source ray retains its actual old frame action with the genuine positive clearing. -/
private theorem first_ray :
    0 < retained.1.eval (Point.environment point) ^ 2 ∧
      transform (Matrix.map (fun table => table.eval (Point.environment point)) retained.2)
          (sourceVelocities.get 0) =
        scale (retained.1.eval (Point.environment point) ^ 2)
          (transform frame.map.matrix (sourceVelocities.get 0)) :=
  localFactor.frame_square_action first last data inside densityReading rfl frame (sourceVelocities.get 0)

/-- The original field's actual polynomial presentations give every retained coframe denominator domain. -/
public theorem defined (position : Point Rational) :
    Matrix.RationalFunctions.Defined expressions (Point.environment position) := by
  refine ⟨?_, ?_, RationalFunction.defined_constant _ _, ?_⟩
  · change sourceMetric.xx.Defined (Point.environment position)
    rewrite [source_first]
    exact RationalFunction.defined_ofPolynomial _ _
  · change sourceMetric.xy.Defined (Point.environment position)
    rewrite [source_mixed]
    exact RationalFunction.defined_ofPolynomial _ _
  · change sourceDensity.Defined (Point.environment position)
    rewrite [source_density]
    exact RationalFunction.defined_ofPolynomial _ _

/-- Every exact original coefficient point retains its same positive denominator-square clearing. -/
public theorem matrix_value (position : Point Rational) :
    0 < retained.1.eval (Point.environment position) ^ 2 ∧
      Matrix.map (fun table => table.eval (Point.environment position)) retained.2 =
        Matrix.scalarScale (retained.1.eval (Point.environment position) ^ 2)
          (Matrix.RationalFunctions.eval (Point.environment position) expressions) :=
  ⟨Arithmetic.exact_rational_sq_pos (Matrix.RationalFunctions.squareCoefficients_denominator_ne_zero
      expressions first last (Point.environment position) (defined position)),
    Matrix.RationalFunctions.squareCoefficients_value expressions first last
      (Point.environment position) (defined position)⟩

/-- Read the last original source-side endpoint without replacing its retained occurrence. -/
private def lastPoint : Point Rational :=
  ⟨(Jacobian.finishes.get 1).re, (Jacobian.finishes.get 1).im⟩

/-- The actual mixed coefficient at the same original last corner is strictly positive. -/
private theorem mixed_positive : 0 < sourceMetric.xy.eval (Point.environment lastPoint) := by
  have reading : sourceMetric.xy.eval (Point.environment lastPoint) = 8 := by
    rewrite [source_mixed, RationalFunction.eval_ofPolynomial]
    decide
  exact (show (0 : Rational) < 8 by decide).trans_eq reading.symm

/-- The cleared coframe preserves the actual nonzero off-diagonal reading of the original varying metric. -/
private theorem mixed_retained :
    0 < (Matrix.map (fun table => table.eval (Point.environment lastPoint)) retained.2).b := by
  have actual := matrix_value lastPoint
  rewrite [actual.2]
  exact Arithmetic.mul_pos_direct actual.1 mixed_positive

/-- Retain polynomial coordinates of the same original first physical source ray. -/
@[expose] public def ray : Point (Sparse Rational 2) :=
  ⟨Sparse.constant (sourceVelocities.get 0).x, Sparse.constant (sourceVelocities.get 0).y⟩

/-- Construct only the missing identity-to-cleared-coframe interpolation coordinates at their actual two parameters. -/
public def coordinates := Grid.Matrix.coefficients retained.2 ray

/-- The original coefficient factory reads its exact identity interpolation, rather than a map Jacobian. -/
private theorem coordinates_original : Grid.Matrix.Realization retained.2 ray coordinates :=
  Grid.Matrix.coefficients_value retained.2 ray

/-- The same local frame, differential and density getters remain the original cache owners used by every reading. -/
private theorem owner_original :
    frame.quadrance = data.form.matrix.a ∧ parameterMap.factor = densityReading :=
  ⟨frame_quadrance, factor_reading⟩


end Coframe

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
