module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSourcesTangent

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.VertexMetric

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Multivariate.Evaluation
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

namespace Coframe.Triangle.Angular.CornerSources

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)
open Jacobian.Boundary
open Jacobian.Boundary.PhysicalSources.Relative

/-- The same actual corner angular rate reads its original local frame and genuine native field derivative. -/
private theorem frame_turning (position : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole (codes.get position)).edges 1)
        ((whole (codes.get position)).edges 1).derivatives 1 time =
      let frame := Corners.frames.get (VertexMetric.slots.get position)
      let value := transform frame.map.matrix (inputRay (codes.get position) time)
      let derivative := transform frame.map.matrix
        (displacement (sourceRay position) (sourceRay (Corner.nextPosition position)))
      Differential.eta (⟨value.x, value.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ := by
  let frame := Corners.frames.get (VertexMetric.slots.get position)
  let value := transform frame.map.matrix (inputRay (codes.get position) time)
  let derivative := transform frame.map.matrix
    (displacement (sourceRay position) (sourceRay (Corner.nextPosition position)))
  let original : Pair Rational 1 := ⟨value.x, value.y⟩
  let tangent : Pair Rational 1 := ⟨derivative.x, derivative.y⟩
  have nonzero : original ≠ 0 := by
    have mapped := transform_nonzero frame.map _ (ray_nonzero position time lower upper)
    intro zero
    exact mapped (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have scalar := Differential.scale_radial (by decide : (0 : Rational) < 1) original tangent nonzero
    (VertexMetric.clearing position) 0 (VertexMetric.matrix_original position).1.ne'
  have radial : Pair.scale (VertexMetric.clearing position) tangent + Pair.scale 0 original =
      Pair.scale (VertexMetric.clearing position) tangent := by
    apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
  rewrite [radial] at scalar
  change Differential.eta _ _ = _
  rewrite [frame_value, frame_tangent]
  exact scalar

/-- The actual native corner coefficient is the covariant field turning at its genuine stationary vertex.

The base velocity is zero because the original corner point path is
stationary. The native ray field remains nonzero and its derivative is
the actual endpoint difference. The original metric, first bank, local
density, frame and connection are retained; the metric need not be constant.
-/
private theorem intrinsic_coefficient (position : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole (codes.get position)).edges 1)
        ((whole (codes.get position)).edges 1).derivatives 1 time =
      Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        (Corners.vertex (VertexMetric.slots.get position)) ⟨0, 0⟩
        (inputRay (codes.get position) time)
        (displacement (sourceRay position) (sourceRay (Corner.nextPosition position))) := by
  let side := VertexMetric.slots.get position
  let data := Corners.data.get side
  let frame := Corners.frames.get side
  let change := localFactor.parameterMap data (source_domain side 1 (by decide) (by decide))
  let connection : Connection data := Eq.mpr
    (congrArg (fun actual => Connection actual) (Corners.data_original side))
    (unitSourceConnection side 1 (by decide) (by decide))
  have retained : data.expressions = partials :=
    (congrArg (fun actual => actual.expressions) (Corners.data_original side)).trans rfl
  let value := inputRay (codes.get position) time
  let derivative := displacement (sourceRay position) (sourceRay (Corner.nextPosition position))
  have zeroAlong : connection.along ⟨0, 0⟩ = (⟨0, 0, 0, 0⟩ : Matrix Rational) := by
    apply Matrix.ext <;> dsimp only [Connection.along, Matrix.add, Matrix.scalarScale] <;> ring1
  have zeroFirst : data.firstVariation ⟨0, 0⟩ = (⟨0, 0, 0, 0⟩ : Matrix Rational) := by
    apply Matrix.ext <;> dsimp only [Field.Differential.firstVariation, Matrix.add, Matrix.scalarScale] <;> ring1
  have zeroVariation : Connection.Frame.variation connection frame ⟨0, 0⟩ =
      (⟨0, 0, 0, 0⟩ : Matrix Rational) := by
    dsimp only [Connection.Frame.variation]
    rewrite [zeroFirst, zeroAlong]
    apply Matrix.ext <;> dsimp only [Matrix.trace]
    ring1
  have covariant : connection.covariantDerivative ⟨0, 0⟩ value derivative = derivative := by
    dsimp only [Connection.covariantDerivative]
    rewrite [zeroAlong]
    apply Point.ext <;> dsimp only <;> ring1
  have rate := Connection.Frame.turning connection change frame ⟨0, 0⟩ value derivative
    (ray_nonzero position time lower upper)
  dsimp only at rate
  have tangentOriginal :
      (⟨(transform (Connection.Frame.variation connection frame ⟨0, 0⟩) value).x +
          (transform frame.map.matrix derivative).x,
        (transform (Connection.Frame.variation connection frame ⟨0, 0⟩) value).y +
          (transform frame.map.matrix derivative).y⟩ : Pair Rational 1) =
      ⟨(transform frame.map.matrix derivative).x, (transform frame.map.matrix derivative).y⟩ := by
    rewrite [zeroVariation]
    apply Pair.ext <;> dsimp only [transform] <;> ring1
  rewrite [tangentOriginal] at rate
  have rightOriginal :
      (frame.map.matrix.d / data.form.quadrance value) *
          Point.Determinant.positionDeterminant value
            (connection.covariantDerivative ⟨0, 0⟩ value derivative) -
        (frame.map.matrix.d / data.form.matrix.a) * (connection.along ⟨0, 0⟩).c =
      (frame.map.matrix.d / data.form.quadrance value) *
        Point.Determinant.positionDeterminant value derivative := by
    rewrite [zeroAlong, covariant]
    ring1
  have densityOriginal : frame.map.matrix.d = sourceDensity.eval (Point.environment (Corners.vertex side)) :=
    (congrArg Matrix.d frame.first_axis_matrix).trans
      (localFactor.parameterMap_factor data (source_domain side 1 (by decide) (by decide)))
  have intrinsic : Connection.Geodesic.value localFactor.factorization connection ⟨0, 0⟩ value derivative =
      (frame.map.matrix.d / data.form.quadrance value) *
        Point.Determinant.positionDeterminant value derivative := by
    dsimp only [Connection.Geodesic.value]
    rewrite [covariant, ← densityOriginal]
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have expression := Connection.Geodesic.expressionValue_eq localFactor.factorization sourceConnection retained
    connection ⟨0, 0⟩ value derivative
  exact (frame_turning position time lower upper).trans
    (rate.trans (rightOriginal.trans (intrinsic.symm.trans expression.symm)))

/-- Each original corner programme admits intrinsic turning of its same native field in the actual vertex metric. -/
public theorem intrinsic_admitted (position : Fin 3) : (program position).Admits (fun time =>
    (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
      (Corners.vertex (VertexMetric.slots.get position)) ⟨0, 0⟩ (inputRay (codes.get position) time)
      (displacement (sourceRay position) (sourceRay (Corner.nextPosition position))), 0⟩ : Canonical)) := by
  apply (admitted position).congr
  intro time lower upper
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (intrinsic_coefficient position time lower upper)

end Coframe.Triangle.Angular.CornerSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
