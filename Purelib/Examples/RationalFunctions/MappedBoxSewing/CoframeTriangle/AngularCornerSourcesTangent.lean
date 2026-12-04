module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.VertexMetric

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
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
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)
open Jacobian.Boundary
open Jacobian.Boundary.PhysicalSources.Relative

/-- The same original corner field reads the actual affine interpolation of its consecutive native rays. -/
private theorem ray_value (position : Fin 3) (time : Rational) :
    inputRay (codes.get position) time =
      (⟨(sourceRay position).x + time * ((sourceRay (Corner.nextPosition position)).x - (sourceRay position).x),
        (sourceRay position).y + time * ((sourceRay (Corner.nextPosition position)).y -
          (sourceRay position).y)⟩ : Point Rational) := by
  have ordered : order.get (codes.get position) = (true, position) := by
    refine Fin.cases rfl (fun next => Fin.cases rfl
      (fun last => Fin.cases rfl (fun empty => Fin.elim0 empty) last) next) position
  dsimp only [inputRay]
  rewrite [ordered]
  apply Point.ext
  all_goals change (1 - time) * _ + time * _ = _ + time * (_ - _)
  all_goals ring1

/-- The actual retained terminal coframe edge is the same local frame applied to its original native ray field. -/
public theorem frame_value (position : Fin 3) (time : Rational) :
    Path.value ((whole (codes.get position)).edges 1) 1 time =
      let frame := Corners.frames.get (VertexMetric.slots.get position)
      let image := transform frame.map.matrix (inputRay (codes.get position) time)
      Pair.scale (VertexMetric.clearing position) (⟨image.x, image.y⟩ : Pair Rational 1) := by
  have actual := VertexMetric.value position time
  apply actual.trans
  rewrite [ray_value]
  apply congrArg (Pair.scale (VertexMetric.clearing position))
  apply Pair.ext <;> dsimp only [transform] <;> ring1

/-- The same original derivative table gives the local frame of the genuine native ray difference.

The first jet follows from the retained whole affine value law by finite
polynomial coefficient extensionality. The clearing and local frame are
constant along this genuine stationary-vertex path; the source metric is
not asserted constant on a neighbourhood.
-/
public theorem frame_tangent (position : Fin 3) (time : Rational) :
    PolynomialEdge.tangent ((whole (codes.get position)).edges 1).derivatives 1 time =
      let frame := Corners.frames.get (VertexMetric.slots.get position)
      let derivative := displacement (sourceRay position) (sourceRay (Corner.nextPosition position))
      let image := transform frame.map.matrix derivative
      Pair.scale (VertexMetric.clearing position) (⟨image.x, image.y⟩ : Pair Rational 1) := by
  let frame := Corners.frames.get (VertexMetric.slots.get position)
  let first := transform frame.map.matrix (sourceRay position)
  let last := transform frame.map.matrix (sourceRay (Corner.nextPosition position))
  let firstValue : Pair Rational 1 := Pair.scale (VertexMetric.clearing position) ⟨first.x, first.y⟩
  let lastValue : Pair Rational 1 := Pair.scale (VertexMetric.clearing position) ⟨last.x, last.y⟩
  have affine (amount : Rational) (_after : 0 < amount) (_before : amount < 1) :
      Path.value ((whole (codes.get position)).edges 1) 1 amount =
        (⟨firstValue.re + amount * (lastValue.re - firstValue.re),
          firstValue.im + amount * (lastValue.im - firstValue.im)⟩ : Pair Rational 1) := by
    apply (VertexMetric.value position amount).trans
    apply Pair.ext <;> dsimp only [firstValue, lastValue, first, last, Pair.scale] <;> ring1
  have tangent := ((whole (codes.get position)).edges 1).tangent_of_affine_values _ rfl 1
    firstValue lastValue 0 1 (by decide) affine time
  apply tangent.trans
  apply Pair.ext <;> dsimp only [firstValue, lastValue, first, last, Pair.scale, transform, displacement] <;> ring1

/-- The original independent terminal scan excludes zero for that same native ray field on the whole unit interval. -/
public theorem ray_nonzero (position : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    inputRay (codes.get position) time ≠ (⟨0, 0⟩ : Point Rational) := by
  let retained := whole (codes.get position)
  have nonzero : Path.value (retained.edges 1) 1 time ≠ 0 :=
    Path.value_ne_zero (retained.comparisons.get 1).traversal.cover 1
      ⟨(retained.comparisons.get 1).start_eq.trans_le ((retained.unit 1).1.trans_le lower),
        upper.trans_eq ((retained.unit 1).2.symm.trans (retained.comparisons.get 1).stop_eq.symm)⟩
  intro zero
  have actual := frame_value position time
  rewrite [zero] at actual
  dsimp only at actual
  rewrite [transform_zero] at actual
  apply nonzero
  exact actual.trans (by apply Pair.ext <;> dsimp only [Pair.scale, Pair.zero_re, Pair.zero_im] <;> ring1)

end Coframe.Triangle.Angular.CornerSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
