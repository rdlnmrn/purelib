module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSourcesMetric

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.VertexMetric

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial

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

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Topology.Surface.Triangulation (Corner)
open Jacobian.Boundary
open Jacobian.Boundary.PhysicalSources.Relative

/-- The same original corner contraction has zero true formal variation in its ray parameter. -/
private theorem point_partial (position : Fin 3) (axis : Fin 2) (environment : Fin 2 → Rational) :
    ((Point.environment (pointMaps (codes.get position)) axis).derivative 1).eval environment = 0 := by
  have ordered : order.get (codes.get position) = (true, position) := by
    refine Fin.cases rfl (fun next => Fin.cases rfl
      (fun last => Fin.cases rfl (fun empty => Fin.elim0 empty) last) next) position
  have repeated : firstVertex (codes.get position) = lastVertex (codes.get position) := by
    dsimp only [firstVertex, lastVertex]
    rewrite [ordered]
    rfl
  rewrite [pointMaps_original, repeated, RationalMap.Contraction.map_coordinate]
  dsimp only
  rewrite [RationalFunction.derivative_eval_ofPolynomial]
  have atom : ((Sparse.atom (0 : Fin 2) : Sparse Rational 2).derivative 1).eval environment = 0 := by
    have actual := (RationalFunction.derivative_eval_ofPolynomial (1 : Fin 2) environment
      (Sparse.atom (0 : Fin 2))).symm.trans (RationalFunction.derivative_eval_coordinate environment 0 1)
    exact actual.trans (ite_eq_right (by decide : (0 : Fin 2) ≠ 1))
  simp only [-eq_self, -iff_self, Sparse.eval_partial_add, Sparse.eval_partial_mul,
    Sparse.eval_partial_sub, Sparse.eval_partial_constant, atom, Sparse.eval_constant]
  ring1

/-- The actual two original point-coordinate partials give the genuine stationary native base velocity. -/
private theorem base_tangent (position : Fin 3) (time : Rational) :
    (⟨((pointMaps (codes.get position)).x.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)),
      ((pointMaps (codes.get position)).y.derivative 1).eval
        (Point.environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) = ⟨0, 0⟩ :=
  Point.ext (point_partial position 0 _) (point_partial position 1 _)

/-- The same old programme has intrinsic corner meaning using its actual original point and field first jets.

The formal point-map jet proves zero base velocity. The nonzero native
ray field and its genuine endpoint difference remain distinct from that
base tangent; no curve-only geodesic identification or constant metric is
introduced. The programme and complete observation remain original.
-/
private theorem intrinsic_admitted_of_point_jet (position : Fin 3) : (program position).Admits (fun time =>
    (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
      (Corners.vertex (VertexMetric.slots.get position))
      ⟨((pointMaps (codes.get position)).x.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)),
        ((pointMaps (codes.get position)).y.derivative 1).eval
          (Point.environment (⟨1, time⟩ : Point Rational))⟩
      (inputRay (codes.get position) time)
      (displacement (sourceRay position) (sourceRay (Corner.nextPosition position))), 0⟩ : Canonical)) := by
  apply (intrinsic_admitted position).congr
  intro time _lower _upper
  rewrite [base_tangent]
  rfl

end Coframe.Triangle.Angular.CornerSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
