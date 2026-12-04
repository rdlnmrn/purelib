module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Surfaces.Triangulation.Face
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

namespace Jacobian.Boundary.SurfaceReference.Triangle

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

attribute [local irreducible] corners slopeExpressions

/-- The same retained corner result is the general matrix action along its original point and ray maps.

The actual source Jacobian, radial contraction and interpolated native
rays remain original owners. Their genuine quotient domains and the
corner's original factory identity derive the whole matrix reading,
including zero source positions, without a scan or turn premise.
-/
private theorem corner_matrix_action (position : Fin 3) (parameters : Canonical) :
    (corners.get position).result.eval (⟨parameters.re, parameters.im⟩ : Point Rational) =
      transform (Matrix2.RationalFunctions.eval
        (Point.environment ((corners.get position).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)))
        slopeExpressions.jacobian)
        ((corners.get position).vectors.eval (⟨parameters.re, parameters.im⟩ : Point Rational)) := by
  let retained := corners.get position
  let input : Point Rational := ⟨parameters.re, parameters.im⟩
  have pointsDefined : retained.points.Defined input := by
    rewrite [retained.points_original]
    exact RationalMap.Contraction.defined _ _ _ input
  have vectorsDefined : retained.vectors.Defined input := by
    rewrite [retained.vectors_original]
    exact RationalMap.Contraction.rays_defined _ _ input
  have matrixDefined := slopeExpressions.jacobian_defined (retained.points.eval input)
    (slope_defined (⟨(retained.points.eval input).x, (retained.points.eval input).y⟩ : Canonical))
  have domains := Matrix2.RationalFunctions.defined_compose slopeExpressions.jacobian
    (Point.environment retained.points) (Point.environment input) (Point.environment (retained.points.eval input))
    (retained.points.coordinate_defined input pointsDefined)
    (fun index => (retained.points.coordinate_eval input index).symm)
    matrixDefined
  have reading := Matrix2.RationalFunctions.eval_compose slopeExpressions.jacobian
    (Point.environment retained.points) (Point.environment input) (Point.environment (retained.points.eval input))
    (retained.points.coordinate_defined input pointsDefined)
    (fun index => (retained.points.coordinate_eval input index).symm)
    matrixDefined
  have action := RationalMap.matrixAction_eval
    (Matrix2.map (fun coefficient => coefficient.compose (Point.environment retained.points)) slopeExpressions.jacobian)
    retained.vectors input domains vectorsDefined
  have original := retained.result_original.trans
    (slopeExpressions.tangentAlong_matrixAction retained.points retained.vectors)
  change retained.result.eval input = _
  exact (congrArg (fun map : RationalMap => map.eval input) original).trans
    (action.trans (congrArg (fun matrix : Matrix2 Rational => transform matrix (retained.vectors.eval input)) reading))

end

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
