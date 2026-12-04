module

public import Purelib.Geometry.Space.Polytope.Preparation
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
import Purelib.Geometry.Plane.Metric.Curvature.Constant
import Purelib.Geometry.Plane.Metric.Connection.Constant
public import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Flat intrinsic metrics and straight intrinsic seams -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount facetCount : Nat} {body : Description vertexCount facetCount}

namespace TriangulatedBoundary

/-- The constant intrinsic rational coefficient field of the actual original spatial triangle. -/
@[expose] public def faceMetric (saved : TriangulatedBoundary body) (face : Fin body.entries.length) : Field :=
  Field.constant (Spatial.inputs saved.charts face).form

/-- The actual original spatial metric is positive at every point of its affine coordinate plane. -/
public theorem faceMetric_admitted (saved : TriangulatedBoundary body)
    (face : Fin body.entries.length) (point : Point Rational) :
    (saved.faceMetric face).Admitted point :=
  Field.constant_admitted _ (saved.realization.face face).positive point

/-- The original constant face field, its coefficient partials and their original connection expressions. -/
@[expose] public def faceExpressions (saved : TriangulatedBoundary body) (face : Fin body.entries.length) :
    Connection.Expressions (saved.faceMetric face) (Field.Expressions.ofMetric (saved.faceMetric face)) :=
  Connection.Expressions.ofPartials (Field.Expressions.ofMetric (saved.faceMetric face))

/-- Evaluate the actual original intrinsic face metric and connection along with their curvature. -/
@[expose] public def faceValues (saved : TriangulatedBoundary body) (face : Fin body.entries.length)
    (point : Point Rational) :
    Curvature.Values (saved.faceExpressions face) point (saved.faceMetric_admitted face point) :=
  Curvature.Values.ofExpressions (saved.faceExpressions face) point (saved.faceMetric_admitted face point)

/-- The actual outgoing affine side has its original coordinate vector as its constant velocity. -/
@[expose] public def sideVelocity (saved : TriangulatedBoundary body) (face : Fin body.entries.length)
    (side : Fin 3) : Point Rational :=
  (saved.realization.face face).triangle.edgeVectorAt side

/-- The smooth Gaussian curvature of each actual original spatial triangle vanishes identically. -/
public theorem faceValues_gaussian (saved : TriangulatedBoundary body) (face : Fin body.entries.length)
    (point : Point Rational) : (saved.faceValues face point).curvature.gaussian = 0 :=
  (saved.faceValues face point).constant_gaussian

/-- The original smooth intrinsic turning coefficient vanishes on each affine side of a flat face.

Both sides of a sewn seam occur among these actual original affine sides;
the connection is the one derived from the original Gram metric. The
constant velocity of each affine side has ordinary derivative zero.
-/
public theorem side_covariantTurning (saved : TriangulatedBoundary body) (face : Fin body.entries.length)
    (side : Fin 3) (point : Point Rational) :
    Connection.Geodesic.covariantTurning (saved.faceValues face point).connection
      (saved.sideVelocity face side) (saved.sideVelocity face side) ⟨0, 0⟩ = 0 := by
  unfold Connection.Geodesic.covariantTurning
  have ordinary : (saved.faceValues face point).connection.covariantDerivative
      (saved.sideVelocity face side) (saved.sideVelocity face side) ⟨0, 0⟩ = ⟨0, 0⟩ :=
    Connection.Constant.covariantDerivative (form := (Spatial.inputs saved.charts face).form)
      (saved.faceValues face point).connection _ _ _
  rw [ordinary]
  have zero : (saved.sideVelocity face side).x * 0 - 0 * (saved.sideVelocity face side).y = 0 := by
    ring1
  exact congrArg (fun numerator => numerator /
    (saved.faceValues face point).data.form.quadrance (saved.sideVelocity face side)) zero |>.trans
      (Purelib.Data.Rat.Fraction.Field.zero_div_direct _)

end TriangulatedBoundary

namespace Prepared

/-- The convex preparation reads its original constant spatial face field. -/
@[expose] public def faceMetric (saved : Prepared body) (face : Fin body.entries.length) : Field :=
  saved.triangulated.faceMetric face

/-- The original spatial face field is admitted on its affine coordinate plane. -/
public theorem faceMetric_admitted (saved : Prepared body) (face : Fin body.entries.length)
    (point : Point Rational) : (saved.faceMetric face).Admitted point :=
  saved.triangulated.faceMetric_admitted face point

/-- The constant spatial face has its original coefficient and connection expressions. -/
@[expose] public def faceExpressions (saved : Prepared body) (face : Fin body.entries.length) :
    Connection.Expressions (saved.faceMetric face) (Field.Expressions.ofMetric (saved.faceMetric face)) :=
  saved.triangulated.faceExpressions face

/-- Read the original spatial metric, connection and curvature at an affine face coordinate. -/
@[expose] public def faceValues (saved : Prepared body) (face : Fin body.entries.length) (point : Point Rational) :
    Curvature.Values (saved.faceExpressions face) point (saved.faceMetric_admitted face point) :=
  saved.triangulated.faceValues face point

/-- Read the actual original affine side velocity in the spatial face chart. -/
@[expose] public def sideVelocity (saved : Prepared body) (face : Fin body.entries.length)
    (side : Fin 3) : Point Rational :=
  saved.triangulated.sideVelocity face side

/-- The original constant face metric has zero Gaussian curvature. -/
public theorem faceValues_gaussian (saved : Prepared body) (face : Fin body.entries.length)
    (point : Point Rational) : (saved.faceValues face point).curvature.gaussian = 0 :=
  saved.triangulated.faceValues_gaussian face point

/-- The actual original affine side has zero intrinsic geodesic turning coefficient. -/
public theorem side_covariantTurning (saved : Prepared body) (face : Fin body.entries.length)
    (side : Fin 3) (point : Point Rational) :
    Connection.Geodesic.covariantTurning (saved.faceValues face point).connection
      (saved.sideVelocity face side) (saved.sideVelocity face side) ⟨0, 0⟩ = 0 :=
  saved.triangulated.side_covariantTurning face side point

end Prepared

end Purelib.Geometry.Space.Polytope
