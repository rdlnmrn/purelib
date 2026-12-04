module

public import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Rational inverse coordinates of a spatial Gram chart -/

namespace Purelib.Geometry.Space.Face.Chart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {first second : Vector3 Rational}

/-- Read the original two affine coordinates by solving the retained Gram system.

The right-hand side consists of the two spatial pairings with the original
edges. The resulting coefficients are rational even for a nonsquare Gram
determinant. For a displacement outside the face plane they give its
projection coordinates.
-/
public def inverseCoordinates (chart : Chart first second) (displacement : Vector3 Rational) :
    Point Rational :=
  Point.Vector.transform chart.form.inverse
    ⟨Vector3.dot first displacement, Vector3.dot second displacement⟩

/-- The inverse Gram readback recovers both coordinates of an original spatial combination. -/
public theorem inverseCoordinates_coordinates (chart : Chart first second) (point : Point Rational) :
    chart.inverseCoordinates (coordinates first second point) = point := by
  have pairings :
      (⟨Vector3.dot first (coordinates first second point),
        Vector3.dot second (coordinates first second point)⟩ : Point Rational) =
        Point.Vector.transform chart.form.matrix point := by
    rewrite [chart.form_eq]
    apply Point.ext
    all_goals
      simp only [-eq_self, -iff_self, coordinates, Vector3.dot_add_right, Vector3.dot_scale_right, gram,
        Gram.ofCoefficients, Gram.ofMatrix, Vector3.quadrance, Point.Vector.transform]
      try rewrite [Vector3.dot_comm second first]
      ring1
  unfold inverseCoordinates
  rewrite [pairings, ← Point.Vector.transform_mul,
    Gram.inverse_mul chart.form chart.positive.2.ne']
  exact Point.Vector.transform_identity point

end Purelib.Geometry.Space.Face.Chart
