module

public import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Common scaling in an original Gram metric

The scalar identity matrix acts on the actual original vectors. Pairing,
quadrance and corner pairs scale by the square of that same scalar; the
original Gram form and its retained quadratic parameter remain unchanged.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Algebra.Quadratic (Pair)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {K : Type*} [ExplicitField K]

/-- Common scalar-identity action multiplies the original metric pairing by its scalar square. -/
theorem pairing_scaled (form : Gram K) (factor : K) (left right : Point K) :
    form.pairing (transform (Matrix2.scalarScale factor Matrix2.identity) left)
      (transform (Matrix2.scalarScale factor Matrix2.identity) right) =
        factor * factor * form.pairing left right := by
  unfold pairing transform Matrix2.scalarScale Matrix2.identity
  ring1

/-- Common scalar-identity action multiplies the original quadrance by the same scalar square. -/
theorem quadrance_scaled (form : Gram K) (factor : K) (vector : Point K) :
    form.quadrance (transform (Matrix2.scalarScale factor Matrix2.identity) vector) =
      factor * factor * form.quadrance vector := form.pairing_scaled factor vector vector

/-- Common scalar-identity action scales both original corner-pair coordinates by the same scalar square. -/
theorem turn_scaled (form : Gram K) (factor : K) (left right : Point K) :
    form.turn (transform (Matrix2.scalarScale factor Matrix2.identity) left)
      (transform (Matrix2.scalarScale factor Matrix2.identity) right) =
        Pair.scale (factor * factor) (form.turn left right) := by
  apply Pair.ext
  · exact form.pairing_scaled factor left right
  · unfold turn transform Matrix2.scalarScale Matrix2.identity Pair.scale Point.Determinant.positionDeterminant
    ring1

end Purelib.Geometry.Plane.Metric.Gram
