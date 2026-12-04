module

public import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Reflection of original Gram charts

The fixed rational reflection changes the second coordinate's sign. The
reflected Gram form retains the original determinant cache and negates its
off-diagonal entries. Pairing is preserved and orientation is reversed.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Reflection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- The original invertible rational matrix reflecting the second coordinate. -/
@[expose] def map : Matrix2.Invertible Rational := ⟨⟨1, 0, 0, -1⟩, by decide⟩

/-- The actual reflected coordinates retain the first coordinate and negate the second. -/
theorem coordinates (point : Point Rational) : transform map.matrix point = ⟨point.x, -point.y⟩ := by
  apply Point.ext <;> unfold transform map <;> ring1

/-- Applying the same original chart reflection twice recovers every original point. -/
theorem involution (point : Point Rational) : transform map.matrix (transform map.matrix point) = point := by
  rewrite [coordinates, coordinates]
  apply Point.ext
  · rfl
  · exact neg_neg point.y

/-- The original chart reflection negates the oriented determinant of its two actual vectors. -/
theorem determinant (left right : Point Rational) :
    positionDeterminant (transform map.matrix left) (transform map.matrix right) =
      -positionDeterminant left right := by
  rewrite [coordinates, coordinates]
  unfold positionDeterminant
  ring1

end Purelib.Geometry.Plane.Metric.Reflection

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Reflect the original chart's metric while retaining its exact determinant cache. -/
@[expose] def reflected (form : Gram Rational) : Gram Rational :=
  { matrix := ⟨form.matrix.a, -form.matrix.b, -form.matrix.c, form.matrix.d⟩
    symmetric := congrArg Neg.neg form.symmetric
    determinant := form.determinant
    determinant_eq := by
      rewrite [form.determinant_eq]
      unfold Matrix2.determinant
      ring1 }

/-- Chart reflection retains the original Gram determinant literally. -/
theorem reflected_determinant (form : Gram Rational) : form.reflected.determinant = form.determinant := rfl

/-- Both original positive principal minors remain positive in the reflected chart. -/
theorem reflected_positive (form : Gram Rational) (positive : form.Positive) : form.reflected.Positive := positive

/-- The reflected metric reads the same pairing on the actual reflected original vectors. -/
theorem reflected_pairing (form : Gram Rational) (left right : Point Rational) :
    form.reflected.pairing (transform Reflection.map.matrix left) (transform Reflection.map.matrix right) =
      form.pairing left right := by
  rewrite [Reflection.coordinates, Reflection.coordinates]
  unfold pairing reflected
  ring1

/-- The reflected original vector has exactly the same quadrance in the reflected metric. -/
theorem reflected_quadrance (form : Gram Rational) (vector : Point Rational) :
    form.reflected.quadrance (transform Reflection.map.matrix vector) = form.quadrance vector :=
  form.reflected_pairing vector vector

/-- Reversing chart orientation conjugates the actual corner pair, with the same retained Gram parameter. -/
theorem reflected_turn (form : Gram Rational) (left right : Point Rational) :
    form.reflected.turn (transform Reflection.map.matrix left) (transform Reflection.map.matrix right) =
      (form.turn left right).conjugate :=
  Purelib.Algebra.Quadratic.Pair.ext (form.reflected_pairing left right) (Reflection.determinant left right)

/-- Reversing chart orientation and exchanging its original vectors preserve the complete actual corner pair. -/
theorem reflected_turn_reverse (form : Gram Rational) (left right : Point Rational) :
    form.reflected.turn (transform Reflection.map.matrix right) (transform Reflection.map.matrix left) =
      form.turn left right := by
  rewrite [form.reflected_turn, form.turn_reverse]
  apply Purelib.Algebra.Quadratic.Pair.ext
  · rfl
  · exact neg_neg _

end Purelib.Geometry.Plane.Metric.Gram
