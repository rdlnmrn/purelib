module
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Tactic.Ring
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Ring.Normalization
public import Purelib.Geometry.Plane.Point.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs

open Purelib.Geometry

/-!
# Divine Proportions, Chapter 9: finite oriented areas

An oriented polygon is represented by a finite `List` of points.  The
denominator-free primitive is twice its signed area; the book's signed area is
obtained by dividing that finite sum by two.  This keeps the cancellation and
characteristic assumptions visible while the core shoelace and
Bretschneider identities remain polynomial.
-/

@[expose] public section

namespace Purelib.Geometry.Plane.Point.Determinant

variable {K : Type*} [Purelib.Algebra.Field.ExplicitField K]

/-- Oriented determinant of two position vectors. -/
def positionDeterminant (first second : Plane.Point K) : K
  :=
  first.x * second.y - second.x * first.y
end Purelib.Geometry.Plane.Point.Determinant

end

public section

namespace Purelib.Geometry.Plane.Point.Determinant

open Purelib.Algebra.Field (ExplicitField)

variable {K : Type*} [ExplicitField K]

/-- An arbitrary linear covector reads a vector in the same original oriented basis.

The identity is polynomial and keeps all three original vectors and both
covector coefficients. No nonzero determinant, metric or division is needed.
-/
theorem linear_basis (first last coefficients vector : Plane.Point K) :
    positionDeterminant first last * (coefficients.x * vector.x + coefficients.y * vector.y) =
      (coefficients.x * first.x + coefficients.y * first.y) * positionDeterminant vector last +
        (coefficients.x * last.x + coefficients.y * last.y) * positionDeterminant first vector := by
  dsimp only [positionDeterminant]
  ring1

end Purelib.Geometry.Plane.Point.Determinant

end

public section

namespace Purelib.Geometry.Plane.Point.Determinant

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Ring

/-- Two original covectors read the signed determinant of the same two vectors.

The reversed covector order corresponds to the two complementary inward
readings. The identity is polynomial; no orientation or nonvanishing
condition is needed.
-/
theorem linear_determinant {K : Type*} [ExplicitField K]
    (first last initial terminal : Plane.Point K) :
    positionDeterminant terminal initial * positionDeterminant first last =
      (initial.x * last.x + initial.y * last.y) *
          (terminal.x * first.x + terminal.y * first.y) -
        (initial.x * first.x + initial.y * first.y) *
          (terminal.x * last.x + terminal.y * last.y) := by
  dsimp only [positionDeterminant]
  ring1

/-- Genuine inward boundary covectors determine the orientation of their retained tangent rays.

Each covector annihilates its own original tangent and is strictly positive
on the other. Their independently oriented dual determinant then forces
the actual tangent determinant to be positive, without a turn or cone
membership premise.
-/
theorem orientation_of_gates (first last initial terminal : Plane.Point Rational)
    (dual : 0 < positionDeterminant terminal initial)
    (initialZero : initial.x * first.x + initial.y * first.y = 0)
    (terminalZero : terminal.x * last.x + terminal.y * last.y = 0)
    (initialInward : 0 < initial.x * last.x + initial.y * last.y)
    (terminalInward : 0 < terminal.x * first.x + terminal.y * first.y) :
    0 < positionDeterminant first last := by
  have product := linear_determinant first last initial terminal
  rewrite [initialZero, terminalZero, zero_mul, Normalization.sub_zero] at product
  have positive : 0 < positionDeterminant terminal initial * positionDeterminant first last :=
    product.symm ▸ Arithmetic.mul_pos_direct initialInward terminalInward
  exact (PositiveMul.positive_mul_iff_of_positive _ _ dual).mp positive

end Purelib.Geometry.Plane.Point.Determinant

end
