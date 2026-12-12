module

public import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Cubic signed loss of a nonnegative oriented primitive triangle -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (TriangleProductBudget)

/-- A nonnegative ordered coordinate triangle has at most cubic signed loss in its actual primitive readings.

Both displacements are bounded by the square of the supplied span.
The tangent coefficient is the primitive's own derivative at its first
corner. Its independent Taylor remainder pays the tolerance proportional
to that span, and yields the explicit cubic loss on the same three values.
-/
public theorem primitive_energy_lower_cubic {polynomial : CoefficientPolynomial} {box : Box}
    (primitive : DensePrimitive polynomial box)
    {first second third firstValue secondValue thirdValue : Canonical}
    (firstInside : box.Contains first) (secondInside : box.Contains second) (thirdInside : box.Contains third)
    (firstRead : firstValue = primitive.value.eval first)
    (secondRead : secondValue = primitive.value.eval second)
    (thirdRead : thirdValue = primitive.value.eval third)
    (span : Rational) (nonnegative : 0 ≤ span)
    (secondSpan : normSq (second - first) ≤ span ^ 2) (thirdSpan : normSq (third - first) ≤ span ^ 2)
    (oriented : 0 ≤ coordinateTriangleArea first second third)
    (unit : (1 + 2 * primitive.remainderBound) * span ≤ 1) :
    -((1 + 2 * primitive.remainderBound) * (2 * Bounds.Box.denseEvalNormMajorant polynomial box + 3) * span ^ 3) ≤
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
        (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  let remainder := primitive.remainderBound
  let factor := 1 + 2 * remainder
  let epsilon := factor * span
  let coefficient := polynomial.eval first
  let ceiling := Bounds.Box.denseEvalNormMajorant polynomial box
  have remainderNonnegative : 0 ≤ remainder := primitive.remainderBound_nonnegative
  have twiceNonnegative : 0 ≤ 2 * remainder :=
    Arithmetic.mul_nonneg_direct (by decide) remainderNonnegative
  have one : 1 ≤ factor :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) twiceNonnegative)
  have factorNonnegative : 0 ≤ factor := (by decide : (0 : Rational) ≤ 1).trans one
  have squareBound : 2 * remainder ≤ factor ^ 2 := by
    have remainderLe : 2 * remainder ≤ factor :=
      (show 2 * remainder = 0 + 2 * remainder by ring1).trans_le
        (Arithmetic.add_le_add_right_direct (by decide) (2 * remainder))
    calc
      2 * remainder ≤ factor := remainderLe
      _ = factor * 1 := (Rat.Fraction.Field.mul_one_direct factor).symm
      _ ≤ factor * factor := Arithmetic.mul_le_mul_of_nonneg_left_direct one factorNonnegative
      _ = factor ^ 2 := by ring1
  have spanSqNonnegative : 0 ≤ span ^ 2 := Arithmetic.sq_nonneg_direct span
  have taylor : remainder * span ^ 2 ≤ epsilon ^ 2 / 2 := by
    apply (Field.le_div_iff_pos (show (0 : Rational) < 2 from by decide)).mpr
    calc
      (remainder * span ^ 2) * 2 = (2 * remainder) * span ^ 2 := by ring1
      _ ≤ factor ^ 2 * span ^ 2 := Arithmetic.mul_le_mul_of_nonneg_right_direct squareBound spanSqNonnegative
      _ = epsilon ^ 2 := by
        dsimp only [epsilon]
        ring1
  have approximation : Canonical.normSq (coefficient - coefficient) ≤ 0 :=
    ((congrArg Canonical.normSq (Gaussian.Basic.sub_self coefficient)).trans Canonical.normSq_zero).le
  have epsilonNonnegative : 0 ≤ epsilon := Arithmetic.mul_nonneg_direct factorNonnegative nonnegative
  have affine := TriangleProductBudget.uniform_primitive_energy_lower primitive coefficient first second third
    firstValue secondValue thirdValue firstInside secondInside thirdInside firstRead secondRead thirdRead
    0 approximation epsilon (span ^ 2) epsilonNonnegative unit spanSqNonnegative
    ((normSq_eq_canonical _).symm.trans_le secondSpan) ((normSq_eq_canonical _).symm.trans_le thirdSpan)
    taylor (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (by decide))
  have tangentNonnegative : 0 ≤ coordinateTriangleArea first second third * normSq coefficient :=
    Arithmetic.mul_nonneg_direct oriented (Gaussian.Norm.Basic.normSq_nonneg coefficient)
  have coefficientUpper := Bounds.Box.normSq_eval_le_denseEvalNormMajorant polynomial firstInside
  have slope : 2 * normSq coefficient + 3 ≤ 2 * ceiling + 3 :=
    Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientUpper (by decide)) 3
  have loss := Arithmetic.mul_le_mul_of_nonneg_left_direct slope
    (Arithmetic.mul_nonneg_direct epsilonNonnegative spanSqNonnegative)
  have cubic : epsilon * span ^ 2 * (2 * ceiling + 3) = factor * (2 * ceiling + 3) * span ^ 3 := by
    dsimp only [epsilon]
    ring1
  have lower := Arithmetic.sub_le_sub_right_direct tangentNonnegative
    (epsilon * span ^ 2 * (2 * normSq coefficient + 3))
  exact (Arithmetic.neg_le_neg_direct (loss.trans_eq cubic)).trans
    (((show -(epsilon * span ^ 2 * (2 * normSq coefficient + 3)) =
        0 - epsilon * span ^ 2 * (2 * normSq coefficient + 3) by ring1).trans_le lower).trans
      (by simpa only [normSq_eq_canonical] using affine))

end Purelib.Integration.Energy.AffineTriangle
