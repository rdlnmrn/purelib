module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Topology.Polygon.Stokes
import Purelib.Riemann.Periods.PrimitiveTriangleBilinear.Determinant
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Paired triangle bounds for two dense primitives in a common coordinate -/

namespace Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Basic.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Periods.PrimitiveTriangleBilinear (bilinearDeterminant_bound)
open Purelib.Topology.Polygon.Stokes (triangleWedgeArea)
open Rat.Fraction (Rational)
open Rat.Fraction.Order

/-- The actual coefficient and Taylor charges for two primitives at three common chart points.

The coefficient maximum uses the first observation, and each remaining
term uses the squared length of its original directed displacement.
-/
public def pairedTriangleAllowance {p q : CoefficientPolynomial} {leftBox rightBox : Box}
    (left : DensePrimitive p leftBox) (right : DensePrimitive q rightBox) (first second third : Canonical) : Rational :=
  let coefficient := max (normSq (p.eval first)) (normSq (q.eval first))
  let remainder := max left.remainderBound right.remainderBound
  let secondSq := normSq (second - first)
  let thirdSq := normSq (third - first)
  16 * (coefficient * secondSq * (remainder * thirdSq ^ 2) +
    coefficient * thirdSq * (remainder * secondSq ^ 2) +
    remainder * secondSq ^ 2 * (remainder * thirdSq ^ 2))

/-- A common diameter upper bound turns the paired allowance into a cubic bound in its quadrance.

The coefficient and remainder bounds apply to the same two retained
primitives. Both actual displacements use the displayed upper bound,
and its unit cap absorbs the product of the two Taylor errors.
-/
public theorem pairedTriangleAllowance_le {p q : CoefficientPolynomial} {leftBox rightBox : Box}
    (left : DensePrimitive p leftBox) (right : DensePrimitive q rightBox)
    (first second third : Canonical) {coefficient remainder diameter : Rational}
    (coefficientBound : max (normSq (p.eval first)) (normSq (q.eval first)) ≤ coefficient)
    (remainderBound : max left.remainderBound right.remainderBound ≤ remainder)
    (secondBound : normSq (second - first) ≤ diameter)
    (thirdBound : normSq (third - first) ≤ diameter)
    (unit : diameter ≤ 1) :
    left.pairedTriangleAllowance right first second third ≤
      16 * ((2 * coefficient * remainder + remainder ^ 2) * diameter ^ 3) := by
  let actualRemainder := max left.remainderBound right.remainderBound
  let secondSq := normSq (second - first)
  let thirdSq := normSq (third - first)
  have diameterNonnegative := (normSq_nonneg (second - first)).trans secondBound
  have coefficientNonnegative :=
    ((normSq_nonneg (p.eval first)).trans (Basic.le_max_left _ _)).trans coefficientBound
  have actualRemainderNonnegative := left.remainderBound_nonnegative.trans
    (show left.remainderBound ≤ actualRemainder from Basic.le_max_left _ _)
  have remainderNonnegative := actualRemainderNonnegative.trans remainderBound
  have secondError : actualRemainder * secondSq ^ 2 ≤ remainder * diameter ^ 2 :=
    Arithmetic.mul_le_mul_direct remainderBound (Arithmetic.pow_le_pow_direct
      (normSq_nonneg _) secondBound 2) (Arithmetic.sq_nonneg_direct _) remainderNonnegative
  have thirdError : actualRemainder * thirdSq ^ 2 ≤ remainder * diameter ^ 2 :=
    Arithmetic.mul_le_mul_direct remainderBound (Arithmetic.pow_le_pow_direct
      (normSq_nonneg _) thirdBound 2) (Arithmetic.sq_nonneg_direct _) remainderNonnegative
  have productNonnegative := Arithmetic.mul_nonneg_direct coefficientNonnegative diameterNonnegative
  have errorNonnegative := Arithmetic.mul_nonneg_direct remainderNonnegative (Arithmetic.sq_nonneg_direct diameter)
  have firstProduct := Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_direct coefficientBound secondBound (normSq_nonneg _) coefficientNonnegative)
    thirdError (Arithmetic.mul_nonneg_direct actualRemainderNonnegative (Arithmetic.sq_nonneg_direct _))
    productNonnegative
  have secondProduct := Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_direct coefficientBound thirdBound (normSq_nonneg _) coefficientNonnegative)
    secondError (Arithmetic.mul_nonneg_direct actualRemainderNonnegative (Arithmetic.sq_nonneg_direct _))
    productNonnegative
  have errorProduct := Arithmetic.mul_le_mul_direct secondError thirdError
    (Arithmetic.mul_nonneg_direct actualRemainderNonnegative (Arithmetic.sq_nonneg_direct _)) errorNonnegative
  have degreeFour : diameter ^ 4 ≤ diameter ^ 3 := by
    have raised := Arithmetic.mul_le_mul_of_nonneg_left_direct unit
      (Arithmetic.pow_nonneg_direct diameterNonnegative 3)
    exact (show diameter ^ 4 = diameter ^ 3 * diameter by ring1).trans_le
      (raised.trans_eq (Rat.Fraction.Field.mul_one_direct _))
  have outer : (0 : Rational) ≤ 16 := by decide
  calc
    _ ≤ 16 * (coefficient * diameter * (remainder * diameter ^ 2) +
        coefficient * diameter * (remainder * diameter ^ 2) +
        (remainder * diameter ^ 2) * (remainder * diameter ^ 2)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add (add_le_add firstProduct secondProduct) errorProduct) outer
    _ = 16 * (2 * coefficient * remainder * diameter ^ 3 + remainder ^ 2 * diameter ^ 4) := by ring1
    _ ≤ 16 * (2 * coefficient * remainder * diameter ^ 3 + remainder ^ 2 * diameter ^ 3) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add le_rfl (Arithmetic.mul_le_mul_of_nonneg_left_direct degreeFour
          (Arithmetic.sq_nonneg_direct remainder))) outer
    _ = _ := by ring1

/-- Bound the two-function wedge of the original dense primitives on one shared chart triangle.

The affine terms use the same two displacements and cancel. The coefficient
norms are read at the original first point and the Taylor bounds come from
the two retained primitives on their respective certified boxes.
-/
public theorem pairedTriangleArea_le {p q : CoefficientPolynomial} {leftBox rightBox : Box}
    (left : DensePrimitive p leftBox) (right : DensePrimitive q rightBox)
    {first second third : Canonical}
    (leftFirst : leftBox.Contains first) (leftSecond : leftBox.Contains second) (leftThird : leftBox.Contains third)
    (rightFirst : rightBox.Contains first) (rightSecond : rightBox.Contains second)
    (rightThird : rightBox.Contains third) :
    let pair (point : Canonical) := (⟨left.value.eval point, right.value.eval point⟩ :
      Purelib.Topology.Polygon.Stokes.PrimitivePoint)
    normSq (triangleWedgeArea (pair first) (pair second) (pair third)) ≤
      left.pairedTriangleAllowance right first second third := by
  intro pair
  let coefficient := max (normSq (p.eval first)) (normSq (q.eval first))
  let remainder := max left.remainderBound right.remainderBound
  let secondSq := normSq (second - first)
  let thirdSq := normSq (third - first)
  have affine {coefficientValue point : Canonical} (paid : normSq coefficientValue ≤ coefficient) :
      normSq (coefficientValue * (point - first)) ≤ 1 * (coefficient * normSq (point - first)) := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_mul,
      Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical, Rat.Fraction.Field.one_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (normSq_nonneg _)
  have error {polynomial : CoefficientPolynomial} {box : Box} (primitive : DensePrimitive polynomial box)
      {point : Canonical} (centerInside : box.Contains first) (pointInside : box.Contains point)
      (paid : primitive.remainderBound ≤ remainder) :
      normSq (primitive.value.eval point - primitive.value.eval first - polynomial.eval first * (point - first)) ≤
        1 * (remainder * normSq (point - first) ^ 2) := by
    rw [Rat.Fraction.Field.one_mul]
    have bounded := primitive.increment_bound centerInside pointInside
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical] at bounded
    exact bounded.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.sq_nonneg_direct _))
  have estimate := bilinearDeterminant_bound (p.eval first) (q.eval first) (second - first) (third - first)
    (left.value.eval second - left.value.eval first) (left.value.eval third - left.value.eval first)
    (right.value.eval second - right.value.eval first) (right.value.eval third - right.value.eval first)
    1 1 (coefficient * secondSq) (coefficient * thirdSq) (remainder * secondSq ^ 2) (remainder * thirdSq ^ 2)
    (affine (Basic.le_max_left _ _)) (affine (Basic.le_max_left _ _))
    (affine (Basic.le_max_right _ _)) (affine (Basic.le_max_right _ _))
    (error left leftFirst leftSecond (Basic.le_max_left _ _))
    (error left leftFirst leftThird (Basic.le_max_left _ _))
    (error right rightFirst rightSecond (Basic.le_max_right _ _))
    (error right rightFirst rightThird (Basic.le_max_right _ _))
  change normSq (triangleWedgeArea (pair first) (pair second) (pair third)) ≤ _ at estimate
  simpa only [Rat.Fraction.Field.one_mul, pairedTriangleAllowance] using estimate

end Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
