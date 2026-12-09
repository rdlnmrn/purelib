module

public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A signed energy loss for three polynomial readings in a rational box -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Bound the signed energy of the original ordered polynomial readings by their actual spans.

Both directed Gaussian increments begin at the first corner. Their
quadrances use the same box Lipschitz ceiling before applying the signed
cross-energy lower bound.
-/
public theorem polynomial_energy_lower_of_span (polynomial : CoefficientPolynomial) (box : Box)
    {first second third : Canonical} (firstInside : box.Contains first)
    (secondInside : box.Contains second) (thirdInside : box.Contains third)
    {span : Rational} (secondSpan : normSq (second - first) ≤ span)
    (thirdSpan : normSq (third - first) ≤ span) :
    -(Bounds.Box.denseLipschitzBound polynomial box * span) ≤
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint (polynomial.eval first))
        (Polygon.energyPrimitivePoint (polynomial.eval second))
        (Polygon.energyPrimitivePoint (polynomial.eval third)) := by
  let slope := Bounds.Box.denseLipschitzBound polynomial box
  let budget := slope * span
  let firstIncrement := polynomial.eval second - polynomial.eval first
  let secondIncrement := polynomial.eval third - polynomial.eval first
  have slopeNonnegative : 0 ≤ slope := (Bounds.Box.denseLipschitzBound_pos polynomial box).le
  have spanNonnegative : 0 ≤ span := (normSq_nonneg _).trans secondSpan
  have budgetNonnegative : 0 ≤ budget := Arithmetic.mul_nonneg_direct slopeNonnegative spanNonnegative
  have firstBound : normSq firstIncrement ≤ budget :=
    (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial secondInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct secondSpan slopeNonnegative)
  have secondBound : normSq secondIncrement ≤ budget :=
    (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial thirdInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct thirdSpan slopeNonnegative)
  have product := Arithmetic.mul_le_mul_direct firstBound secondBound (normSq_nonneg _) budgetNonnegative
  have productNonnegative : 0 ≤ normSq firstIncrement * normSq secondIncrement :=
    Arithmetic.mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _)
  have productBound : normSq firstIncrement * normSq secondIncrement / 4 ≤ budget ^ 2 :=
    (Field.divide_le_self productNonnegative (by decide)).trans (product.trans_eq (by ring1))
  exact (neg_budget_le_crossEnergy firstIncrement secondIncrement budget budgetNonnegative productBound).trans_eq
    (primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy
      (polynomial.eval first) (polynomial.eval second) (polynomial.eval third)).symm

/-- The original enclosing box diagonal pays both ordered polynomial increments. -/
public theorem polynomial_energy_lower_of_box (polynomial : CoefficientPolynomial) (box : Box)
    {first second third : Canonical} (firstInside : box.Contains first)
    (secondInside : box.Contains second) (thirdInside : box.Contains third) :
    -(Bounds.Box.denseLipschitzBound polynomial box * box.diagonalSq) ≤
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint (polynomial.eval first))
        (Polygon.energyPrimitivePoint (polynomial.eval second))
        (Polygon.energyPrimitivePoint (polynomial.eval third)) :=
  polynomial_energy_lower_of_span polynomial box firstInside secondInside thirdInside
    (box.normSq_sub_le_diagonalSq secondInside firstInside) (box.normSq_sub_le_diagonalSq thirdInside firstInside)

/-- Bound the signed energy of a polynomial triangle using separate short and long spans.

The two directed increments begin at the same original corner. The loss
is proportional to the product of their lengths, using the polynomial's
single box Lipschitz bound.
-/
public theorem polynomial_energy_lower_of_squared_spans (polynomial : CoefficientPolynomial) (box : Box)
    {first second third : Canonical} (firstInside : box.Contains first)
    (secondInside : box.Contains second) (thirdInside : box.Contains third)
    {short long : Rational} (shortNonnegative : 0 ≤ short) (longNonnegative : 0 ≤ long)
    (shortSpan : normSq (second - first) ≤ short ^ 2) (longSpan : normSq (third - first) ≤ long ^ 2) :
    -(Bounds.Box.denseLipschitzBound polynomial box * short * long) ≤
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint (polynomial.eval first))
        (Polygon.energyPrimitivePoint (polynomial.eval second))
        (Polygon.energyPrimitivePoint (polynomial.eval third)) := by
  let slope := Bounds.Box.denseLipschitzBound polynomial box
  let budget := slope * short * long
  let firstIncrement := polynomial.eval second - polynomial.eval first
  let secondIncrement := polynomial.eval third - polynomial.eval first
  have slopeNonnegative : 0 ≤ slope := (Bounds.Box.denseLipschitzBound_pos polynomial box).le
  have budgetNonnegative : 0 ≤ budget :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct slopeNonnegative shortNonnegative) longNonnegative
  have firstBound : normSq firstIncrement ≤ slope * short ^ 2 :=
    (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial secondInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct shortSpan slopeNonnegative)
  have secondBound : normSq secondIncrement ≤ slope * long ^ 2 :=
    (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial thirdInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct longSpan slopeNonnegative)
  have product := Arithmetic.mul_le_mul_direct firstBound secondBound (normSq_nonneg _)
    (Arithmetic.mul_nonneg_direct slopeNonnegative (Arithmetic.sq_nonneg_direct _))
  have productNonnegative : 0 ≤ normSq firstIncrement * normSq secondIncrement :=
    Arithmetic.mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _)
  have productBound : normSq firstIncrement * normSq secondIncrement / 4 ≤ budget ^ 2 :=
    (Field.divide_le_self productNonnegative (by decide)).trans (product.trans_eq (by dsimp only [budget]; ring1))
  exact (neg_budget_le_crossEnergy firstIncrement secondIncrement budget budgetNonnegative productBound).trans_eq
    (primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy
      (polynomial.eval first) (polynomial.eval second) (polynomial.eval third)).symm

end Purelib.Integration.Energy.AffineTriangle
