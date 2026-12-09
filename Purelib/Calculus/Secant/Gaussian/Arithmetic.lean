module
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Inverse.Subtraction

import Purelib.Tactic.Ring
public import Purelib.Data.Gaussian.Field

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction

section
@[expose] public section

/-!
# Finite divided differences and limit-free algebraic calculus

The derivative in this module is obtained by constructing a secant kernel
before putting its two displayed arguments equal.  No quotient by `x-y`,
limit, infinitesimal, or completed function graph is used.  Ordinary finite
polynomials, signed powers, and finite Laurent term lists are all evaluated by
structural recursion.
-/

namespace Purelib.Calculus.Secant.Gaussian.Arithmetic

/-! ## Exact compositional secant identities -/

open Purelib.Data
/-- The product-rule kernel factors a product difference through the displayed argument difference.

Each input difference already factors through x minus y with its supplied kernel. Their product difference has kernel
deltaF times gX plus fY times deltaG, without requiring x and y to be distinct. -/
theorem product_kernel_factor
    (x y fX fY gX gY deltaF deltaG : Canonical)
    (fFactor : fX - fY = (x - y) * deltaF)
    (gFactor : gX - gY = (x - y) * deltaG) :
    fX * gX - fY * gY =
      (x - y) * (deltaF * gX + fY * deltaG) := by
  calc
    fX * gX - fY * gY =
        (fX - fY) * gX + fY * (gX - gY) := by
      apply Gaussian.Basic.ext <;>
        simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
          Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;>
        ring1
    _ = ((x - y) * deltaF) * gX +
        fY * ((x - y) * deltaG) := by rw [fFactor, gFactor]
    _ = (x - y) * (deltaF * gX + fY * deltaG) := by
      apply Gaussian.Basic.ext <;>
        simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
          Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;>
        ring1

/-- The product of inner and outer kernels factors the composite difference.

The inner difference factors through x minus y, and the outer difference factors through that inner difference.
Multiplying the two supplied kernels gives the displayed composite identity. -/
theorem composition_kernel_factor
    (x y innerX innerY outerX outerY deltaInner deltaOuter : Canonical)
    (innerFactor : innerX - innerY = (x - y) * deltaInner)
    (outerFactor : outerX - outerY =
      (innerX - innerY) * deltaOuter) :
    outerX - outerY = (x - y) * (deltaInner * deltaOuter) := by
  calc
    outerX - outerY = (innerX - innerY) * deltaOuter := outerFactor
    _ = ((x - y) * deltaInner) * deltaOuter := by rw [innerFactor]
    _ = (x - y) * (deltaInner * deltaOuter) :=
      Gaussian.Basic.mul_assoc _ _ _

/-- The reciprocal-rule kernel factors the inverse difference at two nonzero values.

The original difference factors through x minus y. Negating its kernel times the product of the two inverses gives the
reciprocal kernel, with no nonzero assumption on x minus y. -/
theorem reciprocal_kernel_factor
    (x y fX fY deltaF : Canonical)
    (fXNonzero : fX ≠ 0) (fYNonzero : fY ≠ 0)
    (factor : fX - fY = (x - y) * deltaF) :
    fX⁻¹ - fY⁻¹ =
      (x - y) * (-(deltaF * (fX⁻¹ * fY⁻¹))) := by
  calc
    fX⁻¹ - fY⁻¹ =
        -(fX - fY) * (fX⁻¹ * fY⁻¹) :=
      Gaussian.Inverse.Subtraction.inverse_sub_inverse fXNonzero fYNonzero
    _ = (-((x - y) * deltaF)) * (fX⁻¹ * fY⁻¹) := by
      rw [factor]
    _ = (x - y) * (-(deltaF * (fX⁻¹ * fY⁻¹))) := by
      apply Gaussian.Basic.ext <;>
        simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im,
          Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;>
        ring1

end Purelib.Calculus.Secant.Gaussian.Arithmetic

end

public section

namespace Purelib.Calculus.Secant.Gaussian.Arithmetic

open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- The reciprocal's actual first-order remainder is its squared input displacement times three retained inverses.

Both displayed source values are nonzero. The identity uses their original
reciprocal readings and keeps the actual base value for the linear term.
-/
theorem reciprocal_remainder (first last : Canonical) (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0) :
    first⁻¹ - last⁻¹ + (first - last) * (last⁻¹ * last⁻¹) =
      (first - last) * (first - last) * first⁻¹ * (last⁻¹ * last⁻¹) := by
  have forward := Inverse.Subtraction.inverse_sub_inverse firstNonzero lastNonzero
  have backward := Inverse.Subtraction.inverse_sub_inverse lastNonzero firstNonzero
  calc
    _ = (first - last) * (last⁻¹ - first⁻¹) * last⁻¹ := by
      rewrite [forward]
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
          Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im] <;> ring1
    _ = _ := by
      rewrite [backward]
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im,
          Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- Multiplication by the original variable retains its actual inner remainder and product-rule slope. -/
private theorem product_remainder (first last firstValue lastValue slope : Canonical) :
    first * firstValue - last * lastValue - (first - last) * (lastValue + last * slope) =
      first * (firstValue - lastValue - (first - last) * slope) +
        ((first - last) * (first - last)) * slope := by
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im] <;> ring1

/-- A paid bound on the actual inner remainder controls the same product's first-order error.

The original base reading determines the product-rule coefficient. The
bound retains the first variable's actual quadrance and the inner slope;
it does not identify either displayed value with an exact inverse.
-/
private theorem product_remainder_le (first last firstValue lastValue slope : Canonical)
    (bound : Fraction.Rational)
    (inner : Norm.Basic.normSq (firstValue - lastValue - (first - last) * slope) ≤ bound) :
    Norm.Basic.normSq (first * firstValue - last * lastValue -
      (first - last) * (lastValue + last * slope)) ≤
        2 * (Norm.Basic.normSq first * bound +
          Norm.Basic.normSq (first - last) ^ 2 * Norm.Basic.normSq slope) := by
  have actual := congrArg Norm.Basic.normSq (product_remainder first last firstValue lastValue slope)
  have triangle := Norm.Bounds.normSq_add_le_two
    (first * (firstValue - lastValue - (first - last) * slope))
    (((first - last) * (first - last)) * slope)
  simp only [-eq_self, -iff_self, Norm.Basic.normSq_mul] at triangle
  have paid := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inner (Norm.Basic.normSq_nonneg first)
  have upper := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct paid (Fraction.Order.Basic.le_refl
      (Norm.Basic.normSq (first - last) * Norm.Basic.normSq (first - last) * Norm.Basic.normSq slope)))
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))
  exact actual.trans_le (triangle.trans (upper.trans_eq (by ring1)))

/-- Actual inverse and rational-target error payments bound the same product's first-order remainder.

The derivative has the supplied original positive margin. Both error
bounds keep the actual displayed target increment; the derived estimate
uses the original product-rule coefficient and its actual denominator.
-/
theorem product_target_remainder_le
    (first last firstValue lastValue firstTarget lastTarget slope derivative : Canonical)
    (margin inverseBound targetBound : Fraction.Rational) (marginPositive : 0 < margin)
    (derivativeLower : margin ≤ Norm.Basic.normSq derivative)
    (inverse : Norm.Basic.normSq
      (firstValue - lastValue - (firstTarget - lastTarget) / derivative) ≤ inverseBound)
    (target : Norm.Basic.normSq (firstTarget - lastTarget - (first - last) * slope) ≤ targetBound) :
    Norm.Basic.normSq (first * firstValue - last * lastValue -
      (first - last) * (lastValue + last * (slope / derivative))) ≤
      2 * (Norm.Basic.normSq first * (2 * (inverseBound + targetBound / margin)) +
        Norm.Basic.normSq (first - last) ^ 2 * (Norm.Basic.normSq slope / margin)) := by
  have derivativePositive := marginPositive.trans_le derivativeLower
  have derivativeNonzero : derivative ≠ 0 := by
    intro zero
    exact derivativePositive.2
      (((congrArg Norm.Basic.normSq zero).trans Norm.Basic.normSq_zero).le)
  have inverseOrder := Fraction.Order.Field.inv_le_inv_of_pos_direct marginPositive derivativeLower
  have targetNonnegative := (Norm.Basic.normSq_nonneg _).trans target
  have targetDivided : Norm.Basic.normSq
      ((firstTarget - lastTarget - (first - last) * slope) / derivative) ≤ targetBound / margin := by
    have numerator := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct target
      (Fraction.Order.Field.inv_pos_direct derivativePositive).le
    have denominator := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseOrder targetNonnegative
    exact (Field.normSq_div _ _ derivativeNonzero).trans_le (numerator.trans denominator)
  have identity : firstValue - lastValue - (first - last) * (slope / derivative) =
      (firstValue - lastValue - (firstTarget - lastTarget) / derivative) +
        (firstTarget - lastTarget - (first - last) * slope) / derivative := by
    simp only [-eq_self, -iff_self, Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
    ring1
  have triangle := Norm.Bounds.normSq_add_le_two
    (firstValue - lastValue - (firstTarget - lastTarget) / derivative)
    ((firstTarget - lastTarget - (first - last) * slope) / derivative)
  have inner := (congrArg Norm.Basic.normSq identity).trans_le
    (triangle.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct inverse targetDivided)
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))))
  have product := product_remainder_le first last firstValue lastValue (slope / derivative)
    (2 * (inverseBound + targetBound / margin)) inner
  have slopeBound : Norm.Basic.normSq (slope / derivative) ≤ Norm.Basic.normSq slope / margin :=
    (Field.normSq_div _ _ derivativeNonzero).trans_le
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseOrder (Norm.Basic.normSq_nonneg slope))
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct slopeBound
    (Order.Arithmetic.sq_nonneg_direct (Norm.Basic.normSq (first - last)))
  exact product.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) scaled)
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide)))

section ParameterPayments


/-- Pay the complete product-parameter error by a domain-only quadratic factor.

The original inverse and rational-target errors remain separate arguments.
Two residual payments absorb their linear and squared residual terms; no
factor is obtained by dividing by the displayed increment.
-/
theorem product_parameter_paid_bound
    {value difference targetError targetRemainder slopeNorm firstNorm residual : Rational}
    {inverseFactor targetFactor remainderFactor margin : Rational}
    (targetNonnegative : 0 ≤ targetError)
    (targetRemainderNonnegative : 0 ≤ targetRemainder) (residualNonnegative : 0 ≤ residual)
    (inverseNonnegative : 0 ≤ inverseFactor) (marginPositive : 0 < margin)
    (firstBound : firstNorm ≤ 1)
    (targetBound : targetError ≤ targetFactor * difference)
    (remainderBound : targetRemainder ≤ remainderFactor * difference ^ 2)
    (slopeBound : slopeNorm ≤ targetFactor)
    (small : residual ≤ difference) (paid : residual ≤ margin * difference ^ 2 / 4)
    (original : value ≤ 2 * (firstNorm *
      (2 * (32 * inverseFactor * (targetError + residual) ^ 2 + 4 * residual / margin +
        targetRemainder / margin)) + difference ^ 2 * (slopeNorm / margin))) :
    value ≤ (4 * (32 * inverseFactor * (targetFactor + 1) ^ 2 + 1 + remainderFactor / margin) +
      2 * targetFactor / margin) * difference ^ 2 := by
  have sumNonnegative : 0 ≤ targetError + residual :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct targetNonnegative residualNonnegative)
  have sumBound : targetError + residual ≤ (targetFactor + 1) * difference :=
    (Order.Arithmetic.add_le_add_direct targetBound small).trans_eq (by ring1)
  have squared := Order.Arithmetic.pow_le_pow_direct sumNonnegative sumBound 2
  have firstTerm := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared
    (Order.Arithmetic.mul_nonneg_direct
      (Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide)) inverseNonnegative)
  have residualBound : 4 * residual / margin ≤ difference ^ 2 := by
    apply (Order.Field.div_le_iff_pos marginPositive).mpr
    have cleared := (Order.Field.le_div_iff_pos (show (0 : Rational) < 4 by decide)).mp paid
    exact (show 4 * residual = residual * 4 by ring1).trans_le
      (cleared.trans_eq (by ring1))
  have rationalBound : targetRemainder / margin ≤ (remainderFactor / margin) * difference ^ 2 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct remainderBound
      (Order.Field.inv_pos_direct marginPositive).le).trans_eq (by
        rewrite [Fraction.Field.div_eq_mul_inv_direct]
        ring1)
  have inverseBound := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct firstTerm residualBound) rationalBound
  have originalInnerNonnegative : 0 ≤
      2 * (32 * inverseFactor * (targetError + residual) ^ 2 + 4 * residual / margin +
        targetRemainder / margin) := by
    refine Order.Arithmetic.mul_nonneg_direct (by decide) ?_
    refine (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct ?_ ?_)
    · refine (show (0 : Rational) = 0 + 0 by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct ?_ ?_)
      · exact Order.Arithmetic.mul_nonneg_direct
          (Order.Arithmetic.mul_nonneg_direct
            (Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide)) inverseNonnegative)
          (Order.Arithmetic.sq_nonneg_direct _)
      · exact Order.Field.div_nonneg_direct
          (Order.Arithmetic.mul_nonneg_direct (by decide) residualNonnegative) marginPositive.le
    · exact Order.Field.div_nonneg_direct targetRemainderNonnegative marginPositive.le
  have firstPaid := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound originalInnerNonnegative
  have lastPaid := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound
      (Order.Field.inv_pos_direct marginPositive).le)
    (Order.Arithmetic.sq_nonneg_direct difference)
  have firstTotal := (firstPaid.trans_eq (Fraction.Field.one_mul _)).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseBound (by decide))
  have total := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstTotal lastPaid) (by decide : (0 : Rational) ≤ 2)
  exact original.trans (total.trans_eq (by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1))

end ParameterPayments

end Purelib.Calculus.Secant.Gaussian.Arithmetic
