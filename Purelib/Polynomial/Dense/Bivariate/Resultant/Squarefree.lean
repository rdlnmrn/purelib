module

public import Purelib.Polynomial.Dense.Bivariate.Resultant.Inverse
public import Purelib.Polynomial.Dense.Bivariate.Specialization
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Evaluation
import Purelib.Tactic.QuotientFreeOmega

/-! # Squarefree original fibres from a nonzero derivative resultant

The original outer derivative table supplies the second Sylvester block.
An exact pivot inverse at the selected parameter yields the two original
Bézout cofactors. The finite squarefree constructor consumes their identity
on the unchanged parameter specialization.
-/

public section

namespace Purelib.Polynomial.Dense.Bivariate.Resultant

open Purelib.Data.Gaussian.Basic (Canonical)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)

/-- Compute the parameter polynomial obtained by eliminating the original outer derivative.

The original outer bounds are the displayed degree and its predecessor.
Both the specialization and the Bézout construction use the same original
outer coefficient table.
-/
@[expose] def derivativeResultant (family : Basic.DenseBivariate Canonical) (degree : Nat) :
    CoefficientPolynomial :=
  resultant family (Derivative.outer family) degree (degree - 1)

/-- The derivative resultant is literally the bivariate resultant against the outer derivative. -/
theorem derivativeResultant_eq (family : Basic.DenseBivariate Canonical) (degree : Nat) :
    derivativeResultant family degree =
      resultant family (Derivative.outer family) degree (degree - 1) := by
  rfl

/-- A nonzero derivative resultant certifies the actual specialized polynomial is squarefree.

The displayed positive degree bound covers the original outer coefficient
table. The original specialization is retained as the polynomial owner.
One exact pivot inverse supplies its nonzero scalar and two actual cofactors.
-/
def squarefreeAt (family : Basic.DenseBivariate Canonical) (degree : Nat)
    (degreePositive : 0 < degree) (shape : family.coeffs.length ≤ degree + 1) (parameter : Canonical)
    (nonzero : (Specialization.atInner parameter family).isZero = false)
    (resultantNonzero : (derivativeResultant family degree).eval parameter ≠ 0) :
    (fibre : {polynomial : CoefficientPolynomial // polynomial = Specialization.atInner parameter family}) ×
      SquarefreeCertificate fibre.val := by
  let fibre : {polynomial : CoefficientPolynomial // polynomial = Specialization.atInner parameter family} :=
    ⟨Specialization.atInner parameter family, rfl⟩
  let derivative := Derivative.outer family
  let inverse := inverseOfNonzero family derivative degree (degree - 1) parameter resultantNonzero
  have sizePositive : 0 < degree + (degree - 1) := by omega0
  have derivativeShape : derivative.coeffs.length ≤ (degree - 1) + 1 := by
    change (Derivative.outer family).coeffs.length ≤ _
    rewrite [Derivative.outer_coeffs_length]
    omega0
  let coefficients := cofactors inverse.inverse sizePositive
  refine ⟨fibre, Dense.Gaussian.Squarefree.Evaluation.ofEvalBezoutUnit fibre.val
    nonzero inverse.inverse.scalar inverse.scalar_nonzero coefficients.2 coefficients.1 ?_⟩
  intro point
  have identity := cofactors_identity inverse.inverse sizePositive shape derivativeShape point
  change coefficients.1.eval point * Basic.eval (Derivative.outer family) point parameter +
    coefficients.2.eval point * Basic.eval family point parameter = inverse.inverse.scalar at identity
  rewrite [Derivative.eval_outer, ← Specialization.eval_atInner family point parameter] at identity
  exact (add_comm _ _).trans identity

end Purelib.Polynomial.Dense.Bivariate.Resultant

end
