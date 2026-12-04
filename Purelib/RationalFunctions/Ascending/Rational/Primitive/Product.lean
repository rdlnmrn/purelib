module

public import Purelib.RationalFunctions.Ascending.Rational.Primitive
public import Purelib.RationalFunctions.Ascending.Rational.Arithmetic

/-!
# Exact original rational product primitives

The original rational product and its actual derivative remain retained input
owners admitted by the original primitive certificate constructor. Checked
primitive factors give the product differential rule and the same original
product endpoint increment, with every original denominator guard retained.
No numerical samples or analytic integral interpretation are introduced.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data.Gaussian.Basic (Canonical)

namespace Primitive.Certificate

/-- Two checked original primitive factors derive the product differential rule on all four original domains. -/
theorem product_derivative {firstIntegrand firstCandidate secondIntegrand secondCandidate : RationalPolynomial}
    (first : Primitive.Certificate firstIntegrand firstCandidate)
    (second : Primitive.Certificate secondIntegrand secondCandidate) (point : Canonical)
    (firstIntegrandDefined : firstIntegrand.Defined point) (firstCandidateDefined : firstCandidate.Defined point)
    (secondIntegrandDefined : secondIntegrand.Defined point) (secondCandidateDefined : secondCandidate.Defined point) :
    (mul firstCandidate secondCandidate).derivativeEval point =
      firstIntegrand.eval point * secondCandidate.eval point +
        firstCandidate.eval point * secondIntegrand.eval point := by
  rewrite [mul_derivativeEval _ _ point firstCandidateDefined secondCandidateDefined,
    first.sound point firstIntegrandDefined firstCandidateDefined,
    second.sound point secondIntegrandDefined secondCandidateDefined]
  rfl

/-- The same computed product integrand reads the checked partial-integration differential without replacing its
original owner. -/
theorem product_differentiated_eval {firstIntegrand firstCandidate secondIntegrand secondCandidate : RationalPolynomial}
    {productIntegrand productCandidate : RationalPolynomial}
    (first : Primitive.Certificate firstIntegrand firstCandidate)
    (second : Primitive.Certificate secondIntegrand secondCandidate)
    (product : Primitive.Certificate productIntegrand productCandidate)
    (product_eq : productCandidate = mul firstCandidate secondCandidate) (point : Canonical)
    (firstIntegrandDefined : firstIntegrand.Defined point) (firstCandidateDefined : firstCandidate.Defined point)
    (secondIntegrandDefined : secondIntegrand.Defined point) (secondCandidateDefined : secondCandidate.Defined point) :
    product.computation.differentiated.eval point =
      firstIntegrand.eval point * secondCandidate.eval point +
        firstCandidate.eval point * secondIntegrand.eval point := by
  rewrite [product.computation.differentiated_eq, derivative_eval, product_eq]
  exact first.product_derivative second point firstIntegrandDefined firstCandidateDefined
    secondIntegrandDefined secondCandidateDefined

/-- The checked original product integrand itself reads the partial-integration formula on its actual denominator
domain.

The third certificate binds that same original integrand to the actual product
candidate. Its original coefficient check and all factor domains are consumed;
the integrand is not replaced by the desired product-rule reading.
-/
theorem product_integrand_eval {firstIntegrand firstCandidate secondIntegrand secondCandidate : RationalPolynomial}
    {productIntegrand productCandidate : RationalPolynomial}
    (first : Primitive.Certificate firstIntegrand firstCandidate)
    (second : Primitive.Certificate secondIntegrand secondCandidate)
    (product : Primitive.Certificate productIntegrand productCandidate)
    (product_eq : productCandidate = mul firstCandidate secondCandidate) (point : Canonical)
    (productIntegrandDefined : productIntegrand.Defined point)
    (firstIntegrandDefined : firstIntegrand.Defined point) (firstCandidateDefined : firstCandidate.Defined point)
    (secondIntegrandDefined : secondIntegrand.Defined point) (secondCandidateDefined : secondCandidate.Defined point) :
    productIntegrand.eval point = firstIntegrand.eval point * secondCandidate.eval point +
      firstCandidate.eval point * secondIntegrand.eval point := by
  have productDefined : productCandidate.Defined point := by
    rewrite [product_eq]
    exact mul_defined firstCandidate secondCandidate point firstCandidateDefined secondCandidateDefined
  have original := product.sound point productIntegrandDefined productDefined
  exact original.symm.trans ((congrArg (fun expression => expression.derivativeEval point) product_eq).trans
    (first.product_derivative second point firstIntegrandDefined firstCandidateDefined
      secondIntegrandDefined secondCandidateDefined))

end Primitive.Certificate

/-- The original rational product primitive increment reads the same two original endpoint products on their
domains. -/
theorem increment_mul (left right : RationalPolynomial) (start finish : Canonical)
    (leftStart : left.Defined start) (rightStart : right.Defined start)
    (leftFinish : left.Defined finish) (rightFinish : right.Defined finish) :
    (mul left right).increment start finish =
      left.eval finish * right.eval finish - left.eval start * right.eval start := by
  dsimp only [increment]
  rewrite [mul_eval _ _ finish leftFinish rightFinish, mul_eval _ _ start leftStart rightStart]
  rfl

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
