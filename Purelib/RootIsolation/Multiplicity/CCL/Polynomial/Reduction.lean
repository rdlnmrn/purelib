module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic
public import Purelib.RationalFunctions.Reduction.ConstantDenominator

/-!
# Original and reduced exact polynomial roots

The polynomial result retains the rational-function reduction with denominator
one. Its actual nonzero common factor is constant, so this reduction preserves
all exact Gaussian-rational zeros of the original polynomial.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)

/-- The polynomial root result's constant-one denominator has natural degree zero. -/
theorem unit_denominator_degree_zero : Unit.unitDenominator.natDegree = 0 := by
  have normalized : (DensePolynomial.constant (1 : Canonical)).normalize = DensePolynomial.constant 1 :=
    DensePolynomial.normalize_constant_of_ne (by decide)
  change (DensePolynomial.constant (1 : Canonical)).normalize.coeffs.length - 1 = 0
  rewrite [normalized]
  rfl

namespace NonzeroResult

/-- An exact root of the original polynomial is a root of this result's actual reduced numerator. -/
theorem reduced_root_of_original {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (point : Canonical) (root : polynomial.eval point = 0) :
    result.rfap.input.reduction.numeratorReduced.eval point = 0 :=
  result.rfap.input.reduction.reduced_root_of_numerator_root unit_denominator_degree_zero point root

/-- An exact root of this result's reduced numerator is a root of its original polynomial. -/
theorem original_root_of_reduced {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (point : Canonical) (root : result.rfap.input.reduction.numeratorReduced.eval point = 0) :
    polynomial.eval point = 0 :=
  result.rfap.input.reduction.numerator_root_of_reduced_root unit_denominator_degree_zero point root

end NonzeroResult
end Purelib.RootIsolation.Multiplicity.CCL.Polynomial

end
