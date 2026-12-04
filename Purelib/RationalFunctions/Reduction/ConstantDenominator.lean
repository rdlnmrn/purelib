module

public import Purelib.RationalFunctions.Reduction.Factorization
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Evaluation

/-!
# Cancellation against a constant denominator

The original retained reduction factors the numerator through a nonzero
constant when the original denominator has degree zero. The same original
and reduced numerator therefore have exactly the same Gaussian-rational
zeros; no replacement reduction or factor occurrence is introduced.
-/

public section

namespace Purelib.RationalFunctions.Reduction.Basic.ReducedPair

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- A reduction of a degree-zero denominator has a degree-zero retained common factor. -/
theorem common_degree_zero {numerator denominator : CoefficientPolynomial}
    (reduced : ReducedPair numerator denominator) (degreeZero : denominator.natDegree = 0) :
    reduced.common.natDegree = 0 := by
  have balance := reduced.denominator_degree_balance
  have zeroBalance : reduced.common.natDegree + reduced.denominatorReduced.natDegree = 0 :=
    balance.trans degreeZero
  exact (Nat.eq_zero_of_add_eq_zero zeroBalance).1

/-- The same retained common factor is its nonzero constant leading coefficient. -/
theorem common_eq_constant {numerator denominator : CoefficientPolynomial}
    (reduced : ReducedPair numerator denominator) (degreeZero : denominator.natDegree = 0) :
    reduced.common = DensePolynomial.constant reduced.common.leadingCoeff :=
  reduced.common_normalized.symm.trans
    (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero reduced.common_nonzero
      (reduced.common_degree_zero degreeZero))

/-- The retained common constant is nonzero. -/
theorem common_leading_nonzero {numerator denominator : CoefficientPolynomial}
    (reduced : ReducedPair numerator denominator) : reduced.common.leadingCoeff ≠ 0 :=
  DensePolynomial.leadingCoeff_ne_zero reduced.common_nonzero

/-- Original and reduced numerator evaluations differ by the actual retained nonzero constant. -/
theorem numerator_eval_constant {numerator denominator : CoefficientPolynomial}
    (reduced : ReducedPair numerator denominator) (degreeZero : denominator.natDegree = 0)
    (point : Canonical) :
    numerator.eval point = reduced.common.leadingCoeff * reduced.numeratorReduced.eval point := by
  have identity := reduced.numerator_eval point
  rewrite [reduced.common_eq_constant degreeZero, DensePolynomial.eval_constant] at identity
  exact identity

/-- Every exact Gaussian-rational original numerator zero is a zero of its actual reduced numerator. -/
theorem reduced_root_of_numerator_root {numerator denominator : CoefficientPolynomial}
    (reduced : ReducedPair numerator denominator) (degreeZero : denominator.natDegree = 0)
    (point : Canonical) (root : numerator.eval point = 0) :
    reduced.numeratorReduced.eval point = 0 := by
  have productZero : reduced.common.leadingCoeff * reduced.numeratorReduced.eval point = 0 :=
    (reduced.numerator_eval_constant degreeZero point).symm.trans root
  have cancelled := congrArg (fun value : Canonical => reduced.common.leadingCoeff⁻¹ * value) productZero
  rewrite [← Basic.mul_assoc, Canonical.inv_mul_cancel _ reduced.common_leading_nonzero,
    Basic.one_mul, Basic.mul_zero] at cancelled
  exact cancelled

/-- Every exact Gaussian-rational reduced numerator zero is a zero of its original numerator. -/
theorem numerator_root_of_reduced_root {numerator denominator : CoefficientPolynomial}
    (reduced : ReducedPair numerator denominator) (degreeZero : denominator.natDegree = 0)
    (point : Canonical) (root : reduced.numeratorReduced.eval point = 0) :
    numerator.eval point = 0 := by
  have identity := reduced.numerator_eval_constant degreeZero point
  rewrite [root, Basic.mul_zero] at identity
  exact identity

end Purelib.RationalFunctions.Reduction.Basic.ReducedPair

end
