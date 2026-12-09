module

public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Dense.Gaussian.Fibre
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation
import Purelib.Tactic.Ring

/-!
# Constant fibres of original power polynomials

Changing the radicand is the constant-value fibre of the original monic
power polynomial. The structural coefficient equality, positive degree
and original derivative are retained for the complete translated polynomial.
-/

public section

namespace Purelib.Polynomial.Power.Gaussian

open Purelib
open Purelib.Data
open Purelib.Polynomial

/-- The constant fibre of the original power polynomial is the same power polynomial with the target radicand. -/
theorem fibre_polynomial_eq (source target : Data.Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) :
    Dense.Gaussian.Fibre.polynomial (rootPolynomial source degree) (target - source) =
      rootPolynomial target degree := by
  apply Dense.Extensionality.normalized_eq_of_sub_isZero
    (Dense.Basic.DensePolynomial.normalize_sub _ _) (rootPolynomial_normalized target degree)
  apply Dense.Gaussian.NonzeroEvaluation.difference_isZero_of_candidate_evals
  intro point _member
  calc
    _ = (rootPolynomial source degree).eval point - (target - source) :=
      Dense.Gaussian.Fibre.eval (rootPolynomial source degree) (target - source) point
    _ = (rootPolynomial target degree).eval point := by
      rw [rootPolynomial_eval, rootPolynomial_eval]
      ring1

/-- Constant fibre translation preserves the complete original power derivative coefficient table. -/
theorem fibre_derivative_eq (source target : Data.Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) :
    Dense.Gaussian.GCD.derivative (Dense.Gaussian.Fibre.polynomial (rootPolynomial source degree) (target - source)) =
      Dense.Gaussian.GCD.derivative (rootPolynomial source degree) := by
  rw [fibre_polynomial_eq]
  exact derivative_polynomial_eq target source degree

/-- The constant fibre retains the original positive power degree for every target radicand. -/
theorem fibre_degree (source target : Data.Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) :
    (Dense.Gaussian.Fibre.polynomial (rootPolynomial source degree) (target - source)).natDegree = degree.value := by
  rw [fibre_polynomial_eq, rootPolynomial_degree]

end Purelib.Polynomial.Power.Gaussian
