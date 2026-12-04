module

public import Purelib.Polynomial.Ascending.Rational.Secant
import Purelib.Polynomial.Ascending.Rational.Coefficientwise
import Purelib.Tactic.Ring

/-!
# Coefficient transports of the retained polynomial secant

Zero-padded coefficient equality and rational scaling act on the original
finite secant kernels. These laws preserve table lengths and trailing zeros;
they do not infer a derivative identity from sampled polynomial values.
-/

namespace Purelib.Polynomial.Ascending.Rational.Secant

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Basic (CoefficientPolynomial)

/-- An actual zero-padded zero table has a zero original kernel, by structural recursion on that table. -/
private theorem coefficientsKernel_eq_nil (first second : Canonical) :
    ∀ right : List Rational,
      (∀ degree, Basic.coefficientCoefficients [] degree = Basic.coefficientCoefficients right degree) →
      coefficientsKernel first second [] = coefficientsKernel first second right
  | [], _ => rfl
  | _ :: tail, equal => by
      have tailEqual : ∀ degree, Basic.coefficientCoefficients [] degree =
          Basic.coefficientCoefficients tail degree := fun degree => equal (degree + 1)
      have value := GaussianEvaluation.evalCoefficients_eq_of_coefficients_eq first [] tail tailEqual
      have kernel := coefficientsKernel_eq_nil first second tail tailEqual
      rewrite [coefficientsKernel_nil, coefficientsKernel_cons, ← value, ← kernel,
        GaussianEvaluation.evalCoefficients_nil, coefficientsKernel_nil]
      change (0 : Canonical) = 0 + second * 0
      rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
      rfl

/-- Equal zero-padded coefficient tables give equal original finite secant kernels. -/
private theorem coefficientsKernel_congr (first second : Canonical) :
    ∀ left right : List Rational,
      (∀ degree, Basic.coefficientCoefficients left degree = Basic.coefficientCoefficients right degree) →
      coefficientsKernel first second left = coefficientsKernel first second right
  | [], right, equal => coefficientsKernel_eq_nil first second right equal
  | head :: tail, [], equal =>
      (coefficientsKernel_eq_nil first second (head :: tail) (fun degree => (equal degree).symm)).symm
  | _ :: leftTail, _ :: rightTail, equal => by
      have tailEqual : ∀ degree, Basic.coefficientCoefficients leftTail degree =
          Basic.coefficientCoefficients rightTail degree := fun degree => equal (degree + 1)
      rewrite [coefficientsKernel_cons, coefficientsKernel_cons]
      rewrite [GaussianEvaluation.evalCoefficients_eq_of_coefficients_eq first leftTail rightTail tailEqual,
        coefficientsKernel_congr first second leftTail rightTail tailEqual]
      rfl

/-- Scaling the original coefficient list scales its same two-point secant kernel. -/
private theorem coefficientsKernel_scale (factor : Rational) (first second : Canonical) :
    ∀ coefficients : List Rational,
      coefficientsKernel first second (coefficients.map (factor * ·)) =
        Gaussian.Scale.scale factor (coefficientsKernel first second coefficients)
  | [] => by
      change coefficientsKernel first second [] = Gaussian.Scale.scale factor (coefficientsKernel first second [])
      rewrite [coefficientsKernel_nil]
      apply Gaussian.Basic.ext <;>
        simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
          Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1
  | head :: tail => by
      change coefficientsKernel first second ((factor * head) :: tail.map (factor * ·)) =
        Gaussian.Scale.scale factor (coefficientsKernel first second (head :: tail))
      rewrite [coefficientsKernel_cons, coefficientsKernel_cons]
      rewrite [GaussianEvaluation.evalCoefficients_map_scale, coefficientsKernel_scale factor first second tail]
      apply Gaussian.Basic.ext <;>
        simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
          Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

public section

/-- Zero-padded coefficient equality preserves the actual polynomial secant, including at equal arguments. -/
theorem polynomialKernel_congr {left right : CoefficientPolynomial}
    (equal : Coefficientwise.CoefficientwiseEqual left right) (first second : Canonical) :
    polynomialKernel left first second = polynomialKernel right first second :=
  coefficientsKernel_congr first second left.coefficients right.coefficients equal

/-- Rational scaling acts on the original polynomial secant without replacing its retained coefficient table. -/
theorem polynomialKernel_scale (factor : Rational) (polynomial : CoefficientPolynomial) (first second : Canonical) :
    polynomialKernel (Basic.scale factor polynomial) first second =
      Gaussian.Scale.scale factor (polynomialKernel polynomial first second) :=
  coefficientsKernel_scale factor first second polynomial.coefficients

/-- A table coefficientwise equal to a constant has an actual zero secant kernel at every pair of points. -/
theorem polynomialKernel_constant {polynomial : CoefficientPolynomial} (value : Rational)
    (equal : Coefficientwise.CoefficientwiseEqual polynomial (Basic.constant value)) (first second : Canonical) :
    polynomialKernel polynomial first second = 0 := by
  rewrite [polynomialKernel_congr equal first second]
  change (0 : Canonical) + second * 0 = 0
  rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
  rfl

end

end Purelib.Polynomial.Ascending.Rational.Secant
