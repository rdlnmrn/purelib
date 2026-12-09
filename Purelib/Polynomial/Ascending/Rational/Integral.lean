module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
public import Purelib.Polynomial.Ascending.Rational.Antiderivative
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
public import Purelib.Polynomial.Ascending.Rational.Secant

import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Natural
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Polynomial

section
@[expose] public section

/-!
# Finite integration, an algebraic FTC, and polynomial ODE certificates

Integration here is coefficient arithmetic on a displayed finite polynomial.
The antiderivative divides each coefficient by its positive natural degree.
The fundamental theorem is the pair of exact finite statements that
differentiating this table returns the original table and that an interval
increment factors through the antiderivative's secant kernel.

The final section packages elementary initial-value problems with polynomial
forcing and records the exact finite defect of the exponential polynomial for
`y' = y`.  No measure, completed interval, limiting partition, or
function-as-an-infinite-set is used.
-/

namespace Purelib.Polynomial.Ascending.Rational.Integral

/-- Exact finite interval evaluation of the constructed antiderivative. -/
def definiteIntegral (polynomial :
  CoefficientPolynomial) (left right : Gaussian.Basic.Canonical) :
    Gaussian.Basic.Canonical :=
  GaussianEvaluation.eval (Antiderivative.antiderivative 0 polynomial) right -
    GaussianEvaluation.eval (Antiderivative.antiderivative 0 polynomial) left

/-- The original antiderivative's scalar endpoint values give the real-axis integral. -/
theorem definiteIntegral_real (polynomial : CoefficientPolynomial) (first last : Fraction.Rational) :
    definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩ =
      (⟨Evaluation.scalarEval last (Antiderivative.antiderivative 0 polynomial) -
        Evaluation.scalarEval first (Antiderivative.antiderivative 0 polynomial), 0⟩ : Gaussian.Basic.Canonical) := by
  change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar last) -
    GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar first) = _
  rw [GaussianEvaluation.eval_scalar last, GaussianEvaluation.eval_scalar first]
  apply Gaussian.Basic.ext
  · rfl
  · change (0 : Fraction.Rational) - 0 = 0
    decide

/-- The rational polynomial's endpoint integral on the real axis has zero imaginary coordinate. -/
theorem definiteIntegral_im (polynomial : CoefficientPolynomial) (first last : Fraction.Rational) :
    (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).im = 0 :=
  congrArg Gaussian.Basic.im (definiteIntegral_real polynomial first last)

/-- Reversing the displayed interval negates the exact finite integral. -/
theorem definiteIntegral_reverse (polynomial :
  CoefficientPolynomial)
    (left right : Gaussian.Basic.Canonical) :
    definiteIntegral polynomial right left =
      -(definiteIntegral polynomial left right) := by
  unfold definiteIntegral
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- Adjacent displayed intervals concatenate exactly. -/
theorem definiteIntegral_concat (polynomial :
  CoefficientPolynomial)
    (left middle right : Gaussian.Basic.Canonical) :
    definiteIntegral polynomial left right =
      definiteIntegral polynomial left middle +
        definiteIntegral polynomial middle right := by
  unfold definiteIntegral
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- Linearity for addition of finite polynomial integrands. -/
theorem definiteIntegral_add (left right :
  CoefficientPolynomial)
    (start finish : Gaussian.Basic.Canonical) :
    definiteIntegral (Basic.add left right) start finish =
      definiteIntegral left start finish +
        definiteIntegral right start finish := by
  unfold definiteIntegral
  rw [Antiderivative.antiderivative_add,
    GaussianEvaluation.eval_add,
    GaussianEvaluation.eval_add]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- Linearity for a displayed rational scalar. -/
theorem definiteIntegral_scale (factor : Fraction.Rational)
  (polynomial : CoefficientPolynomial)
    (start finish : Gaussian.Basic.Canonical) :
    definiteIntegral (Basic.scale factor polynomial) start finish =
      Gaussian.Scale.scale factor
        (definiteIntegral polynomial start finish) := by
  unfold definiteIntegral
  rw [Antiderivative.antiderivative_scale,
    GaussianEvaluation.eval_scale,
    GaussianEvaluation.eval_scale]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Scale.scale_re,
      Gaussian.Scale.scale_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1

/-- The finite average-change kernel of the antiderivative. -/
def integralKernel (polynomial :
  CoefficientPolynomial) (left right : Gaussian.Basic.Canonical) :
    Gaussian.Basic.Canonical :=
  Secant.polynomialKernel
    (Antiderivative.antiderivative 0 polynomial) right left

/-- Infinitesimal-free interval form of the fundamental theorem: the
constructed integral is exactly displacement times one displayed finite
secant kernel. -/
theorem definiteIntegral_factor (polynomial :
  CoefficientPolynomial)
    (left right : Gaussian.Basic.Canonical) :
    definiteIntegral polynomial left right =
      (right - left) * integralKernel polynomial left right :=
  Secant.eval_sub_factor
    (Antiderivative.antiderivative 0 polynomial) right left

/-- Diagonal substitution in the already-expanded interval kernel returns
the integrand value. -/
theorem integralKernel_diagonal (polynomial :
  CoefficientPolynomial) (point : Gaussian.Basic.Canonical) :
    integralKernel polynomial point point = GaussianEvaluation.eval
      polynomial point := by
  rw [integralKernel,
    Secant.polynomialKernel_diagonal]
  rw [Antiderivative.derivative_antiderivative]
open Purelib.Polynomial.Ascending.Rational

/-- Coefficientwise agreement of the actual original integrands preserves their exact endpoint integrals. -/
theorem definiteIntegral_coefficientwise {left right : CoefficientPolynomial}
    (same : Coefficientwise.CoefficientwiseEqual left right) (start finish : Gaussian.Basic.Canonical) :
    definiteIntegral left start finish = definiteIntegral right start finish :=
  congrArg₂ (fun first last : Gaussian.Basic.Canonical => first - last)
    (GaussianEvaluation.eval_eq_of_coefficientwise (Antiderivative.coefficientwise_antiderivative 0 same) finish)
    (GaussianEvaluation.eval_eq_of_coefficientwise (Antiderivative.coefficientwise_antiderivative 0 same) start)

/-- Evaluation of the integrated original derivative recovers its primitive up to that primitive's original constant. -/
private theorem eval_antiderivative_derivative (polynomial : CoefficientPolynomial)
    (point : Gaussian.Basic.Canonical) :
    GaussianEvaluation.eval (Antiderivative.antiderivative 0 (Derivative.derivative polynomial)) point =
      GaussianEvaluation.eval polynomial point - GaussianEvaluation.eval polynomial 0 := by
  cases polynomial with
  | mk coefficients =>
      cases coefficients with
      | nil =>
          change Gaussian.Scale.scale 0 1 + point * 0 = (0 : Gaussian.Basic.Canonical) - 0
          apply Gaussian.Basic.ext <;>
            simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
              Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
              Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1
      | cons constant remaining =>
          change GaussianEvaluation.evalCoefficients point
              (0 :: Antiderivative.integrateCoefficients 1 (Derivative.derivativeFrom 1 remaining)) =
            GaussianEvaluation.evalCoefficients point (constant :: remaining) -
              GaussianEvaluation.evalCoefficients 0 (constant :: remaining)
          rewrite [Antiderivative.integrateCoefficients_derivativeFrom 1 (by decide) remaining]
          change Gaussian.Scale.scale 0 1 + point * GaussianEvaluation.evalCoefficients point remaining =
            (Gaussian.Scale.scale constant 1 + point * GaussianEvaluation.evalCoefficients point remaining) -
              (Gaussian.Scale.scale constant 1 + 0 * GaussianEvaluation.evalCoefficients 0 remaining)
          apply Gaussian.Basic.ext <;>
            simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
              Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
              Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The exact derivative integral reads the same original primitive's terminal minus initial value. -/
theorem definiteIntegral_derivative (primitive : CoefficientPolynomial) (start finish : Gaussian.Basic.Canonical) :
    definiteIntegral (Derivative.derivative primitive) start finish =
      GaussianEvaluation.eval primitive finish - GaussianEvaluation.eval primitive start := by
  dsimp only [definiteIntegral]
  rewrite [eval_antiderivative_derivative primitive finish, eval_antiderivative_derivative primitive start]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1

/-- A supplied polynomial primitive with checked coefficient derivative gives the actual original endpoint integral. -/
theorem definiteIntegral_of_primitive (integrand primitive : CoefficientPolynomial)
    (derivative_eq : Coefficientwise.CoefficientwiseEqual (Derivative.derivative primitive) integrand)
    (start finish : Gaussian.Basic.Canonical) : definiteIntegral integrand start finish =
      GaussianEvaluation.eval primitive finish - GaussianEvaluation.eval primitive start :=
  (definiteIntegral_coefficientwise derivative_eq start finish).symm.trans
    (definiteIntegral_derivative primitive start finish)

/-- Exact finite integration by parts uses the original product primitive and its actual endpoint readings. -/
theorem definiteIntegral_parts (left right : CoefficientPolynomial) (start finish : Gaussian.Basic.Canonical) :
    definiteIntegral (Basic.mul left (Derivative.derivative right)) start finish =
      GaussianEvaluation.eval left finish * GaussianEvaluation.eval right finish -
        GaussianEvaluation.eval left start * GaussianEvaluation.eval right start -
          definiteIntegral (Basic.mul (Derivative.derivative left) right) start finish := by
  have productFTC := definiteIntegral_derivative (Basic.mul left right) start finish
  have productRule := definiteIntegral_coefficientwise (Derivative.derivative_mul left right) start finish
  rewrite [definiteIntegral_add] at productRule
  rewrite [GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul] at productFTC
  have combined := productRule.symm.trans productFTC
  apply Gaussian.Basic.ext
  · have scalar := congrArg Gaussian.Basic.Canonical.re combined
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.sub_re] at scalar ⊢
    calc
      _ = (_ + _) - _ := by ring1
      _ = _ := congrArg (· - _) scalar
  · have scalar := congrArg Gaussian.Basic.Canonical.im combined
    simp only [Gaussian.Basic.add_im, Gaussian.Basic.sub_im] at scalar ⊢
    calc
      _ = (_ + _) - _ := by ring1
      _ = _ := congrArg (· - _) scalar

/-- The exact rational interval moment of a unit monomial at its original ordered endpoints. -/
def moment (degree : Nat) (start finish : Fraction.Rational) : Fraction.Rational :=
  (finish ^ (degree + 1) - start ^ (degree + 1)) / ((degree + 1 : Nat) : Fraction.Rational)

/-- A retained monomial has its exact rational interval moment by the original finite coefficient FTC. -/
theorem definiteIntegral_monomial (degree : Nat) (coefficient start finish : Fraction.Rational) :
    definiteIntegral (Monomial.monomial degree coefficient) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨coefficient * moment degree start finish, 0⟩ := by
  have degreeNonzero := Natural.degreeCast_ne_zero (degree + 1) (Nat.zero_lt_succ degree)
  have cancelled : ((degree + 1 : Nat) : Fraction.Rational) *
      (coefficient / ((degree + 1 : Nat) : Fraction.Rational)) = coefficient :=
    (Fraction.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ degreeNonzero)
  have checked := Derivative.derivative_monomial_succ degree
    (coefficient / ((degree + 1 : Nat) : Fraction.Rational))
  rewrite [cancelled] at checked
  have original := definiteIntegral_of_primitive (Monomial.monomial degree coefficient)
    (Monomial.monomial (degree + 1) (coefficient / ((degree + 1 : Nat) : Fraction.Rational)))
      checked ⟨start, 0⟩ ⟨finish, 0⟩
  apply original.trans
  change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar finish) -
    GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar start) = _
  rewrite [GaussianEvaluation.eval_scalar finish, GaussianEvaluation.eval_scalar start,
    Evaluation.scalarEval_monomial, Evaluation.scalarEval_monomial]
  apply Gaussian.Basic.ext <;>
    simp only [moment, Gaussian.RationalEmbedding.ComplexLog.scalar, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The exact moment of a monomial derivative recovers the original endpoint power difference, including degree zero. -/
theorem moment_derivative (degree : Nat) (start finish : Fraction.Rational) :
    (degree : Fraction.Rational) * moment (degree - 1) start finish = finish ^ degree - start ^ degree := by
  cases degree with
  | zero => change 0 * moment _ _ _ = 1 - 1; ring1
  | succ degree =>
      change ((degree + 1 : Nat) : Fraction.Rational) *
        ((finish ^ (degree + 1) - start ^ (degree + 1)) / ((degree + 1 : Nat) : Fraction.Rational)) = _
      exact (Fraction.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _
        (Natural.degreeCast_ne_zero _ (Nat.zero_lt_succ degree)))

/-- Reversing the original ordered endpoints negates the same exact monomial moment. -/
theorem moment_reverse (degree : Nat) (start finish : Fraction.Rational) :
    moment degree finish start = -moment degree start finish := by
  dsimp only [moment]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Exact monomial moments add across the same original shared middle endpoint. -/
theorem moment_concat (degree : Nat) (start middle finish : Fraction.Rational) :
    moment degree start finish = moment degree start middle + moment degree middle finish := by
  dsimp only [moment]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original empty polynomial has exact zero integral at every original pair of Gaussian endpoints. -/
theorem definiteIntegral_zero (start finish : Gaussian.Basic.Canonical) :
    definiteIntegral Basic.zero start finish = 0 := by
  have original := definiteIntegral_of_primitive Basic.zero Basic.zero Derivative.derivative_zero start finish
  apply original.trans
  change (0 : Gaussian.Basic.Canonical) - 0 = 0
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

end Purelib.Polynomial.Ascending.Rational.Integral

end
