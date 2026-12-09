module

public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Ascending.Rational.Evaluation.Composition
import Purelib.Polynomial.Ascending.Rational.Integral.Bernstein
import Purelib.Polynomial.Ascending.Rational.Integral.Substitution
import Purelib.Tactic.Ring

/-! # Order bounds for the original finite polynomial integrals -/

namespace Purelib.Polynomial.Ascending.Rational.Integral

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

public section

/-- A uniform upper bound gives a sharp bound on the original finite endpoint integral.

An affine pullback transports the bound on an arbitrary ordered rational
interval to the unit-interval Bernstein average.
-/
theorem definiteIntegral_le (polynomial : CoefficientPolynomial) (first last upper : Rational)
    (ordered : first ≤ last)
    (bounded : ∀ time : Rational, first ≤ time → time ≤ last → Evaluation.scalarEval time polynomial ≤ upper) :
    (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re ≤ (last - first) * upper := by
  let width := last - first
  let affine := Ascending.Rational.Basic.linear first width
  have widthNonnegative : 0 ≤ width := Arithmetic.sub_nonneg_direct ordered
  have atPoint (x : Rational) :
      GaussianEvaluation.eval affine ⟨x, 0⟩ = ⟨first + width * x, 0⟩ := by
    change GaussianEvaluation.eval affine (Gaussian.RationalEmbedding.ComplexLog.scalar x) = _
    rw [GaussianEvaluation.eval_scalar, Evaluation.scalarEval_linear]
    rfl
  have substitution := definiteIntegral_pullback polynomial affine ⟨0, 0⟩ ⟨1, 0⟩
  rw [atPoint 0, atPoint 1,
    show first + width * 0 = first by ring1,
    show first + width * 1 = last by dsimp only [width]; ring1] at substitution
  have comparison := definiteIntegral_unit_le (pullback polynomial affine) (width * upper) (by
    intro time nonnegative atMostOne
    dsimp only [pullback]
    rw [Evaluation.scalarEval_mul, Derivative.linear, Evaluation.Composition.scalarEval_compose,
      Evaluation.scalarEval_linear]
    have atConstant : Evaluation.scalarEval time (Ascending.Rational.Basic.constant width) = width := by
      change width + time * 0 = width
      ring1
    rw [atConstant]
    have lower : first ≤ first + width * time :=
      (show first = first + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.mul_nonneg_direct widthNonnegative nonnegative))
    have higher : first + width * time ≤ last :=
      (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct atMostOne widthNonnegative)).trans_eq
          (by dsimp only [width]; ring1)
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (bounded _ lower higher) widthNonnegative)
  rw [substitution] at comparison
  exact comparison

/-- A whole-interval lower coefficient bound bounds the real coordinate of the same original endpoint integral.

Exact integral linearity transports the upper bound on the negatively scaled coefficient table.
-/
theorem le_definiteIntegral (polynomial : CoefficientPolynomial) (first last lower : Rational)
    (ordered : first ≤ last)
    (bounded : ∀ time : Rational, first ≤ time → time ≤ last → lower ≤ Evaluation.scalarEval time polynomial) :
    (last - first) * lower ≤ (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re := by
  have negated := definiteIntegral_le (Basic.scale (-1) polynomial) first last (-lower) ordered (by
    intro time start stop
    rewrite [Evaluation.scalarEval_scale]
    exact (show -1 * Evaluation.scalarEval time polynomial = -Evaluation.scalarEval time polynomial by ring1).trans_le
      (Arithmetic.neg_le_neg_direct (bounded time start stop)))
  rewrite [definiteIntegral_scale, Gaussian.Scale.scale_re] at negated
  have reversed := Arithmetic.neg_le_neg_direct negated
  exact (show (last - first) * lower = -((last - first) * -lower) by ring1).trans_le
    (reversed.trans_eq (by ring1))

/-- Genuine whole-interval coefficient bounds enclose the same original finite polynomial endpoint integral. -/
theorem definiteIntegral_bounds (polynomial : CoefficientPolynomial) (first last lower upper : Rational)
    (ordered : first ≤ last)
    (bounded : ∀ time : Rational, first ≤ time → time ≤ last →
      lower ≤ Evaluation.scalarEval time polynomial ∧ Evaluation.scalarEval time polynomial ≤ upper) :
    (last - first) * lower ≤ (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re ∧
      (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re ≤ (last - first) * upper :=
  ⟨le_definiteIntegral polynomial first last lower ordered (fun time start stop => (bounded time start stop).1),
    definiteIntegral_le polynomial first last upper ordered (fun time start stop => (bounded time start stop).2)⟩

/-- A nonnegative original polynomial coefficient throughout an ordered interval gives a nonnegative actual integral. -/
theorem definiteIntegral_nonneg (polynomial : CoefficientPolynomial) (first last : Rational)
    (ordered : first ≤ last)
    (nonnegative : ∀ time : Rational, first ≤ time → time ≤ last → 0 ≤ Evaluation.scalarEval time polynomial) :
    0 ≤ (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re :=
  (show (0 : Rational) = (last - first) * 0 by ring1).trans_le
    (le_definiteIntegral polynomial first last 0 ordered nonnegative)

end

end Purelib.Polynomial.Ascending.Rational.Integral
