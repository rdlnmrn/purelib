module

import Purelib.Examples.Dynamics.Interval.ThreeCycle
import Purelib.Dynamics.Affine
import Purelib.Polynomial.Ascending.Rational.Iteration.Degree
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.RationalAffine
import Purelib.Polynomial.Dense.Rational.Map.Gaussian

/-!
# Quadratic cycle and return-polynomial regressions

The original quadratic cycle supplies actual coherent Horner comparisons.
Its derived degree bound then covers return polynomials at periods one to four.
-/

namespace TestPurelib.Dynamics.Interval.Degree

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

/-- The original quadratic in the normalized dense rational representation. -/
private abbrev quadraticDense := Rational.Ascending.ofAscending quadratic

/-- The same dense table with its rational coefficients embedded on the Gaussian real axis. -/
private abbrev quadraticGaussian := Dense.Rational.Map.Gaussian.gaussianPolynomial quadraticDense

/-- The original cycle's first exact coherent point. -/
private abbrev first := Coherence.exact (⟨-1, 0⟩ : Gaussian.Basic.Canonical)

/-- The original cycle's second exact coherent point. -/
private abbrev second := Coherence.exact (⟨0, 0⟩ : Gaussian.Basic.Canonical)

/-- The original cycle's third exact coherent point. -/
private abbrev third := Coherence.exact (⟨1, 0⟩ : Gaussian.Basic.Canonical)

/-- Exact Horner evaluation carries the first retained cycle point to the second. -/
private def firstStep : NamedEquivalent (Horner.polynomialEval quadraticGaussian first).name second.name := by
  have evaluated : quadraticGaussian.eval (⟨-1, 0⟩ : Gaussian.Basic.Canonical) = ⟨0, 0⟩ := by
    change quadraticGaussian.eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate (-1)) = _
    rewrite [Dense.Rational.Map.Gaussian.eval_gaussianPolynomial,
      Rational.Ascending.eval_ofAscending, quadratic_cycle.1]
    rfl
  have actual := Horner.polynomialEval_exact quadraticGaussian (⟨-1, 0⟩ : Gaussian.Basic.Canonical)
  rw [evaluated] at actual
  exact actual

/-- Exact Horner evaluation carries the second retained cycle point to the third. -/
private def secondStep : NamedEquivalent (Horner.polynomialEval quadraticGaussian second).name third.name := by
  have evaluated : quadraticGaussian.eval (⟨0, 0⟩ : Gaussian.Basic.Canonical) = ⟨1, 0⟩ := by
    change quadraticGaussian.eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate 0) = _
    rewrite [Dense.Rational.Map.Gaussian.eval_gaussianPolynomial,
      Rational.Ascending.eval_ofAscending, quadratic_cycle.2.1]
    rfl
  have actual := Horner.polynomialEval_exact quadraticGaussian (⟨0, 0⟩ : Gaussian.Basic.Canonical)
  rw [evaluated] at actual
  exact actual

/-- Exact Horner evaluation carries the third retained cycle point back to the first. -/
private def thirdStep : NamedEquivalent (Horner.polynomialEval quadraticGaussian third).name first.name := by
  have evaluated : quadraticGaussian.eval (⟨1, 0⟩ : Gaussian.Basic.Canonical) = ⟨-1, 0⟩ := by
    change quadraticGaussian.eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate 1) = _
    rewrite [Dense.Rational.Map.Gaussian.eval_gaussianPolynomial,
      Rational.Ascending.eval_ofAscending, quadratic_cycle.2.2]
    rfl
  have actual := Horner.polynomialEval_exact quadraticGaussian (⟨1, 0⟩ : Gaussian.Basic.Canonical)
  rw [evaluated] at actual
  exact actual

/-- The original first and second exact cycle points have different readings. -/
private theorem distinct : ¬ Nonempty (NamedEquivalent second.name first.name) := by
  intro purported
  cases purported with
  | intro comparison =>
    have equal := comparison.constant_samples_eq
      (⟨0, 0⟩ : Gaussian.Basic.Canonical) ⟨-1, 0⟩ (fun _ => rfl) (fun _ => rfl)
    have realEqual := congrArg Gaussian.Basic.Canonical.re equal
    exact (show (0 : Fraction.Rational) ≠ -1 by decide +kernel) realEqual

/-- The cycle itself supplies the source-degree premise used by the return theorem. -/
private theorem quadraticDegree : 2 ≤ quadraticDense.natDegree :=
  Horner.RationalAffine.two_le_degree_of_three_cycle quadraticDense
    (Rational.Ascending.ofAscending_normalized quadratic) first second third
    firstStep secondStep thirdStep distinct

example (slope : Fraction.Rational) (intercept : Gaussian.Basic.Canonical)
    (stepOne : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) first)
        (Coherence.exact intercept)).name second.name)
    (stepTwo : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) second)
        (Coherence.exact intercept)).name third.name)
    (stepThree : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) third)
        (Coherence.exact intercept)).name first.name) : False :=
  Horner.RationalAffine.threeCycleImpossible slope intercept first second third
    stepOne stepTwo stepThree distinct

example (slope intercept x0 x1 x2 : Fraction.Rational)
    (h0 : slope * x0 + intercept = x1)
    (h1 : slope * x1 + intercept = x2)
    (h2 : slope * x2 + intercept = x0)
    (hNe : x1 ≠ x0) : False :=
  Purelib.Dynamics.Affine.threeCycleImpossible_rational slope intercept x0 x1 x2 h0 h1 h2 hNe

example (slope : Fraction.Rational) (intercept x0 x1 x2 : Gaussian.Basic.Canonical)
    (h0 : (⟨slope, 0⟩ : Gaussian.Basic.Canonical) * x0 + intercept = x1)
    (h1 : (⟨slope, 0⟩ : Gaussian.Basic.Canonical) * x1 + intercept = x2)
    (h2 : (⟨slope, 0⟩ : Gaussian.Basic.Canonical) * x2 + intercept = x0)
    (hNe : x1 ≠ x0) : False :=
  Purelib.Dynamics.Affine.threeCycleImpossible_gaussian slope intercept x0 x1 x2 h0 h1 h2 hNe

example : (Iteration.Degree.returnPolynomial quadratic 0).isZero = true := by decide +kernel

example (position : Fin 4) :
    (Iteration.Degree.returnPolynomial quadratic (position.val + 1)).isZero = false :=
  Iteration.Degree.returnPolynomial_nonzero quadratic quadraticDegree
    (position.val + 1) (Nat.zero_lt_succ position.val)

example (position : Fin 4) :
    (Rational.Ascending.ofAscending (Iteration.iterate quadratic (position.val + 1))).natDegree =
      2 ^ (position.val + 1) := by
  have degree := (Iteration.Degree.iterate_leading quadratic quadraticDegree (position.val + 1)).degree_eq
  have sourceDegree : quadraticDense.natDegree = 2 := by decide +kernel
  rewrite [sourceDegree] at degree
  exact degree

example : (Iteration.Degree.returnPolynomial quadratic 1).eval (-1) = 1 := by
  rewrite [Iteration.Degree.eval_returnPolynomial]
  change Evaluation.scalarEval (-1) quadratic - (-1) = 1
  rewrite [quadratic_cycle.1]
  decide +kernel

example : (Iteration.Degree.returnPolynomial quadratic 2).eval (-1) = 2 := by
  rewrite [Iteration.Degree.eval_returnPolynomial]
  change Evaluation.scalarEval (Evaluation.scalarEval (-1) quadratic) quadratic - (-1) = 2
  rewrite [quadratic_cycle.1, quadratic_cycle.2.1]
  decide +kernel

example : (Iteration.Degree.returnPolynomial quadratic 3).eval (-1) = 0 := by
  rewrite [Iteration.Degree.eval_returnPolynomial]
  change Evaluation.scalarEval (Evaluation.scalarEval (Evaluation.scalarEval (-1) quadratic) quadratic)
    quadratic - (-1) = 0
  rewrite [quadratic_cycle.1, quadratic_cycle.2.1, quadratic_cycle.2.2]
  decide +kernel

example : (Iteration.Degree.returnPolynomial quadratic 4).eval (-1) = 1 := by
  rewrite [Iteration.Degree.eval_returnPolynomial]
  change Evaluation.scalarEval (Evaluation.scalarEval (Evaluation.scalarEval
    (Evaluation.scalarEval (-1) quadratic) quadratic) quadratic) quadratic - (-1) = 1
  rewrite [quadratic_cycle.1, quadratic_cycle.2.1, quadratic_cycle.2.2, quadratic_cycle.1]
  decide +kernel

end TestPurelib.Dynamics.Interval.Degree
