module

import Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples
meta import Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples

/-! Fixed signed-sample checks for an exact rational endpoint and the identity polynomial. -/

namespace TestPurelib.Polynomial.RealSamples

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- The nonconstant rational polynomial `x`. -/
private def polynomial : Basic.CoordinatePolynomial := ⟨[1, 0]⟩

/-- The exact rational endpoint at negative one. -/
private def negative := Coherence.exact (⟨-1, 0⟩ : Canonical)

/-- The exact rational endpoint at zero. -/
private def zero := Coherence.exact (0 : Canonical)

/-- The exact rational endpoint at one. -/
private def positive := Coherence.exact (⟨1, 0⟩ : Canonical)

/-- The exact endpoints negative one and zero retain a unit strict gap. -/
private def negativeOrder : RealOrder.Strict negative zero where
  firstState := negative.name.state
  firstPersists := fun possible => possible
  secondState := zero.name.state
  secondPersists := fun possible => possible
  gap := 1
  positive := by decide
  lower := by
    intro x y firstPossible secondPossible
    change x = (⟨-1, 0⟩ : Canonical) at firstPossible
    change y = (0 : Canonical) at secondPossible
    subst x
    subst y
    decide

/-- The exact endpoints zero and one retain a unit strict gap. -/
private def positiveOrder : RealOrder.Strict zero positive where
  firstState := zero.name.state
  firstPersists := fun possible => possible
  secondState := positive.name.state
  secondPersists := fun possible => possible
  gap := 1
  positive := by decide
  lower := by
    intro x y firstPossible secondPossible
    change x = (0 : Canonical) at firstPossible
    change y = (⟨1, 0⟩ : Canonical) at secondPossible
    subst x
    subst y
    decide

/-- A displayed real rational is operationally equal to its own conjugate. -/
private def exactReal (point : Fraction.Rational) :
    NamedEquivalent (Coherence.exact (⟨point, 0⟩ : Canonical)).name
      (Coherence.exact (⟨point, 0⟩ : Canonical)).conj.name := by
  have same : Canonical.conj (⟨point, 0⟩ : Canonical) = ⟨point, 0⟩ := by
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · change -(0 : Fraction.Rational) = 0
      decide
  have conjugated := CoherentNamed.conj_exact (⟨point, 0⟩ : Canonical)
  rw [same] at conjugated
  exact conjugated.symm

/-- Pay both actual transported polynomial-sign requests at the exact endpoints. -/
private def check : IO Unit := do
  have negativeValue : (Map.Gaussian.gaussianPolynomial polynomial).eval (⟨-1, 0⟩ : Canonical) = ⟨-1, 0⟩ := by
    decide
  have negativeEvaluated : NamedEquivalent
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) negative).name negative.name := by
    have original := Horner.polynomialEval_exact (Map.Gaussian.gaussianPolynomial polynomial)
      (⟨-1, 0⟩ : Canonical)
    rw [negativeValue] at original
    exact original
  let negativeSign := (negativeOrder.replaceFirst negativeEvaluated.symm).2.val
  let negativeSelected := RealSamples.selectNegative polynomial negative (exactReal (-1)) negativeSign
  let negativeIndex : Nat := negativeSelected.2.val.firstState
  let negativeSample := (RealProjection.source negative).sample negativeIndex
  unless negativeSample.im = 0 ∧ polynomial.eval negativeSample.re < 0 ∧ 0 < negativeSelected.2.val.gap do
    throw (IO.userError "negative paid sign did not reach the retained real sample")
  have positiveValue : (Map.Gaussian.gaussianPolynomial polynomial).eval (⟨1, 0⟩ : Canonical) = ⟨1, 0⟩ := by
    decide
  have positiveEvaluated : NamedEquivalent
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) positive).name positive.name := by
    have original := Horner.polynomialEval_exact (Map.Gaussian.gaussianPolynomial polynomial)
      (⟨1, 0⟩ : Canonical)
    rw [positiveValue] at original
    exact original
  let positiveSign := (positiveOrder.replaceSecond positiveEvaluated.symm).2.val
  let positiveSelected := RealSamples.selectPositive polynomial positive (exactReal 1) positiveSign
  let positiveIndex : Nat := positiveSelected.2.val.secondState
  let positiveSample := (RealProjection.source positive).sample positiveIndex
  unless positiveSample.im = 0 ∧ 0 < polynomial.eval positiveSample.re ∧ 0 < positiveSelected.2.val.gap do
    throw (IO.userError "positive paid sign did not reach the retained real sample")

#eval check

end TestPurelib.Polynomial.RealSamples
