module

import Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealInterval
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! Fixed endpoint and strict-interior checks for closed-interval range transport. -/

namespace TestPurelib.Polynomial.ClosedInterval

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- The fixed closed interval from zero to one. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- The original exact real channel at the supplied rational coordinate. -/
private def exact (point : Fraction.Rational) : CoherentNamed := IntervalSampler.endpoint point

/-- The nonconstant rational identity polynomial and its original Gaussian table. -/
private def polynomial : Basic.CoordinatePolynomial := ⟨[1, 0]⟩

/-- The exact real channel agrees with its conjugate. -/
private def exactReal (point : Fraction.Rational) : NamedEquivalent (exact point).name (exact point).conj.name := by
  have same : Canonical.conj (⟨point, 0⟩ : Canonical) = ⟨point, 0⟩ := by
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · change -(0 : Fraction.Rational) = 0
      decide
  have compared := CoherentNamed.conj_exact (⟨point, 0⟩ : Canonical)
  rewrite [same] at compared
  exact compared.symm

/-- Exact ordered rational channels retain their original strict gap. -/
private def exactOrder (first second : Fraction.Rational) (less : first < second) :
    RealOrder.Strict (exact first) (exact second) where
  firstState := (exact first).name.state
  firstPersists := fun possible => possible
  secondState := (exact second).name.state
  secondPersists := fun possible => possible
  gap := second - first
  positive := Fraction.Order.Arithmetic.sub_pos_direct less
  lower := by
    intro x y firstPossible secondPossible
    change x = (⟨first, 0⟩ : Canonical) at firstPossible
    change y = (⟨second, 0⟩ : Canonical) at secondPossible
    subst x
    subst y
    exact le_rfl

/-- The Gaussian polynomial has the same real value as its original rational input. -/
private theorem identityValue (point : Fraction.Rational) :
    (Map.Gaussian.gaussianPolynomial polynomial).eval (⟨point, 0⟩ : Canonical) = ⟨point, 0⟩ := by
  change (Map.Gaussian.gaussianPolynomial polynomial).eval
    (Purelib.Data.Gaussian.Cast.CoordinateTaylor.ofCoordinate point) = _
  rewrite [Map.Gaussian.eval_gaussianPolynomial]
  have scalar : polynomial.eval point = point := by
    change (0 * point + 1) * point + 0 = point
    ring1
  rewrite [scalar]
  rfl

/-- The identity maps the entire fixed rational interval into itself. -/
private theorem identityRange (point : Fraction.Rational) (inside : interval.Contains point) :
    ((Map.Gaussian.gaussianPolynomial polynomial).eval (⟨point, 0⟩ : Canonical)).im = 0 ∧
      interval.Contains ((Map.Gaussian.gaussianPolynomial polynomial).eval (⟨point, 0⟩ : Canonical)).re := by
  rewrite [identityValue]
  exact ⟨rfl, inside⟩

/-- The generic range transport applies to every selected branch of the fixed identity map. -/
example {input : CoherentNamed} {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection interval input real) :
    Name.RealInterval.Contains interval
      (RealInterval.Transport.outputSource selected
        (Map.Gaussian.gaussianPolynomial polynomial)).toApproximation.toNamed :=
  RealInterval.Transport.outputContains selected (Map.Gaussian.gaussianPolynomial polynomial) interval identityRange

/-- Read one actual bounded-source sample and pay one original Horner comparison. -/
private def checkSelected {input : CoherentNamed} {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection interval input real) (expected : Fraction.Rational) : IO Unit := do
  let source := IntervalSampler.weakSource selected
  let sampled := source.sample 0
  unless sampled.im = 0 ∧ sampled.re = expected ∧ (0 : Fraction.Rational) ≤ sampled.re ∧ sampled.re ≤ 1 do
    throw (IO.userError "the selected closed-interval source changed the original real point")
  let output := RealInterval.Transport.outputSource selected (Map.Gaussian.gaussianPolynomial polynomial)
  let outputSample := output.sample 0
  unless outputSample.im = 0 ∧ outputSample.re = expected do
    throw (IO.userError "the selected identity evaluation lost its original sampled input")
  let compared := (RealInterval.Transport.outputEquivalent selected
    (Map.Gaussian.gaussianPolynomial polynomial)).compare 0 0 (1 / 2 : Fraction.Rational) (by decide)
  let original := (Name.Sampling.approximation
    (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name).sample compared.leftIndex
  let retained := (Name.Sampling.approximation output.toApproximation.toNamed).sample compared.rightIndex
  unless Purelib.Data.Gaussian.Norm.Basic.normSq (original - retained) < (1 / 2 : Fraction.Rational) do
    throw (IO.userError "the original Horner output comparison missed its fixed target")

/-- Exercise both endpoint equalities and the strict interior using their original evidence. -/
public def check : IO Unit := do
  let lower := IntervalSampler.selectWeak interval (exact 0) (exactReal 0)
    (.inr (NamedEquivalent.refl _)) (.inl (exactOrder 0 1 (by decide)))
  match lower with
  | .lower _ _ => checkSelected lower 0
  | _ => throw (IO.userError "lower endpoint equality did not retain its original branch")
  let upper := IntervalSampler.selectWeak interval (exact 1) (exactReal 1)
    (.inl (exactOrder 0 1 (by decide))) (.inr (NamedEquivalent.refl _))
  match upper with
  | .upper _ _ => checkSelected upper 1
  | _ => throw (IO.userError "upper endpoint equality did not retain its original branch")
  let middle := IntervalSampler.selectWeak interval (exact (1 / 2)) (exactReal (1 / 2))
    (.inl (exactOrder 0 (1 / 2) (by decide))) (.inl (exactOrder (1 / 2) 1 (by decide)))
  match middle with
  | .interior _ _ selected =>
    unless 0 < selected.lowerPaid.2.val.gap ∧ 0 < selected.upperPaid.2.val.gap do
      throw (IO.userError "the strict interior lost a paid endpoint alignment")
    checkSelected middle (1 / 2)
  | _ => throw (IO.userError "strict interval membership did not select its original projected tail")

end TestPurelib.Polynomial.ClosedInterval
