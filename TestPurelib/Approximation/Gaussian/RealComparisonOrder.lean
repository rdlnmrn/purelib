module

import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Between
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
meta import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Between
meta import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
meta import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
meta import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
meta import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparison
meta import Purelib.Approximation.Gaussian.Provenance.Algebraic.Comparison
meta import Purelib.Approximation.Gaussian.Provenance.Algebraic
meta import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
meta import Purelib.Approximation.Gaussian.Name.Coherent
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Order.Basic

/-! Exact real algebraic equality and both strict comparison directions. -/

namespace TestPurelib.Approximation.Gaussian.RealComparisonOrder

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The original exact zero channel. -/
private def zero := Coherence.exact (0 : Canonical)

/-- The original exact one channel. -/
private def one := Coherence.exact (1 : Canonical)

/-- The original zero endpoint presented as a sum of exact channels. -/
private def zeroSum := zero.add zero

/-- The original one endpoint presented as a sum of exact channels. -/
private def oneSum := one.add zero

/-- Exact zero agrees with the same zero-sum arithmetic presentation. -/
private def zeroSumEquivalent : NamedEquivalent zero.name zeroSum.name := by
  have same : (0 : Canonical) + 0 = 0 := by decide +kernel
  have comparison := Name.Coherent.Exact.Arithmetic.exact_add (0 : Canonical) 0
  rewrite [same] at comparison
  exact comparison.symm

/-- Exact one agrees with the same one-sum arithmetic presentation. -/
private def oneSumEquivalent : NamedEquivalent one.name oneSum.name := by
  have same : (1 : Canonical) + 0 = 1 := by decide +kernel
  have comparison := Name.Coherent.Exact.Arithmetic.exact_add (1 : Canonical) 0
  rewrite [same] at comparison
  exact comparison.symm

/-- Exact zero agrees operationally with its own conjugate. -/
private def zeroReal : NamedEquivalent zero.name zero.conj.name := by
  have same : Canonical.conj (0 : Canonical) = 0 := by decide +kernel
  have conjugated := CoherentNamed.conj_exact (0 : Canonical)
  rewrite [same] at conjugated
  exact conjugated.symm

/-- Exact one agrees operationally with its own conjugate. -/
private def oneReal : NamedEquivalent one.name one.conj.name := by
  have same : Canonical.conj (1 : Canonical) = 1 := by decide +kernel
  have conjugated := CoherentNamed.conj_exact (1 : Canonical)
  rewrite [same] at conjugated
  exact conjugated.symm

/-- The constructed point retains the requested observation and both original endpoint states. -/
example {first second : CoherentNamed} (strict : RealOrder.Strict first second) :
    let middle := strict.between
    middle.request = Equivalence.Observation.Request.build (first.based strict.firstState)
      strict.betweenBudget strict.betweenBudget_positive ∧
    middle.left.firstState = middle.request.reading.state.source ∧
    middle.right.secondState = strict.secondState :=
  ⟨strict.between.request_eq, strict.between.left_state, strict.between.right_state⟩

/-- A first-endpoint transport retains both original paid requests and the result's state links. -/
example {first second target : CoherentNamed} (strict : RealOrder.Strict first second)
    (equivalent : NamedEquivalent first.name target.name) :
    let transported := strict.replaceFirst equivalent
    transported.1.sourceRequest = Equivalence.Observation.Request.build (first.based strict.firstState)
      (RealOrder.Strict.transportBudget strict.gap) (RealOrder.Strict.transportBudget_positive strict.positive) ∧
    transported.1.targetRequest = Equivalence.Observation.Request.build target
      (RealOrder.Strict.transportBudget strict.gap) (RealOrder.Strict.transportBudget_positive strict.positive) ∧
    transported.2.val.firstState = transported.1.targetRequest.reading.state ∧
    transported.2.val.secondState = strict.secondState :=
  ⟨(strict.replaceFirst equivalent).1.source_eq, (strict.replaceFirst equivalent).1.target_eq,
    (strict.replaceFirst equivalent).2.property.1, (strict.replaceFirst equivalent).2.property.2.1⟩

/-- A second-endpoint transport retains both original paid requests and the result's state links. -/
example {first second target : CoherentNamed} (strict : RealOrder.Strict first second)
    (equivalent : NamedEquivalent second.name target.name) :
    let transported := strict.replaceSecond equivalent
    transported.1.sourceRequest = Equivalence.Observation.Request.build (second.based strict.secondState)
      (RealOrder.Strict.transportBudget strict.gap) (RealOrder.Strict.transportBudget_positive strict.positive) ∧
    transported.1.targetRequest = Equivalence.Observation.Request.build target
      (RealOrder.Strict.transportBudget strict.gap) (RealOrder.Strict.transportBudget_positive strict.positive) ∧
    transported.2.val.firstState = strict.firstState ∧
    transported.2.val.secondState = transported.1.targetRequest.reading.state :=
  ⟨(strict.replaceSecond equivalent).1.source_eq, (strict.replaceSecond equivalent).1.target_eq,
    (strict.replaceSecond equivalent).2.property.1, (strict.replaceSecond equivalent).2.property.2.1⟩

/-- Check the actual cached classification, gap and original states for three exact comparisons. -/
private def check : IO Unit := do
  let zeroSidecar := Sidecar.ofRational (RationalSidecar.exact 0)
  let oneSidecar := Sidecar.ofRational (RationalSidecar.exact 1)
  let equal := Sidecar.compareOrder zeroSidecar zeroSidecar zeroReal zeroReal
  match equal.order with
  | .inl _ => pure ()
  | .inr _ => throw (IO.userError "equal exact inputs produced a strict ordering")
  let less := Sidecar.compareOrder zeroSidecar oneSidecar zeroReal oneReal
  match less.order with
  | .inr (.inl strict) =>
      let first := zero.name.process.witness strict.firstState
      let second := one.name.process.witness strict.secondState
      unless first.val = 0 ∧ second.val = 1 ∧ 0 < strict.gap ∧ strict.gap ≤ 1 do
        throw (IO.userError "zero-before-one lost its original states or rational gap")
      let middle := strict.between
      let observed := zero.name.process.witness middle.request.reading.state.source
      let left := zero.name.process.witness middle.left.firstState
      let right := one.name.process.witness middle.right.secondState
      unless 0 < middle.point ∧ middle.point < 1 ∧ 0 < middle.left.gap ∧ 0 < middle.right.gap ∧
          observed.val = 0 ∧ left.val = 0 ∧ right.val = 1 do
        throw (IO.userError "rational interpolation lost its strict gaps or retained endpoint observations")
      let bracket := strict.interiorBracket (leftRadius := 1 / 8) (rightRadius := 2) (by decide +kernel) (by decide)
      unless 0 < bracket.span.lower ∧ bracket.span.lower ≤ 1 / 8 ∧
          bracket.span.lower < bracket.span.upper ∧ bracket.span.upper < 1 ∧
          bracket.span.upper = 1 - strict.gap / 4 / 2 do
        throw (IO.userError "asymmetric interior bracket lost its endpoint distance or reversed the right endpoint")
      let firstTransport := strict.replaceFirst zeroSumEquivalent
      let secondTransport := strict.replaceSecond oneSumEquivalent
      let firstReading := zeroSum.name.process.witness firstTransport.2.val.firstState
      let secondReading := oneSum.name.process.witness secondTransport.2.val.secondState
      unless firstTransport.1.sourceRequest.reading.value = 0 ∧
          firstTransport.1.targetRequest.reading.value = 0 ∧ firstReading.val = 0 ∧
          secondTransport.1.sourceRequest.reading.value = 1 ∧
          secondTransport.1.targetRequest.reading.value = 1 ∧ secondReading.val = 1 ∧
          0 < firstTransport.2.val.gap ∧ 0 < secondTransport.2.val.gap do
        throw (IO.userError "endpoint transport lost its requests, original readings or positive gaps")
  | _ => throw (IO.userError "zero-before-one returned the wrong comparison direction")
  let greater := Sidecar.compareOrder oneSidecar zeroSidecar oneReal zeroReal
  match greater.order with
  | .inr (.inr strict) =>
      let first := zero.name.process.witness strict.firstState
      let second := one.name.process.witness strict.secondState
      unless first.val = 0 ∧ second.val = 1 ∧ 0 < strict.gap ∧ strict.gap ≤ 1 do
        throw (IO.userError "one-after-zero lost its original states or rational gap")
  | _ => throw (IO.userError "one-after-zero returned the wrong comparison direction")

#eval check

end TestPurelib.Approximation.Gaussian.RealComparisonOrder
