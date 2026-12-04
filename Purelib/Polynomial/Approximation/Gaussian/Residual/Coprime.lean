module

public import Purelib.Polynomial.Approximation.Gaussian.Residual
public import Purelib.Polynomial.Dense.Gaussian.Coprime.Basic
public import Purelib.Approximation.Gaussian.Geometric.Preparation
public import Purelib.Approximation.Gaussian.Process.Apart.Possible
public import Purelib.Approximation.Gaussian.Process.Based
public import Purelib.Polynomial.Approximation.Evaluation
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Quantitative denominators from a retained root residual and a coefficient inverse

The Gaussian Bézout identity writes one as the target value times its
retained inverse plus the annihilator residual times the other cofactor.
A finite tail pays the latter term. The original inverse's uniform bound
gives a positive target norm floor at every same later sample, and the
existing candidate-apartness preparation uses that actual source state.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Residual

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Gaussian.Norm.Bounds
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Coprime.Basic (CoprimeCertificate)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {parameter : CoherentNamed} {annihilator polynomial : CoefficientPolynomial}

/-- A positive uniform bound for the original samples of a geometric presentation. -/
@[expose] def positiveCenterBound (approximation : GeometricApproximation) : Rational :=
  1 + approximation.centerBound

/-- The original positive center bound is strictly positive. -/
theorem positiveCenterBound_positive (approximation : GeometricApproximation) :
    0 < positiveCenterBound approximation :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) approximation.centerBound_nonneg

/-- The same original positive center bound controls each retained sample. -/
theorem normSq_sample_le_positiveCenterBound (approximation : GeometricApproximation) (index : Nat) :
    normSq (approximation.sample index) ≤ positiveCenterBound approximation := by
  have upper := Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1)
    (show approximation.centerBound ≤ approximation.centerBound from le_rfl)
  rewrite [_root_.zero_add] at upper
  exact (approximation.sample_bounded index).trans upper

set_option genInjectivity false in
/-- The original coefficient presentations, actual finite source state, and quantitative denominator. -/
structure CoprimePreparation (root : Residual annihilator parameter)
    (coprime : CoprimeCertificate annihilator polynomial) where
  /-- The original target evaluated directly on the retained root samples. -/
  value : {stored : GeometricApproximation // stored = Evaluation.evaluate polynomial root.source}
  /-- The same original left Bézout cofactor evaluated on the retained root samples. -/
  left : {stored : GeometricApproximation // stored = Evaluation.evaluate coprime.left root.source}
  /-- The same original inverse polynomial evaluated on the retained root samples. -/
  right : {stored : GeometricApproximation // stored = Evaluation.evaluate coprime.right root.source}
  /-- The first retained residual stage whose scale pays the same left-cofactor bound. -/
  anchor : Search.Selection root.scale 0 ((1 / 4 : Rational) / positiveCenterBound left.val)
  /-- The actual direct geometric program retains the same original finite starting stage. -/
  state : {stored : Geometric.Preparation.State value.val // stored.source = anchor.stage}
  /-- Every original possible sample from that same actual state meets the quantitative floor. -/
  evidence : Process.Apart.Possible.PossibleApart (Process.Based.based
    (Geometric.Preparation.sampledChannel value.val).name.process state.val.source)
  /-- The norm floor uses the retained upper bound of the original inverse. -/
  floor_eq : evidence.lowerSq = ((1 / 4 : Rational) / positiveCenterBound right.val)
  /-- Apply the original candidate-apartness preparation to the same retained original source state. -/
  numerical : {prepared : Division.Prepared (Geometric.Preparation.sampledChannel value.val) //
    prepared = Division.Prepared.ofEvidence state.val evidence}
  /-- The unchanged named target agrees with the same original direct evaluation. -/
  agrees : NamedEquivalent (Horner.polynomialEval polynomial parameter).name
    (Geometric.Preparation.sampledChannel value.val).name

constructive_injectivity CoprimePreparation

/-- Pay apartness from the original residual and actual coefficient Bézout inverse.

The residual bound determines a finite starting index. Every later sample
has Bézout correction quadrance at most one quarter, so the other summand
has quadrance at least one quarter. The cached inverse norm bound transfers
that same product floor to the target and the retained original tail.
-/
def prepareCoprime (root : Residual annihilator parameter) (coprime : CoprimeCertificate annihilator polynomial) :
    CoprimePreparation root coprime := by
  let value := Evaluation.evaluate polynomial root.source
  let left := Evaluation.evaluate coprime.left root.source
  let right := Evaluation.evaluate coprime.right root.source
  let leftBound := positiveCenterBound left
  let rightBound := positiveCenterBound right
  have quarterPositive : (0 : Rational) < 1 / 4 := by decide +kernel
  have leftPositive : 0 < leftBound := positiveCenterBound_positive left
  have rightPositive : 0 < rightBound := positiveCenterBound_positive right
  let target := (1 / 4 : Rational) / leftBound
  let lower := (1 / 4 : Rational) / rightBound
  have targetPositive : 0 < target := Field.div_pos_direct quarterPositive leftPositive
  have lowerPositive : 0 < lower := Field.div_pos_direct quarterPositive rightPositive
  let anchor := Search.Selection.build root.scale root.scale_nonnegative 0 target targetPositive
  let channel := Geometric.Preparation.sampledChannel value
  let agrees := CoherentEvaluation.evaluate_agrees polynomial parameter root.source root.equivalent
  have lowerSamples (stage : Nat) (ordered : anchor.stage ≤ stage) : lower ≤ normSq (value.sample stage) := by
    let sample := root.source.sample stage
    have small : normSq (annihilator.eval sample) ≤ target := by
      have monotone := quarterRadius_antitone root.scale_nonnegative ordered
      have needed := monotone.trans_lt (anchor.allowance_eq ▸ anchor.accurate)
      exact (root.bound stage).trans needed.le
    have leftUpper : normSq (coprime.left.eval sample) ≤ leftBound := by
      have original := normSq_sample_le_positiveCenterBound left stage
      change normSq (left.sample stage) ≤ leftBound at original
      rewrite [Evaluation.evaluate_sample] at original
      exact original
    have productSmall : normSq (coprime.left.eval sample * annihilator.eval sample) ≤ 1 / 4 := by
      rw [normSq_mul]
      have bound := Arithmetic.mul_le_mul_direct leftUpper small (normSq_nonneg _) leftPositive.le
      have quarter := (Field.le_div_iff_pos leftPositive).mp (show target ≤ (1 / 4 : Rational) / leftBound from le_rfl)
      rewrite [Purelib.Data.Rat.Fraction.Field.mul_comm target leftBound] at quarter
      exact bound.trans quarter
    have originalProduct : (1 / 4 : Rational) ≤ normSq (coprime.right.eval sample * polynomial.eval sample) := by
      apply other_normSq_lower_of_sum (coprime.left.eval sample * annihilator.eval sample) _
      · rewrite [← coprime.identity sample]
        decide +kernel
      · exact productSmall
    have rightUpper : normSq (coprime.right.eval sample) ≤ rightBound := by
      have original := normSq_sample_le_positiveCenterBound right stage
      change normSq (right.sample stage) ≤ rightBound at original
      rewrite [Evaluation.evaluate_sample] at original
      exact original
    rewrite [Evaluation.evaluate_sample]
    have product : (1 / 4 : Rational) ≤ normSq (polynomial.eval sample * coprime.right.eval sample) := by
      rewrite [Purelib.Data.Gaussian.Basic.mul_comm]
      exact originalProduct
    exact factor_normSq_lower rightPositive rightUpper product
  let state : Geometric.Preparation.State value :=
    { source := anchor.stage
      nextIndex := 0
      persists := fun possible => value.toApproximation.possible_persists (Nat.zero_le _) possible }
  let evidence : Process.Apart.Possible.PossibleApart (Process.Based.based channel.name.process state.source) :=
    { lowerSq := lower
      positive := lowerPositive
      lower := by
        intro laterState candidate possible
        have original := laterState.persists possible
        change value.toApproximation.Possible anchor.stage candidate at original
        obtain ⟨later, ordered, equal⟩ := original
        rewrite [equal]
        exact lowerSamples later ordered }
  let prepared := Division.Prepared.ofEvidence state evidence
  exact ⟨⟨value, rfl⟩, ⟨left, rfl⟩, ⟨right, rfl⟩, anchor, ⟨state, rfl⟩, evidence, rfl, ⟨prepared, rfl⟩, agrees⟩

/-- Transport the same quantitative denominator from the direct source to the original coefficient channel. -/
def CoprimePreparation.prepared {root : Residual annihilator parameter}
    {coprime : CoprimeCertificate annihilator polynomial} (payment : CoprimePreparation root coprime) :
    Division.Prepared (Horner.polynomialEval polynomial parameter) :=
  payment.numerical.val.transport payment.agrees.symm

end Purelib.Polynomial.Approximation.Gaussian.Residual

end
