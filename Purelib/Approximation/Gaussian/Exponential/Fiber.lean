module

public import Purelib.Approximation.Gaussian.Equivalence.NamedComparison
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
public import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.Inspection
public import Purelib.Approximation.Gaussian.Enclosure.Residual
public import Purelib.Approximation.Rational.Request.Sixth
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.SmallOrApart
import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
import Purelib.Approximation.Gaussian.Exponential.Laws
import Purelib.Approximation.Gaussian.Exponential.LocalInjectivity
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
import Purelib.Approximation.Gaussian.Division.Prepared.FromEvidence

/-! A single finite enclosure distinguishes equal and separated logarithms with the same exponential. -/

public section
namespace Purelib.Approximation.Gaussian.Exponential.Fiber

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Rational.Request.Sixth (requestTarget_positive)
open Purelib.Approximation.Gaussian.Equivalence (NamedComparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Refinement (State Inspection)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name (named)

/-- The retained refinement of a discrepancy at the squared radius used for exponential separation. -/
abbrev Reading (input : CoherentNamed) (threshold : Rational := 1) (positive : 0 < threshold := by decide) :=
  Inspection input (State.initial input) (threshold / 6) (requestTarget_positive positive)

/-- Inspect the original discrepancy once at one sixth of the selected threshold. -/
def read (input : CoherentNamed) (threshold : Rational := 1) (positive : 0 < threshold := by decide) :
    Reading input threshold positive :=
  Inspection.request (State.initial input) _ _

/-- A small retained enclosure identifies the original preimage of one with zero on all finite prefixes. -/
def zero_of_small {input : CoherentNamed} {start : State input} {target : Rational} {positive : 0 < target}
    (reading : Inspection input start target positive) {threshold : Rational} (bounded : threshold ≤ 1)
    (unit : NamedEquivalent (named input.name) (Named.exact 1))
    (small : Enclosure.Residual.SmallBall reading.ball threshold) :
    NamedEquivalent input.name (Named.exact 0) := by
  let reduced := reading.based
  have same := reading.based_equivalent
  have exp := Progressive.Range.Congruence.automaticExp_respects input reduced same
  apply same.trans
  apply LocalInjectivity.zero_of_unit reduced _ (exp.symm.trans unit)
  constructor
  intro candidate possible
  apply (Enclosure.Residual.normSq_lt_of_contains small _).le.trans bounded
  rw [reading.ball_eq]
  exact input.name.process.possible_inside possible

/-- An operational zero identity forces the rational small-ball test to succeed at the retained reading. -/
theorem small_of_zero {input : CoherentNamed} {threshold : Rational} {positive : 0 < threshold}
    (reading : Reading input threshold positive)
    (zero : NamedEquivalent input.name (Named.exact 0)) : Enclosure.Residual.SmallBall reading.ball threshold := by
  by_cases small : Enclosure.Residual.SmallBall reading.ball threshold
  · exact small
  · obtain ⟨apart, _⟩ := Name.Coherent.Refinement.SmallOrApart.classify_apart threshold positive reading small
    exact False.elim (Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared zero
      (Division.Prepared.ofEvidence reading.retained apart))

/-- Decide zero for a unit-exponential channel from the retained small-or-apart inspection.

The small branch uses exponential separation. The apart branch keeps the positive lower bound on the
original discrepancy through its retained equivalent presentation. -/
def decideZero {input : CoherentNamed} {threshold : Rational} {positive : 0 < threshold}
    (reading : Reading input threshold positive) (bounded : threshold ≤ 1)
    (unit : NamedEquivalent (named input.name) (Named.exact 1)) : Division.Prepared.Decision input := by
  let report := Name.Coherent.Refinement.SmallOrApart.classify threshold positive reading
  match h : report.outcome with
  | .inl apart => exact .prepared (Division.Prepared.ofEvidence report.inspection.retained apart)
  | .inr small => exact .excluded (zero_of_small reading bounded unit (report.small_ball small h))

/-- Compare the original names of two exponential preimages by refining their difference once.

Agreement produces a finite-prefix equivalence. Separation produces an apart presentation of the difference
and rules out operational equivalence of the original names. -/
def compare (left right : CoherentNamed) (same : NamedEquivalent (named left.name) (named right.name)) :
    NamedComparison left right :=
  NamedComparison.ofDecision left right (decideZero (read (Name.Coherent.Difference.difference left right))
    (by decide : (1 : Rational) ≤ 1) (Laws.exp_difference_unit left right same.symm))

end Purelib.Approximation.Gaussian.Exponential.Fiber
