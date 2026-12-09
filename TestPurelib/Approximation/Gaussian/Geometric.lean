module

import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Enclosure.Ball.Mul
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Data.Gaussian.Field
import Purelib.System.IO
import Init.System.IOError

/-!
# Retained geometric tails, finite powers and original input enclosures

Tail comparisons keep their original sample floors. Power comparisons
and the executable check retain the original input stream and enclosure,
including its distinct optimized algebraic reading.
-/

namespace TestPurelib.Approximation.Gaussian.Geometric

open Purelib
open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence

/-- The exact nonzero reference stream for a transported candidate floor. -/
private def reference : GeometricApproximation := GeometricApproximation.exact 2

/-- The original reference samples have their exact positive quadrance floor. -/
private def referenceApart := reference.possibleApart 4 (by decide) (by
  intro index
  change (4 : Rat.Fraction.Rational) ≤ Gaussian.Norm.Basic.normSq (2 : Gaussian.Basic.Canonical)
  decide)

/-- Transport the reference floor to the same original stream already retained beyond stage seven. -/
private def retained := GeometricApproximation.ApartTail.ofEquivalent
  (reference.tail 7) reference referenceApart (reference.tail_equivalent 7).symm

/-- Preparation retains the actual original sample with both finite floors in their original order. -/
private theorem original_sample_retained (index : Nat) :
    retained.samples.sample index = reference.sample (max 7 (max retained.1 index)) := rfl

/-- Transport computes the quarter-reference candidate floor from the actual exact quadrance certificate. -/
private theorem transported_lower : retained.2.lowerSq = (1 : Rat.Fraction.Rational) := rfl

/-- Every original source sample beyond the computed comparison floor has strictly positive quadrance. -/
private theorem original_tail_positive (index : Nat) :
    0 < Gaussian.Norm.Basic.normSq ((reference.tail 7).sample (max retained.1 index)) :=
  retained.2.positive.trans_le (retained.samples.sample_lower retained.2 index)

/-- The same retained geometric tail constructs a usable whole-ball division certificate. -/
private def prepared_apart : Name.Basic.Named.Apart retained.value.name := retained.apart

/-- Tail preparation agrees with the original input stream before its comparison floor. -/
private def prepared_original_agreement :
    NamedEquivalent (reference.tail 7).toApproximation.toNamed retained.value.name := retained.equivalent

/-- Independent retained operand floors preserve their actual signed difference comparison. -/
private def differenceAgreement :
    Equivalent
      ((reference.tail 7).sub ((GeometricApproximation.exact 1).tail 3)).toApproximation
      (reference.sub (GeometricApproximation.exact 1)).toApproximation :=
  GeometricApproximation.sub_equivalent _ _ _ _ (reference.tail_equivalent 7).symm
    ((GeometricApproximation.exact 1).tail_equivalent 3).symm

/-- A difference request retains both requested starts rather than resetting either operand schedule. -/
private theorem difference_requested_starts :
    let comparison := differenceAgreement.compare 15 21 (1 / 16) (by decide)
    15 ≤ comparison.leftIndex ∧ 21 ≤ comparison.rightIndex := by
  exact ⟨(differenceAgreement.compare 15 21 (1 / 16) (by decide)).left_ge,
    (differenceAgreement.compare 15 21 (1 / 16) (by decide)).right_ge⟩

/-- A positive gap of the original synchronized difference rules out operational equality of its two source programs. -/
private theorem positive_difference_distinct :
    Equivalent reference.toApproximation (GeometricApproximation.exact 0).toApproximation → False := by
  let difference := reference.sub (GeometricApproximation.exact 0)
  have bounded : ∀ index, (4 : Rat.Fraction.Rational) ≤ Gaussian.Norm.Basic.normSq (difference.sample index) := by
    intro index
    change (4 : Rat.Fraction.Rational) ≤ Gaussian.Norm.Basic.normSq (2 - 0 : Gaussian.Basic.Canonical)
    decide
  let gap := GeometricApproximation.ApartTail.ofLower difference 7 4 (by decide) (fun index => bounded (max 7 index))
  exact gap.not_equivalent

end TestPurelib.Approximation.Gaussian.Geometric

namespace TestPurelib.Approximation.Gaussian.Geometric

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Enclosure (Ball)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Approximation
open Purelib.Data.Gaussian.Basic (Canonical)

example (source : GeometricApproximation) : source.pow 0 = .exact 1 := source.pow_zero

example (source : GeometricApproximation) (exponent : Nat) :
    source.pow (exponent + 1) = (source.pow exponent).mul source := source.pow_succ exponent

example (source : GeometricApproximation) (exponent index : Nat) :
    (source.pow exponent).sample index = source.sample index ^ exponent := source.pow_sample exponent index

example (source : GeometricApproximation) (exponent : Nat) :
    (source.pow exponent).centerBound = source.centerBound ^ exponent := source.pow_centerBound exponent

example (ball : Ball) : ball.pow 0 = .point 1 := ball.pow_zero

example (ball : Ball) (exponent : Nat) :
    ball.pow (exponent + 1) = (ball.pow exponent).mul ball := ball.pow_succ exponent

example (ball : Ball) (exponent : Nat) : (ball.pow exponent).center = ball.center ^ exponent :=
  ball.pow_center exponent

example {ball : Ball} {value : Canonical} (inside : ball.Contains value) (exponent : Nat) :
    (ball.pow exponent).Contains (value ^ exponent) := Ball.contains_pow inside exponent

example (input : CoherentNamed) (source : GeometricApproximation)
    (same : NamedEquivalent input.name source.toApproximation.toNamed) (exponent : Nat) :
    NamedEquivalent (Power.namedPower input exponent).name (source.pow exponent).toApproximation.toNamed :=
  CoherentEvaluation.pow_agrees input source same exponent

example (input : CoherentNamed) (source : GeometricApproximation)
    (same : NamedEquivalent input.name source.toApproximation.toNamed) :
    NamedEquivalent (Power.namedPower input 0).name (source.pow 0).toApproximation.toNamed :=
  CoherentEvaluation.pow_agrees input source same 0

/-- Check powers of an actual retained input and distinguish its formal samples from optimized algebraic samples.

The original input enclosure certifies every finite sample. Only its initial
observation is read for positive powers; zero power is also read at a large
index without running that original input's numerical refinement program.
-/
public def check (source : GeometricApproximation) (ball : Ball)
    (inside : ∀ index, ball.Contains (source.sample index)) (optimized : GeometricApproximation) : IO Unit := do
  let first := source.sample 0
  let zero := source.pow 0
  unless zero.sample 100000 = 1 ∧ zero.errorScale = 0 ∧ (ball.pow 0).radiusSq = 0 do
    throw (IO.userError "zero geometric power changed its exact unit program or enclosure")
  for exponent in [1, 3, 4, 7] do
    let powered := source.pow exponent
    let enclosure := ball.pow exponent
    let reading := powered.sample 0
    have member := Ball.contains_pow (inside 0) exponent
    have sampleMember : enclosure.Contains reading := by
      change (ball.pow exponent).Contains ((source.pow exponent).sample 0)
      rewrite [source.pow_sample exponent 0]
      exact member
    let retained : { value : Canonical // enclosure.Contains value } :=
      ⟨reading, sampleMember⟩
    unless retained.val = first ^ exponent ∧ enclosure.Contains retained.val do
      throw (IO.userError "finite power changed its actual original sample or lost its computed enclosure")
  let formal := (source.pow 3).sample 0
  let exactReading := optimized.sample 0
  unless formal ≠ exactReading do
    throw (IO.userError "formal root power was incorrectly replaced by its optimized algebraic sample")
  Purelib.System.IO.println
    "geometric power: original root samples, full input enclosure and distinct optimized reading checked"

end TestPurelib.Approximation.Gaussian.Geometric
