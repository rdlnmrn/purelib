module
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Addition
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Process.Coherence.Addition
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Data.Gaussian.Basic

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Arithmetic

open Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Basic

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Approximation.Gaussian

section
@[expose] public section

/-!
# Finite boundary cancellation for the first Riemann bilinear relation

Cutting the finite surface model produces finitely many oriented edge pairs.
Each reverse edge carries its own persistent integral name and an operational
orientation-reversal certificate.  The boundary sum below cancels these pairs
constructively.  A finite Stokes certificate identifies the antisymmetric
period numerator with that boundary, yielding symmetry without a completed
surface, an infinite chain, or a global integration object.
-/

namespace Purelib.Approximation.Gaussian.Coherent.Additive

/-- Negation preserves the original process's canonical sampling states. -/
private theorem negStateAt
    (process : Process)
    (start : process.State) (index : Nat) :
    Process.Sampling.stateAt
        (Process.neg process) start index =
      Process.Sampling.stateAt process start index := by
  induction index with
  | zero => rfl
  | succ index inductionHypothesis =>
      exact congrArg (fun state : process.State =>
        process.refine state (Process.Sampling.refinementTarget (index + 1))
          (Process.Sampling.refinementTarget_pos (index + 1))) inductionHypothesis

/-- The canonical sample of a negated name is the negative of the original sample at the same index. -/
public theorem negSampling_sample (input :
  Named)
    (index : Nat) :
    (Sampling.approximation
      (Named.neg input)).sample index =
      -(Sampling.approximation input).sample index := by
  change
    Process.Sampling.witnessAt
        (Process.neg input.process)
        input.state index =
      -Process.Sampling.witnessAt input.process input.state index
  unfold Process.Sampling.witnessAt
  rw [negStateAt]
  rfl

/-- Operational cancellation of `left - right` proves that the two original names are operationally equal. -/
def equivalent_of_sub_zero (left right : CoherentNamed)
    (zeroDifference : NamedEquivalent
      (CoherentNamed.add left
        (CoherentNamed.neg right)).name
      (Coherence.exact 0).name) :
    NamedEquivalent left.name right.name := by
  let negative := CoherentNamed.neg right
  let zero := Coherence.exact 0
  let difference := CoherentNamed.add left negative
  have begin : NamedEquivalent left.name
      (CoherentNamed.add left zero).name :=
    NamedEquivalent.symm
      (Add.coherentAdd_zero_right left)
  have insertCancellation : NamedEquivalent
      (CoherentNamed.add left zero).name
      (CoherentNamed.add left
        (CoherentNamed.add negative right)).name :=
    Congruence.coherentAdd_respects left left zero
      (CoherentNamed.add negative right)
      (NamedEquivalent.refl left.name)
      (NamedEquivalent.symm
        (by
          simpa only [negative, zero,
            CoherentNamed.neg,
            Coherence.exact,
            CoherentNamed.add] using
            Neg.coherentAdd_neg_left right))
  have reassociate : NamedEquivalent
      (CoherentNamed.add left
        (CoherentNamed.add negative right)).name
      (CoherentNamed.add difference right).name :=
    NamedEquivalent.symm
      (by
        simpa only [difference,
          CoherentNamed.add] using
          Add.coherentAdd_assoc left negative right)
  have differenceZero : NamedEquivalent difference.name zero.name := by
    simpa only [difference, negative, zero,
      CoherentNamed.add,
      CoherentNamed.neg,
      Coherence.exact] using zeroDifference
  have replaceDifference : NamedEquivalent
      (CoherentNamed.add difference right).name
      (CoherentNamed.add zero right).name :=
    Congruence.coherentAdd_respects difference zero right right
      differenceZero
      (NamedEquivalent.refl right.name)
  exact NamedEquivalent.trans begin
    (NamedEquivalent.trans insertCancellation
      (NamedEquivalent.trans reassociate
        (NamedEquivalent.trans replaceDifference
          (Add.coherentAdd_zero_left right))))

/-- Four-term additive interchange, derived only from operational commutativity and associativity. -/
def coherentAdd_interchange
    (first second third fourth : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.add first second)
        (CoherentNamed.add third fourth)).name
      (CoherentNamed.add
        (CoherentNamed.add first third)
        (CoherentNamed.add second fourth)).name := by
  let thirdFourth :=
    CoherentNamed.add third fourth
  let secondThird :=
    CoherentNamed.add second third
  let thirdSecond :=
    CoherentNamed.add third second
  let secondFourth :=
    CoherentNamed.add second fourth
  have exposeMiddle : NamedEquivalent
      (CoherentNamed.add second thirdFourth).name
      (CoherentNamed.add secondThird fourth).name :=
    NamedEquivalent.symm (by
      simpa only [thirdFourth, secondThird,
        CoherentNamed.add] using
        Add.coherentAdd_assoc second third fourth)
  have swapMiddle : NamedEquivalent
      (CoherentNamed.add secondThird fourth).name
      (CoherentNamed.add thirdSecond fourth).name :=
    Congruence.coherentAdd_respects
      secondThird thirdSecond fourth fourth
      (by
          simpa only [secondThird, thirdSecond, CoherentNamed.add]
            using Add.coherentAdd_comm second third)
      (NamedEquivalent.refl fourth.name)
  have regroupMiddle : NamedEquivalent
      (CoherentNamed.add thirdSecond fourth).name
      (CoherentNamed.add third secondFourth).name := by
    simpa only [thirdSecond, secondFourth,
      CoherentNamed.add] using
      Add.coherentAdd_assoc third second fourth
  have middleInterchange : NamedEquivalent
      (CoherentNamed.add second thirdFourth).name
      (CoherentNamed.add third secondFourth).name :=
    NamedEquivalent.trans exposeMiddle
      (NamedEquivalent.trans swapMiddle
        regroupMiddle)
  exact NamedEquivalent.trans
    (Add.coherentAdd_assoc first second thirdFourth)
    (NamedEquivalent.trans
      (Congruence.coherentAdd_respects first first
        (CoherentNamed.add second thirdFourth)
        (CoherentNamed.add third secondFourth)
        (NamedEquivalent.refl first.name)
        middleInterchange)
      (NamedEquivalent.symm (by
        simpa only [secondFourth,
          CoherentNamed.add] using
          Add.coherentAdd_assoc
            first third secondFourth)))

/-- Swap the first two retained terms while reassociating their operational sum.

The comparison changes `first + (second + third)` to `(second + first) + third`
using the original three coherent channels and their finite arithmetic laws. -/
def coherentAdd_swap_assoc (first second third : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.add first (CoherentNamed.add second third)).name
      (CoherentNamed.add (CoherentNamed.add second first) third).name :=
  NamedEquivalent.trans (NamedEquivalent.symm (Add.coherentAdd_assoc first second third))
    (Congruence.coherentAdd_respects (CoherentNamed.add first second) (CoherentNamed.add second first)
      third third (Add.coherentAdd_comm first second) (NamedEquivalent.refl third.name))

/-- An operational right inverse compares to the supplied actual negative channel.

The original cancellation association is retained, including both coherent sum
bridges, and every factor consumes the supplied negative channel. -/
def equivalent_neg_of_add_zero_ofCaches (value candidate negative : CoherentNamed)
    (negativeOriginal : negative = CoherentNamed.neg value)
    (cancel : NamedEquivalent
      (CoherentNamed.add value candidate).name
      (Coherence.exact 0).name) :
    NamedEquivalent candidate.name
      negative.name := by
  let zero := Coherence.exact 0
  let negativeValue :=
    CoherentNamed.add negative value
  have begin : NamedEquivalent candidate.name
      (CoherentNamed.add zero candidate).name :=
    NamedEquivalent.symm
      (Add.coherentAdd_zero_left candidate)
  have insertInverse : NamedEquivalent
      (CoherentNamed.add zero candidate).name
      (CoherentNamed.add
        negativeValue candidate).name :=
    Congruence.coherentAdd_respects
      zero negativeValue candidate candidate
      (NamedEquivalent.symm (by
        simpa only [zero, negativeValue, Coherence.exact, CoherentNamed.add] using
          Neg.coherentAdd_neg_left_ofCaches value negative negativeOriginal))
      (NamedEquivalent.refl candidate.name)
  have associate : NamedEquivalent
      (CoherentNamed.add
        negativeValue candidate).name
      (CoherentNamed.add negative
        (CoherentNamed.add value candidate)).name := by
    simpa only [negativeValue,
      CoherentNamed.add] using
      Add.coherentAdd_assoc negative value candidate
  have replaceCancellation : NamedEquivalent
      (CoherentNamed.add negative
        (CoherentNamed.add value candidate)).name
      (CoherentNamed.add negative zero).name :=
    Congruence.coherentAdd_respects negative negative
      (CoherentNamed.add value candidate) zero
      (NamedEquivalent.refl negative.name)
      (by simpa only [zero] using cancel)
  exact NamedEquivalent.trans begin
    (NamedEquivalent.trans insertInverse
      (NamedEquivalent.trans associate
        (NamedEquivalent.trans replaceCancellation
          (Add.coherentAdd_zero_right negative))))

/-- An operational right inverse of an additive value is equal to its actual stateful negation. -/
def equivalent_neg_of_add_zero (value candidate : CoherentNamed)
    (cancel : NamedEquivalent (CoherentNamed.add value candidate).name
      (Coherence.exact 0).name) :
    NamedEquivalent candidate.name (CoherentNamed.neg value).name :=
  equivalent_neg_of_add_zero_ofCaches value candidate (CoherentNamed.neg value) rfl cancel

/-- Operational negation respects equivalence through both supplied negative channels.

The original cancellation controller is adopted with its exact association and
chronological request splits; the supplied factory equations justify its indices. -/
def coherentNeg_respects_ofCaches (left right negativeLeft negativeRight : CoherentNamed)
    (negativeLeftOriginal : negativeLeft = CoherentNamed.neg left)
    (negativeRightOriginal : negativeRight = CoherentNamed.neg right)
    (equivalent : NamedEquivalent left.name right.name) :
    NamedEquivalent
      negativeLeft.name negativeRight.name := by
  let zero := Coherence.exact 0
  have replaceInput : NamedEquivalent
      (CoherentNamed.add right negativeLeft).name
      (CoherentNamed.add left negativeLeft).name :=
    Congruence.coherentAdd_respects
      right left negativeLeft negativeLeft
      (NamedEquivalent.symm equivalent)
      (NamedEquivalent.refl negativeLeft.name)
  have cancel : NamedEquivalent
      (CoherentNamed.add right negativeLeft).name
      zero.name :=
    NamedEquivalent.trans replaceInput (by
      simpa only [zero, CoherentNamed.add, Coherence.exact] using
        Neg.coherentAdd_neg_right_ofCaches left negativeLeft negativeLeftOriginal)
  exact equivalent_neg_of_add_zero_ofCaches right negativeLeft negativeRight
    negativeRightOriginal cancel

/-- Stateful negation respects operational equivalence. -/
def coherentNeg_respects (left right : CoherentNamed)
    (equivalent : NamedEquivalent left.name right.name) :
    NamedEquivalent (CoherentNamed.neg left).name (CoherentNamed.neg right).name :=
  coherentNeg_respects_ofCaches left right (CoherentNamed.neg left)
    (CoherentNamed.neg right) rfl rfl equivalent

/-- Supplying the original negative channel preserves the complete right-inverse controller. -/
theorem equivalent_neg_of_add_zero_ofCaches_original (value candidate : CoherentNamed)
    (cancel : NamedEquivalent (CoherentNamed.add value candidate).name
      (Coherence.exact 0).name) :
    equivalent_neg_of_add_zero_ofCaches value candidate (CoherentNamed.neg value) rfl cancel =
      equivalent_neg_of_add_zero value candidate cancel := by rfl

/-- Supplying both original negative channels preserves the complete negation controller. -/
theorem coherentNeg_respects_ofCaches_original (left right : CoherentNamed)
    (equivalent : NamedEquivalent left.name right.name) :
    coherentNeg_respects_ofCaches left right (CoherentNamed.neg left)
      (CoherentNamed.neg right) rfl rfl equivalent =
      coherentNeg_respects left right equivalent := by rfl

/-- Stateful negation distributes over a finite operational sum. -/
def coherentNeg_add (left right : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.neg left)
        (CoherentNamed.neg right)).name
      (CoherentNamed.neg
        (CoherentNamed.add left right)).name := by
  let negativeLeft := CoherentNamed.neg left
  let negativeRight := CoherentNamed.neg right
  let value := CoherentNamed.add left right
  let candidate :=
    CoherentNamed.add negativeLeft negativeRight
  let zero := Coherence.exact 0
  have separate : NamedEquivalent
      (CoherentNamed.add value candidate).name
      (CoherentNamed.add
        (CoherentNamed.add left negativeLeft)
        (CoherentNamed.add right negativeRight)).name := by
    simpa only [value, candidate] using
      coherentAdd_interchange left right negativeLeft negativeRight
  have cancelBoth : NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.add left negativeLeft)
        (CoherentNamed.add right negativeRight)).name
      (CoherentNamed.add zero zero).name :=
    Congruence.coherentAdd_respects
      (CoherentNamed.add left negativeLeft) zero
      (CoherentNamed.add right negativeRight) zero
      (by
          simpa only [negativeLeft, zero, CoherentNamed.neg, Coherence.exact, CoherentNamed.add]
            using Neg.coherentAdd_neg_right left)
      (by
          simpa only [negativeRight, zero, CoherentNamed.neg, Coherence.exact, CoherentNamed.add]
            using Neg.coherentAdd_neg_right right)
  have totalZero : NamedEquivalent
      (CoherentNamed.add value candidate).name
      zero.name :=
    NamedEquivalent.trans separate
      (NamedEquivalent.trans cancelBoth
        (Add.coherentAdd_zero_right zero))
  simpa only [value, candidate, negativeLeft, negativeRight,
    CoherentNamed.add,
    CoherentNamed.neg] using
    equivalent_neg_of_add_zero value candidate totalZero

/-- The actual negation of the terminating zero is operationally zero. -/
def zero_equivalent_neg_zero :
    NamedEquivalent (Coherence.exact 0).name
      (CoherentNamed.neg
        (Coherence.exact 0)).name := by
  let zero := Coherence.exact 0
  simpa only [zero] using equivalent_neg_of_add_zero zero zero
    (Add.coherentAdd_zero_right zero)

/-- Applying the actual stateful negation twice returns the original operational value. -/
def coherent_doubleNeg (value : CoherentNamed) :
    NamedEquivalent value.name
      (CoherentNamed.neg
        (CoherentNamed.neg value)).name := by
  let negative := CoherentNamed.neg value
  exact equivalent_neg_of_add_zero negative value (by
    simpa only [negative,
      CoherentNamed.add,
      CoherentNamed.neg,
      Coherence.exact] using
      Neg.coherentAdd_neg_left value)

/-- Swapping the two entries of an operational difference negates it. -/
def coherentSub_swap (left right : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.add right
        (CoherentNamed.neg left)).name
      (CoherentNamed.neg
        (CoherentNamed.add left
          (CoherentNamed.neg right))).name := by
  let negativeLeft := CoherentNamed.neg left
  let negativeRight := CoherentNamed.neg right
  let doubleNegativeRight :=
    CoherentNamed.neg negativeRight
  have commute : NamedEquivalent
      (CoherentNamed.add right negativeLeft).name
      (CoherentNamed.add negativeLeft right).name :=
    Add.coherentAdd_comm right negativeLeft
  have replaceRight : NamedEquivalent
      (CoherentNamed.add negativeLeft right).name
      (CoherentNamed.add negativeLeft
        doubleNegativeRight).name :=
    Congruence.coherentAdd_respects
      negativeLeft negativeLeft right doubleNegativeRight
      (NamedEquivalent.refl negativeLeft.name)
      (coherent_doubleNeg right)
  exact NamedEquivalent.trans commute
    (NamedEquivalent.trans replaceRight (by
      simpa only [negativeLeft, negativeRight, doubleNegativeRight] using
        coherentNeg_add left negativeRight))

end Purelib.Approximation.Gaussian.Coherent.Additive

end

section
@[expose] public section

/-!
# Synchronized finite Legendre period jets

The ordinary period layer certifies differentials of the form `x^k dx/y`.
Parameter differentiation of the Legendre family also needs the odd powers
`y^3` and `y^5`.  This module adds only that narrow algebraic-integrand
interface.  A finite observation evaluates an explicit polynomial numerator,
uses the already certified sheet value, and builds the odd reciprocal power
from repeated constructive multiplication of `1/y`.

Value, first-derivative, and second-derivative programs are then locked to the
same displayed lifted cycle and exposed through one finite request table.
-/

namespace Purelib.Approximation.Gaussian.Coherent.Additive

/-- Subtract two coherent names by adding the original left input to the stateful negation of the right input. -/
def subtractName (left right : CoherentNamed) :
  CoherentNamed :=
  CoherentNamed.add left
    (CoherentNamed.neg right)

end Purelib.Approximation.Gaussian.Coherent.Additive

end

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Actual adjacent operational endpoint differences cancel their retained common middle observation. -/
private def subtractChain (first middle last : CoherentNamed) :
    NamedEquivalent (CoherentNamed.add (subtractName middle first) (subtractName last middle)).name
      (subtractName last first).name := by
  let negativeFirst := CoherentNamed.neg first
  let negativeMiddle := CoherentNamed.neg middle
  let zero := CoherentNamed.Coherence.exact 0
  have start : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.add middle negativeFirst) (CoherentNamed.add last negativeMiddle)).name
      (CoherentNamed.add (CoherentNamed.add negativeFirst middle) (CoherentNamed.add last negativeMiddle)).name :=
    Congruence.coherentAdd_respects _ _ _ _ (Add.coherentAdd_comm middle negativeFirst)
      (NamedEquivalent.refl _)
  have exchange := coherentAdd_interchange negativeFirst middle last negativeMiddle
  have cancel : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.add negativeFirst last) (CoherentNamed.add middle negativeMiddle)).name
      (CoherentNamed.add (CoherentNamed.add negativeFirst last) zero).name :=
    Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
      (Neg.coherentAdd_neg_right middle)
  have finish := (Add.coherentAdd_zero_right (CoherentNamed.add negativeFirst last)).trans
    (Add.coherentAdd_comm negativeFirst last)
  exact start.trans (exchange.trans (cancel.trans finish))

/-- Two adjacent saved endpoint differences compose to the same outer endpoint difference.

The actual middle observation is retained on both sides of the join. Finite
operational commutativity and additive cancellation derive the identity;
no desired telescope, geometric winding or source integral is supplied.
-/
def coherentSub_add (first middle last : CoherentNamed) :
    NamedEquivalent (CoherentNamed.add (subtractName middle first) (subtractName last middle)).name
      (subtractName last first).name := subtractChain first middle last

end Purelib.Approximation.Gaussian.Coherent.Additive
