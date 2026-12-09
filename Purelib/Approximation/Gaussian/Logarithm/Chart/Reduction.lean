module
public import Purelib.Approximation.Gaussian.Process.Homography.Affine
public import Purelib.Approximation.Gaussian.Process.Homography
public import Purelib.Geometry.Projective.Homography.Cayley.Basic
public import Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Local.Domain
public import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Apart.Possible
public import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Local

open Purelib.Approximation.Gaussian.Name.Basic

open Purelib.Approximation.Gaussian.Process.Apart

open Purelib.Data.Rat

section
@[expose] public section

/-! The projective and denominator-separated affine Cayley observations of one Gaussian name. -/

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction

open Purelib.Geometry.Projective

/-- Observe the reduced coordinate projectively from a single state, including the pole of the affine Cayley chart. -/
def projectiveReduced (input : Gaussian.Name.Basic.Named) (factor : Canonical) (nonzero : factor ≠ 0)
    (state : input.process.State) : Approximation.Observation Line.GaussianLine Chordal.Basic.chordalSq :=
  input.process.homography (Homography.Cayley.Basic.reducedMatrix factor)
    (Homography.Cayley.Basic.reducedMatrix_nonsingular nonzero) state

/-- The terminating Gaussian name for one. -/
def exactOne : Gaussian.Name.Basic.Named :=
  Named.exact 1

/-- Multiply the original Gaussian name by the exact displayed Gaussian scale factor. -/
def scaled (input : Gaussian.Name.Basic.Named) (factor :
  Canonical) : Gaussian.Name.Basic.Named :=
  Named.mul
    (Named.exact factor) input

/-- The scaled input name plus the exact unit name. -/
def denominator (input : Gaussian.Name.Basic.Named)
  (factor : Canonical) : Gaussian.Name.Basic.Named :=
  Named.add
    (scaled input factor)
      exactOne

/-- Every possible scaled reading is the factor times a possible reading of the original process at the retained operand
state. -/
theorem scaled_possible (input :
  Gaussian.Name.Basic.Named) (factor : Canonical)
    {state : (scaled input factor).process.State} {value :
      Canonical}
    (possible : (scaled input factor).process.Possible state value) :
    ∃ source : Canonical,
      input.process.Possible state.2 source ∧ value = factor * source := by
  rcases possible with
    ⟨exactFactor, source, factorPossible, sourcePossible, valueEqual⟩
  change exactFactor = factor at factorPossible
  subst exactFactor
  exact ⟨source, sourcePossible, valueEqual⟩

/-- Every possible denominator reading is the factor times an original possible reading, plus one. -/
theorem denominator_possible (input :
  Gaussian.Name.Basic.Named) (factor : Canonical)
    {state : (denominator input factor).process.State} {value :
      Canonical}
    (possible : (denominator input factor).process.Possible state
      value) :
    ∃ source : Canonical,
      input.process.Possible state.1.2 source ∧
        value = factor * source + 1 := by
  rcases possible with
    ⟨scaledValue, oneValue, scaledPossible, onePossible, valueEqual⟩
  rcases scaled_possible input factor scaledPossible with
    ⟨source, sourcePossible, scaledEqual⟩
  change oneValue = (1 : Canonical) at onePossible
  subst oneValue
  rw [scaledEqual] at valueEqual
  exact ⟨source, sourcePossible, valueEqual⟩

/-- A lower bound stated only for genuine input candidates supplies the possible-denominator apartness used by chart
preparation. -/
def denominatorPossibleApart (input :
  Gaussian.Name.Basic.Named) (factor : Canonical)
    (lowerSq : Fraction.Rational) (positive : 0 < lowerSq)
    (lower : ∀ (state : input.process.State) {source : Canonical},
      input.process.Possible state source →
        lowerSq ≤
          Data.Gaussian.Norm.Basic.normSq (factor * source + 1)) :
    Possible.PossibleApart (denominator input factor).process where
  lowerSq := lowerSq
  positive := positive
  lower := by
    intro state value possible
    rcases denominator_possible input factor possible with
      ⟨source, sourcePossible, valueEqual⟩
    rw [valueEqual]
    exact lower state.1.2 sourcePossible

/-- Restrict the displayed denominator guard to candidates of the original chart state. -/
def denominatorFloor (input : Gaussian.Name.Basic.Named) (factor : Canonical)
    (apart : Possible.PossibleApart (denominator input factor).process) :
    Gaussian.Process.Homography.DenominatorFloor input.process input.state
      (Homography.Cayley.Basic.reducedMatrix factor) where
  lowerSq := apart.lowerSq
  positive := apart.positive
  lower := fun {z} possible => apart.lower (denominator input factor).state
    (value := factor * z + 1) ⟨factor * z, 1, ⟨factor, z, rfl, possible, rfl⟩, rfl, rfl⟩

/-- Read the reduced logarithm argument by applying its affine matrix to one input state. -/
def reduced (input : Gaussian.Name.Basic.Named) (factor : Canonical)
    (apart : Possible.PossibleApart (denominator input factor).process) : Gaussian.Name.Basic.Named :=
  ⟨(denominatorFloor input factor apart).affine, Gaussian.Process.Based.BasedState.initial _ _⟩

/-- Every possible reduced reading uses the same possible source value in both coordinates. -/
theorem reduced_possible (input : Gaussian.Name.Basic.Named) (factor : Canonical)
    (apart : Possible.PossibleApart (denominator input factor).process) {value : Canonical}
    (possible : (reduced input factor apart).process.Possible (reduced input factor apart).state value) :
    ∃ z, input.process.Possible input.state z ∧ value = (factor * z - 1) / (factor * z + 1) := by
  obtain ⟨z, member, rfl⟩ := possible
  exact ⟨z, member, Homography.Cayley.Basic.reducedMatrix_homographic _ _⟩

/-- A disk bound on each original candidate suffices for the local logarithm certificate. -/
theorem reducedDiskOfBounds (input : Gaussian.Name.Basic.Named) (factor : Canonical)
    (apart : Possible.PossibleApart (denominator input factor).process)
    (bound : ∀ {z}, input.process.Possible input.state z →
      Data.Gaussian.Norm.Basic.normSq ((factor * z - 1) / (factor * z + 1)) ≤ 1 / 9) :
    Domain.Disk (reduced input factor apart) where
  possible_normSq := by
    intro value possible
    obtain ⟨z, member, rfl⟩ := reduced_possible input factor apart possible
    exact bound member

end Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction

end
