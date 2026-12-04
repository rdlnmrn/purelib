module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Tactic.Ring
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Ordered differences of original coherent channels

A strict comparison directly orders the actual addition-and-negation
difference against exact zero. The original operand states and gap are kept.
-/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)

/-- A strict original order gives a positive actual difference with the same two operand states and gap. -/
def positiveDifference {first second : CoherentNamed} (original : Strict first second) :
    Strict (Coherence.exact 0) (Difference.difference first second) where
  firstState := ()
  firstPersists := by intro value possible; exact possible
  secondState := (original.secondState, original.firstState)
  secondPersists := by
    intro value possible
    change ∃ right negative : Canonical, second.name.process.Possible original.secondState right ∧
      (∃ left : Canonical, first.name.process.Possible original.firstState left ∧ negative = -left) ∧
      value = right + negative at possible
    obtain ⟨right, negative, rightPossible, ⟨left, leftPossible, negativeEq⟩, valueEq⟩ := possible
    change ∃ right negative : Canonical, second.name.process.Possible second.name.state right ∧
      (∃ left : Canonical, first.name.process.Possible first.name.state left ∧ negative = -left) ∧
      value = right + negative
    exact ⟨right, negative, original.secondPersists rightPossible,
      ⟨left, original.firstPersists leftPossible, negativeEq⟩, valueEq⟩
  gap := original.gap
  positive := original.positive
  lower := by
    intro x y firstPossible secondPossible
    change x = 0 at firstPossible
    change ∃ right negative : Canonical, second.name.process.Possible original.secondState right ∧
      (∃ left : Canonical, first.name.process.Possible original.firstState left ∧ negative = -left) ∧
      y = right + negative at secondPossible
    obtain ⟨right, negative, rightPossible, ⟨left, leftPossible, rfl⟩, rfl⟩ := secondPossible
    cases firstPossible
    have bound := original.lower leftPossible rightPossible
    calc
      original.gap ≤ right.re - left.re := bound
      _ = (right + -left).re - (0 : Canonical).re := by
        simp only [Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
          Gaussian.Basic.zero_re]
        ring1

/-- A strict original order gives a negative reverse difference with the same operand states and gap. -/
def negativeDifference {first second : CoherentNamed} (original : Strict first second) :
    Strict (Difference.difference second first) (Coherence.exact 0) where
  firstState := (original.firstState, original.secondState)
  firstPersists := by
    intro value possible
    change ∃ left negative : Canonical, first.name.process.Possible original.firstState left ∧
      (∃ right : Canonical, second.name.process.Possible original.secondState right ∧ negative = -right) ∧
      value = left + negative at possible
    obtain ⟨left, negative, leftPossible, ⟨right, rightPossible, negativeEq⟩, valueEq⟩ := possible
    change ∃ left negative : Canonical, first.name.process.Possible first.name.state left ∧
      (∃ right : Canonical, second.name.process.Possible second.name.state right ∧ negative = -right) ∧
      value = left + negative
    exact ⟨left, negative, original.firstPersists leftPossible,
      ⟨right, original.secondPersists rightPossible, negativeEq⟩, valueEq⟩
  secondState := ()
  secondPersists := by intro value possible; exact possible
  gap := original.gap
  positive := original.positive
  lower := by
    intro x y firstPossible secondPossible
    change ∃ left negative : Canonical, first.name.process.Possible original.firstState left ∧
      (∃ right : Canonical, second.name.process.Possible original.secondState right ∧ negative = -right) ∧
      x = left + negative at firstPossible
    change y = 0 at secondPossible
    obtain ⟨left, negative, leftPossible, ⟨right, rightPossible, rfl⟩, rfl⟩ := firstPossible
    cases secondPossible
    have bound := original.lower leftPossible rightPossible
    calc
      original.gap ≤ right.re - left.re := bound
      _ = (0 : Canonical).re - (left + -right).re := by
        simp only [Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
          Gaussian.Basic.zero_re]
        ring1

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Difference

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {input image output : CoherentNamed}

set_option genInjectivity false in
/-- The retained paid strict transport or zero comparison for a nonnegative difference. -/
inductive Nonnegative (agreement : NamedEquivalent output.name (Coherent.Difference.difference input image).name) :
    (Strict input image ⊕ NamedEquivalent input.name image.name) → Type 1 where
  /-- The original strict operand order and its actual paid difference transport. -/
  | strict (original : Strict input image) (paid : Strict.SecondResult original.positiveDifference agreement.symm)
      (computed : paid = original.positiveDifference.replaceSecond agreement.symm) :
      Nonnegative agreement (.inl original)
  /-- The original operand equality and its actual composed zero comparison. -/
  | equal (original : NamedEquivalent input.name image.name)
      (compared : NamedEquivalent (Coherence.exact 0).name output.name)
      (computed : compared = (agreement.trans
        (Coherent.Difference.difference_zero_of_equivalent input image original.symm)).symm) :
      Nonnegative agreement (.inr original)

constructive_injectivity Nonnegative

/-- Compute the nonnegative evidence from the original weak operand comparison. -/
def nonnegative (agreement : NamedEquivalent output.name (Coherent.Difference.difference input image).name) :
    (compared : Strict input image ⊕ NamedEquivalent input.name image.name) → Nonnegative agreement compared
  | .inl strict => .strict strict (strict.positiveDifference.replaceSecond agreement.symm) rfl
  | .inr equal => .equal equal (agreement.trans
      (Coherent.Difference.difference_zero_of_equivalent input image equal.symm)).symm rfl

/-- Read the weak nonnegative sign from the same retained comparison branch. -/
def Nonnegative.bound {agreement : NamedEquivalent output.name (Coherent.Difference.difference input image).name}
    {compared : Strict input image ⊕ NamedEquivalent input.name image.name} :
    Nonnegative agreement compared → Strict (Coherence.exact 0) output ⊕
      NamedEquivalent (Coherence.exact 0).name output.name
  | .strict _ paid _ => .inl paid.2.val
  | .equal _ comparedValue _ => .inr comparedValue

set_option genInjectivity false in
/-- The retained paid strict transport or zero comparison for a nonpositive difference. -/
inductive Nonpositive (agreement : NamedEquivalent output.name (Coherent.Difference.difference input image).name) :
    (Strict image input ⊕ NamedEquivalent image.name input.name) → Type 1 where
  /-- The original strict operand order and its actual paid difference transport. -/
  | strict (original : Strict image input) (paid : Strict.FirstResult original.negativeDifference agreement.symm)
      (computed : paid = original.negativeDifference.replaceFirst agreement.symm) :
      Nonpositive agreement (.inl original)
  /-- The original operand equality and its actual composed zero comparison. -/
  | equal (original : NamedEquivalent image.name input.name)
      (compared : NamedEquivalent output.name (Coherence.exact 0).name)
      (computed : compared = agreement.trans (Coherent.Difference.difference_zero_of_equivalent input image original)) :
      Nonpositive agreement (.inr original)

constructive_injectivity Nonpositive

/-- Compute the nonpositive evidence from the original weak operand comparison. -/
def nonpositive (agreement : NamedEquivalent output.name (Coherent.Difference.difference input image).name) :
    (compared : Strict image input ⊕ NamedEquivalent image.name input.name) → Nonpositive agreement compared
  | .inl strict => .strict strict (strict.negativeDifference.replaceFirst agreement.symm) rfl
  | .inr equal => .equal equal
      (agreement.trans (Coherent.Difference.difference_zero_of_equivalent input image equal)) rfl

/-- Read the weak nonpositive sign from the same retained comparison branch. -/
def Nonpositive.bound {agreement : NamedEquivalent output.name (Coherent.Difference.difference input image).name}
    {compared : Strict image input ⊕ NamedEquivalent image.name input.name} :
    Nonpositive agreement compared → Strict output (Coherence.exact 0) ⊕
      NamedEquivalent output.name (Coherence.exact 0).name
  | .strict _ paid _ => .inl paid.2.val
  | .equal _ comparedValue _ => .inr comparedValue

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Difference

end
