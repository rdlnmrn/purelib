module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence

/-!
# Geometrically selected canonical source references

The original geometry supplies the signed integer. The retained canonical
circle loop supplies the actual source programs and their independently
computed period increment. A supplied bank must equal their exact signed
combination. Its proved unit exponential validates an anchored reference;
small-cell matching then derives the original target discrepancy.

This is a checked matching construction. It does not assert that every
arbitrary path supplies the required memberships or a terminating matcher.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn

/-- The actual signed source bank has unit exponential because of its retained closed-input primitive path.

The supplied bank identity concerns actual programs, not an integral value.
Its integer is the original geometric correction's computed value. The
proof uses finite source linearity solely to establish chart validity. -/
def signed_source_unit {source target : Lifted 1} (correction : Lifted.Correction source target)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (bank : List RefinementProgram)
    (bank_eq : bank = RefinementProgram.signedCopies correction.value loop.2.programs)
    (increment : CoherentNamed) (increment_eq : increment = RefinementProgram.outputSum bank) :
    Equivalence.NamedEquivalent
      (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1) := by
  have periodUnit := Chart.Primitive.closed_increment_unit seed loop.1 loop.2
  rw [loop.2.integralSum_eq_outputSum] at periodUnit
  have multiple := Exponential.Laws.exp_intMultiple_unit _ periodUnit correction.value
  have reading : Equivalence.NamedEquivalent increment.name
      (intMultiple correction.value (RefinementProgram.outputSum loop.2.programs)).name := by
    rw [increment_eq]
    cases bank_eq
    exact RefinementProgram.outputSum_signedCopies loop.2.programs correction.value
  exact (Exponential.Progressive.Range.Congruence.automaticExp_respects increment _ reading).trans multiple

/-- Construct an anchored reference from a supplied canonical loop cache and its geometry-selected signed source bank.

The complete original loop, bank and output increment are supplied once.
Their exact cache identities are checked propositions. The constructor
adopts that actual increment and shifts only the original branch correction; the
integer is never inferred from unit exponential. -/
@[expose] def reference {input : CoherentNamed} (branch : Chart.Anchored.AnchoredChart input)
    {source target : Lifted 1} (correction : Lifted.Correction source target)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (_canonical : loop = unitLoop seed)
    (bank : List RefinementProgram)
    (bank_eq : bank = RefinementProgram.signedCopies correction.value loop.2.programs)
    (increment : CoherentNamed) (increment_eq : increment = RefinementProgram.outputSum bank) :
    Chart.Anchored.AnchoredChart input :=
  branch.translateUnit increment (signed_source_unit correction seed loop bank bank_eq increment increment_eq)

/-- Matching the supplied original target to the constructed reference derives its actual signed period discrepancy.

The target keeps its original chart and output. The only matching premises
are genuine whole-process memberships in one proved small cell. The final
multiple is derived from the actual retained source programs and the exact
original geometric correction; it is not accepted as certificate data. -/
def reference_transition_ofCell {input : CoherentNamed} (branch targetBranch : Chart.Anchored.AnchoredChart input)
    {source target : Lifted 1} (correction : Lifted.Correction source target)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (canonical : loop = unitLoop seed) (bank : List RefinementProgram)
    (bank_eq : bank = RefinementProgram.signedCopies correction.value loop.2.programs)
    (increment : CoherentNamed) (increment_eq : increment = RefinementProgram.outputSum bank)
    (referenceBranch : Chart.Anchored.AnchoredChart input)
    (reference_eq : referenceBranch =
      reference branch correction seed loop canonical bank bank_eq increment increment_eq)
    (cell : Cell) (small : cell.radiusSq ≤ 1 / 16)
    (referenceMember : Cell.CellMember cell referenceBranch.output)
    (targetMember : Cell.CellMember cell targetBranch.output) :
    Equivalence.NamedEquivalent (Chart.Transition.transition branch targetBranch).name
      (intMultiple correction.value loop.2.integralSum).name := by
  have actual := Chart.Primitive.transition_ofTranslationCell branch targetBranch
    increment (signed_source_unit correction seed loop bank bank_eq increment increment_eq)
    referenceBranch reference_eq cell small referenceMember targetMember
  have reading : Equivalence.NamedEquivalent increment.name
      (intMultiple correction.value loop.2.integralSum).name := by
    rw [increment_eq, loop.2.integralSum_eq_outputSum]
    cases bank_eq
    exact RefinementProgram.outputSum_signedCopies loop.2.programs correction.value
  exact actual.trans reading

/-- Refined views of the original reference and target derive their same geometry-selected period discrepancy.

The original canonical loop, signed bank, cached increment and both original
charts are retained. Their equivalent inspected futures may supply the
small-cell memberships without replacing those source owners. -/
def reference_transition_ofCellViews {input : CoherentNamed} (branch targetBranch : Chart.Anchored.AnchoredChart input)
    {source target : Lifted 1} (correction : Lifted.Correction source target)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (canonical : loop = unitLoop seed) (bank : List RefinementProgram)
    (bank_eq : bank = RefinementProgram.signedCopies correction.value loop.2.programs)
    (increment : CoherentNamed) (increment_eq : increment = RefinementProgram.outputSum bank)
    (referenceBranch : Chart.Anchored.AnchoredChart input)
    (reference_eq : referenceBranch =
      reference branch correction seed loop canonical bank bank_eq increment increment_eq)
    (referenceView targetView : CoherentNamed)
    (referenceEquivalent : Equivalence.NamedEquivalent referenceBranch.output.name referenceView.name)
    (targetEquivalent : Equivalence.NamedEquivalent targetBranch.output.name targetView.name)
    (cell : Cell) (small : cell.radiusSq ≤ 1 / 16)
    (referenceMember : Cell.CellMember cell referenceView) (targetMember : Cell.CellMember cell targetView) :
    Equivalence.NamedEquivalent (Chart.Transition.transition branch targetBranch).name
      (intMultiple correction.value loop.2.integralSum).name := by
  have actual := Chart.Primitive.transition_ofTranslationCellViews branch targetBranch
    increment (signed_source_unit correction seed loop bank bank_eq increment increment_eq)
    referenceBranch reference_eq referenceView targetView referenceEquivalent targetEquivalent
    cell small referenceMember targetMember
  have reading : Equivalence.NamedEquivalent increment.name
      (intMultiple correction.value loop.2.integralSum).name := by
    rw [increment_eq, loop.2.integralSum_eq_outputSum]
    cases bank_eq
    exact RefinementProgram.outputSum_signedCopies loop.2.programs correction.value
  exact actual.trans reading

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

end
