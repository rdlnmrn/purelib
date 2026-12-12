module
import Purelib.Approximation.Matrix.Operational.Named

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Reference
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Admission
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Cell.Refinement
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.Tactic.Ring

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Actual original circle source-loop increments

Four original circle quarters retain twelve guarded source integration
programs. Their actual finite model integrals are tested separately from
the operational endpoint and signed return-transition certificates.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.CircleLoop

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions

/-- Retain the actual source-loop result built from the original unit anchor. -/
private def source := Circle.Logarithm.unitLoop Chart.Anchor.Unit.exactOneAnchor

/-- The actual loop keeps all twelve original source program occurrences. -/
theorem original_program_count : source.2.programs.length = 12 :=
  Circle.Logarithm.unitLoop_programs_length _

/-- The same original twelve anchored source programs admit the real circle kernel on their ordered restoring windows.

The four differentials are the retained preparations used by the original
independent turning scans. Each program keeps its actual source singleton
and allowance under minus-imaginary scaling; no loop or stage is rebuilt.
-/
theorem original_real_kernel_admission :
    let windows : List (Rational × Rational) := [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]
    List.Forall₂ (fun program (window : Rational × Rational) =>
      (program.scale (⟨0, -1⟩ : Canonical)).Admits (fun parameter =>
        (⟨window.2 * (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate (parameter * window.2))).re, 0⟩ : Canonical)))
      source.2.programs (((windows ++ windows) ++ windows) ++ windows) :=
  Circle.Logarithm.unitLoop_real_kernel_admits Chart.Anchor.Unit.exactOneAnchor
    CircleQuarterTurning.prepared0.differential CircleQuarterTurning.prepared1.differential
    CircleQuarterTurning.prepared2.differential CircleQuarterTurning.prepared3.differential

/-- The genuine original source integration output has the continued anchored endpoint meaning. -/
def original_increment : Equivalence.NamedEquivalent source.2.integralSum.name
    (primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output source.1.output).name :=
  source.2.integralSum_eq_difference

/-- The original return transition has the negative sign of that same retained source integration output. -/
def original_return_sign : Equivalence.NamedEquivalent
    (Chart.Transition.transition source.1 Chart.Anchor.Unit.exactOneAnchor).name
    (Name.Coherent.CoherentNamed.neg source.2.integralSum).name :=
  Chart.Primitive.returnTransition Chart.Anchor.Unit.exactOneAnchor source.1 source.2

/-- The actual return transition is the computed signed multiple of the same original source-loop increment.

The coefficient is the correction computed from the four retained original
circle comparisons. The period program is the independently constructed
twelve-cell source path, with its actual anchored endpoint interpretation.
-/
def original_return_period : Equivalence.NamedEquivalent
    (Chart.Transition.transition source.1 Chart.Anchor.Unit.exactOneAnchor).name
    (Multiple.intMultiple CircleQuarterTurning.correction.value source.2.integralSum).name := by
  have negativeOne : Equivalence.NamedEquivalent
      (Multiple.intMultiple (-1) source.2.integralSum).name
      (Name.Coherent.CoherentNamed.neg source.2.integralSum).name :=
    Multiple.intMultiple_neg_one source.2.integralSum
  have retained : Equivalence.NamedEquivalent
      (Multiple.intMultiple CircleQuarterTurning.correction.value source.2.integralSum).name
      (Name.Coherent.CoherentNamed.neg source.2.integralSum).name :=
    CircleQuarterTurning.original_return_integer.symm ▸ negativeOne
  exact original_return_sign.trans retained.symm

/-- Retain the genuine signed source bank selected by the independently computed geometric return correction. -/
private def returnPrograms := RefinementProgram.signedCopies CircleQuarterTurning.correction.value source.2.programs

/-- Actual model integration derives the computed signed multiple of the same retained source period. -/
def original_signed_source : Equivalence.NamedEquivalent (RefinementProgram.outputSum returnPrograms).name
    (Multiple.intMultiple CircleQuarterTurning.correction.value source.2.integralSum).name := by
  rw [source.2.integralSum_eq_outputSum]
  exact RefinementProgram.outputSum_signedCopies source.2.programs CircleQuarterTurning.correction.value

/-- The original anchored return transition agrees with the actual signed original source-program bank. -/
def original_return_source : Equivalence.NamedEquivalent
    (Chart.Transition.transition source.1 Chart.Anchor.Unit.exactOneAnchor).name
    (RefinementProgram.outputSum returnPrograms).name :=
  original_return_period.trans original_signed_source.symm

/-- The computed minus-one correction retains twelve actual scaled original source occurrences. -/
theorem original_signed_count : returnPrograms.length = 12 := by
  rw [returnPrograms, RefinementProgram.signedCopies_length, CircleQuarterTurning.original_return_integer]
  change 1 * source.2.programs.length = 12
  rw [Nat.one_mul]
  exact original_program_count

/-- The negative source bank scales the genuine original model samples, rather than assigning a return period. -/
theorem original_signed_samples (depth : Nat) :
    returnPrograms.map (fun program => (program.model depth).integralSample) =
      source.2.programs.map (fun program => -(program.model depth).integralSample) := by
  rw [returnPrograms, CircleQuarterTurning.original_return_integer]
  change ((source.2.programs.map (fun program : RefinementProgram => program.scale (-1))) ++ []).map
    (fun program : RefinementProgram => (program.model depth).integralSample) = _
  rw [List.append_nil]
  induction source.2.programs with
  | nil => rfl
  | cons program remaining induction =>
    apply congrArg₂ List.cons
    · exact (RefinementProgram.scale_integralSample (-1) program depth).trans (by ring1)
    · exact induction

/-- Cache the actual signed-bank output once for the anchored reference. -/
private def returnIncrement := RefinementProgram.outputSum returnPrograms

/-- Construct the original minus-one source reference using the same already retained loop and signed bank. -/
private def returnReference := Circle.Logarithm.reference source.1 CircleQuarterTurning.correction
  Chart.Anchor.Unit.exactOneAnchor source rfl returnPrograms rfl returnIncrement rfl

/-- The actual nonzero reference keeps the original terminal factor and denominator guard. -/
theorem original_nonzero_reference_guards : returnReference.chart.factor = source.1.chart.factor ∧
    returnReference.chart.denominatorApart.lowerSq = source.1.chart.denominatorApart.lowerSq := ⟨rfl, rfl⟩

/-- The actual reference output adds the same retained signed source-bank increment to the original terminal output. -/
def original_nonzero_reference_output : Equivalence.NamedEquivalent returnReference.output.name
    (Name.Coherent.CoherentNamed.add source.1.output (RefinementProgram.outputSum returnPrograms)).name :=
  source.1.translateUnit_output _ _

/-- The retained negative bank cancels the actual continued source endpoint back to the original seed.

This uses the original twelve-program source FTC and the actual signed-bank
readback. Unit exponential alone supplies no output agreement.
-/
def original_nonzero_reference_returns : Equivalence.NamedEquivalent returnReference.output.name
    Chart.Anchor.Unit.exactOneAnchor.output.name :=
  original_nonzero_reference_output.trans
    ((Congruence.coherentAdd_respects source.1.output source.1.output returnIncrement
      (Chart.Transition.transition source.1 Chart.Anchor.Unit.exactOneAnchor)
      (Equivalence.NamedEquivalent.refl _) original_return_source.symm).trans
        (Name.Coherent.Difference.add_difference_cancel source.1.output Chart.Anchor.Unit.exactOneAnchor.output))

/-- The actual original unit seed has zero output by its reduced Horner samples and unchanged zero correction. -/
def original_seed_zero : Equivalence.NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
    (CoherentNamed.Coherence.exact 0).name :=
  Chart.Primitive.unitOutput_zero

/-- Retain the original exact-centered small region used to compare the actual nonzero return reference. -/
private def returnCell : Cell := ⟨0, 1 / 16, by decide, by decide⟩

/-- Compute and retain a genuine original reference future using its source-derived zero reading. -/
private def referenceRefinement := returnCell.refineOfExact returnReference.output
  (original_nonzero_reference_returns.trans original_seed_zero)

/-- Compute and retain a genuine original seed future using its original source samples. -/
private def seedRefinement := returnCell.refineOfExact Chart.Anchor.Unit.exactOneAnchor.output original_seed_zero

/-- Retain the actual based original reference, rather than replacing its chart or signed-bank output. -/
private def referenceView := returnReference.output.based referenceRefinement.val.source

/-- Retain the actual based original seed with its own computed source state. -/
private def seedView := Chart.Anchor.Unit.exactOneAnchor.output.based seedRefinement.val.source

/-- Both computed futures carry whole-state membership, not merely sampled center inequalities. -/
theorem original_nonzero_matching_members : Cell.CellMember returnCell referenceView ∧
    Cell.CellMember returnCell seedView := ⟨referenceRefinement.property, seedRefinement.property⟩

/-- Original refinement provenance is retained for every possible reading in the nonzero reference view. -/
theorem original_nonzero_reference_provenance {candidate : Canonical}
    (possible : returnReference.output.name.process.Possible referenceRefinement.val.source candidate) :
    returnReference.output.name.process.Possible returnReference.output.name.state candidate :=
  referenceRefinement.val.persists possible

/-- Genuine constructed views match the original seed and derive its actual geometry-selected minus-one period.

The coefficient comes from the independent original circle comparisons.
The reference and target memberships are computed from original source
program identities; the transition reading is a consequence of matching.
-/
def original_nonzero_matched_period : Equivalence.NamedEquivalent
    (Chart.Transition.transition source.1 Chart.Anchor.Unit.exactOneAnchor).name
    (Multiple.intMultiple CircleQuarterTurning.correction.value source.2.integralSum).name :=
  Circle.Logarithm.reference_transition_ofCellViews source.1 Chart.Anchor.Unit.exactOneAnchor
    CircleQuarterTurning.correction Chart.Anchor.Unit.exactOneAnchor source rfl
    returnPrograms rfl returnIncrement rfl returnReference rfl referenceView seedView
    (returnReference.output.basedEquivalent referenceRefinement.val.source)
    (Chart.Anchor.Unit.exactOneAnchor.output.basedEquivalent seedRefinement.val.source)
    returnCell (by decide) referenceRefinement.property seedRefinement.property

/-- Every actual source-loop cell admits the same supplied geometric quarter differential and original payment. -/
theorem original_source_admission :
    ∃ first second third fourth : List Integration.Program.Gaussian.Basic.RefinementProgram,
      source.2.programs = ((first ++ second) ++ third) ++ fourth ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.RestoredAdmission CircleQuarterTurning.prepared0.differential program window.1 window.2)
        first [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.RestoredAdmission CircleQuarterTurning.prepared1.differential program window.1 window.2)
        second [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.RestoredAdmission CircleQuarterTurning.prepared2.differential program window.1 window.2)
        third [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.RestoredAdmission CircleQuarterTurning.prepared3.differential program window.1 window.2)
        fourth [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] :=
  Circle.Logarithm.unitLoop_admission Chart.Anchor.Unit.exactOneAnchor
    CircleQuarterTurning.prepared0.differential CircleQuarterTurning.prepared1.differential
    CircleQuarterTurning.prepared2.differential CircleQuarterTurning.prepared3.differential

/-- Read the actual original source-program finite cell integrals at the same depth. -/
private def samples (depth : Nat) : List Canonical :=
  source.2.programs.map (fun program => (program.model depth).integralSample)

/-- Every depth-zero original source cell has its genuine finite coefficient integral.

The three unequal increments repeat once for each original axis base.
These are actual source-program model integrals, not an assigned circle period.
-/
theorem original_zero_samples : samples 0 =
    [⟨0, 2 / 3⟩, ⟨0, 6 / 11⟩, ⟨0, 2 / 5⟩,
     ⟨0, 2 / 3⟩, ⟨0, 6 / 11⟩, ⟨0, 2 / 5⟩,
     ⟨0, 2 / 3⟩, ⟨0, 6 / 11⟩, ⟨0, 2 / 5⟩,
     ⟨0, 2 / 3⟩, ⟨0, 6 / 11⟩, ⟨0, 2 / 5⟩] := by
  exact (Circle.Logarithm.unitLoop_samples Chart.Anchor.Unit.exactOneAnchor 0).trans (by decide)

/-- Retain the original equal-index geometric view of the same twelve source programs. -/
private def sourceGeometric := RefinementProgram.geometricSum source.2.programs

/-- Every genuine finite stage of the original loop source has imaginary height at least three. -/
theorem original_period_samples_positive (depth : Nat) :
    (3 : Rational) ≤ (sourceGeometric.sample depth).im :=
  Circle.Logarithm.Period.unitLoop_sample_im Chart.Anchor.Unit.exactOneAnchor source.2.programs rfl depth

/-- The exact retained source geometric cache supplies a positive whole-ball enclosure. -/
def original_period_positive : Process.Imaginary.Positive.Basic.PositiveEnclosure
    (geometricNamed sourceGeometric) :=
  Circle.Logarithm.Period.positiveEnclosure Chart.Anchor.Unit.exactOneAnchor source.2.programs rfl sourceGeometric rfl

/-- One request at an arbitrary retained stage certifies height four on the whole ball after any further restaging. -/
example (current extra : Nat) :
    let saved := Circle.Logarithm.Period.requestSourcePrefix Chart.Anchor.Unit.exactOneAnchor
      source.2.programs rfl sourceGeometric rfl current
    let later := saved.stage + extra
    current ≤ later ∧ ∀ z : Canonical,
      ((geometricNamed sourceGeometric).name.process.ball later).Contains z →
      (4 : Rational) ≤ z.im := by
  dsimp only
  let saved := Circle.Logarithm.Period.requestSourcePrefix Chart.Anchor.Unit.exactOneAnchor
    source.2.programs rfl sourceGeometric rfl current
  have ordered := Nat.le_add_right saved.stage extra
  exact ⟨saved.advances.trans ordered, fun _ inside => (saved.positiveAt _ ordered).inside_lower inside⟩

/-- The actual anchored twelve-program source increment is operationally nonzero. -/
theorem original_period_nonzero : ¬ Equivalence.Zero.IsZero source.2.integralSum :=
  Circle.Logarithm.Period.integralSum_not_isZero Chart.Anchor.Unit.exactOneAnchor
    source.1 source.2 rfl sourceGeometric rfl

/-- The original signed source period vanishes precisely at its actual integer zero. -/
theorem original_multiple_zero_iff (count : Int) :
    Equivalence.Zero.IsZero (Multiple.intMultiple count source.2.integralSum) ↔ count = 0 :=
  Circle.Logarithm.Period.intMultiple_isZero_iff Chart.Anchor.Unit.exactOneAnchor source.1 source.2 rfl count

/-- Two operationally equal original signed period multiples have identical retained integers. -/
theorem original_multiple_unique (first second : Int)
    (same : Equivalence.NamedEquivalent (Multiple.intMultiple first source.2.integralSum).name
      (Multiple.intMultiple second source.2.integralSum).name) : first = second :=
  Circle.Logarithm.Period.intMultiple_injective Chart.Anchor.Unit.exactOneAnchor source.1 source.2 rfl first second same

/-- The independently selected minus-one return branch is operationally nonzero by original source separation. -/
theorem original_return_nonzero :
    ¬ Equivalence.Zero.IsZero (Chart.Transition.transition source.1 Chart.Anchor.Unit.exactOneAnchor) := by
  intro zero
  have multipleZero := (Equivalence.Zero.isZero_respects original_return_period).mp zero
  have integerZero := (original_multiple_zero_iff CircleQuarterTurning.correction.value).mp multipleZero
  rewrite [CircleQuarterTurning.original_return_integer] at integerZero
  exact (by decide : (-1 : Int) ≠ 0) integerZero

/-- Distinct nonzero signed source coefficients cannot be operationally identified. -/
theorem original_positive_negative_distinct :
    Equivalence.NamedEquivalent (Multiple.intMultiple 2 source.2.integralSum).name
      (Multiple.intMultiple (-3) source.2.integralSum).name → False := by
  intro same
  exact (by decide : (2 : Int) ≠ -3) (original_multiple_unique 2 (-3) same)

/-- The exact signed-period zero decision retains both outcomes without running the source producers. -/
def original_zero_decision (count : Int) :
    Decidable (Equivalence.Zero.IsZero (Multiple.intMultiple count source.2.integralSum)) :=
  Circle.Logarithm.Period.intMultipleZeroDecidable Chart.Anchor.Unit.exactOneAnchor source.1 source.2 rfl count

end TestPurelib.Approximation.Gaussian.Logarithm.CircleLoop
