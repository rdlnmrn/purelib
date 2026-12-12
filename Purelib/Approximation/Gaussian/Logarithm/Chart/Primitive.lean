module
import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Arithmetic.Add

public import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Exact.Reconstruction
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Translation
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Logarithm.Complex.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Primitive increments of original exact anchored charts

The actual reduced input witnesses are read from the retained chart and its
apartness guard. Their original Horner samples identify the same source
primitive models. The original chart correction is retained by operational
endpoint translation; it is not replaced by an independently named logarithm.
-/

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitiveEdge)
open Purelib.Integration.Path.Primitive
  (PrimitivePath primitiveDifference primitiveDifference_finish_respects increment_eq_primitiveDifference)

/-- View the original exact chart's reduced Horner stream with its original guard and finite movement law. -/
@[expose] def source (input : Canonical) (chart : Chart (Named.exact input)) :
    GeometricApproximation :=
  Local.Primitive.source (Exact.Reconstruction.exactReducedValue input chart)
    (Exact.Reconstruction.exactReducedValue_disk input chart)

/-- The source view reads the original retained reduced input's actual same-depth sample. -/
theorem source_sample (input : Canonical) (chart : Chart (Named.exact input)) (depth : Nat) :
    (source input chart).sample depth =
      Complex.Progressive.Local.Name.domainSample
        (Reduction.reduced (Named.exact input) chart.factor chart.denominatorApart)
        chart.reducedDisk depth := by
  change Local.Horner.Sample.sample (Exact.Reconstruction.exactReducedValue input chart) depth =
    Local.Horner.Sample.sample
      (Gaussian.Name.Sampling.ComplexLog.inputSample
        (Reduction.reduced (Named.exact input) chart.factor chart.denominatorApart) depth) depth
  rw [Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue]

/-- Compare the original chart output using its actual retained reduced endpoint.

The supplied equality identifies the same exact chart reduction. Its
numeric cache feeds the original Horner source directly, avoiding another
reconstruction of that endpoint inside the operational comparison.
-/
def source_equivalent_localOutput_ofReduced (input : Canonical) (chart : Chart (Named.exact input))
    (reduced : Canonical) (reduced_eq : reduced = Exact.Reconstruction.exactReducedValue input chart)
    (bound : Data.Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9) :
    Equivalence.NamedEquivalent (geometricNamed (Local.Primitive.source reduced bound)).name
      (Coherent.localOutputCoherentNamed (Named.exact input) chart).name := by
  exact Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Local.Primitive.source reduced bound).toApproximation
      (Complex.Progressive.Local.Name.approximation
        (Reduction.reduced (Named.exact input) chart.factor chart.denominatorApart)
        chart.reducedDisk)
      (fun depth => by
        have original := source_sample input chart depth
        change Local.Horner.Sample.sample reduced depth = _
        exact (congrArg (fun value => Local.Horner.Sample.sample value depth) reduced_eq).trans original))

/-- The same source samples operationally realize the original chart's local output process. -/
def source_equivalent_localOutput (input : Canonical) (chart : Chart (Named.exact input)) :
    Equivalence.NamedEquivalent (geometricNamed (source input chart)).name
      (Coherent.localOutputCoherentNamed (Named.exact input) chart).name :=
  source_equivalent_localOutput_ofReduced input chart
    (Exact.Reconstruction.exactReducedValue input chart) rfl
    (Exact.Reconstruction.exactReducedValue_disk input chart)

/-- An original exact chart with reduced input zero has operationally exact zero local output.

Each actual retained Horner sample is zero, so the comparison uses the
original sampler and the original terminating zero name. -/
def localOutput_zero (input : Canonical) (chart : Chart (Named.exact input))
    (reduced : Exact.Reconstruction.exactReducedValue input chart = 0) :
    Equivalence.NamedEquivalent (Coherent.localOutputCoherentNamed (Named.exact input) chart).name
      (CoherentNamed.Coherence.exact 0).name := by
  exact (source_equivalent_localOutput input chart).symm.trans
    (Local.Primitive.source_zero (Exact.Reconstruction.exactReducedValue_disk input chart) reduced)

/-- The original anchored output retains the same coherent local output and original correction. -/
theorem output_eq_add {input : CoherentNamed} (branch : Anchored.AnchoredChart input) :
    branch.output = CoherentNamed.add (Coherent.localOutputCoherentNamed input.name branch.chart)
      (Coherent.correctionCoherentNamed input.name branch.chart
        branch.correctionCoherent) := rfl

/-- The original unit anchor has zero logarithm, from its zero reduced coordinate and its exact zero correction. -/
@[expose] def unitOutput_zero :
    Equivalence.NamedEquivalent Anchor.Unit.exactOneAnchor.output.name (CoherentNamed.Coherence.exact 0).name :=
  (Arithmetic.Add.coherentAdd_zero_right (Coherent.localOutputCoherentNamed (Named.exact 1)
    Anchor.Unit.exactOneAnchor.chart)).trans (localOutput_zero 1 Anchor.Unit.exactOneAnchor.chart (by
      change (1 * 1 - 1) / (1 * 1 + 1) = (0 : Canonical)
      decide +kernel))

/-- Construct an original primitive edge between supplied anchored outputs from their actual retained source stages.

The coordinate cache belongs to the two actual reduced inputs. The original
chart corrections are compared explicitly; their retained operational
comparison permits translating both endpoints by the starting correction.
The finite source integration program remains unchanged. -/
def edge (start finish : Canonical)
    (left : Anchored.AnchoredChart (CoherentNamed.Coherence.exact start))
    (right : Anchored.AnchoredChart (CoherentNamed.Coherence.exact finish))
    (coordinate : Spatial.Coordinate (Exact.Reconstruction.exactReducedValue start left.chart)
      (Exact.Reconstruction.exactReducedValue finish right.chart))
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (correction : Equivalence.NamedEquivalent left.chart.correction right.chart.correction) :
    PrimitiveEdge left.output right.output := by
  let localEdge := (Local.Primitive.primitiveEdge stages
    (Exact.Reconstruction.exactReducedValue_disk start left.chart)
    (Exact.Reconstruction.exactReducedValue_disk finish right.chart)).changeEndpoints
      (Coherent.localOutputCoherentNamed _ left.chart) (Coherent.localOutputCoherentNamed _ right.chart)
      (source_equivalent_localOutput start left.chart) (source_equivalent_localOutput finish right.chart)
  let leftCorrection := Coherent.correctionCoherentNamed _ left.chart left.correctionCoherent
  let rightCorrection := Coherent.correctionCoherentNamed _ right.chart right.correctionCoherent
  exact (localEdge.translate leftCorrection).changeEndpoints left.output right.output
    (Equivalence.NamedEquivalent.refl _) (Congruence.coherentAdd_respects
      (Coherent.localOutputCoherentNamed _ right.chart) (Coherent.localOutputCoherentNamed _ right.chart)
      leftCorrection rightCorrection (Equivalence.NamedEquivalent.refl _) correction)

/-- The anchored-output edge adopts the same original source-stage program and its actual cells. -/
theorem edge_program (start finish : Canonical)
    (left : Anchored.AnchoredChart (CoherentNamed.Coherence.exact start))
    (right : Anchored.AnchoredChart (CoherentNamed.Coherence.exact finish))
    (coordinate : Spatial.Coordinate (Exact.Reconstruction.exactReducedValue start left.chart)
      (Exact.Reconstruction.exactReducedValue finish right.chart))
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (correction : Equivalence.NamedEquivalent left.chart.correction right.chart.correction) :
    (edge start finish left right coordinate stages correction).program =
      Local.Primitive.program stages
        (Exact.Reconstruction.exactReducedValue_disk start left.chart)
        (Exact.Reconstruction.exactReducedValue_disk finish right.chart) := by
  unfold edge
  exact Local.Primitive.primitiveEdge_program stages _ _

/-- Adopt supplied anchored output caches while deriving their original finite source edge.

The original charts, coordinate, stages and correction comparison remain
supplied. Endpoint provenance is used only in proofs; executable endpoint
arithmetic consumes the two actual output caches instead of rebuilding
the original anchored output operations.
-/
def edgeOfOutputs (start finish : Canonical)
    (left : Anchored.AnchoredChart (CoherentNamed.Coherence.exact start))
    (right : Anchored.AnchoredChart (CoherentNamed.Coherence.exact finish))
    (leftOutput rightOutput : CoherentNamed) (left_eq : leftOutput = left.output)
    (right_eq : rightOutput = right.output)
    (coordinate : Spatial.Coordinate (Exact.Reconstruction.exactReducedValue start left.chart)
      (Exact.Reconstruction.exactReducedValue finish right.chart))
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (correction : Equivalence.NamedEquivalent left.chart.correction right.chart.correction) :
    PrimitiveEdge leftOutput rightOutput := by
  let localEdge := (Local.Primitive.primitiveEdge stages
    (Exact.Reconstruction.exactReducedValue_disk start left.chart)
    (Exact.Reconstruction.exactReducedValue_disk finish right.chart)).changeEndpoints
      (Coherent.localOutputCoherentNamed _ left.chart) (Coherent.localOutputCoherentNamed _ right.chart)
      (source_equivalent_localOutput start left.chart) (source_equivalent_localOutput finish right.chart)
  let leftCorrection := Coherent.correctionCoherentNamed _ left.chart left.correctionCoherent
  let rightCorrection := Coherent.correctionCoherentNamed _ right.chart right.correctionCoherent
  have leftReading : Equivalence.NamedEquivalent
      (CoherentNamed.add (Coherent.localOutputCoherentNamed _ left.chart) leftCorrection).name leftOutput.name := by
    have same : CoherentNamed.add (Coherent.localOutputCoherentNamed _ left.chart) leftCorrection = leftOutput :=
      left_eq.symm
    rewrite [same]
    exact Equivalence.NamedEquivalent.refl leftOutput.name
  have rightReading : Equivalence.NamedEquivalent
      (CoherentNamed.add (Coherent.localOutputCoherentNamed _ right.chart) leftCorrection).name rightOutput.name := by
    have same : CoherentNamed.add (Coherent.localOutputCoherentNamed _ right.chart) rightCorrection = rightOutput :=
      right_eq.symm
    have original := Congruence.coherentAdd_respects
      (Coherent.localOutputCoherentNamed _ right.chart) (Coherent.localOutputCoherentNamed _ right.chart)
      leftCorrection rightCorrection (Equivalence.NamedEquivalent.refl _) correction
    exact same ▸ original
  exact (localEdge.translate leftCorrection).changeEndpoints leftOutput rightOutput leftReading rightReading

/-- Adopting actual output caches retains the same original stage program and every original source cell. -/
theorem edgeOfOutputs_program (start finish : Canonical)
    (left : Anchored.AnchoredChart (CoherentNamed.Coherence.exact start))
    (right : Anchored.AnchoredChart (CoherentNamed.Coherence.exact finish))
    (leftOutput rightOutput : CoherentNamed) (left_eq : leftOutput = left.output)
    (right_eq : rightOutput = right.output)
    (coordinate : Spatial.Coordinate (Exact.Reconstruction.exactReducedValue start left.chart)
      (Exact.Reconstruction.exactReducedValue finish right.chart))
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (correction : Equivalence.NamedEquivalent left.chart.correction right.chart.correction) :
    (edgeOfOutputs start finish left right leftOutput rightOutput left_eq right_eq
      coordinate stages correction).program =
      Local.Primitive.program stages
        (Exact.Reconstruction.exactReducedValue_disk start left.chart)
        (Exact.Reconstruction.exactReducedValue_disk finish right.chart) := by
  unfold edgeOfOutputs
  exact Local.Primitive.primitiveEdge_program stages _ _

/-- Identify the actual increments of two original source paths ending in one proved small chart cell.

Both terminal branches belong to the same original input and retain their
own charts, corrections and output processes. Their inverse laws and actual
whole-process cell memberships prove the terminal comparison; the retained
primitive paths then identify their actual program sums. -/
def compare_ofCell {input start : CoherentNamed}
    (left right : Anchored.AnchoredChart input)
    (leftPath : PrimitivePath start left.output) (rightPath : PrimitivePath start right.output)
    (cell : Cell) (small : cell.radiusSq ≤ 1 / 4)
    (leftMember : Cell.CellMember cell left.output) (rightMember : Cell.CellMember cell right.output) :
    Equivalence.NamedEquivalent leftPath.integralSum.name rightPath.integralSum.name := by
  have terminal := Name.Coherent.Difference.equivalent_of_difference_zero left.output right.output
    (Transition.zero_ofCell left right cell small leftMember rightMember)
  exact leftPath.integralSum_respects rightPath (Equivalence.NamedEquivalent.refl _) terminal.symm

/-- A retained original source path between branches of the same input has unit-exponential increment.

Only chart validity is concluded. The retained actual primitive increment
is not assigned an integer or replaced by an independently chosen period. -/
def closed_increment_unit {input : CoherentNamed} (start finish : Anchored.AnchoredChart input)
    (path : PrimitivePath start.output finish.output) :
    Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named path.integralSum.name)
      (Named.exact 1) := by
  have endpoint := path.integralSum_eq_difference.trans
    (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg start.output) finish.output)
  exact (Exponential.Progressive.Range.Congruence.automaticExp_respects path.integralSum
    (Transition.transition start finish) endpoint).trans (Transition.exp_transition_unit start finish)

/-- Identify the actual transition to a supplied original target through a constructed unit-shifted reference.

The reference cache must be the original source chart shifted by the
supplied increment. Same-input inverse laws and whole-process memberships
in one small cell derive target agreement; no desired discrepancy is an
input field. -/
def transition_ofTranslationCell {input : CoherentNamed}
    (source target : Anchored.AnchoredChart input) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name)
      (Named.exact 1))
    (reference : Anchored.AnchoredChart input) (reference_eq : reference = source.translateUnit increment unit)
    (cell : Cell) (small : cell.radiusSq ≤ 1 / 4)
    (referenceMember : Cell.CellMember cell reference.output) (targetMember : Cell.CellMember cell target.output) :
    Equivalence.NamedEquivalent (Transition.transition source target).name increment.name := by
  have target_eq := Name.Coherent.Difference.equivalent_of_difference_zero reference.output target.output
    (Transition.zero_ofCell reference target cell small referenceMember targetMember)
  have referenceOutput : Equivalence.NamedEquivalent reference.output.name
      (CoherentNamed.add source.output increment).name := by
    cases reference_eq
    exact source.translateUnit_output increment unit
  have finish := target_eq.trans referenceOutput
  exact (Arithmetic.Add.coherentAdd_comm target.output (CoherentNamed.neg source.output)).trans
    ((primitiveDifference_finish_respects source.output target.output _ finish).trans
      (increment_eq_primitiveDifference source.output increment).symm)

/-- Derive the original target transition from small-cell memberships of equivalent retained output views.

The supplied reference is still the constructed original correction shift.
The two operational comparisons preserve its original output and the target
output while using their actual retained refinement views for separation. -/
def transition_ofTranslationCellViews {input : CoherentNamed}
    (source target : Anchored.AnchoredChart input) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1))
    (reference : Anchored.AnchoredChart input) (reference_eq : reference = source.translateUnit increment unit)
    (referenceView targetView : CoherentNamed)
    (referenceEquivalent : Equivalence.NamedEquivalent reference.output.name referenceView.name)
    (targetEquivalent : Equivalence.NamedEquivalent target.output.name targetView.name)
    (cell : Cell) (small : cell.radiusSq ≤ 1 / 4)
    (referenceMember : Cell.CellMember cell referenceView) (targetMember : Cell.CellMember cell targetView) :
    Equivalence.NamedEquivalent (Transition.transition source target).name increment.name := by
  have target_eq := Name.Coherent.Difference.equivalent_of_difference_zero reference.output target.output
    (Transition.zero_ofCellViews reference target referenceView targetView referenceEquivalent targetEquivalent
      cell small referenceMember targetMember)
  have referenceOutput : Equivalence.NamedEquivalent reference.output.name
      (CoherentNamed.add source.output increment).name := by
    cases reference_eq
    exact source.translateUnit_output increment unit
  have finish := target_eq.trans referenceOutput
  exact (Arithmetic.Add.coherentAdd_comm target.output (CoherentNamed.neg source.output)).trans
    ((primitiveDifference_finish_respects source.output target.output _ finish).trans
      (increment_eq_primitiveDifference source.output increment).symm)

/-- Original anchored paths with operationally equal increments derive their actual target-minus-source transition.

The actual cached output owners and original path endpoints are retained.
A separately supplied joining path owns the prefix increment. Finite source
FTC derives the transition after comparing the original unequal words.
-/
def transition_of_integrals_eq {input : CoherentNamed}
    (source target : Anchored.AnchoredChart input) (sourceOutput targetOutput : CoherentNamed)
    (sourceOutput_eq : sourceOutput = source.output) (targetOutput_eq : targetOutput = target.output)
    (sourceStart targetStart : CoherentNamed)
    (sourcePath : PrimitivePath sourceStart sourceOutput) (targetPath : PrimitivePath targetStart targetOutput)
    (joiningPath : PrimitivePath sourceStart targetStart)
    (same : Equivalence.NamedEquivalent sourcePath.integralSum.name targetPath.integralSum.name) :
    Equivalence.NamedEquivalent (Transition.transition source target).name joiningPath.integralSum.name := by
  have cached := (Arithmetic.Add.coherentAdd_comm targetOutput (CoherentNamed.neg sourceOutput)).trans
    (sourcePath.finishDifference_of_integrals_eq targetPath joiningPath same)
  have transition_eq : Transition.transition source target =
      CoherentNamed.add targetOutput (CoherentNamed.neg sourceOutput) := by
    rw [sourceOutput_eq, targetOutput_eq]
    rfl
  exact transition_eq.symm ▸ cached

/-- Parallel original program words derive the actual chart transition from their retained prefix source path.

The charts keep their original input and output owners. The source paths
retain identical ordered programs, while the actual prefix joins their
original starting branches. The supplied certified output caches are
consumed directly, with chart-index transport confined to equality proofs.
Original FTC derives target minus source;
no desired transition or integer-period identity is supplied.
-/
def transition_of_parallelPrograms {input : CoherentNamed}
    (source target : Anchored.AnchoredChart input) (sourceOutput targetOutput : CoherentNamed)
    (sourceOutput_eq : sourceOutput = source.output) (targetOutput_eq : targetOutput = target.output)
    (sourceStart targetStart : CoherentNamed)
    (sourcePath : PrimitivePath sourceStart sourceOutput) (targetPath : PrimitivePath targetStart targetOutput)
    (joiningPath : PrimitivePath sourceStart targetStart) (programs_eq : sourcePath.programs = targetPath.programs) :
    Equivalence.NamedEquivalent (Transition.transition source target).name joiningPath.integralSum.name := by
  have cached := (Arithmetic.Add.coherentAdd_comm targetOutput (CoherentNamed.neg sourceOutput)).trans
    (sourcePath.finishDifference_of_programs_eq targetPath joiningPath programs_eq)
  have transition_eq : Transition.transition source target =
      CoherentNamed.add targetOutput (CoherentNamed.neg sourceOutput) := by
    rw [sourceOutput_eq, targetOutput_eq]
    rfl
  exact transition_eq.symm ▸ cached

/-- Returning from a continued original branch to the initial branch negates the actual primitive path output.

The two retained branches have the same original coherent input, while
the path retains their original integration programs. This identifies the
signed source increment without classifying exponential-unit values. -/
def returnTransition {input : CoherentNamed}
    (start finish : Anchored.AnchoredChart input) (path : PrimitivePath start.output finish.output) :
    Equivalence.NamedEquivalent (Transition.transition finish start).name
      (CoherentNamed.neg path.integralSum).name := by
  have swap := Coherent.Additive.coherentSub_swap finish.output start.output
  have commute := Arithmetic.Add.coherentAdd_comm finish.output (CoherentNamed.neg start.output)
  have reverseDifference := Coherent.Additive.coherentNeg_respects
    (CoherentNamed.add finish.output (CoherentNamed.neg start.output))
    (primitiveDifference start.output finish.output) commute
  have reverseIntegral := Coherent.Additive.coherentNeg_respects
    path.integralSum (primitiveDifference start.output finish.output) path.integralSum_eq_difference
  exact swap.trans (reverseDifference.trans reverseIntegral.symm)

/-- Equal retained reduced inputs identify the two original exact-chart local output streams.

Both charts keep their own inputs, factors, apartness guards and local
Horner processes. Their same supplied reduced coordinate identifies each
actual finite sample; no common source, programme or observation is built.
-/
def localOutput_equivalent_ofReduced (first last : Canonical)
    (left : Chart (Named.exact first)) (right : Chart (Named.exact last))
    (reduced : Canonical)
    (leftOriginal : reduced = Exact.Reconstruction.exactReducedValue first left)
    (rightOriginal : reduced = Exact.Reconstruction.exactReducedValue last right) :
    Equivalence.NamedEquivalent
      (Coherent.localOutputCoherentNamed (Named.exact first) left).name
      (Coherent.localOutputCoherentNamed (Named.exact last) right).name :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Complex.Progressive.Local.Name.approximation
        (Reduction.reduced (Named.exact first) left.factor left.denominatorApart) left.reducedDisk)
      (Complex.Progressive.Local.Name.approximation
        (Reduction.reduced (Named.exact last) right.factor right.denominatorApart) right.reducedDisk)
      (fun depth => by
        change Local.Horner.Sample.sample
          (Gaussian.Name.Sampling.ComplexLog.inputSample
            (Reduction.reduced (Named.exact first) left.factor left.denominatorApart) depth) depth =
          Local.Horner.Sample.sample
            (Gaussian.Name.Sampling.ComplexLog.inputSample
              (Reduction.reduced (Named.exact last) right.factor right.denominatorApart) depth) depth
        exact congrArg (fun point : Canonical => Local.Horner.Sample.sample point depth)
          ((Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue first left depth).trans
            (leftOriginal.symm.trans (rightOriginal.trans
              (Exact.Reconstruction.reduced_inputSample_eq_exactReducedValue last right depth).symm)))))

end Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive

end
