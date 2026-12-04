module

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Inverse
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
import Purelib.Integration.Path.Primitive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Data.Gaussian.Division
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Reanchoring original exact logarithm branches

The new factor is the inverse of the original source point. Its correction
is the supplied original branch output. Exact target denominator and local
disk evidence are required; the original exponential inverse proves the
new anchoring certificate. No integer branch classification is assumed.
-/

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.AnchoredChart

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive
  (PrimitiveEdge primitiveDifference primitiveDifference_finish_respects increment_eq_primitiveDifference)

/-- Adopt an original exact anchored chart at a provably equal exact input.

Only its input index is transported. The original chart, guards,
correction and output computation remain those of the supplied branch. -/
def castExact {start finish : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (input_eq : start = finish) :
    AnchoredChart (CoherentNamed.Coherence.exact finish) := input_eq ▸ branch

/-- Exact input transport preserves the complete original chart cache. -/
theorem castExact_chart {start finish : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (input_eq : start = finish) :
    HEq (branch.castExact input_eq).chart branch.chart := by
  cases input_eq
  rfl

/-- Exact input transport preserves the original anchored output literally. -/
theorem castExact_output {start finish : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (input_eq : start = finish) :
    (branch.castExact input_eq).output = branch.output := by
  cases input_eq
  rfl

/-- Reanchor a supplied original exact branch at an exact target satisfying the actual new chart guards.

The source output itself is retained as the correction. The original
source exponential inverse proves its required meaning at the inverse
source factor, while the target chart keeps its own exact domain evidence.
A supplied certified output cache is adopted directly; the default computes
the original source output. -/
@[expose] def reanchorExact {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (outputCache : Option { output : CoherentNamed // output = branch.output } := none) :
    AnchoredChart (CoherentNamed.Coherence.exact finish) := by
  let sourceOutput := match outputCache with
    | none => branch.output
    | some cached => cached.val
  have sourceOutput_eq : sourceOutput = branch.output := by
    cases outputCache with
    | none => rfl
    | some cached => exact cached.property
  let chart := Chart.ofBounds (Named.exact finish) start⁻¹
    (Gaussian.Norm.Basic.normSq (start⁻¹ * finish + 1)) (Gaussian.Norm.Basic.normSq_pos denominator)
    (by
      intro state value possible
      change value = finish at possible
      subst value
      exact Rat.Fraction.Order.Basic.le_refl _)
    (by
      intro numerator denominator numeratorPossible denominatorPossible
      change numerator = finish at numeratorPossible
      change denominator = finish at denominatorPossible
      subst numerator
      subst denominator
      exact bound)
    sourceOutput.name
  have reciprocal : 1 / start⁻¹ = start := by
    apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.inv_ne_zero_direct startNonzero)
    rw [Gaussian.Division.gaussian_div_mul_cancel _ _ (Gaussian.Field.inv_ne_zero_direct startNonzero)]
    exact (Gaussian.Basic.Canonical.mul_inv_cancel start startNonzero).symm
  exact
    { chart := chart
      certificate :=
        { factor_ne_zero := Gaussian.Field.inv_ne_zero_direct startNonzero
          correction_exponential := by
            change Equivalence.NamedEquivalent
              (Exponential.Progressive.Range.Name.named sourceOutput.name) (Named.exact (1 / start⁻¹))
            rw [reciprocal]
            exact sourceOutput_eq.symm ▸ branch.exponential_inverse }
      correctionCoherent := sourceOutput.coherent }

/-- Adopting a certified original output cache preserves the original complete reanchored chart.

The literal output equation changes no mathematical branch data. The
supplied cache is used for execution; equality transports only its original
chart specification and anchoring evidence.
-/
theorem reanchorExact_cache_eq {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (output : CoherentNamed) (output_eq : output = branch.output) :
    branch.reanchorExact startNonzero finish denominator bound (some ⟨output, output_eq⟩) =
      branch.reanchorExact startNonzero finish denominator bound := by
  cases output_eq
  rfl

/-- An admitted supplied source cache becomes the actual original target correction without being rebuilt. -/
theorem reanchorExact_cached_correction {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (output : CoherentNamed) (output_eq : output = branch.output) :
    (branch.reanchorExact startNonzero finish denominator bound (some ⟨output, output_eq⟩)).chart.correction =
      output.name := rfl

/-- The reanchored original chart retains the inverse of the actual original source point as its factor. -/
theorem reanchorExact_factor {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9) :
    (branch.reanchorExact startNonzero finish denominator bound).chart.factor = start⁻¹ := rfl

/-- Reanchoring adopts the supplied original branch output as its actual correction name. -/
theorem reanchorExact_correction {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9) :
    (branch.reanchorExact startNonzero finish denominator bound).chart.correction = branch.output.name := rfl

/-- Reanchoring at the same original point preserves its supplied branch output operationally.

The actual new reduced input is zero. Its retained local output therefore
vanishes by the original Horner samples, leaving the original correction. -/
def reanchorExact_source {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (denominator : start⁻¹ * start + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * start - 1) / (start⁻¹ * start + 1)) ≤ 1 / 9) :
    Equivalence.NamedEquivalent (branch.reanchorExact startNonzero start denominator bound).output.name
      branch.output.name := by
  let renewed := branch.reanchorExact startNonzero start denominator bound
  have reduced : Exact.Reconstruction.exactReducedValue start renewed.chart = 0 := by
    change (start⁻¹ * start - 1) / (start⁻¹ * start + 1) = 0
    rw [Gaussian.Basic.Canonical.inv_mul_cancel start startNonzero]
    change (0 : Canonical) / (1 + 1) = 0
    exact Gaussian.Basic.zero_mul _
  have localZero := Primitive.localOutput_zero start renewed.chart reduced
  have eliminate := Congruence.coherentAdd_respects
    (Coherent.localOutputCoherentNamed (Named.exact start) renewed.chart)
    (CoherentNamed.Coherence.exact 0)
    branch.output branch.output localZero (Equivalence.NamedEquivalent.refl _)
  exact eliminate.trans (Arithmetic.Add.coherentAdd_zero_left branch.output)

/-- Construct an original source primitive edge adopting the supplied original reanchored target.

The supplied original coordinate and stages run from zero to the actual
target chart's reduced input. Their polynomial integrals are translated by
the exact original source output already stored as the target correction.
The supplied terminal output cache is consumed directly. Only the source
index is transported through its proved record equality; the original
output, target and coefficient caches are not rebuilt. -/
def reanchorExactEdgeOfOutput {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (terminal : AnchoredChart (CoherentNamed.Coherence.exact finish))
    (terminal_eq : terminal = branch.reanchorExact startNonzero finish denominator bound)
    (output : CoherentNamed) (output_eq : output = terminal.output)
    (reduced : Canonical) (reduced_eq : reduced = Exact.Reconstruction.exactReducedValue finish terminal.chart)
    {coordinate : Spatial.Coordinate 0 reduced}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) :
    PrimitiveEdge branch.output output := by
  let localFinish := Coherent.localOutputCoherentNamed (Named.exact finish) terminal.chart
  let targetCorrection := Coherent.correctionCoherentNamed (Named.exact finish) terminal.chart
    terminal.correctionCoherent
  have source_eq : targetCorrection = branch.output := by
    cases terminal_eq
    rfl
  have finishBound : Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9 :=
    reduced_eq.symm ▸ Exact.Reconstruction.exactReducedValue_disk finish terminal.chart
  let uncorrected := (Local.Primitive.primitiveEdge (start := 0) (finish := reduced) stages
    (by decide) finishBound).changeEndpoints
      (CoherentNamed.Coherence.exact 0) localFinish
      (Local.Primitive.source_zero (by decide) rfl)
      (Primitive.source_equivalent_localOutput_ofReduced finish terminal.chart reduced reduced_eq finishBound)
  let cachedEdge := (uncorrected.translate targetCorrection).changeEndpoints targetCorrection output
    (Arithmetic.Add.coherentAdd_zero_left targetCorrection)
    (by cases output_eq; exact Equivalence.NamedEquivalent.refl _)
  exact source_eq ▸ cachedEdge

/-- Construct an original source primitive edge and compute its terminal output once.

The original source-stage program and target chart are passed to the
same output-adopting branch used by retained-cache construction. -/
def reanchorExactEdge {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (terminal : AnchoredChart (CoherentNamed.Coherence.exact finish))
    (terminal_eq : terminal = branch.reanchorExact startNonzero finish denominator bound)
    {coordinate : Spatial.Coordinate 0 (Exact.Reconstruction.exactReducedValue finish terminal.chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) :
    PrimitiveEdge branch.output terminal.output :=
  branch.reanchorExactEdgeOfOutput startNonzero finish denominator bound terminal terminal_eq
    terminal.output rfl (Exact.Reconstruction.exactReducedValue finish terminal.chart) rfl stages

/-- Reanchored primitive transport adopts the supplied original source-stage integration program literally. -/
theorem reanchorExactEdge_program {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (terminal : AnchoredChart (CoherentNamed.Coherence.exact finish))
    (terminal_eq : terminal = branch.reanchorExact startNonzero finish denominator bound)
    {coordinate : Spatial.Coordinate 0 (Exact.Reconstruction.exactReducedValue finish terminal.chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) :
    (branch.reanchorExactEdge startNonzero finish denominator bound terminal terminal_eq stages).program =
      Local.Primitive.program stages (by decide)
        (Exact.Reconstruction.exactReducedValue_disk finish terminal.chart) := by
  cases terminal_eq
  unfold reanchorExactEdge reanchorExactEdgeOfOutput
  exact Local.Primitive.primitiveEdge_program stages _ _

/-- Supplied-output primitive transport retains its actual original source-stage program literally. -/
theorem reanchorExactEdgeOfOutput_program {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (terminal : AnchoredChart (CoherentNamed.Coherence.exact finish))
    (terminal_eq : terminal = branch.reanchorExact startNonzero finish denominator bound)
    (output : CoherentNamed) (output_eq : output = terminal.output)
    (reduced : Canonical) (reduced_eq : reduced = Exact.Reconstruction.exactReducedValue finish terminal.chart)
    {coordinate : Spatial.Coordinate 0 reduced}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) :
    (branch.reanchorExactEdgeOfOutput startNonzero finish denominator bound terminal terminal_eq
      output output_eq reduced reduced_eq stages).program =
      Local.Primitive.program stages (by decide)
        (reduced_eq.symm ▸ Exact.Reconstruction.exactReducedValue_disk finish terminal.chart) := by
  cases reduced_eq
  cases output_eq
  cases terminal_eq
  unfold reanchorExactEdgeOfOutput
  exact Local.Primitive.primitiveEdge_program stages _ _

/-- A genuine reanchored branch's saved endpoint difference is its same retained local output.

The two supplied whole outputs and the local output have their exact
original factory equations. The actual reanchor correction is the saved
source output, so finite additive cancellation derives the increment
without rebuilding any programme, observation or primitive controller.
-/
def reanchorExact_incrementOfOutputs {start : Canonical}
    (branch : AnchoredChart (CoherentNamed.Coherence.exact start)) (startNonzero : start ≠ 0)
    (finish : Canonical) (denominator : start⁻¹ * finish + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq ((start⁻¹ * finish - 1) / (start⁻¹ * finish + 1)) ≤ 1 / 9)
    (terminal : AnchoredChart (CoherentNamed.Coherence.exact finish))
    (terminalOriginal : terminal = branch.reanchorExact startNonzero finish denominator bound)
    (sourceOutput terminalOutput localOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = branch.output)
    (outputOriginal : terminalOutput = terminal.output)
    (localOriginal : localOutput = Coherent.localOutputCoherentNamed (Named.exact finish) terminal.chart) :
    Equivalence.NamedEquivalent (primitiveDifference sourceOutput terminalOutput).name localOutput.name := by
  have correctionOriginal : Coherent.correctionCoherentNamed (Named.exact finish) terminal.chart
      terminal.correctionCoherent = sourceOutput := by
    cases terminalOriginal
    exact sourceOriginal.symm
  have additionOriginal : terminalOutput = CoherentNamed.add localOutput sourceOutput :=
    outputOriginal.trans ((Primitive.output_eq_add terminal).trans
      (congrArg₂ CoherentNamed.add localOriginal.symm correctionOriginal))
  have endpoint : Equivalence.NamedEquivalent terminalOutput.name
      (CoherentNamed.add sourceOutput localOutput).name := by
    exact additionOriginal.symm ▸ Arithmetic.Add.coherentAdd_comm localOutput sourceOutput
  exact (primitiveDifference_finish_respects sourceOutput terminalOutput
    (CoherentNamed.add sourceOutput localOutput) endpoint).trans
      (increment_eq_primitiveDifference sourceOutput localOutput).symm

end Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.AnchoredChart

end
