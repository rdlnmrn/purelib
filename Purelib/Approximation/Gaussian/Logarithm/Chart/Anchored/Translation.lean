module

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
public import Purelib.Approximation.Gaussian.Exponential.Laws
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul

/-!
# Unit-exponential shifts of original anchored charts

A supplied increment changes only the original chart's correction. Its
proved unit exponential establishes anchoring; it neither computes nor
classifies an integer. The original input, factor and safety guards remain
the parents of the resulting chart.
-/

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.AnchoredChart

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Exponential.Progressive.Range

/-- Shift the correction of a supplied anchored chart by an actual coherent increment with proved unit exponential.

The source correction is read once and added to the supplied increment.
The original factor, denominator certificate and reduced-disk certificate
are adopted literally; the addition law proves the shifted anchoring. -/
@[expose] def translateUnit {input : CoherentNamed} (branch : AnchoredChart input) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    AnchoredChart input := by
  let sourceCorrection := Coherent.correctionCoherentNamed input.name branch.chart branch.correctionCoherent
  let correction := CoherentNamed.add sourceCorrection increment
  let chart := { branch.chart with correction := correction.name }
  have meaning := Congruence.coherentMul_respects (Coherent.exp sourceCorrection.name)
    (CoherentNamed.Coherence.exact (1 / branch.chart.factor)) (Coherent.exp increment.name)
    (CoherentNamed.Coherence.exact 1) branch.certificate.correction_exponential unit
  exact
    { chart := chart
      correctionCoherent := correction.coherent
      certificate :=
        { factor_ne_zero := branch.certificate.factor_ne_zero
          correction_exponential := (Addition.automaticExp_add sourceCorrection increment).symm.trans
            (meaning.trans (Arithmetic.Mul.coherentMul_one_right (CoherentNamed.Coherence.exact _))) } }

/-- The correction shift retains the complete original factor and denominator certificate. -/
theorem translateUnit_guards {input : CoherentNamed} (branch : AnchoredChart input) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    (branch.translateUnit increment unit).chart.factor = branch.chart.factor ∧
      HEq (branch.translateUnit increment unit).chart.denominatorApart branch.chart.denominatorApart ∧
      HEq (branch.translateUnit increment unit).chart.reducedDisk branch.chart.reducedDisk := ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- The shifted chart retains the supplied increment in its actual original correction addition. -/
theorem translateUnit_correction {input : CoherentNamed} (branch : AnchoredChart input) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    (branch.translateUnit increment unit).chart.correction =
      (CoherentNamed.add (Coherent.correctionCoherentNamed input.name branch.chart branch.correctionCoherent)
        increment).name := rfl

/-- The actual shifted anchored output is the original output plus the same supplied increment operationally. -/
def translateUnit_output {input : CoherentNamed} (branch : AnchoredChart input) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    Equivalence.NamedEquivalent (branch.translateUnit increment unit).output.name
      (CoherentNamed.add branch.output increment).name :=
  (Arithmetic.Add.coherentAdd_assoc
    (Coherent.localOutputCoherentNamed input.name branch.chart)
    (Coherent.correctionCoherentNamed input.name branch.chart branch.correctionCoherent) increment).symm

end Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.AnchoredChart

end
