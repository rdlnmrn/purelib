module
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Coherent
import Purelib.Approximation.Gaussian.Logarithm.Chart.Name
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Cell

open Purelib.Approximation.Gaussian.Logarithm.Chart

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Coherent

section
@[expose] public section

/-!
# Finite branch calculus for certified complex logarithms

A branch is represented by a finite chart, its operational anchoring
certificate, and coherence of its progressive correction.  Transitions are
ordinary CCL subtraction trees.  Their laws compare finite observations; no
completed logarithm, global cut, integer branch index, or completed `2πi` is
introduced.
-/

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
namespace AnchoredChart

/-- The actual charted-logarithm CCL process with its finite coherence sidecar. -/
def output {input :
  CoherentNamed} (branch : Anchored.AnchoredChart input) :
    Coherent.CoherentNamed :=
  { name := Name.named input.name branch.chart
    coherent :=
      Coherent.complexLogNamedCoherent
        input.name branch.chart branch.correctionCoherent }

/-- Certify an original anchored output in a retained cell from its reduced-input and correction bounds.

The payment is the finite squared-distance estimate for the original sum
process. The chart's correction, guards and output construction remain
unchanged; every possible reading is covered, including all later source
samples admitted by that original process.
-/
theorem output_member {input : CoherentNamed} (branch : AnchoredChart input) (cell : Cell)
    (reducedBound correctionBound : Purelib.Data.Rat.Fraction.Rational)
    (reduced : ∀ {candidate},
      (Reduction.reduced input.name branch.chart.factor branch.chart.denominatorApart).process.Possible
        (Reduction.reduced input.name branch.chart.factor branch.chart.denominatorApart).state candidate →
      Purelib.Data.Gaussian.Norm.Basic.normSq candidate ≤ reducedBound)
    (correction : ∀ {candidate},
      branch.chart.correction.process.Possible branch.chart.correction.state candidate →
      Purelib.Data.Gaussian.Norm.Basic.normSq (candidate - cell.center) ≤ correctionBound)
    (payment : 2 * (9 * reducedBound + correctionBound) ≤ cell.radiusSq) : Cell.CellMember cell branch.output where
  possible_near possible :=
    (Name.possible_near input.name branch.chart cell.center reducedBound correctionBound
      reduced correction possible).trans payment
end AnchoredChart
end Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored

end
