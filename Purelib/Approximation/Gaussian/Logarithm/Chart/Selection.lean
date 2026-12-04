module
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.LocalInjectivity
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
import Purelib.Approximation.Gaussian.Logarithm.Chart.Inverse
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Transport
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
import Init.Core
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Inverse
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
import Purelib.Approximation.Gaussian.Name.Basic

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Selection

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic

public section

/-!
# Finite geometry for transporting and selecting logarithm branches

An anchored complex logarithm is local data.  This file supplies the missing
geometric constructors around that data.

* `SafeOverlapExtension` rechecks one chart's rational denominator and
  reduced-disk inequalities on a second coherent name and records an actual
  rational point admitted by both finite enclosures.  The original factor,
  correction process, and correction certificate can then be transported.
* `LocalExpInjectivity` is a displayed finite cell, membership certificates
  for two particular coherent names, and the local exponential-injectivity
  rule for that pair.  It is deliberately local and never chooses a global
  logarithm branch.
* `SelectedLogarithm.ofOverlap` combines those two pieces of finite data.  It
  constructs an anchored chart over the computed exponential and derives the
  zero-alignment certificate required for `log (exp x) = x`.

The local complex-log congruence proved first is quantitative: it compares
finite reduced-argument samples with the existing rational sensitivity bound
and finite truncation bounds.  No completed logarithm or limiting argument is
introduced.
-/

open Purelib.Approximation

/-- The result of finite preimage selection: both the constructed anchored chart and the derived zero alignment are
retained. -/
@[expose] def SelectedLogarithm (input : CoherentNamed) : Type 1 :=
  Sigma fun branch : Anchored.AnchoredChart
    (Range.Coherent.exp input.name) =>
      Difference.LocalAlignment input branch.output

namespace SelectedLogarithm

/-- Read the selected anchored chart over the actual exponential input. -/
@[expose] def branch {input : CoherentNamed} (selection :
  SelectedLogarithm input) :
    Anchored.AnchoredChart (Range.Coherent.exp input.name) :=
  selection.1

/-- Read the selected branch's retained zero alignment with the original input. -/
@[expose] def alignment {input : CoherentNamed} (selection :
  SelectedLogarithm input) :
    Difference.LocalAlignment input selection.branch.output :=
  selection.2

/-- Construct the logarithm branch over the actual computed exponential by transport through a certified overlap, then
use the displayed local injectivity cell to select the preimage near `input`.

The caller supplies no `LocalAlignment`; it is computed below. -/
@[expose] def ofOverlap (input sourceInput : CoherentNamed)
    (source : Anchored.AnchoredChart sourceInput)
    (extension : Transport.SafeOverlapExtension sourceInput
      (Range.Coherent.exp input.name) source)
    (injectivity : LocalInjectivity.LocalExpInjectivity
      (extension.transport source).output input) :
    SelectedLogarithm input := by
  let branch := extension.transport source
  have exponentials : NamedEquivalent
      (Range.Name.named branch.output.name)
      (Range.Name.named input.name) := by
    simpa only [branch,
      Range.Coherent.exp] using
      branch.exponential_inverse
  have selected : NamedEquivalent branch.output.name input.name :=
    injectivity.identify exponentials
  exact ⟨branch, Difference.difference_zero_of_equivalent input branch.output selected⟩

/-- Select a supplied original branch from two retained memberships in one sufficiently small cell.

The branch is already the anchored chart over the actual computed
exponential. Its output and the original input share the supplied cell of
squared radius at most one sixteenth, so finite local exponential separation
derives their alignment without a caller-supplied identification rule.
-/
@[expose] def ofCell (input : CoherentNamed)
    (branch : Anchored.AnchoredChart (Range.Coherent.exp input.name))
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 16)
    (outputMember : Cell.CellMember cell branch.output)
    (inputMember : Cell.CellMember cell input) : SelectedLogarithm input := by
  let output := branch.output
  let injectivity := LocalInjectivity.LocalExpInjectivity.ofCell output input cell radius outputMember inputMember
  have exponentials : NamedEquivalent
      (Range.Name.named output.name)
      (Range.Name.named input.name) :=
    branch.exponential_inverse
  have selected : NamedEquivalent output.name input.name := injectivity.identify exponentials
  exact ⟨branch, Difference.difference_zero_of_equivalent input output selected⟩

/-- Small-cell selection retains the supplied original anchored chart itself. -/
theorem ofCell_branch (input : CoherentNamed)
    (branch : Anchored.AnchoredChart (Range.Coherent.exp input.name))
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 16)
    (outputMember : Cell.CellMember cell branch.output) (inputMember : Cell.CellMember cell input) :
    (ofCell input branch cell radius outputMember inputMember).branch = branch := rfl

/-- The constructed local branch proves the reverse exponential/logarithm inverse without a caller-supplied alignment
premise. -/
@[expose] def logarithm_exponential_inverse (input : CoherentNamed)
    (selection : SelectedLogarithm input) :
    NamedEquivalent selection.branch.output.name input.name :=
  Inverse.logarithm_exponential_inverse input
    selection.branch selection.alignment

/-- Bit-producing form of the automatically selected local inverse. -/
@[expose] def logarithm_exponential_bitLaw (input : CoherentNamed)
    (selection : SelectedLogarithm input) :
    BitLaw selection.branch.output input :=
  BitLaw.ofEquivalent
    (selection.logarithm_exponential_inverse input)

/-- Direct non-circular local inverse `log(exp(z)) ≈ z` from membership in a shared small cell (`radiusSq ≤ 1/16`),
deriving branch alignment via local injectivity of `exp` rather than taking `LocalAlignment` as an assumption. -/
@[expose] def logarithm_exponential_inverse_ofCell (input : CoherentNamed)
    (branch : Anchored.AnchoredChart (Range.Coherent.exp input.name))
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 16)
    (outputMember : Cell.CellMember cell branch.output)
    (inputMember : Cell.CellMember cell input) :
    NamedEquivalent branch.output.name input.name :=
  (ofCell input branch cell radius outputMember inputMember).logarithm_exponential_inverse input

end SelectedLogarithm

end

end Purelib.Approximation.Gaussian.Logarithm.Chart.Selection
