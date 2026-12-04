module
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Inverse
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Laws
import Purelib.Approximation.Gaussian.Exponential.LocalInjectivity
public import Purelib.Approximation.Gaussian.Name.Coherent.Cell
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Addition
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Data.Gaussian.Basic

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Transition

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

public section

/-!
# Finite branch calculus for certified complex logarithms

A branch is represented by a finite chart, its operational anchoring
certificate, and coherence of its progressive correction.  Transitions are
ordinary CCL subtraction trees.  Their laws compare finite observations; no
completed logarithm, global cut, integer branch index, or completed `2πi` is
introduced.
-/

open Purelib.Approximation

/-- The finite transition from one anchored chart to another chart over the same coherent input. -/
@[expose] def transition {input : CoherentNamed}
    (source target : AnchoredChart input) : CoherentNamed :=
  Difference.difference (AnchoredChart.output source) (AnchoredChart.output target)

/-- Every certified finite chart transition exponentiates operationally to the exact rational unit. -/
@[expose] def exp_transition_unit {input : CoherentNamed}
    (source target : AnchoredChart input) :
    NamedEquivalent
      (Progressive.Range.Name.named
        (transition source target).name)
      (Named.exact 1) := by
  have exponentials : NamedEquivalent
      (Progressive.Range.Name.named target.output.name)
      (Progressive.Range.Name.named source.output.name) :=
    NamedEquivalent.trans
      (AnchoredChart.exponential_inverse target)
      (NamedEquivalent.symm
        (AnchoredChart.exponential_inverse source))
  exact Laws.exp_difference_unit (AnchoredChart.output source) (AnchoredChart.output target) exponentials

/-- Original anchored charts over the same input have zero transition when their outputs share a small cell.

The original inverse laws compare their actual exponential outputs. The
finite small-cell separation theorem then derives equality of the original
charted logarithms, so unit exponential alone is never used as a zero rule.
-/
def zero_ofCell {input : CoherentNamed} (source target : AnchoredChart input)
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 16)
    (sourceMember : Cell.CellMember cell source.output) (targetMember : Cell.CellMember cell target.output) :
    NamedEquivalent (transition source target).name (Named.exact 0) := by
  let sourceOutput := source.output
  let targetOutput := target.output
  let injectivity := LocalInjectivity.LocalExpInjectivity.ofCell sourceOutput targetOutput cell radius
    sourceMember targetMember
  have exponentials : NamedEquivalent (Progressive.Range.Name.named sourceOutput.name)
      (Progressive.Range.Name.named targetOutput.name) :=
    source.exponential_inverse.trans target.exponential_inverse.symm
  exact Difference.difference_zero_of_equivalent sourceOutput targetOutput
    (injectivity.identify exponentials).symm

/-- Original chart transitions vanish when equivalent retained output views share one sufficiently small cell.

Each view keeps its own original operational comparison to the supplied
branch output, such as a retained inspected refinement. The actual inverse
laws compare their exponentials, while finite separation of the viewed
names derives equality of the original outputs. -/
def zero_ofCellViews {input : CoherentNamed} (source target : AnchoredChart input)
    (sourceView targetView : CoherentNamed)
    (sourceEquivalent : NamedEquivalent source.output.name sourceView.name)
    (targetEquivalent : NamedEquivalent target.output.name targetView.name)
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 16)
    (sourceMember : Cell.CellMember cell sourceView) (targetMember : Cell.CellMember cell targetView) :
    NamedEquivalent (transition source target).name (Named.exact 0) := by
  let injectivity := LocalInjectivity.LocalExpInjectivity.ofCell sourceView targetView cell radius
    sourceMember targetMember
  have exponentials := (Progressive.Range.Congruence.automaticExp_respects source.output sourceView
    sourceEquivalent).symm.trans
    (source.exponential_inverse.trans (target.exponential_inverse.symm.trans
      (Progressive.Range.Congruence.automaticExp_respects target.output targetView targetEquivalent)))
  have originals := sourceEquivalent.trans ((injectivity.identify exponentials).trans targetEquivalent.symm)
  exact Difference.difference_zero_of_equivalent source.output target.output originals.symm

/-- The branch discrepancy between `log(left * right)` and `log(left) + log(right)`, formed entirely from actual CCL
operations. -/
@[expose] def productBranchDiscrepancy
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : AnchoredChart leftInput)
    (rightBranch : AnchoredChart rightInput)
    (productBranch : AnchoredChart productInput) : CoherentNamed :=
  Difference.difference
    (CoherentNamed.add
      (AnchoredChart.output leftBranch) (AnchoredChart.output rightBranch))
    (AnchoredChart.output productBranch)

/-- Guarded logarithm multiplication law: whenever the supplied product input is operationally the actual CCL product,
the computed branch discrepancy exponentiates to exact one.

The theorem neither chooses nor completes a branch correction. -/
@[expose] def exp_productBranchDiscrepancy_unit
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : AnchoredChart leftInput)
    (rightBranch : AnchoredChart rightInput)
    (productBranch : AnchoredChart productInput)
    (productEquivalent : NamedEquivalent productInput.name
      (Named.mul
        leftInput.name rightInput.name)) :
    NamedEquivalent
      (Progressive.Range.Name.named
        (productBranchDiscrepancy leftInput rightInput productInput
          leftBranch rightBranch productBranch).name)
      (Named.exact 1) :=
  compare leftInput rightInput productInput leftBranch.output rightBranch.output productBranch.output
    (AnchoredChart.exponential_inverse leftBranch) (AnchoredChart.exponential_inverse rightBranch)
    (AnchoredChart.exponential_inverse productBranch) productEquivalent
where
  /-- Compose the exponential comparisons at the supplied chart outputs. -/
  compare (leftInput rightInput productInput leftLog rightLog productLog : CoherentNamed)
      (leftInverse : NamedEquivalent (Progressive.Range.Name.named leftLog.name) leftInput.name)
      (rightInverse : NamedEquivalent (Progressive.Range.Name.named rightLog.name) rightInput.name)
      (productInverse : NamedEquivalent (Progressive.Range.Name.named productLog.name) productInput.name)
      (productEquivalent : NamedEquivalent productInput.name (Named.mul leftInput.name rightInput.name)) :
      NamedEquivalent
        (Progressive.Range.Name.named (Difference.difference (CoherentNamed.add leftLog rightLog) productLog).name)
        (Named.exact 1) := by
    let sumLog := CoherentNamed.add leftLog rightLog
    let leftExp := Progressive.Range.Coherent.exp leftLog.name
    let rightExp := Progressive.Range.Coherent.exp rightLog.name
    have productToInputs : NamedEquivalent (Named.mul leftExp.name rightExp.name)
        (Named.mul leftInput.name rightInput.name) :=
      Congruence.coherentMul_respects leftExp leftInput rightExp rightInput leftInverse rightInverse
    have productToSum : NamedEquivalent (Named.mul leftExp.name rightExp.name)
        (Progressive.Range.Name.named sumLog.name) :=
      Progressive.Range.Addition.automaticExp_add leftLog rightLog
    have sumToProduct : NamedEquivalent (Progressive.Range.Name.named sumLog.name) productInput.name :=
      NamedEquivalent.trans productToSum.symm (NamedEquivalent.trans productToInputs productEquivalent.symm)
    exact Laws.exp_difference_unit sumLog productLog (NamedEquivalent.trans productInverse sumToProduct.symm)

/-- A chart's transition to itself is operationally the exact zero name. -/
@[expose] def transition_self_zero {input : CoherentNamed}
    (branch : AnchoredChart input) :
    NamedEquivalent (transition branch
      branch).name
      (Named.exact 0) :=
  Neg.coherentAdd_neg_right (AnchoredChart.output branch)

/-- Finite chart transitions compose additively. -/
@[expose] def transition_compose {input : CoherentNamed}
    (first second third : AnchoredChart input) :
    NamedEquivalent
      (Named.add
        (transition first second).name
        (transition second third).name)
      (transition first third).name := by
  let firstOutput := (AnchoredChart.output first)
  let secondOutput := (AnchoredChart.output second)
  let thirdOutput := (AnchoredChart.output third)
  let negativeFirst :=
    CoherentNamed.neg firstOutput
  let negativeSecond :=
    CoherentNamed.neg secondOutput
  let firstSecond := Difference.difference firstOutput secondOutput
  let secondThird := Difference.difference secondOutput thirdOutput
  let negativeSecondPlusFirstSecond :=
    CoherentNamed.add
      negativeSecond firstSecond
  let cancelledSecond :=
    CoherentNamed.add
      negativeSecond secondOutput
  let cancelledThenFirst :=
    CoherentNamed.add
      cancelledSecond negativeFirst
  let zero :=
    Coherence.exact 0
  let zeroPlusFirst :=
    CoherentNamed.add zero negativeFirst
  have swapTransitions : NamedEquivalent
      (Named.add
        firstSecond.name secondThird.name)
      (Named.add
        secondThird.name firstSecond.name) :=
    Add.coherentAdd_comm firstSecond secondThird
  have exposeThird : NamedEquivalent
      (Named.add
        secondThird.name firstSecond.name)
      (Named.add
        thirdOutput.name negativeSecondPlusFirstSecond.name) := by
    simpa only [secondThird, Difference.difference, negativeSecondPlusFirstSecond,
      negativeSecond,
      CoherentNamed.add,
      CoherentNamed.neg] using
      Add.coherentAdd_assoc thirdOutput negativeSecond firstSecond
  have cancelInside : NamedEquivalent negativeSecondPlusFirstSecond.name
      cancelledThenFirst.name := by
    simpa only [negativeSecondPlusFirstSecond, firstSecond, Difference.difference,
      cancelledThenFirst, cancelledSecond, negativeSecond, negativeFirst,
      CoherentNamed.add,
      CoherentNamed.neg] using
      NamedEquivalent.symm
        (Add.coherentAdd_assoc negativeSecond secondOutput negativeFirst)
  have replaceInside : NamedEquivalent
      (Named.add
        thirdOutput.name negativeSecondPlusFirstSecond.name)
      (Named.add
        thirdOutput.name cancelledThenFirst.name) :=
    Congruence.coherentAdd_respects thirdOutput thirdOutput
      negativeSecondPlusFirstSecond cancelledThenFirst
      (NamedEquivalent.refl
        thirdOutput.name)
      cancelInside
  have cancelSecond : NamedEquivalent cancelledSecond.name zero.name := by
    simpa only [cancelledSecond, negativeSecond, zero,
      CoherentNamed.add,
      CoherentNamed.neg,
      Coherence.exact] using
      Neg.coherentAdd_neg_left secondOutput
  have reduceCancellation : NamedEquivalent cancelledThenFirst.name
      zeroPlusFirst.name :=
    Congruence.coherentAdd_respects cancelledSecond zero negativeFirst negativeFirst
      cancelSecond
      (NamedEquivalent.refl
        negativeFirst.name)
  have removeZero : NamedEquivalent zeroPlusFirst.name negativeFirst.name := by
    simpa only [zeroPlusFirst, zero,
      CoherentNamed.add,
      Coherence.exact] using
      Add.coherentAdd_zero_left negativeFirst
  have reduceInside : NamedEquivalent cancelledThenFirst.name
      negativeFirst.name :=
    NamedEquivalent.trans
      reduceCancellation removeZero
  have finish : NamedEquivalent
      (Named.add
        thirdOutput.name cancelledThenFirst.name)
      (Named.add
        thirdOutput.name negativeFirst.name) :=
    Congruence.coherentAdd_respects thirdOutput thirdOutput
      cancelledThenFirst negativeFirst
      (NamedEquivalent.refl
        thirdOutput.name)
      reduceInside
  exact NamedEquivalent.trans
    (by
      simpa only [transition, firstSecond, secondThird] using
        swapTransitions)
    (NamedEquivalent.trans exposeThird
      (NamedEquivalent.trans
        replaceInside
        (NamedEquivalent.trans finish
          (NamedEquivalent.refl _))))

/-- Opposite chart transitions cancel operationally. -/
@[expose] def transition_reverse_zero {input : CoherentNamed}
    (first second : AnchoredChart input) :
    NamedEquivalent
      (Named.add
        (transition first second).name
        (transition second first).name)
      (Named.exact 0) :=
  NamedEquivalent.trans
    (transition_compose first second first)
    (transition_self_zero first)

end

end Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
