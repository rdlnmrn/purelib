module
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Exponential.LocalInjectivity
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
public import Purelib.Integration.Path.Primitive
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
import Purelib.Data.Gaussian.Basic

namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Product

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Path.Primitive (PrimitivePath)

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

/-- Actual additive source FTC identifies the original product discrepancy with its product-source transition.

All four original anchored branches and the actual product input remain
owners. The three original primitive paths retain their cached outputs and
program words. Initial alignment and a source-derived additive increment
comparison reconstruct the product-source output as the sum of the two
factor outputs. No finishing balance, period reading or integer is an input.
-/
def discrepancy_of_integrals_add {leftInput rightInput productInput : CoherentNamed}
    (leftBranch : Anchored.AnchoredChart leftInput) (rightBranch : Anchored.AnchoredChart rightInput)
    (source target : Anchored.AnchoredChart productInput)
    (_productInput_eq : NamedEquivalent productInput.name (Named.mul leftInput.name rightInput.name))
    (leftOutput rightOutput sourceOutput targetOutput : CoherentNamed)
    (leftOutput_eq : leftOutput = leftBranch.output) (rightOutput_eq : rightOutput = rightBranch.output)
    (sourceOutput_eq : sourceOutput = source.output) (targetOutput_eq : targetOutput = target.output)
    (leftStart rightStart sourceStart : CoherentNamed)
    (leftPath : PrimitivePath leftStart leftOutput) (rightPath : PrimitivePath rightStart rightOutput)
    (sourcePath : PrimitivePath sourceStart sourceOutput)
    (initial : NamedEquivalent sourceStart.name (CoherentNamed.add leftStart rightStart).name)
    (increments : NamedEquivalent sourcePath.integralSum.name
      (CoherentNamed.add leftPath.integralSum rightPath.integralSum).name) :
    NamedEquivalent (Transition.productBranchDiscrepancy leftInput rightInput productInput
      leftBranch rightBranch target).name (Transition.transition source target).name := by
  have sourceSum := leftPath.finish_eq_add_of_integrals_eq rightPath sourcePath initial increments
  have difference := Congruence.coherentAdd_respects targetOutput targetOutput
    (CoherentNamed.neg (CoherentNamed.add leftOutput rightOutput)) (CoherentNamed.neg sourceOutput)
    (NamedEquivalent.refl _) (Coherent.Additive.coherentNeg_respects _ _ sourceSum.symm)
  have product_eq : Transition.productBranchDiscrepancy leftInput rightInput productInput
      leftBranch rightBranch target =
      CoherentNamed.add targetOutput (CoherentNamed.neg (CoherentNamed.add leftOutput rightOutput)) := by
    rewrite [leftOutput_eq, rightOutput_eq, targetOutput_eq]
    rfl
  have transition_eq : Transition.transition source target =
      CoherentNamed.add targetOutput (CoherentNamed.neg sourceOutput) := by
    rewrite [sourceOutput_eq, targetOutput_eq]
    rfl
  exact product_eq.symm ▸ transition_eq.symm ▸ difference

/-- Explicit finite data for the guarded logarithm product law: the displayed product input must be the actual CCL
product, and the selected product branch must have zero discrepancy from the selected sum branch. -/
@[expose] def ProductAlignment
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Anchored.AnchoredChart leftInput)
    (rightBranch : Anchored.AnchoredChart rightInput)
    (productBranch : Anchored.AnchoredChart productInput) : Type :=
  NamedEquivalent productInput.name
      (Named.mul
        leftInput.name rightInput.name) ×
    Difference.LocalAlignment
      (CoherentNamed.add
        leftBranch.output rightBranch.output) productBranch.output

namespace ProductAlignment

/-- Derive the original product alignment from whole-output small-cell bounds and the actual product input.

The sum and product keep all three original anchored charts. Their complete
candidate bounds put the actual discrepancy in the finite exponential
separation disk; the original inverse and multiplication laws then derive
zero discrepancy rather than accepting it as certificate data.
-/
def ofCell (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Anchored.AnchoredChart leftInput) (rightBranch : Anchored.AnchoredChart rightInput)
    (productBranch : Anchored.AnchoredChart productInput)
    (productEquivalent : NamedEquivalent productInput.name (Named.mul leftInput.name rightInput.name))
    (cell : Cell) (small : cell.radiusSq ≤ 1 / 16)
    (sumMember : Cell.CellMember cell (CoherentNamed.add leftBranch.output rightBranch.output))
    (productMember : Cell.CellMember cell productBranch.output) :
    ProductAlignment leftInput rightInput productInput leftBranch rightBranch productBranch := by
  let sum := CoherentNamed.add leftBranch.output rightBranch.output
  let discrepancy := Difference.difference sum productBranch.output
  have bounded : ∀ {candidate}, discrepancy.name.process.Possible discrepancy.name.state candidate →
      Data.Gaussian.Norm.Basic.normSq candidate ≤ 1 / 4 := by
    intro candidate possible
    calc
      Data.Gaussian.Norm.Basic.normSq candidate ≤ 4 * cell.radiusSq :=
        sumMember.difference_normSq_le productMember possible
      _ ≤ 4 * (1 / 16 : Data.Rat.Fraction.Rational) :=
        Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct small (by decide)
      _ = 1 / 4 := by decide
  exact ⟨productEquivalent, Exponential.LocalInjectivity.zero_of_unit discrepancy bounded
    (Transition.exp_productBranchDiscrepancy_unit leftInput rightInput productInput
      leftBranch rightBranch productBranch productEquivalent)⟩

/-- Read the retained operational equivalence between the displayed product input and the actual coherent product. -/
@[expose] def productEquivalent
    {leftInput rightInput productInput : CoherentNamed}
    {leftBranch : Anchored.AnchoredChart leftInput}
    {rightBranch : Anchored.AnchoredChart rightInput}
    {productBranch : Anchored.AnchoredChart productInput}
    (alignment : ProductAlignment leftInput rightInput productInput
      leftBranch rightBranch productBranch) :
    NamedEquivalent productInput.name
      (Named.mul
        leftInput.name rightInput.name) :=
  alignment.1

/-- Read the retained zero discrepancy between the selected product branch and the selected sum of logarithms. -/
@[expose] def zeroDiscrepancy
    {leftInput rightInput productInput : CoherentNamed}
    {leftBranch : Anchored.AnchoredChart leftInput}
    {rightBranch : Anchored.AnchoredChart rightInput}
    {productBranch : Anchored.AnchoredChart productInput}
    (alignment : ProductAlignment leftInput rightInput productInput
      leftBranch rightBranch productBranch) :
    Difference.LocalAlignment
      (CoherentNamed.add
        leftBranch.output rightBranch.output) productBranch.output :=
  alignment.2

end ProductAlignment

/-- The same finite product certificate also recovers the weaker but unconditional branch statement: its discrepancy
exponentiates to one. -/
@[expose] def logarithm_product_discrepancy_unit
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Anchored.AnchoredChart leftInput)
    (rightBranch : Anchored.AnchoredChart rightInput)
    (productBranch : Anchored.AnchoredChart productInput)
    (alignment : ProductAlignment leftInput rightInput productInput
      leftBranch rightBranch productBranch) :
    NamedEquivalent
      (Exponential.Progressive.Range.Name.named
        (Transition.productBranchDiscrepancy
          leftInput rightInput productInput leftBranch rightBranch
            productBranch).name)
      (Named.exact 1) :=
  Transition.exp_productBranchDiscrepancy_unit
    leftInput rightInput productInput leftBranch rightBranch productBranch
      alignment.productEquivalent

/-- On an explicitly zero-aligned product branch, the actual logarithm CCL equals the actual sum of the two logarithm
CCLs. -/
@[expose] def logarithm_product_of_alignment
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Anchored.AnchoredChart leftInput)
    (rightBranch : Anchored.AnchoredChart rightInput)
    (productBranch : Anchored.AnchoredChart productInput)
    (alignment : ProductAlignment leftInput rightInput productInput
      leftBranch rightBranch productBranch) :
    NamedEquivalent productBranch.output.name
      (CoherentNamed.add
        leftBranch.output rightBranch.output).name :=
  Difference.equivalent_of_difference_zero _ _ alignment.zeroDiscrepancy

/-- Bit-producing form of the guarded logarithm product law. -/
@[expose] def logarithm_product_bitLaw
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Anchored.AnchoredChart leftInput)
    (rightBranch : Anchored.AnchoredChart rightInput)
    (productBranch : Anchored.AnchoredChart productInput)
    (alignment : ProductAlignment leftInput rightInput productInput
      leftBranch rightBranch productBranch) :
    BitLaw productBranch.output
      (CoherentNamed.add
        leftBranch.output rightBranch.output) :=
  BitLaw.ofEquivalent
    (logarithm_product_of_alignment leftInput rightInput productInput
      leftBranch rightBranch productBranch alignment)

end

end Purelib.Approximation.Gaussian.Logarithm.Chart.Product
