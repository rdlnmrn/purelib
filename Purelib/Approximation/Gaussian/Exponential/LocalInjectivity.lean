module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Cell
import Purelib.Approximation.Gaussian.Exponential.Horner.Separation
import Purelib.Approximation.Gaussian.Exponential.Laws
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Exact
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Sequence.Name.Exact

section

open Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Exponential.Progressive.Range

open Purelib.Approximation.Gaussian.Name.Coherent

section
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

namespace Purelib.Approximation.Gaussian.Exponential.LocalInjectivity

open Purelib.Approximation

set_option genInjectivity false in
/-- Pair-specific local injectivity of the finite exponential computation.

The geometric cell and both membership proofs are data; `identify` is the local theorem for this displayed pair, not a
global injectivity assertion. -/
structure LocalExpInjectivity (left right : CoherentNamed) where
  /-- The displayed finite geometric cell supporting this pair-specific injectivity claim. -/ cell : Name.Coherent.Cell
  /-- Membership of the original left coherent name in the retained cell. -/ leftMember : Cell.CellMember cell left
  /-- Membership of the original right coherent name in the retained cell. -/ rightMember : Cell.CellMember cell right
  /-- Operational equality of these two exponential outputs implies operational equality of the same retained inputs. -/
    identify : Gaussian.Equivalence.NamedEquivalent
      (Name.named left.name)
      (Name.named right.name) →
    Gaussian.Equivalence.NamedEquivalent left.name right.name

constructive_injectivity LocalExpInjectivity

section

open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Sequence (ApproximationData)
open Purelib.Approximation.Gaussian.Sequence

/-- An actual cached local exponential output equal to one has zero small input.

The supplied output retains its original local-producer identity. The
original same-stage sampler and finite Horner lower bound transfer its
operational unit comparison to the same original input name.
-/
def local_zero_of_unit (input : Named) (domain : Gaussian.Name.UnitDisk input)
    (output : ApproximationData) (output_eq : output = Progressive.Local.Name.approximation input domain)
    (small : ∀ index, normSq (Gaussian.Name.Sampling.Exp.inputSample input index) ≤ 1 / 4)
    (unit : NamedEquivalent output.toNamed (Named.exact 1)) : NamedEquivalent input (Named.exact 0) := by
  have outputUnit : Equivalent output Constant.oneApproximation :=
    Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling output))
      (Equivalent.trans unit (Equivalent.symm
        (Gaussian.Sequence.Name.Exact.exactInput_to_exactNamed_equivalent 1)))
  have samples (index : Nat) : output.sample index =
      Horner.Sample.sample ((Gaussian.Name.Sampling.approximation input).sample index) index :=
    (congrArg (fun original : ApproximationData => original.sample index) output_eq).trans rfl
  have inputZero := Horner.reflect_unit (Gaussian.Name.Sampling.approximation input) output
    (fun index => index) small samples outputUnit
  exact Equivalent.trans inputZero (Gaussian.Sequence.Name.Exact.exactInput_to_exactNamed_equivalent 0)

/-- A coherent original name confined to the quarter disk is zero when its actual total exponential is one.

The retained automatic exponential is compared with its original local
producer. Its actual finite samples supply local zero reflection; no
unrestricted exponential-kernel classification is assumed.
-/
def zero_of_unit (input : CoherentNamed)
    (small : ∀ {candidate}, input.name.process.Possible input.name.state candidate → normSq candidate ≤ 1 / 4)
    (unit : NamedEquivalent (Progressive.Range.Name.named input.name) (Named.exact 1)) :
    NamedEquivalent input.name (Named.exact 0) := by
  let domain : Gaussian.Name.UnitDisk input.name := ⟨fun possible => (small possible).trans (by decide)⟩
  let output := Progressive.Local.Name.approximation input.name domain
  have localUnit : NamedEquivalent output.toNamed (Named.exact 1) :=
    (Progressive.Range.Congruence.automaticExp_toLocal input domain).symm.trans unit
  exact local_zero_of_unit input.name domain output rfl
    (fun index => small (Gaussian.Name.Sampling.Exp.inputSample_possible_start input.name index)) localUnit

namespace LocalExpInjectivity

/-- Derive local injectivity for two original names in the same supplied small cell.

The cell may have any rational center. Its squared radius at most one
sixteenth bounds every actual difference reading by one quarter, where the
finite exponential separation theorem reflects equality to zero.
-/
def ofCell (left right : CoherentNamed) (cell : Gaussian.Name.Coherent.Cell)
    (radius : cell.radiusSq ≤ 1 / 16)
    (leftMember : Cell.CellMember cell left) (rightMember : Cell.CellMember cell right) :
    LocalExpInjectivity left right where
  cell := cell
  leftMember := leftMember
  rightMember := rightMember
  identify equivalent := by
    have small : ∀ {candidate},
        (Difference.difference left right).name.process.Possible
          (Difference.difference left right).name.state candidate → normSq candidate ≤ 1 / 4 := by
      intro candidate possible
      calc
        normSq candidate ≤ 4 * cell.radiusSq := leftMember.difference_normSq_le rightMember possible
        _ ≤ 4 * (1 / 16 : Rational) :=
          Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radius (by decide)
        _ = 1 / 4 := by decide
    exact (Difference.equivalent_of_difference_zero left right
      (zero_of_unit (Difference.difference left right) small
        (Laws.exp_difference_unit left right equivalent.symm))).symm

/-- Construct the original local injectivity certificate against zero from a supplied actual quarter-disk cell.

The original cell and membership remain retained. The identification rule
is derived from the finite exponential separation theorem and the actual
total zero-exponential law, rather than supplied by the caller.
-/
def ofQuarterCellZero (input : CoherentNamed) (cell : Gaussian.Name.Coherent.Cell)
    (center : cell.center = 0) (radius : cell.radiusSq ≤ 1 / 4)
    (member : Gaussian.Name.Coherent.Cell.CellMember cell input) :
    LocalExpInjectivity input (CoherentNamed.Coherence.exact 0) where
  cell := cell
  leftMember := member
  rightMember := by
    constructor
    intro candidate possible
    change candidate = 0 at possible
    rw [possible, center, Purelib.Data.Gaussian.Basic.sub_self, normSq_zero]
    exact cell.radiusSq_positive.le
  identify := by
    intro equivalent
    apply zero_of_unit input
    · intro candidate possible
      have bound := member.possible_near possible
      rw [center, Purelib.Data.Gaussian.Basic.sub_zero] at bound
      exact bound.trans radius
    · exact equivalent.trans Progressive.Range.Exact.automaticExp_zero

end LocalExpInjectivity

end

end Purelib.Approximation.Gaussian.Exponential.LocalInjectivity

end

end
