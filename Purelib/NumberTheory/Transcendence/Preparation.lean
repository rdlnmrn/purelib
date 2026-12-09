module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Division.Prepared.FromEvidence
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.SmallOrApart
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quantitative margin bridge into productive division preparation

Turns an explicit positive rational squared lower bound on late canonical
samples of any `CoherentNamed` channel into a typed `Division.Prepared`
certificate, with a fast coarse-ball check and operational equivalence
transport.
-/

namespace Purelib.NumberTheory.Transcendence.Preparation

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Refinement
open Purelib.Approximation.Gaussian.Process
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

public section

/-- Any positive rational lower bound `4 * marginSq` holding on all canonical samples from
some finite stage onward certifies `Division.Prepared channel` in one prescribed refinement step. -/
def prepared_of_eventually_apart
    (channel : CoherentNamed) (marginSq : Rational) (hpos : 0 < marginSq)
    (hmargin : ∃ startIndex : Nat, ∀ j, startIndex ≤ j →
      4 * marginSq ≤ Norm.Basic.normSq ((Name.Sampling.approximation channel.name).sample j)) :
    Division.Prepared channel :=
  let report := SmallOrApart.acquire (State.initial channel) marginSq hpos
  match report.outcome with
  | .inl evidence => Division.Prepared.ofEvidence report.inspection.retained evidence
  | .inr small =>
      False.elim <| by
        obtain ⟨startIndex, hmargin⟩ := hmargin
        let base := report.inspection.retained.source
        let compare := (channel.rebaseEquivalent base).compare startIndex 0 marginSq hpos
        have near := compare.close (Nat.le_refl _) (Nat.le_refl _)
        have large := Norm.Bounds.lower_of_close (hmargin compare.leftIndex compare.left_ge) near.le
        exact (small.bound
          (Sampling.witnessAt_possible_start channel.name.process base compare.rightIndex)).not_ge large

/-- Any positive rational lower bound `4 * marginSq` holding on all canonical samples from
`startIndex` onward certifies `Division.Prepared channel` in one prescribed refinement step. -/
def prepared_of_late_sample_margin
    (channel : CoherentNamed) (marginSq : Rational) (hpos : 0 < marginSq)
    (startIndex : Nat)
    (hmargin : ∀ j, startIndex ≤ j →
      4 * marginSq ≤ Norm.Basic.normSq ((Name.Sampling.approximation channel.name).sample j)) :
    Division.Prepared channel :=
  prepared_of_eventually_apart channel marginSq hpos ⟨startIndex, hmargin⟩

/-- Fast-path wrapper for `prepared_of_eventually_apart` that first inspects at a coarse positive
threshold `coarseSq` and falls back to `marginSq` only if needed. -/
def prepared_of_eventually_apart_fast
    (channel : CoherentNamed) (coarseSq : Rational) (hcoarse : 0 < coarseSq)
    (marginSq : Rational) (hpos : 0 < marginSq)
    (hmargin : ∃ startIndex : Nat, ∀ j, startIndex ≤ j →
      4 * marginSq ≤ Norm.Basic.normSq ((Name.Sampling.approximation channel.name).sample j)) :
    Division.Prepared channel :=
  let coarseReport := SmallOrApart.acquire (State.initial channel) coarseSq hcoarse
  match coarseReport.outcome with
  | .inl evidence => Division.Prepared.ofEvidence coarseReport.inspection.retained evidence
  | .inr _ => prepared_of_eventually_apart channel marginSq hpos hmargin

/-- Fast-path wrapper that first inspects at a coarse positive threshold `coarseSq` and only falls
back to the guaranteed theoretical margin `marginSq` if the coarse enclosure still straddles zero. -/
def prepared_of_late_sample_margin_fast
    (channel : CoherentNamed) (coarseSq : Rational) (hcoarse : 0 < coarseSq)
    (marginSq : Rational) (hpos : 0 < marginSq) (startIndex : Nat)
    (hmargin : ∀ j, startIndex ≤ j →
      4 * marginSq ≤ Norm.Basic.normSq ((Name.Sampling.approximation channel.name).sample j)) :
    Division.Prepared channel :=
  prepared_of_eventually_apart_fast channel coarseSq hcoarse marginSq hpos ⟨startIndex, hmargin⟩

/-- Transport a prepared denominator along an operational equivalence between coherent channels. -/
@[expose] def prepared_of_equivalent {first second : CoherentNamed}
    (prepared : Division.Prepared first)
    (equivalent : NamedEquivalent first.name second.name) :
    Division.Prepared second :=
  Division.Prepared.transport prepared equivalent

/-- Transport a late sample lower bound along an operational equivalence: if `first` satisfies
`16 * marginSq ≤ normSq (sample j)` for all `j ≥ startIndex`, then `second` satisfies
`4 * marginSq ≤ normSq (sample k)` from an explicitly computed stage onward. -/
theorem late_sample_margin_of_equivalent {first second : CoherentNamed}
    (equivalent : NamedEquivalent first.name second.name)
    (marginSq : Rational) (hpos : 0 < marginSq) (startIndex : Nat)
    (hmargin : ∀ j, startIndex ≤ j →
      16 * marginSq ≤ Norm.Basic.normSq ((Name.Sampling.approximation first.name).sample j)) :
    ∃ secondStart : Nat, ∀ k, secondStart ≤ k →
      4 * marginSq ≤ Norm.Basic.normSq ((Name.Sampling.approximation second.name).sample k) := by
  let comparison := equivalent.compare startIndex 0 (4 * marginSq) (Arithmetic.mul_pos_direct (by decide) hpos)
  refine ⟨comparison.rightIndex, fun k hk => ?_⟩
  exact Norm.Bounds.lower_of_close
    ((by ring1 : 4 * (4 * marginSq) = 16 * marginSq).trans_le (hmargin comparison.leftIndex comparison.left_ge))
    (comparison.close (Nat.le_refl _) hk).le

end

end Purelib.NumberTheory.Transcendence.Preparation
