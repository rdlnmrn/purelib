module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
public import Purelib.Approximation.Gaussian.Division.Prepared.FromEvidence
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.SmallOrApart
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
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
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

private theorem four_times_two_sixteenths (x : Rational) :
    4 * ((1 / 16 : Rational) * x + (1 / 16 : Rational) * x) = (1 / 2 : Rational) * x := by
  have hc : (4 : Rational) * ((1 / 16 : Rational) + (1 / 16 : Rational)) = (1 / 2 : Rational) := by
    decide +kernel
  calc
    4 * ((1 / 16 : Rational) * x + (1 / 16 : Rational) * x)
        = (4 * ((1 / 16 : Rational) + (1 / 16 : Rational))) * x := by ring1
    _ = (1 / 2 : Rational) * x := by rw [hc]

private theorem two_times_half_add_one (x : Rational) :
    2 * ((1 / 2 : Rational) * x + x) = 3 * x := by
  have hc : (2 : Rational) * ((1 / 2 : Rational) + 1) = 3 := by decide +kernel
  calc
    2 * ((1 / 2 : Rational) * x + x) = (2 * ((1 / 2 : Rational) + 1)) * x := by ring1
    _ = 3 * x := by rw [hc]

private theorem half_times_twelve (x : Rational) :
    (1 / 2 : Rational) * (12 * x) = 6 * x := by
  have hc : (1 / 2 : Rational) * 12 = 6 := by decide +kernel
  calc
    (1 / 2 : Rational) * (12 * x) = ((1 / 2 : Rational) * 12) * x := by ring1
    _ = 6 * x := by rw [hc]

private theorem half_times_two (x : Rational) :
    (1 / 2 : Rational) * (2 * x) = x := by
  have hc : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
  calc
    (1 / 2 : Rational) * (2 * x) = ((1 / 2 : Rational) * 2) * x := by ring1
    _ = 1 * x := by rw [hc]
    _ = x := by ring1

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
        let accTarget : Rational := (1 / 16 : Rational) * marginSq
        have hAccPos : 0 < accTarget :=
          Arithmetic.mul_pos_direct (by decide +kernel) hpos
        let accReq : Rational := channel.coherent.accuracyRequest accTarget
        have hReqPos : 0 < accReq := channel.coherent.accuracyRequest_pos hAccPos
        let halfReq : Rational := accReq / 2
        have hHalfReqPos : 0 < halfReq :=
          Field.div_pos_direct hReqPos (by decide +kernel)
        have hHalfReqLt : halfReq < accReq := by
          apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
          have hmul : accReq * 1 < accReq * 2 :=
            Arithmetic.mul_lt_mul_of_pos_left_direct
              hReqPos (by decide +kernel : (1 : Rational) < 2)
          simpa only [Fraction.Field.mul_one_direct] using hmul
        let s1 := channel.name.process.refine report.inspection.retained.source halfReq hHalfReqPos
        have hs1Allow : channel.coherent.allowance s1 < accTarget :=
          channel.coherent.refine_accurate report.inspection.retained.source
            accTarget hAccPos halfReq hHalfReqPos hHalfReqLt
        let w1 := channel.name.process.witness s1
        have hw1PosRet : channel.name.process.Possible report.inspection.retained.source w1.val :=
          channel.name.process.refine_persists report.inspection.retained.source halfReq hHalfReqPos w1.property
        have hw1Small : Norm.Basic.normSq w1.val < marginSq := small.bound hw1PosRet
        let fuel := Nat.log2 (Rounding.Floor.ceilNat (1 / accReq)) + 1
        let j := startIndex + fuel
        have hjGe : startIndex ≤ j := Nat.le_add_right startIndex fuel
        have hRefLt : Sampling.refinementTarget j < accReq :=
          Search.terminal_quarterRadius_lt (by decide +kernel : (0 : Rational) ≤ 1) hReqPos startIndex
        let s2 := Sampling.stateAt channel.name.process channel.name.state j
        have hs2Allow : channel.coherent.allowance s2 < accTarget :=
          Coherence.Basic.Coherent.stateAt_allowance_lt channel.coherent
            channel.name.state j accTarget hAccPos hRefLt
        let w2 := (Name.Sampling.approximation channel.name).sample j
        have hw2Poss2 : channel.name.process.Possible s2 w2 :=
          (channel.name.process.witness s2).property
        have hw2Large : 4 * marginSq ≤ Norm.Basic.normSq w2 := hmargin j hjGe
        have hClose : Norm.Basic.normSq (w2 - w1.val) ≤
            4 * (channel.coherent.allowance s2 + channel.coherent.allowance s1) :=
          channel.coherent.possible_close hw2Poss2 w1.property
        have hSumAllow : channel.coherent.allowance s2 + channel.coherent.allowance s1 <
            accTarget + accTarget :=
          Arithmetic.add_lt_add_direct hs2Allow hs1Allow
        have hCloseLt : Norm.Basic.normSq (w2 - w1.val) < (1 / 2 : Rational) * marginSq := by
          have h4 : 4 * (channel.coherent.allowance s2 + channel.coherent.allowance s1) <
              4 * (accTarget + accTarget) :=
            Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel) hSumAllow
          rw [four_times_two_sixteenths marginSq] at h4
          exact lt_of_le_of_lt hClose h4
        have hTri : Norm.Basic.normSq w2 ≤ 2 * (Norm.Basic.normSq (w2 - w1.val) + Norm.Basic.normSq w1.val) := by
          have hSplit : w2 = (w2 - w1.val) + w1.val := by ring1
          conv_lhs => rw [hSplit]
          exact Norm.Bounds.normSq_add_le_two (w2 - w1.val) w1.val
        have hBound : 2 * (Norm.Basic.normSq (w2 - w1.val) + Norm.Basic.normSq w1.val) < 4 * marginSq := by
          have hSum : Norm.Basic.normSq (w2 - w1.val) + Norm.Basic.normSq w1.val <
              (1 / 2 : Rational) * marginSq + marginSq :=
            Arithmetic.add_lt_add_direct hCloseLt hw1Small
          have hMul : 2 * (Norm.Basic.normSq (w2 - w1.val) + Norm.Basic.normSq w1.val) <
              2 * ((1 / 2 : Rational) * marginSq + marginSq) :=
            Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel) hSum
          rw [two_times_half_add_one marginSq] at hMul
          have h3lt4 : 3 * marginSq < 4 * marginSq :=
            Arithmetic.mul_lt_mul_of_pos_right_direct (by decide +kernel : (3 : Rational) < 4) hpos
          exact lt_trans hMul h3lt4
        exact (not_le_of_gt (lt_of_le_of_lt hTri hBound)) hw2Large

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
  have htargetPos : 0 < 2 * marginSq :=
    Arithmetic.mul_pos_direct (by decide +kernel) hpos
  let cmp := equivalent.compare startIndex 0 (2 * marginSq) htargetPos
  refine ⟨cmp.rightIndex, ?_⟩
  intro k hk
  have hClose := cmp.close (le_refl cmp.leftIndex) hk
  have hFirstLarge : 16 * marginSq ≤
      Norm.Basic.normSq ((Name.Sampling.approximation first.name).sample cmp.leftIndex) :=
    hmargin cmp.leftIndex cmp.left_ge
  let a := (Name.Sampling.approximation first.name).sample cmp.leftIndex
  let b := (Name.Sampling.approximation second.name).sample k
  have hTri : Norm.Basic.normSq a ≤ 2 * (Norm.Basic.normSq (a - b) + Norm.Basic.normSq b) := by
    have hSplit : a = (a - b) + b := by ring1
    conv_lhs => rw [hSplit]
    exact Norm.Bounds.normSq_add_le_two (a - b) b
  have hSum : 16 * marginSq ≤ 2 * (2 * marginSq + Norm.Basic.normSq b) := by
    have h1 : Norm.Basic.normSq (a - b) + Norm.Basic.normSq b ≤ 2 * marginSq + Norm.Basic.normSq b :=
      Arithmetic.add_le_add_right_direct hClose.le _
    have h2 : 2 * (Norm.Basic.normSq (a - b) + Norm.Basic.normSq b) ≤
        2 * (2 * marginSq + Norm.Basic.normSq b) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel)
    exact (hFirstLarge.trans hTri).trans h2
  have hLin : 2 * (2 * marginSq + Norm.Basic.normSq b) = 4 * marginSq + 2 * Norm.Basic.normSq b := by
    ring1
  rw [hLin] at hSum
  have hGe12 : 12 * marginSq ≤ 2 * Norm.Basic.normSq b := by
    have := Arithmetic.sub_le_sub_right_direct hSum (4 * marginSq)
    have hL : 16 * marginSq - 4 * marginSq = 12 * marginSq := by ring1
    have hR : 4 * marginSq + 2 * Norm.Basic.normSq b - 4 * marginSq = 2 * Norm.Basic.normSq b := by ring1
    rw [hL, hR] at this
    exact this
  have hGe6 : 6 * marginSq ≤ Norm.Basic.normSq b := by
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hGe12 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    rw [half_times_twelve marginSq, half_times_two (Norm.Basic.normSq b)] at hmul
    exact hmul
  have h4le6 : 4 * marginSq ≤ 6 * marginSq :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (4 : Rational) ≤ 6) hpos.le
  exact h4le6.trans hGe6

end

end Purelib.NumberTheory.Transcendence.Preparation
