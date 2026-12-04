module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Tactic.Ring

/-!
# Fast stage-zero bank matching by box exclusion

When an already isolated polynomial root bank has pairwise-separated initial
boxes, checking each site's initial box against the source channel's current
enclosure ball eliminates every incompatible site without invoking Newton
refinement or localization. If exactly one site survives, its index is
returned immediately and operational equivalence delegates lazily to the
complete eager matcher.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex rootIndices mem_rootIndices)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Geometry.Rational (Box)

/-- Derive a positive lower bound `eps ≤ |b - a|` when `a` lies in a ball of radius `< g` and `g ≤ b - c`. -/
private theorem coord_gap_of_ball_sep {c rSq g a b : Rational}
    (rNonneg : 0 ≤ rSq) (gPos : 0 < g) (rLt : rSq < g ^ 2)
    (aIn : (a - c) ^ 2 ≤ rSq) (bFar : g ≤ b - c) :
    (g ^ 2 - rSq) / (2 * g) ≤ b - a := by
  let delta := g ^ 2 - rSq
  have deltaPos : 0 < delta := sub_pos_direct rLt
  have twoGPos : 0 < 2 * g := mul_pos_direct (by decide) gPos
  let eps := delta / (2 * g)
  have epsPos : 0 < eps := Fraction.Order.Field.div_pos_direct deltaPos twoGPos
  have marginPos : 0 < g - eps := by
    have halfPos : 0 < g / 2 := Fraction.Order.Field.div_pos_direct gPos (by decide)
    have deltaLe : delta ≤ g ^ 2 := by
      have h := sub_le_sub_left_direct rNonneg (g ^ 2)
      have eqR : g ^ 2 - 0 = g ^ 2 := by ring1
      rwa [eqR] at h
    have epsLe : eps ≤ g / 2 := by
      apply (Fraction.Order.Field.div_le_iff_pos twoGPos).mpr
      have eqR : (g / 2) * (2 * g) = g ^ 2 := by
        rw [div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc g * (2 : Rational)⁻¹ * (2 * g) = g * ((2 : Rational)⁻¹ * 2) * g := by ring1
          _ = g * 1 * g := by rw [h2]
          _ = g ^ 2 := by ring1
      rwa [eqR]
    have hSub := sub_le_sub_left_direct epsLe g
    have eqL : g - g / 2 = g / 2 := by
      rw [div_eq_mul_inv_direct]
      have h : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      calc g - g * (2 : Rational)⁻¹ = g * (1 - (2 : Rational)⁻¹) := by ring1
        _ = g * (2 : Rational)⁻¹ := by rw [h]
    rw [eqL] at hSub
    exact halfPos.trans_le hSub
  have rLtMarginSq : rSq < (g - eps) ^ 2 := by
    have epsSqPos : 0 < eps ^ 2 := pow_pos_direct epsPos 2
    have expand : (g - eps) ^ 2 = rSq + eps ^ 2 := by
      have mulEps : 2 * g * eps = delta := by
        change 2 * g * (delta / (2 * g)) = delta
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne delta (2 * g) twoGPos.ne'
      calc (g - eps) ^ 2 = g ^ 2 - (2 * g * eps) + eps ^ 2 := by ring1
        _ = g ^ 2 - delta + eps ^ 2 := by rw [mulEps]
        _ = rSq + eps ^ 2 := by change g ^ 2 - (g ^ 2 - rSq) + eps ^ 2 = rSq + eps ^ 2; ring1
    rw [expand]
    have h := add_lt_add_left_direct epsSqPos rSq
    have eqL : rSq + 0 = rSq := by ring1
    rwa [eqL] at h
  have aLe : a - c ≤ g - eps := by
    if hLe : a - c ≤ g - eps then exact hLe
    else
      have hGt : g - eps < a - c := lt_of_not_ge hLe
      have p1 := mul_lt_mul_of_pos_left_direct marginPos hGt
      have p2 := mul_lt_mul_of_pos_left_direct (marginPos.trans hGt) hGt
      have sqGt : (g - eps) ^ 2 < (a - c) ^ 2 := by
        have e1 : (g - eps) * (g - eps) = (g - eps) ^ 2 := by ring1
        have e2 : (a - c) * (a - c) = (a - c) ^ 2 := by ring1
        have mid := p1.trans ((Fraction.Field.mul_comm _ _).symm ▸ p2)
        rw [e1, e2] at mid
        exact mid
      exact False.elim ((not_lt_of_ge aIn) (rLtMarginSq.trans sqGt))
  have step := sub_le_sub_direct bFar aLe
  have eqL : g - (g - eps) = eps := by ring1
  have eqR : (b - c) - (a - c) = b - a := by ring1
  rw [eqL, eqR] at step
  exact step

/-- Every possible reading at any sampled state was already possible at the starting state. -/
private theorem sample_stateAt_persists (process : Process) (start : process.State) :
    ∀ (index : Nat) {v : Canonical},
      process.Possible (Process.Sampling.stateAt process start index) v → process.Possible start v
  | 0, _, possible => process.refine_persists start _ _ possible
  | index + 1, _, possible =>
      sample_stateAt_persists process start index
        (process.refine_persists (Process.Sampling.stateAt process start index) _ _ possible)

/-- Two coherent channels whose candidates stay uniformly separated by `gap > 0` cannot be equivalent. -/
private theorem not_equiv_of_normSq_lower {first second : CoherentNamed}
    (state : first.name.process.State) {gap : Rational} (gapPos : 0 < gap)
    (apart : ∀ {v w : Canonical},
      first.name.process.Possible state v →
      second.name.process.Possible second.name.state w →
      gap ^ 2 ≤ normSq (v - w)) :
    ¬ Nonempty (NamedEquivalent first.name second.name) := by
  intro ⟨equiv⟩
  let based := first.based state
  let basedEquiv : NamedEquivalent based.name second.name := (first.basedEquivalent state).symm.trans equiv
  have gapSqPos : 0 < gap ^ 2 := pow_pos_direct gapPos 2
  let cmp := basedEquiv.compare 0 0 (gap ^ 2) gapSqPos
  have close : normSq ((Name.Sampling.approximation based.name).sample cmp.leftIndex -
      (Name.Sampling.approximation second.name).sample cmp.rightIndex) < gap ^ 2 :=
    cmp.close (Nat.le_refl _) (Nat.le_refl _)
  have vPoss : first.name.process.Possible state ((Name.Sampling.approximation based.name).sample cmp.leftIndex) := by
    have p := Process.Sampling.witnessAt_possible based.name.process based.name.state cmp.leftIndex
    exact (Process.Sampling.stateAt based.name.process based.name.state cmp.leftIndex).persists p
  have wPoss : second.name.process.Possible second.name.state
      ((Name.Sampling.approximation second.name).sample cmp.rightIndex) :=
    sample_stateAt_persists second.name.process second.name.state cmp.rightIndex
      (Process.Sampling.witnessAt_possible second.name.process second.name.state cmp.rightIndex)
  exact (not_lt_of_ge (apart vPoss wPoss)) close

/-- Exact stage-zero enclosing box `(xL, xU, yL, yU)` for a bank admission without refining. -/
private def admissionInitialBox {polynomial : CoefficientPolynomial} {result : NonzeroResult polynomial}
    {index : RootIndex result} (adm : Admission result index) :
    Option (PSigma fun box : Box =>
      PLift (∀ {w : Canonical}, adm.channel.name.process.Possible adm.channel.name.state w → box.Contains w)) :=
  match adm.view? with
  | some view =>
    match view.channelEq? with
    | some ⟨channelEq⟩ =>
      let b0 := view.track.initial.box
      some ⟨b0, ⟨by
        intro w possible
        have possible' : view.root.value.name.process.Possible view.root.value.name.state w :=
          Eq.mp (congrArg (fun c : CoherentNamed => c.name.process.Possible c.name.state w) channelEq) possible
        exact view.root.possible_initial_inside possible'⟩⟩
    | none => none
  | none =>
    let b := adm.channel.name.process.ball adm.channel.name.state
    if rZero : b.radiusSq = 0 then
      some ⟨⟨b.center.re, b.center.re, b.center.im, b.center.im, le_rfl, le_rfl⟩, ⟨by
        intro w possible
        have inBall := adm.channel.name.process.possible_inside possible
        have normZero : normSq (w - b.center) ≤ 0 := rZero ▸ inBall
        have reZero : (w.re - b.center.re) ^ 2 ≤ 0 := by
          have h := add_le_add_direct (le_refl ((w.re - b.center.re) ^ 2)) (sq_nonneg_direct (w.im - b.center.im))
          have eqL : (w.re - b.center.re) ^ 2 + 0 = (w.re - b.center.re) ^ 2 := by ring1
          rw [eqL] at h
          exact h.trans normZero
        have imZero : (w.im - b.center.im) ^ 2 ≤ 0 := by
          have h := add_le_add_direct (sq_nonneg_direct (w.re - b.center.re)) (le_refl ((w.im - b.center.im) ^ 2))
          have eqL : 0 + (w.im - b.center.im) ^ 2 = (w.im - b.center.im) ^ 2 := by ring1
          rw [eqL] at h
          exact h.trans normZero
        have sqZero : ∀ x : Rational, x ^ 2 ≤ 0 → x = 0 := fun x hx => by
          if h0 : x = 0 then exact h0
          else
            have posSq : 0 < x ^ 2 := by
              rcases lt_or_gt_of_ne h0 with hLt | hGt
              · have hNeg : 0 < -x := by
                  have h := sub_pos_direct hLt
                  have eq0 : (0 : Rational) - x = -x := by ring1
                  rwa [eq0] at h
                have hSq := pow_pos_direct hNeg 2
                have eqSq : (-x) ^ 2 = x ^ 2 := by ring1
                rwa [eqSq] at hSq
              · exact pow_pos_direct hGt 2
            exact False.elim ((not_lt_of_ge hx) posSq)
        have hRe : w.re = b.center.re := by
          have h := sqZero (w.re - b.center.re) reZero
          calc w.re = (w.re - b.center.re) + b.center.re := by ring1
            _ = 0 + b.center.re := by rw [h]
            _ = b.center.re := by ring1
        have hIm : w.im = b.center.im := by
          have h := sqZero (w.im - b.center.im) imZero
          calc w.im = (w.im - b.center.im) + b.center.im := by ring1
            _ = 0 + b.center.im := by rw [h]
            _ = b.center.im := by ring1
        exact ⟨hRe.ge, hRe.le, hIm.ge, hIm.le⟩⟩⟩
    else none

/-- Try proving that a channel at `state` cannot agree with a bank admission via stage-zero box separation. -/
private def tryExcludeSite {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (state : channel.name.process.State) (index : RootIndex result) :
    Option (PLift (¬ Nonempty (NamedEquivalent channel.name (Admission.ofResult result index).channel.name))) :=
  let adm := Admission.ofResult result index
  match admissionInitialBox adm with
  | none => none
  | some ⟨box, ⟨boxContains⟩⟩ =>
    let b := channel.name.process.ball state
    let dx1 := box.xLower - b.center.re
    let dx2 := b.center.re - box.xUpper
    let dy1 := box.yLower - b.center.im
    let dy2 := b.center.im - box.yUpper
    if h1 : 0 < dx1 then
      if r1 : b.radiusSq < dx1 ^ 2 then
        let eps : Rational := (dx1 ^ 2 - b.radiusSq) / (2 * dx1)
        have epsPos : 0 < eps :=
          Fraction.Order.Field.div_pos_direct (sub_pos_direct r1) (mul_pos_direct (by decide) h1)
        some ⟨not_equiv_of_normSq_lower state epsPos (fun {v w} vPoss wPoss => by
          have inB := channel.name.process.possible_inside vPoss
          have vRe : (v.re - b.center.re) ^ 2 ≤ b.radiusSq := by
            have h := add_le_add_direct (le_refl ((v.re - b.center.re) ^ 2)) (sq_nonneg_direct (v.im - b.center.im))
            have eqL : (v.re - b.center.re) ^ 2 + 0 = (v.re - b.center.re) ^ 2 := by ring1
            rw [eqL] at h
            exact h.trans inB
          have wFar : dx1 ≤ w.re - b.center.re := sub_le_sub_right_direct (boxContains wPoss).1 b.center.re
          have sep := coord_gap_of_ball_sep b.radiusSq_nonneg h1 r1 vRe wFar
          have sqSep := pow_le_pow_direct epsPos.le sep 2
          have eqSq : (w.re - v.re) ^ 2 = (v.re - w.re) ^ 2 := by ring1
          rw [eqSq] at sqSep
          have leNorm : (v.re - w.re) ^ 2 ≤ normSq (v - w) := by
            have h := add_le_add_direct (le_refl ((v.re - w.re) ^ 2)) (sq_nonneg_direct (v.im - w.im))
            have eqL : (v.re - w.re) ^ 2 + 0 = (v.re - w.re) ^ 2 := by ring1
            rwa [eqL] at h
          exact sqSep.trans leNorm)⟩
      else none
    else if h2 : 0 < dx2 then
      if r2 : b.radiusSq < dx2 ^ 2 then
        let eps : Rational := (dx2 ^ 2 - b.radiusSq) / (2 * dx2)
        have epsPos : 0 < eps :=
          Fraction.Order.Field.div_pos_direct (sub_pos_direct r2) (mul_pos_direct (by decide) h2)
        some ⟨not_equiv_of_normSq_lower state epsPos (fun {v w} vPoss wPoss => by
          have inB := channel.name.process.possible_inside vPoss
          have vRe : (-v.re - (-b.center.re)) ^ 2 ≤ b.radiusSq := by
            have h := add_le_add_direct (le_refl ((v.re - b.center.re) ^ 2)) (sq_nonneg_direct (v.im - b.center.im))
            have eqL : (v.re - b.center.re) ^ 2 + 0 = (v.re - b.center.re) ^ 2 := by ring1
            have eqSq : (-v.re - -b.center.re) ^ 2 = (v.re - b.center.re) ^ 2 := by ring1
            rw [eqL] at h
            rw [eqSq]
            exact h.trans inB
          have wFar : dx2 ≤ -w.re - (-b.center.re) := by
            have h := sub_le_sub_left_direct (boxContains wPoss).2.1 b.center.re
            have eqR : b.center.re - w.re = -w.re - -b.center.re := by ring1
            rwa [← eqR]
          have sep := coord_gap_of_ball_sep b.radiusSq_nonneg h2 r2 vRe wFar
          have sqSep := pow_le_pow_direct epsPos.le sep 2
          have eqSq : (-w.re - -v.re) ^ 2 = (v.re - w.re) ^ 2 := by ring1
          rw [eqSq] at sqSep
          have leNorm : (v.re - w.re) ^ 2 ≤ normSq (v - w) := by
            have h := add_le_add_direct (le_refl ((v.re - w.re) ^ 2)) (sq_nonneg_direct (v.im - w.im))
            have eqL : (v.re - w.re) ^ 2 + 0 = (v.re - w.re) ^ 2 := by ring1
            rwa [eqL] at h
          exact sqSep.trans leNorm)⟩
      else none
    else if h3 : 0 < dy1 then
      if r3 : b.radiusSq < dy1 ^ 2 then
        let eps : Rational := (dy1 ^ 2 - b.radiusSq) / (2 * dy1)
        have epsPos : 0 < eps :=
          Fraction.Order.Field.div_pos_direct (sub_pos_direct r3) (mul_pos_direct (by decide) h3)
        some ⟨not_equiv_of_normSq_lower state epsPos (fun {v w} vPoss wPoss => by
          have inB := channel.name.process.possible_inside vPoss
          have vIm : (v.im - b.center.im) ^ 2 ≤ b.radiusSq := by
            have h := add_le_add_direct (sq_nonneg_direct (v.re - b.center.re)) (le_refl ((v.im - b.center.im) ^ 2))
            have eqL : 0 + (v.im - b.center.im) ^ 2 = (v.im - b.center.im) ^ 2 := by ring1
            rw [eqL] at h
            exact h.trans inB
          have wFar : dy1 ≤ w.im - b.center.im := sub_le_sub_right_direct (boxContains wPoss).2.2.1 b.center.im
          have sep := coord_gap_of_ball_sep b.radiusSq_nonneg h3 r3 vIm wFar
          have sqSep := pow_le_pow_direct epsPos.le sep 2
          have eqSq : (w.im - v.im) ^ 2 = (v.im - w.im) ^ 2 := by ring1
          rw [eqSq] at sqSep
          have leNorm : (v.im - w.im) ^ 2 ≤ normSq (v - w) := by
            have h := add_le_add_direct (sq_nonneg_direct (v.re - w.re)) (le_refl ((v.im - w.im) ^ 2))
            have eqL : 0 + (v.im - w.im) ^ 2 = (v.im - w.im) ^ 2 := by ring1
            rwa [eqL] at h
          exact sqSep.trans leNorm)⟩
      else none
    else if h4 : 0 < dy2 then
      if r4 : b.radiusSq < dy2 ^ 2 then
        let eps : Rational := (dy2 ^ 2 - b.radiusSq) / (2 * dy2)
        have epsPos : 0 < eps :=
          Fraction.Order.Field.div_pos_direct (sub_pos_direct r4) (mul_pos_direct (by decide) h4)
        some ⟨not_equiv_of_normSq_lower state epsPos (fun {v w} vPoss wPoss => by
          have inB := channel.name.process.possible_inside vPoss
          have vIm : (-v.im - (-b.center.im)) ^ 2 ≤ b.radiusSq := by
            have h := add_le_add_direct (sq_nonneg_direct (v.re - b.center.re)) (le_refl ((v.im - b.center.im) ^ 2))
            have eqL : 0 + (v.im - b.center.im) ^ 2 = (v.im - b.center.im) ^ 2 := by ring1
            have eqSq : (-v.im - -b.center.im) ^ 2 = (v.im - b.center.im) ^ 2 := by ring1
            rw [eqL] at h
            rw [eqSq]
            exact h.trans inB
          have wFar : dy2 ≤ -w.im - (-b.center.im) := by
            have h := sub_le_sub_left_direct (boxContains wPoss).2.2.2 b.center.im
            have eqR : b.center.im - w.im = -w.im - -b.center.im := by ring1
            rwa [← eqR]
          have sep := coord_gap_of_ball_sep b.radiusSq_nonneg h4 r4 vIm wFar
          have sqSep := pow_le_pow_direct epsPos.le sep 2
          have eqSq : (-w.im - -v.im) ^ 2 = (v.im - w.im) ^ 2 := by ring1
          rw [eqSq] at sqSep
          have leNorm : (v.im - w.im) ^ 2 ≤ normSq (v - w) := by
            have h := add_le_add_direct (sq_nonneg_direct (v.re - w.re)) (le_refl ((v.im - w.im) ^ 2))
            have eqL : 0 + (v.im - w.im) ^ 2 = (v.im - w.im) ^ 2 := by ring1
            rwa [eqL] at h
          exact sqSep.trans leNorm)⟩
      else none
    else none

/-- Scan a list of bank indices, keeping only sites not excluded by stage-zero box separation. -/
private def filterCandidates {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (state : channel.name.process.State) :
    (indices : List (RootIndex result)) →
    (kept : List (RootIndex result)) ×
      PLift (∀ k, k ∈ indices →
        k ∈ kept ∨ ¬ Nonempty (NamedEquivalent channel.name (Admission.ofResult result k).channel.name))
  | [] => ⟨[], ⟨fun _ mem => by cases mem⟩⟩
  | head :: tail =>
    let rest := filterCandidates result state tail
    match tryExcludeSite result state head with
    | some ⟨excluded⟩ =>
      ⟨rest.1, ⟨fun k mem => by
        cases mem with
        | head => exact Or.inr excluded
        | tail _ hTail => exact rest.2.down k hTail⟩⟩
    | none =>
      ⟨head :: rest.1, ⟨fun k mem => by
        cases mem with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ hTail =>
          rcases rest.2.down k hTail with inRest | excl
          · exact Or.inl (List.Mem.tail _ inRest)
          · exact Or.inr excl⟩⟩

/-- Try identifying the unique matching bank index at a supplied refinement state, delegating equivalence lazily. -/
private def tryFastMatchAt {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (state : channel.name.process.State)
    (fallback : Unit → (index : RootIndex result) ×
      NamedEquivalent channel.name (Admission.ofResult result index).channel.name) :
    Option ((index : RootIndex result) ×
      NamedEquivalent channel.name (Admission.ofResult result index).channel.name) :=
  let scanned := filterCandidates result state (rootIndices result)
  match hKept : scanned.1 with
  | [uniqueIndex] =>
    have onlyMatch : ∀ k : RootIndex result,
        k = uniqueIndex ∨ ¬ Nonempty (NamedEquivalent channel.name (Admission.ofResult result k).channel.name) := by
      intro k
      rcases scanned.2.down k (mem_rootIndices result k) with inKept | excl
      · rw [hKept] at inKept
        exact Or.inl (Purelib.Data.List.Membership.mem_singleton.mp inKept)
      · exact Or.inr excl
    let lazyEquiv : NamedEquivalent channel.name (Admission.ofResult result uniqueIndex).channel.name :=
      { compare := fun leftStart rightStart target targetPos => by
          let eager := fallback ()
          have sameIdx : eager.1 = uniqueIndex := by
            rcases onlyMatch eager.1 with eq | excl
            · exact eq
            · exact False.elim (excl ⟨eager.2⟩)
          have eqUnique : NamedEquivalent channel.name (Admission.ofResult result uniqueIndex).channel.name :=
            sameIdx ▸ eager.2
          exact eqUnique.compare leftStart rightStart target targetPos }
    some ⟨uniqueIndex, lazyEquiv⟩
  | _ => none

/-- Try identifying the unique matching bank index by refining the source channel up to `fuel` steps. -/
def tryFastMatchWithFuel {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed}
    (fallback : Unit → (index : RootIndex result) ×
      NamedEquivalent channel.name (Admission.ofResult result index).channel.name) :
    Nat → Name.Coherent.Refinement.State channel →
    Option ((index : RootIndex result) ×
      NamedEquivalent channel.name (Admission.ofResult result index).channel.name)
  | 0, state => tryFastMatchAt result state.source fallback
  | fuel + 1, state =>
    match tryFastMatchAt result state.source fallback with
    | some found => some found
    | none => tryFastMatchWithFuel result fallback fuel state.advance

/-- Try identifying the unique matching bank index at stage zero and delegating equivalence lazily. -/
def tryFastMatch {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed}
    (fallback : Unit → (index : RootIndex result) ×
      NamedEquivalent channel.name (Admission.ofResult result index).channel.name) :
    Option ((index : RootIndex result) ×
      NamedEquivalent channel.name (Admission.ofResult result index).channel.name) :=
  tryFastMatchAt result channel.name.state fallback

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence
end
