module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Calculus.Analytic.Identity
public import Purelib.Calculus.Analytic.Meromorphic
public import Purelib.Calculus.Analytic.Recenter
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Constructive Weierstrass analytic continuation, permanence, and functional-equation shifts

Defines certified overlapping disks (`DiskOverlap`), finite continuation chains
(`ContinuationChain`), convex overlap propagation (`agreeOnSubdisk_of_overlap`), uniqueness of
analytic continuation along matching routes, permanence of functional relations (`AnalyticRelation`
and `permanence_of_relation`), and meromorphic continuation via functional-equation shifts
`f(z) = G(z) * f(z + a)` (`shiftByFunctionalEq`) with exact evaluation and residue formulas.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle (normSq_add_le_sq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne zero_div_direct)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem normSq_real_rat (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 := by
  rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
  change q * q + 0 * 0 = q ^ 2
  ring1

private theorem normSq_le_max_sq {u : Canonical} {a b : Rational}
    (ha : 0 ≤ a) (h : normSq u ≤ a ^ 2) :
    normSq u ≤ max a b ^ 2 :=
  Basic.le_trans _ _ _ h (Arithmetic.pow_le_pow_direct ha (Basic.le_max_left a b) 2)

private theorem normSq_le_max_sq_right {u : Canonical} {a b : Rational}
    (hb : 0 ≤ b) (h : normSq u ≤ b ^ 2) :
    normSq u ≤ max a b ^ 2 :=
  Basic.le_trans _ _ _ h (Arithmetic.pow_le_pow_direct hb (Basic.le_max_right a b) 2)

/-! ### Convex overlap propagation inside `D(E1) ∩ D(E2)` -/

public section

/-- **Convex Overlap Propagation**: since the intersection of two disks `D(E1) ∩ D(E2)` is convex,
if `E1` and `E2` agree on any rational sub-disk `D(w1, r1) ⊆ D(E1) ∩ D(E2)`, then they agree on
every other rational sub-disk `D(w2, r2) ⊆ D(E1) ∩ D(E2)`. -/
theorem agreeOnSubdisk_of_overlap {E1 E2 : AnalyticElement}
    (w1 : Canonical) (d1 d2 r1 : Rational)
    (hSub11 : SubdiskIn E1 w1 d1 r1) (hSub21 : SubdiskIn E2 w1 d2 r1)
    (hAgree1 : AgreeOnSubdisk E1 E2 w1 r1)
    (w2 : Canonical) (e1 e2 r2 : Rational)
    (hSub12 : SubdiskIn E1 w2 e1 r2) (hSub22 : SubdiskIn E2 w2 e2 r2) :
    AgreeOnSubdisk E1 E2 w2 r2 := by
  let m1 := max d1 e1
  let m2 := max d2 e2
  have hm10 : 0 ≤ m1 := Basic.le_trans _ _ _ hSub11.1 (Basic.le_max_left d1 e1)
  have hm20 : 0 ≤ m2 := Basic.le_trans _ _ _ hSub21.1 (Basic.le_max_left d2 e2)
  have hm1Lt : m1 < E1.radius := by
    dsimp only [m1]
    cases Basic.le_total d1 e1 with
    | inl h => rw [Basic.max_eq_right h]; exact hSub12.dist_lt_radius
    | inr h => rw [Basic.max_eq_left h]; exact hSub11.dist_lt_radius
  have hm2Lt : m2 < E2.radius := by
    dsimp only [m2]
    cases Basic.le_total d2 e2 with
    | inl h => rw [Basic.max_eq_right h]; exact hSub22.dist_lt_radius
    | inr h => rw [Basic.max_eq_left h]; exact hSub21.dist_lt_radius
  have hRem1Pos : 0 < E1.radius - m1 := Arithmetic.sub_pos_direct hm1Lt
  have hRem2Pos : 0 < E2.radius - m2 := Arithmetic.sub_pos_direct hm2Lt
  let margin := min (E1.radius - m1) (E2.radius - m2)
  have hMarginPos : 0 < margin := by
    dsimp only [margin]
    cases Basic.le_total (E1.radius - m1) (E2.radius - m2) with
    | inl h => rw [Basic.min_eq_left h]; exact hRem1Pos
    | inr h => rw [Basic.min_eq_right h]; exact hRem2Pos
  have hMarginLe1 : margin ≤ E1.radius - m1 := Basic.min_le_left _ _
  have hMarginLe2 : margin ≤ E2.radius - m2 := Basic.min_le_right _ _
  -- Distance bound `L := 1 + normSq (w2 - w1)` so `normSq (w2 - w1) ≤ L ^ 2`
  let L : Rational := 1 + normSq (w2 - w1)
  have hLPos : 0 < L := by
    have h := Arithmetic.add_lt_add_left_direct (show (0 : Rational) < 1 by decide +kernel) (normSq (w2 - w1))
    rw [_root_.add_zero, _root_.add_comm] at h
    exact (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _).trans_lt h
  have hLBound : normSq (w2 - w1) ≤ L ^ 2 := by
    have hDiff : L ^ 2 - normSq (w2 - w1) =
        1 + normSq (w2 - w1) + normSq (w2 - w1) ^ 2 := by
      dsimp only [L]; ring1
    have hPos : 0 ≤ 1 + normSq (w2 - w1) + normSq (w2 - w1) ^ 2 :=
      rat_add_nonneg (rat_add_nonneg (by decide +kernel) (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _))
        (Arithmetic.sq_nonneg_direct _)
    exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸ hPos)
  -- Walk along `p j = w1 + (j / K) * (w2 - w1)` with step length `L / K ≤ margin / 4`
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have h4Pos : (0 : Rational) < 4 := by decide +kernel
  let K : Nat := ratCeilNat (4 * L / margin)
  have hKPos : (0 : Rational) < (K : Rational) := natCast_pos_direct (Nat.succ_pos _)
  let step : Rational := L / (K : Rational)
  have hStep0 : 0 ≤ step := Field.div_nonneg_direct hLPos.le hKPos.le
  have hStepQtr : step ≤ margin / 4 := by
    have hCeil : 4 * L / margin ≤ (K : Rational) := le_ratCeilNat _
    have hMul := (Field.div_le_iff_pos hMarginPos).mp hCeil
    apply (Field.div_le_iff_pos hKPos).mpr
    have hEq : margin / 4 * (K : Rational) = (K : Rational) * margin / 4 := by
      apply mul_right_cancel_of_ne h4Pos.ne'
      rw [div_mul_cancel_of_ne _ 4 h4Pos.ne']
      calc margin / 4 * (K : Rational) * 4 = (margin / 4 * 4) * (K : Rational) := by ring1
        _ = margin * (K : Rational) := by rw [div_mul_cancel_of_ne margin 4 h4Pos.ne']
        _ = (K : Rational) * margin := by ring1
    rw [hEq]
    apply (Field.le_div_iff_pos h4Pos).mpr
    rw [_root_.mul_comm]
    exact hMul
  let p : Nat → Canonical := fun j =>
    w1 + ⟨(j : Rational) / (K : Rational), 0⟩ * (w2 - w1)
  -- Convexity: every `p j` (`j ≤ K`) stays within `m1` of `E1.center` and `m2` of `E2.center`
  have hpConvex : ∀ (c : Canonical) (m : Rational), 0 ≤ m →
      normSq (w1 - c) ≤ m ^ 2 → normSq (w2 - c) ≤ m ^ 2 →
      ∀ j : Nat, j ≤ K → normSq (p j - c) ≤ m ^ 2 := by
    intro c m hm0 hw1 hw2 j hj
    have ht0 : 0 ≤ (j : Rational) / (K : Rational) :=
      Field.div_nonneg_direct (by have h := natCast_le_direct (Nat.zero_le j); rwa [Nat.cast_zero] at h) hKPos.le
    have ht1 : (j : Rational) / (K : Rational) ≤ 1 := by
      apply (Field.div_le_iff_pos hKPos).mpr
      rw [_root_.one_mul]
      exact natCast_le_direct hj
    have h1t0 : 0 ≤ 1 - (j : Rational) / (K : Rational) := Arithmetic.sub_nonneg_direct ht1
    have hEq : p j - c =
        ⟨1 - (j : Rational) / (K : Rational), 0⟩ * (w1 - c) +
          ⟨(j : Rational) / (K : Rational), 0⟩ * (w2 - c) := by
      show w1 + ⟨(j : Rational) / (K : Rational), 0⟩ * (w2 - w1) - c = _
      have hOne : (1 : Canonical) = ⟨1, 0⟩ := rfl
      have hSubG : (⟨1, 0⟩ : Canonical) - ⟨(j : Rational) / (K : Rational), 0⟩ =
          ⟨1 - (j : Rational) / (K : Rational), 0⟩ := by
        apply Purelib.Data.Gaussian.Basic.ext
        · rfl
        · change (0 : Rational) - 0 = 0; ring1
      rw [← hSubG, ← hOne]
      ring1
    rw [hEq]
    have hA : normSq (⟨1 - (j : Rational) / (K : Rational), 0⟩ * (w1 - c)) ≤
        ((1 - (j : Rational) / (K : Rational)) * m) ^ 2 := by
      rw [normSq_mul, normSq_real_rat]
      have hSq : ((1 - (j : Rational) / (K : Rational)) * m) ^ 2 =
          (1 - (j : Rational) / (K : Rational)) ^ 2 * m ^ 2 := by ring1
      rw [hSq]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct hw1 (Arithmetic.sq_nonneg_direct _)
    have hB : normSq (⟨(j : Rational) / (K : Rational), 0⟩ * (w2 - c)) ≤
        ((j : Rational) / (K : Rational) * m) ^ 2 := by
      rw [normSq_mul, normSq_real_rat]
      have hSq : ((j : Rational) / (K : Rational) * m) ^ 2 =
          ((j : Rational) / (K : Rational)) ^ 2 * m ^ 2 := by ring1
      rw [hSq]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct hw2 (Arithmetic.sq_nonneg_direct _)
    have hSum := normSq_add_le_sq
      (Arithmetic.mul_nonneg_direct h1t0 hm0) (Arithmetic.mul_nonneg_direct ht0 hm0) hA hB
    have hCoeff : (1 - (j : Rational) / (K : Rational)) * m + (j : Rational) / (K : Rational) * m = m := by
      ring1
    rwa [hCoeff] at hSum
  have hpDist1 : ∀ j : Nat, j ≤ K → normSq (p j - E1.center) ≤ m1 ^ 2 :=
    hpConvex E1.center m1 hm10 (normSq_le_max_sq hSub11.1 hSub11.2.2.1)
      (normSq_le_max_sq_right hSub12.1 hSub12.2.2.1)
  have hpDist2 : ∀ j : Nat, j ≤ K → normSq (p j - E2.center) ≤ m2 ^ 2 :=
    hpConvex E2.center m2 hm20 (normSq_le_max_sq hSub21.1 hSub21.2.2.1)
      (normSq_le_max_sq_right hSub22.1 hSub22.2.2.1)
  -- Induction along `j = 0, ..., K`: `(recenter E1 (p j) m1).CoeffEqv (recenter E2 (p j) m2)`
  have hInd : ∀ j : Nat, (hj : j ≤ K) →
      CoeffEqv (recenter E1 (p j) m1 hm10 hm1Lt (hpDist1 j hj))
               (recenter E2 (p j) m2 hm20 hm2Lt (hpDist2 j hj)) := by
    intro j
    induction j with
    | zero =>
        intro hj
        have hp0 : p 0 = w1 := by
          show w1 + ⟨((0 : Nat) : Rational) / (K : Rational), 0⟩ * (w2 - w1) = w1
          rw [Nat.cast_zero, zero_div_direct]
          change w1 + 0 * (w2 - w1) = w1; ring1
        let r0 := min r1 (margin / 2)
        have hr0Pos : 0 < r0 := by
          dsimp only [r0]
          cases Basic.le_total r1 (margin / 2) with
          | inl h => rw [Basic.min_eq_left h]; exact hSub11.2.1
          | inr h => rw [Basic.min_eq_right h]; exact Field.div_pos_direct hMarginPos h2Pos
        have hHalfLt : margin / 2 < margin := by
          apply (Field.div_lt_iff_pos h2Pos).mpr
          have hDiff : margin * 2 - margin = margin := by ring1
          exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMarginPos)
        have hr0Lt1 : r0 < E1.radius - m1 :=
          ((Basic.min_le_right r1 (margin / 2)).trans_lt hHalfLt).trans_le hMarginLe1
        have hr0Lt2 : r0 < E2.radius - m2 :=
          ((Basic.min_le_right r1 (margin / 2)).trans_lt hHalfLt).trans_le hMarginLe2
        let R1 := recenter E1 (p 0) m1 hm10 hm1Lt (hpDist1 0 hj)
        let R2 := recenter E2 (p 0) m2 hm20 hm2Lt (hpDist2 0 hj)
        have hSubR1 : SubdiskIn R1 w1 0 r0 := ⟨Basic.le_refl 0, hr0Pos,
          by rw [recenter_center, hp0, show w1 - w1 = 0 by ring1, normSq_zero]; decide +kernel,
          by rw [_root_.zero_add, recenter_radius]; exact hr0Lt1⟩
        have hSubR2 : SubdiskIn R2 w1 0 r0 := ⟨Basic.le_refl 0, hr0Pos,
          by rw [recenter_center, hp0, show w1 - w1 = 0 by ring1, normSq_zero]; decide +kernel,
          by rw [_root_.zero_add, recenter_radius]; exact hr0Lt2⟩
        have hSubE1r0 : SubdiskIn E1 w1 d1 r0 := ⟨hSub11.1, hr0Pos, hSub11.2.2.1,
          (Arithmetic.add_le_add_direct (Basic.le_refl d1) (Basic.min_le_left r1 (margin / 2))).trans_lt hSub11.2.2.2⟩
        have hSubE2r0 : SubdiskIn E2 w1 d2 r0 := ⟨hSub21.1, hr0Pos, hSub21.2.2.1,
          (Arithmetic.add_le_add_direct (Basic.le_refl d2) (Basic.min_le_left r1 (margin / 2))).trans_lt hSub21.2.2.2⟩
        apply coeffEqv_of_agreeOnSubdisk
          ((recenter_center E1 (p 0) m1 hm10 hm1Lt (hpDist1 0 hj)).trans
            (recenter_center E2 (p 0) m2 hm20 hm2Lt (hpDist2 0 hj)).symm)
          w1 0 0 r0 hSubR1 hSubR2
        exact agreeOnSubdisk_trans hSubE1r0 (agreeOnSubdisk_recenter E1 (p 0) m1 hm10 hm1Lt (hpDist1 0 hj) w1 r0)
          (agreeOnSubdisk_trans hSubE2r0
            (agreeOnSubdisk_mono_radius hr0Pos.le (Basic.min_le_left r1 (margin / 2)) hAgree1)
            (agreeOnSubdisk_symm (agreeOnSubdisk_recenter E2 (p 0) m2 hm20 hm2Lt (hpDist2 0 hj) w1 r0)))
    | succ j ih =>
        intro hj
        have hjPrev : j ≤ K := Nat.le_of_succ_le hj
        let R1p := recenter E1 (p j) m1 hm10 hm1Lt (hpDist1 j hjPrev)
        let R2p := recenter E2 (p j) m2 hm20 hm2Lt (hpDist2 j hjPrev)
        let R1n := recenter E1 (p (j + 1)) m1 hm10 hm1Lt (hpDist1 (j + 1) hj)
        let R2n := recenter E2 (p (j + 1)) m2 hm20 hm2Lt (hpDist2 (j + 1) hj)
        have hPrevEq : CoeffEqv R1p R2p := ih hjPrev
        -- `|p (j + 1) - p j| ≤ step ≤ margin / 4`, so `D(p (j + 1), margin / 4) ⊆ D(p j, margin / 2)`
        have hStepDist : normSq (p (j + 1) - p j) ≤ step ^ 2 := by
          have hDiff : p (j + 1) - p j = ⟨1 / (K : Rational), 0⟩ * (w2 - w1) := by
            show w1 + ⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ * (w2 - w1) -
              (w1 + ⟨(j : Rational) / (K : Rational), 0⟩ * (w2 - w1)) = _
            have hFracDiff : ((j + 1 : Nat) : Rational) / (K : Rational) - (j : Rational) / (K : Rational) =
                1 / (K : Rational) := by
              apply mul_right_cancel_of_ne hKPos.ne'
              rw [Purelib.Algebra.NatCast.add, Nat.cast_one]
              calc (((j : Rational) + 1) / (K : Rational) - (j : Rational) / (K : Rational)) * (K : Rational)
                  = (((j : Rational) + 1) / (K : Rational) * (K : Rational)) -
                      ((j : Rational) / (K : Rational) * (K : Rational)) := by ring1
                _ = ((j : Rational) + 1) - (j : Rational) := by
                    rw [div_mul_cancel_of_ne _ _ hKPos.ne', div_mul_cancel_of_ne _ _ hKPos.ne']
                _ = 1 := by ring1
                _ = 1 / (K : Rational) * (K : Rational) := (div_mul_cancel_of_ne 1 _ hKPos.ne').symm
            have hSubG : (⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ : Canonical) -
                ⟨(j : Rational) / (K : Rational), 0⟩ = ⟨1 / (K : Rational), 0⟩ := by
              apply Purelib.Data.Gaussian.Basic.ext
              · exact hFracDiff
              · change (0 : Rational) - 0 = 0; ring1
            calc w1 + ⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ * (w2 - w1) -
                  (w1 + ⟨(j : Rational) / (K : Rational), 0⟩ * (w2 - w1))
                = (⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ -
                    ⟨(j : Rational) / (K : Rational), 0⟩) * (w2 - w1) := by ring1
              _ = ⟨1 / (K : Rational), 0⟩ * (w2 - w1) := by rw [hSubG]
          rw [hDiff, normSq_mul, normSq_real_rat]
          have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hLBound
            (Arithmetic.sq_nonneg_direct (1 / (K : Rational)))
          have hEq : (1 / (K : Rational)) ^ 2 * L ^ 2 = step ^ 2 := by
            have hS : 1 / (K : Rational) * L = step := by
              apply mul_right_cancel_of_ne hKPos.ne'
              rw [div_mul_cancel_of_ne L _ hKPos.ne']
              calc 1 / (K : Rational) * L * (K : Rational) = (1 / (K : Rational) * (K : Rational)) * L := by ring1
                _ = 1 * L := by rw [div_mul_cancel_of_ne 1 _ hKPos.ne']
                _ = L := _root_.one_mul L
            rw [← hS]; ring1
          rwa [hEq] at hM
        let rS := margin / 4
        have hrSPos : 0 < rS := Field.div_pos_direct hMarginPos h4Pos
        have hrSLtMargin : rS < margin := by
          apply (Field.div_lt_iff_pos h4Pos).mpr
          have hDiff : margin * 4 - margin = 3 * margin := by ring1
          exact Arithmetic.lt_of_sub_pos_direct
            (hDiff.symm ▸ Arithmetic.mul_pos_direct (by decide +kernel) hMarginPos)
        have hStepAddLtMargin : step + rS < margin := by
          have hSumLe : step + rS ≤ margin / 2 := by
            have h1 := Arithmetic.add_le_add_right_direct hStepQtr rS
            have hEq : margin / 4 + margin / 4 = margin / 2 := by
              apply mul_right_cancel_of_ne h4Pos.ne'
              calc (margin / 4 + margin / 4) * 4 = 2 * (margin / 4 * 4) := by ring1
                _ = 2 * margin := by rw [div_mul_cancel_of_ne margin 4 h4Pos.ne']
                _ = 2 * (margin / 2 * 2) := by rw [div_mul_cancel_of_ne margin 2 h2Pos.ne']
                _ = margin / 2 * 4 := by ring1
            rwa [hEq] at h1
          have hHalfLt : margin / 2 < margin := by
            apply (Field.div_lt_iff_pos h2Pos).mpr
            have hDiff : margin * 2 - margin = margin := by ring1
            exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMarginPos)
          exact hSumLe.trans_lt hHalfLt
        have hSubR1p : SubdiskIn R1p (p (j + 1)) step rS := ⟨hStep0, hrSPos,
          by rw [recenter_center]; exact hStepDist,
          by rw [recenter_radius]; exact hStepAddLtMargin.trans_le hMarginLe1⟩
        have hSubR2p : SubdiskIn R2p (p (j + 1)) step rS := ⟨hStep0, hrSPos,
          by rw [recenter_center]; exact hStepDist,
          by rw [recenter_radius]; exact hStepAddLtMargin.trans_le hMarginLe2⟩
        have hSubR1n : SubdiskIn R1n (p (j + 1)) 0 rS := ⟨Basic.le_refl 0, hrSPos,
          by rw [recenter_center, show p (j + 1) - p (j + 1) = 0 by ring1, normSq_zero]; decide +kernel,
          by rw [_root_.zero_add, recenter_radius]; exact hrSLtMargin.trans_le hMarginLe1⟩
        have hSubR2n : SubdiskIn R2n (p (j + 1)) 0 rS := ⟨Basic.le_refl 0, hrSPos,
          by rw [recenter_center, show p (j + 1) - p (j + 1) = 0 by ring1, normSq_zero]; decide +kernel,
          by rw [_root_.zero_add, recenter_radius]; exact hrSLtMargin.trans_le hMarginLe2⟩
        have hSubE1n : SubdiskIn E1 (p (j + 1)) m1 rS := ⟨hm10, hrSPos, hpDist1 (j + 1) hj, by
          have h1 := Arithmetic.add_lt_add_left_direct (hrSLtMargin.trans_le hMarginLe1) m1
          have hEq : m1 + (E1.radius - m1) = E1.radius := by ring1
          rwa [hEq] at h1⟩
        have hSubE2n : SubdiskIn E2 (p (j + 1)) m2 rS := ⟨hm20, hrSPos, hpDist2 (j + 1) hj, by
          have h1 := Arithmetic.add_lt_add_left_direct (hrSLtMargin.trans_le hMarginLe2) m2
          have hEq : m2 + (E2.radius - m2) = E2.radius := by ring1
          rwa [hEq] at h1⟩
        -- Chain agreement on `D(p (j + 1), rS)`: `R1n ≈ E1 ≈ R1p ≈ R2p ≈ E2 ≈ R2n`
        have hAgreeStep : AgreeOnSubdisk R1n R2n (p (j + 1)) rS :=
          agreeOnSubdisk_trans hSubE1n (agreeOnSubdisk_recenter E1 (p (j + 1)) m1 hm10 hm1Lt (hpDist1 (j + 1) hj) _ _)
            (agreeOnSubdisk_trans hSubR1p
              (agreeOnSubdisk_symm (agreeOnSubdisk_recenter E1 (p j) m1 hm10 hm1Lt (hpDist1 j hjPrev) _ _))
              (agreeOnSubdisk_trans hSubR2p (agreeOnSubdisk_of_coeffEqv hPrevEq _ _)
                (agreeOnSubdisk_trans hSubE2n
                  (agreeOnSubdisk_recenter E2 (p j) m2 hm20 hm2Lt (hpDist2 j hjPrev) _ _)
                  (agreeOnSubdisk_symm
                    (agreeOnSubdisk_recenter E2 (p (j + 1)) m2 hm20 hm2Lt (hpDist2 (j + 1) hj) _ _)))))
        exact coeffEqv_of_agreeOnSubdisk
          ((recenter_center E1 (p (j + 1)) m1 hm10 hm1Lt (hpDist1 (j + 1) hj)).trans
            (recenter_center E2 (p (j + 1)) m2 hm20 hm2Lt (hpDist2 (j + 1) hj)).symm)
          (p (j + 1)) 0 0 rS hSubR1n hSubR2n hAgreeStep
  -- At `j = K`, `p K = w2`, so `R1_K.CoeffEqv R2_K`, giving agreement on `D(w2, r2)` via recentering at `w2`!
  have hpK : p K = w2 := by
    show w1 + ⟨(K : Rational) / (K : Rational), 0⟩ * (w2 - w1) = w2
    have hDivSelf : (K : Rational) / (K : Rational) = 1 := by
      apply mul_right_cancel_of_ne hKPos.ne'
      rw [div_mul_cancel_of_ne _ _ hKPos.ne', _root_.one_mul]
    rw [hDivSelf]
    change w1 + 1 * (w2 - w1) = w2; ring1
  have hKEq := hInd K (Nat.le_refl K)
  let W1 := recenter E1 w2 e1 hSub12.1 hSub12.dist_lt_radius hSub12.2.2.1
  let W2 := recenter E2 w2 e2 hSub22.1 hSub22.dist_lt_radius hSub22.2.2.1
  let rEnd := min r2 (margin / 2)
  have hrEndPos : 0 < rEnd := by
    dsimp only [rEnd]
    cases Basic.le_total r2 (margin / 2) with
    | inl h => rw [Basic.min_eq_left h]; exact hSub12.2.1
    | inr h => rw [Basic.min_eq_right h]; exact Field.div_pos_direct hMarginPos h2Pos
  have hHalfLt : margin / 2 < margin := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have hDiff : margin * 2 - margin = margin := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMarginPos)
  have hrEndLtW1 : rEnd < W1.radius := by
    rw [recenter_radius]; exact (Basic.min_le_left r2 (margin / 2)).trans_lt hSub12.rad_lt_rem
  have hrEndLtW2 : rEnd < W2.radius := by
    rw [recenter_radius]; exact (Basic.min_le_left r2 (margin / 2)).trans_lt hSub22.rad_lt_rem
  have hSubW1 : SubdiskIn W1 w2 0 rEnd := ⟨Basic.le_refl 0, hrEndPos,
    by rw [recenter_center, show w2 - w2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add]; exact hrEndLtW1⟩
  have hSubW2 : SubdiskIn W2 w2 0 rEnd := ⟨Basic.le_refl 0, hrEndPos,
    by rw [recenter_center, show w2 - w2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add]; exact hrEndLtW2⟩
  let RK1 := recenter E1 (p K) m1 hm10 hm1Lt (hpDist1 K (Nat.le_refl K))
  let RK2 := recenter E2 (p K) m2 hm20 hm2Lt (hpDist2 K (Nat.le_refl K))
  have hSubRK1 : SubdiskIn RK1 w2 0 rEnd := ⟨Basic.le_refl 0, hrEndPos,
    by rw [recenter_center, hpK, show w2 - w2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add, recenter_radius]; exact ((Basic.min_le_right _ _).trans_lt hHalfLt).trans_le hMarginLe1⟩
  have hSubRK2 : SubdiskIn RK2 w2 0 rEnd := ⟨Basic.le_refl 0, hrEndPos,
    by rw [recenter_center, hpK, show w2 - w2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add, recenter_radius]; exact ((Basic.min_le_right _ _).trans_lt hHalfLt).trans_le hMarginLe2⟩
  have hSubE1End : SubdiskIn E1 w2 e1 rEnd := ⟨hSub12.1, hrEndPos, hSub12.2.2.1,
    (Arithmetic.add_le_add_direct (Basic.le_refl e1) (Basic.min_le_left r2 (margin / 2))).trans_lt hSub12.2.2.2⟩
  have hSubE2End : SubdiskIn E2 w2 e2 rEnd := ⟨hSub22.1, hrEndPos, hSub22.2.2.1,
    (Arithmetic.add_le_add_direct (Basic.le_refl e2) (Basic.min_le_left r2 (margin / 2))).trans_lt hSub22.2.2.2⟩
  have hWEq : CoeffEqv W1 W2 := by
    apply coeffEqv_of_agreeOnSubdisk
      ((recenter_center E1 w2 e1 hSub12.1 hSub12.dist_lt_radius hSub12.2.2.1).trans
        (recenter_center E2 w2 e2 hSub22.1 hSub22.dist_lt_radius hSub22.2.2.1).symm)
      w2 0 0 rEnd hSubW1 hSubW2
    exact agreeOnSubdisk_trans hSubE1End
      (agreeOnSubdisk_recenter E1 w2 e1 hSub12.1 hSub12.dist_lt_radius hSub12.2.2.1 _ _)
      (agreeOnSubdisk_trans hSubRK1
        (agreeOnSubdisk_symm (agreeOnSubdisk_recenter E1 (p K) m1 hm10 hm1Lt (hpDist1 K (Nat.le_refl K)) _ _))
        (agreeOnSubdisk_trans hSubRK2 (agreeOnSubdisk_of_coeffEqv hKEq _ _)
          (agreeOnSubdisk_trans hSubE2End
            (agreeOnSubdisk_recenter E2 (p K) m2 hm20 hm2Lt (hpDist2 K (Nat.le_refl K)) _ _)
            (agreeOnSubdisk_symm
              (agreeOnSubdisk_recenter E2 w2 e2 hSub22.1 hSub22.dist_lt_radius hSub22.2.2.1 _ _)))))
  -- Finally, `W1.CoeffEqv W2` implies `E1` and `E2` agree on ALL of `D(w2, r2)`!
  have hSubW1Full : SubdiskIn W1 w2 0 r2 := ⟨Basic.le_refl 0, hSub12.2.1,
    by rw [recenter_center, show w2 - w2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add, recenter_radius]; exact hSub12.rad_lt_rem⟩
  have hSubW2Full : SubdiskIn W2 w2 0 r2 := ⟨Basic.le_refl 0, hSub22.2.1,
    by rw [recenter_center, show w2 - w2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add, recenter_radius]; exact hSub22.rad_lt_rem⟩
  exact agreeOnSubdisk_trans hSubW1Full
    (agreeOnSubdisk_symm (agreeOnSubdisk_recenter E1 w2 e1 hSub12.1 hSub12.dist_lt_radius hSub12.2.2.1 w2 r2))
    (agreeOnSubdisk_trans hSubW2Full (agreeOnSubdisk_of_coeffEqv hWEq w2 r2)
      (agreeOnSubdisk_recenter E2 w2 e2 hSub22.1 hSub22.dist_lt_radius hSub22.2.2.1 w2 r2))

/-! ### Certified overlaps and finite continuation chains -/

set_option genInjectivity false in
/-- Certified overlap sub-disk `D(point, radius) ⊆ D(E1) ∩ D(E2)` on which `E1` and `E2` agree. -/
structure DiskOverlap (E1 E2 : AnalyticElement) where
  /-- Rational Gaussian center `w ∈ ℚ(i)` of the overlap sub-disk. -/
  point : Canonical
  /-- Distance witness from `point` to `E1.center`. -/
  dist1 : Rational
  /-- Distance witness from `point` to `E2.center`. -/
  dist2 : Rational
  /-- Positive rational radius `r` of the overlap sub-disk. -/
  radius : Rational
  /-- Containment `D(point, radius) ⊆ D(E1)`. -/
  sub1 : SubdiskIn E1 point dist1 radius
  /-- Containment `D(point, radius) ⊆ D(E2)`. -/
  sub2 : SubdiskIn E2 point dist2 radius
  /-- Exact evaluation agreement on `D(point, radius)`. -/
  agree : AgreeOnSubdisk E1 E2 point radius

namespace DiskOverlap

/-- Symmetry of a certified `DiskOverlap`. -/
def symm {E1 E2 : AnalyticElement} (o : DiskOverlap E1 E2) : DiskOverlap E2 E1 where
  point := o.point
  dist1 := o.dist2
  dist2 := o.dist1
  radius := o.radius
  sub1 := o.sub2
  sub2 := o.sub1
  agree := agreeOnSubdisk_symm o.agree

/-- Direct `DiskOverlap` between `E` and `recenter E c' δ` centered at `c'` with radius
`(E.radius - δ) / 2`. -/
def ofRecenter (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    DiskOverlap E (recenter E c' δ hδ0 hδLt hDist) where
  point := c'
  dist1 := δ
  dist2 := 0
  radius := (E.radius - δ) / 2
  sub1 := ⟨hδ0, Field.div_pos_direct (Arithmetic.sub_pos_direct hδLt) (by decide +kernel), hDist, by
    have h2Pos : (0 : Rational) < 2 := by decide +kernel
    have hHalf : (E.radius - δ) / 2 < E.radius - δ := by
      apply (Field.div_lt_iff_pos h2Pos).mpr
      have hDiff : (E.radius - δ) * 2 - (E.radius - δ) = E.radius - δ := by ring1
      exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ Arithmetic.sub_pos_direct hδLt)
    have h1 := Arithmetic.add_lt_add_left_direct hHalf δ
    have hEq : δ + (E.radius - δ) = E.radius := by ring1
    rwa [hEq] at h1⟩
  sub2 := ⟨Basic.le_refl 0, Field.div_pos_direct (Arithmetic.sub_pos_direct hδLt) (by decide +kernel),
    by rw [recenter_center, show c' - c' = 0 by ring1, normSq_zero]; decide +kernel,
    by
      rw [_root_.zero_add, recenter_radius]
      have h2Pos : (0 : Rational) < 2 := by decide +kernel
      apply (Field.div_lt_iff_pos h2Pos).mpr
      have hDiff : (E.radius - δ) * 2 - (E.radius - δ) = E.radius - δ := by ring1
      exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ Arithmetic.sub_pos_direct hδLt)⟩
  agree := agreeOnSubdisk_symm (agreeOnSubdisk_recenter E c' δ hδ0 hδLt hDist c' ((E.radius - δ) / 2))

/-- `DiskOverlap` between two coefficientwise-equivalent elements. -/
def ofCoeffEqv {E1 E2 : AnalyticElement} (hEq : CoeffEqv E1 E2) : DiskOverlap E1 E2 where
  point := E1.center
  dist1 := 0
  dist2 := 0
  radius := min E1.radius E2.radius / 2
  sub1 := ⟨Basic.le_refl 0,
    Field.div_pos_direct (by
      cases Basic.le_total E1.radius E2.radius with
      | inl h => rw [Basic.min_eq_left h]; exact E1.radius_pos
      | inr h => rw [Basic.min_eq_right h]; exact E2.radius_pos) (by decide +kernel),
    by rw [show E1.center - E1.center = 0 by ring1, normSq_zero]; decide +kernel,
    by
      rw [_root_.zero_add]
      have h2Pos : (0 : Rational) < 2 := by decide +kernel
      have hMinPos : 0 < min E1.radius E2.radius := by
        cases Basic.le_total E1.radius E2.radius with
        | inl h => rw [Basic.min_eq_left h]; exact E1.radius_pos
        | inr h => rw [Basic.min_eq_right h]; exact E2.radius_pos
      have hHalf : min E1.radius E2.radius / 2 < min E1.radius E2.radius := by
        apply (Field.div_lt_iff_pos h2Pos).mpr
        have hDiff : min E1.radius E2.radius * 2 - min E1.radius E2.radius = min E1.radius E2.radius := by ring1
        exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMinPos)
      exact hHalf.trans_le (Basic.min_le_left _ _)⟩
  sub2 := ⟨Basic.le_refl 0,
    Field.div_pos_direct (by
      cases Basic.le_total E1.radius E2.radius with
      | inl h => rw [Basic.min_eq_left h]; exact E1.radius_pos
      | inr h => rw [Basic.min_eq_right h]; exact E2.radius_pos) (by decide +kernel),
    by rw [hEq.1, show E2.center - E2.center = 0 by ring1, normSq_zero]; decide +kernel,
    by
      rw [_root_.zero_add]
      have h2Pos : (0 : Rational) < 2 := by decide +kernel
      have hMinPos : 0 < min E1.radius E2.radius := by
        cases Basic.le_total E1.radius E2.radius with
        | inl h => rw [Basic.min_eq_left h]; exact E1.radius_pos
        | inr h => rw [Basic.min_eq_right h]; exact E2.radius_pos
      have hHalf : min E1.radius E2.radius / 2 < min E1.radius E2.radius := by
        apply (Field.div_lt_iff_pos h2Pos).mpr
        have hDiff : min E1.radius E2.radius * 2 - min E1.radius E2.radius = min E1.radius E2.radius := by ring1
        exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMinPos)
      exact hHalf.trans_le (Basic.min_le_right _ _)⟩
  agree := agreeOnSubdisk_of_coeffEqv hEq E1.center (min E1.radius E2.radius / 2)

/-- Transport the left element of a `DiskOverlap` across coefficientwise equivalence `CoeffEqv A B`
when `B.radius ≤ A.radius`. -/
def congrLeft {A B C : AnalyticElement} (hEq : CoeffEqv A B) (hRad : B.radius ≤ A.radius)
    (o : DiskOverlap B C) : DiskOverlap A C where
  point := o.point
  dist1 := o.dist1
  dist2 := o.dist2
  radius := o.radius
  sub1 := ⟨o.sub1.1, o.sub1.2.1, hEq.1.symm ▸ o.sub1.2.2.1, o.sub1.2.2.2.trans_le hRad⟩
  sub2 := o.sub2
  agree := agreeOnSubdisk_trans o.sub1 (agreeOnSubdisk_of_coeffEqv hEq o.point o.radius) o.agree

/-- Transport the right element of a `DiskOverlap` across coefficientwise equivalence `CoeffEqv B C`
when `B.radius ≤ C.radius`. -/
def congrRight {A B C : AnalyticElement} (hEq : CoeffEqv B C) (hRad : B.radius ≤ C.radius)
    (o : DiskOverlap A B) : DiskOverlap A C :=
  (o.symm.congrLeft (coeffEqv_symm hEq) hRad).symm

/-- Negate both elements of a `DiskOverlap`. -/
def neg {E1 E2 : AnalyticElement} (o : DiskOverlap E1 E2) :
    DiskOverlap (AnalyticElement.neg E1) (AnalyticElement.neg E2) where
  point := o.point
  dist1 := o.dist1
  dist2 := o.dist2
  radius := o.radius
  sub1 := by
    unfold SubdiskIn
    rw [neg_center, neg_radius]
    exact o.sub1
  sub2 := by
    unfold SubdiskIn
    rw [neg_center, neg_radius]
    exact o.sub2
  agree := by
    intro z hz ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
    rw [evalG_eq_eval, evalG_eq_eval]
    have h1 := eval_neg E1 (ofGaussian z) ρ1 h10 (castLt h1Lt (neg_radius E1))
      (normLe_of_eqv (ofGaussian_sub z E1.center)
        ((normLe_ofGaussian_iff _ h10).mpr (by rw [neg_center] at hb1; exact hb1)))
    have h2 := eval_neg E2 (ofGaussian z) ρ2 h20 (castLt h2Lt (neg_radius E2))
      (normLe_of_eqv (ofGaussian_sub z E2.center)
        ((normLe_ofGaussian_iff _ h20).mpr (by rw [neg_center] at hb2; exact hb2)))
    have hAg := o.agree z hz ρ1 h10 (castLt h1Lt (neg_radius E1)) (by rw [neg_center] at hb1; exact hb1)
      ρ2 h20 (castLt h2Lt (neg_radius E2)) (by rw [neg_center] at hb2; exact hb2)
    rw [evalG_eq_eval, evalG_eq_eval] at hAg
    exact eqv_trans h1 (eqv_trans (neg_congr hAg) (eqv_symm h2))

end DiskOverlap

set_option genInjectivity false in
/-- A finite chain of overlapping `AnalyticElement`s witnessing Weierstrass analytic continuation
from `start` to `finish`. -/
inductive ContinuationChain : AnalyticElement → AnalyticElement → Type where
  /-- Zero-step trivial continuation chain at a single element. -/
  | single (E : AnalyticElement) : ContinuationChain E E
  /-- Prepend a certified `DiskOverlap E1 E2` step onto a chain from `E2` to `E3`. -/
  | step {E1 E2 E3 : AnalyticElement}
      (overlap : DiskOverlap E1 E2)
      (rest : ContinuationChain E2 E3) : ContinuationChain E1 E3

namespace ContinuationChain

/-- Number of overlap steps in a continuation chain. -/
def length : {E1 E2 : AnalyticElement} → ContinuationChain E1 E2 → Nat
  | _, _, .single _ => 0
  | _, _, .step _ rest => rest.length + 1

/-- Concatenate two continuation chains. -/
def append : {E1 E2 E3 : AnalyticElement} →
    ContinuationChain E1 E2 → ContinuationChain E2 E3 → ContinuationChain E1 E3
  | _, _, _, .single _, c2 => c2
  | _, _, _, .step o rest, c2 => .step o (rest.append c2)

/-- Reverse a continuation chain from `E1 → E2` into `E2 → E1`. -/
def reverse : {E1 E2 : AnalyticElement} → ContinuationChain E1 E2 → ContinuationChain E2 E1
  | _, _, .single E => .single E
  | _, _, .step o rest => rest.reverse.append (.step o.symm (.single _))

/-- Length of a single-disk chain is `0`. -/
@[simp] theorem length_single (E : AnalyticElement) : (ContinuationChain.single E).length = 0 := by rfl

/-- Length of a step chain adds `1`. -/
@[simp] theorem length_step {E1 E2 E3 : AnalyticElement} (o : DiskOverlap E1 E2)
    (rest : ContinuationChain E2 E3) : (ContinuationChain.step o rest).length = rest.length + 1 := by rfl

/-- Length of concatenated chains equals the sum of their lengths. -/
@[simp] theorem length_append : {E1 E2 E3 : AnalyticElement} →
    (c1 : ContinuationChain E1 E2) → (c2 : ContinuationChain E2 E3) →
    (c1.append c2).length = c1.length + c2.length
  | _, _, _, .single _, _ => by
      change _ = 0 + _
      rw [Nat.zero_add]
      rfl
  | _, _, _, .step o rest, c2 => by
      have ih := length_append rest c2
      change (rest.append c2).length + 1 = rest.length + 1 + c2.length
      rw [ih]
      exact Nat.add_right_comm rest.length c2.length 1

/-- Reversing a continuation chain preserves its length. -/
@[simp] theorem length_reverse : {E1 E2 : AnalyticElement} →
    (c : ContinuationChain E1 E2) → c.reverse.length = c.length
  | _, _, .single _ => rfl
  | _, _, .step o rest => by
      have ih := length_reverse rest
      change (rest.reverse.append (.step o.symm (.single _))).length = rest.length + 1
      rw [length_append, ih]
      rfl

/-- One-step continuation chain from `E` to `recenter E c' δ`. -/
def ofRecenter (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    ContinuationChain E (recenter E c' δ hδ0 hδLt hDist) :=
  .step (DiskOverlap.ofRecenter E c' δ hδ0 hδLt hDist) (.single _)

end ContinuationChain

/-! ### Uniqueness of analytic continuation along matching disk routes -/

set_option genInjectivity false in
/-- Containment witness placing the rational sub-disk `D(point, radius)` inside `D(E)`. -/
structure SubdiskWitness (E : AnalyticElement) (point : Canonical) (radius : Rational) where
  /-- Distance witness from `point` to `E.center`. -/
  dist : Rational
  /-- Containment proof `D(point, radius) ⊆ D(E)`. -/
  sub : SubdiskIn E point dist radius

set_option genInjectivity false in
/-- Certified common rational sub-disk `D(point, radius)` inside `D(A1) ∩ D(A2) ∩ D(B1) ∩ D(B2)`
together with matching target centers `A2.center = B2.center`. -/
structure MatchingStepOverlap (A1 A2 B1 B2 : AnalyticElement) where
  /-- Matching centers of the step targets `A2` and `B2`. -/
  targetCenterEq : A2.center = B2.center
  /-- Rational Gaussian center of the common overlap sub-disk. -/
  point : Canonical
  /-- Positive rational radius of the common overlap sub-disk. -/
  radius : Rational
  /-- Containment in `D(A1)`. -/
  inA1 : SubdiskWitness A1 point radius
  /-- Containment in `D(A2)`. -/
  inA2 : SubdiskWitness A2 point radius
  /-- Containment in `D(B1)`. -/
  inB1 : SubdiskWitness B1 point radius
  /-- Containment in `D(B2)`. -/
  inB2 : SubdiskWitness B2 point radius

/-- Reflexive `MatchingStepOverlap` induced by a single `DiskOverlap`. -/
def MatchingStepOverlap.refl {A1 A2 : AnalyticElement} (o : DiskOverlap A1 A2) :
    MatchingStepOverlap A1 A2 A1 A2 where
  targetCenterEq := rfl
  point := o.point
  radius := o.radius
  inA1 := ⟨o.dist1, o.sub1⟩
  inA2 := ⟨o.dist2, o.sub2⟩
  inB1 := ⟨o.dist1, o.sub1⟩
  inB2 := ⟨o.dist2, o.sub2⟩

set_option genInjectivity false in
/-- Witness that two continuation chains follow matching disk centers with shared overlap
sub-disks at every step. -/
inductive MatchingRoute :
    {A1 A2 B1 B2 : AnalyticElement} →
    ContinuationChain A1 A2 → ContinuationChain B1 B2 → Type where
  /-- Base case: two zero-step chains (start-center equality is carried by `CoeffEqv A B`). -/
  | single {A B : AnalyticElement} :
      MatchingRoute (.single A) (.single B)
  /-- Step case: matching target centers `A2.center = B2.center` and a common overlap sub-disk
  `D(w, r)` inside all four disks. -/
  | step {A1 A2 A3 B1 B2 B3 : AnalyticElement}
      {oA : DiskOverlap A1 A2} {oB : DiskOverlap B1 B2}
      {rA : ContinuationChain A2 A3} {rB : ContinuationChain B2 B3}
      (overlap : MatchingStepOverlap A1 A2 B1 B2)
      (rest : MatchingRoute rA rB) :
      MatchingRoute (.step oA rA) (.step oB rB)

/-- Reflexivity of `MatchingRoute` on any continuation chain. -/
def MatchingRoute.refl : {A1 A2 : AnalyticElement} → (C : ContinuationChain A1 A2) → MatchingRoute C C
  | _, _, .single _ => .single
  | _, _, .step o rest =>
      .step (MatchingStepOverlap.refl o) (MatchingRoute.refl rest)

/-- **Uniqueness of Analytic Continuation**: two continuation chains along matching disk routes
starting from coefficientwise-equivalent initial elements end at coefficientwise-equivalent
terminal elements. -/
theorem continuation_unique :
    {A1 A2 B1 B2 : AnalyticElement} →
    {C1 : ContinuationChain A1 A2} → {C2 : ContinuationChain B1 B2} →
    MatchingRoute C1 C2 → CoeffEqv A1 B1 → CoeffEqv A2 B2
  | _, _, _, _, _, _, .single, hStart => hStart
  | A1', _, B1', _, .step oA _, .step oB _,
      .step ov rest, hStart => by
      have hAgA : AgreeOnSubdisk A1' _ ov.point ov.radius :=
        agreeOnSubdisk_of_overlap oA.point oA.dist1 oA.dist2 oA.radius oA.sub1 oA.sub2 oA.agree
          ov.point ov.inA1.dist ov.inA2.dist ov.radius ov.inA1.sub ov.inA2.sub
      have hAgB : AgreeOnSubdisk B1' _ ov.point ov.radius :=
        agreeOnSubdisk_of_overlap oB.point oB.dist1 oB.dist2 oB.radius oB.sub1 oB.sub2 oB.agree
          ov.point ov.inB1.dist ov.inB2.dist ov.radius ov.inB1.sub ov.inB2.sub
      have hAgStart : AgreeOnSubdisk A1' B1' ov.point ov.radius := agreeOnSubdisk_of_coeffEqv hStart ov.point ov.radius
      have hAgNext : AgreeOnSubdisk _ _ ov.point ov.radius :=
        agreeOnSubdisk_trans ov.inA1.sub (agreeOnSubdisk_symm hAgA)
          (agreeOnSubdisk_trans ov.inB1.sub hAgStart hAgB)
      exact continuation_unique rest
        (coeffEqv_of_agreeOnSubdisk ov.targetCenterEq ov.point ov.inA2.dist ov.inB2.dist ov.radius
          ov.inA2.sub ov.inB2.sub hAgNext)

/-! ### Permanence of functional relations -/

set_option genInjectivity false in
/-- A certified analytic functional relation assigning to each `AnalyticElement` `E` and shrunk
radius `R' < E.radius` a residual `AnalyticElement` with the same center and radius `R'`, whose
values agree on any overlap sub-disk whenever the underlying elements agree there. Covers
algebraic identities (`f(z)² - z = 0`, `(1 - z) f(z) - 1 = 0`) and linear/polynomial ODEs. -/
structure AnalyticRelation where
  /-- Residual analytic element on the shrunk disk `D(E.center, R')`. -/
  residual : (E : AnalyticElement) → (R' : Rational) → (0 < R') → (R' < E.radius) → AnalyticElement
  /-- The residual preserves the center. -/
  residual_center : ∀ E R' h0 hLt, (residual E R' h0 hLt).center = E.center
  /-- The residual has radius `R'`. -/
  residual_radius : ∀ E R' h0 hLt, (residual E R' h0 hLt).radius = R'
  /-- Whenever `E1, E2` agree on an overlap sub-disk `D(o.point, o.radius)` contained in the shrunk
  disks `D(E1.center, R1)` and `D(E2.center, R2)`, their residuals agree on `D(o.point, o.radius)`. -/
  residual_agree : ∀ {E1 E2 : AnalyticElement} (o : DiskOverlap E1 E2)
    (R1 : Rational) (h10 : 0 < R1) (h1Lt : R1 < E1.radius) (_hSub1 : o.dist1 + o.radius < R1)
    (R2 : Rational) (h20 : 0 < R2) (h2Lt : R2 < E2.radius) (_hSub2 : o.dist2 + o.radius < R2),
    AgreeOnSubdisk (residual E1 R1 h10 h1Lt) (residual E2 R2 h20 h2Lt) o.point o.radius

/-- Radius independence of `AnalyticRelation`: if the residual of `E` vanishes at ANY single
shrunk radius `R0 < E.radius`, then it vanishes at EVERY shrunk radius `R' < E.radius`. -/
theorem AnalyticRelation.allZero_of_radius (Φ : AnalyticRelation) {E : AnalyticElement}
    (R0 : Rational) (h0 : 0 < R0) (hLt0 : R0 < E.radius)
    (hZero : (Φ.residual E R0 h0 hLt0).AllZero)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (Φ.residual E R' hR'0 hR'Lt).AllZero := by
  let rSmall := min R' R0 / 2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hMinPos : 0 < min R' R0 := by
    cases Basic.le_total R' R0 with
    | inl h => rw [Basic.min_eq_left h]; exact hR'0
    | inr h => rw [Basic.min_eq_right h]; exact h0
  have hrSmallPos : 0 < rSmall := Field.div_pos_direct hMinPos h2Pos
  have hHalfLt : rSmall < min R' R0 := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have hDiff : min R' R0 * 2 - min R' R0 = min R' R0 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMinPos)
  let hSelfO : DiskOverlap E E :=
    ⟨E.center, 0, 0, rSmall,
      ⟨Basic.le_refl 0, hrSmallPos,
        by rw [show E.center - E.center = 0 by ring1, normSq_zero]; decide +kernel,
        by rw [_root_.zero_add]; exact (hHalfLt.trans_le (Basic.min_le_left _ _)).trans hR'Lt⟩,
      ⟨Basic.le_refl 0, hrSmallPos,
        by rw [show E.center - E.center = 0 by ring1, normSq_zero]; decide +kernel,
        by rw [_root_.zero_add]; exact (hHalfLt.trans_le (Basic.min_le_left _ _)).trans hR'Lt⟩,
      agreeOnSubdisk_refl E E.center rSmall⟩
  have hAgSelf := Φ.residual_agree hSelfO R0 h0 hLt0
    (by dsimp only [hSelfO]; rw [_root_.zero_add]; exact hHalfLt.trans_le (Basic.min_le_right _ _))
    R' hR'0 hR'Lt
    (by dsimp only [hSelfO]; rw [_root_.zero_add]; exact hHalfLt.trans_le (Basic.min_le_left _ _))
  have hSub' : SubdiskIn (Φ.residual E R' hR'0 hR'Lt) E.center 0 rSmall :=
    ⟨Basic.le_refl 0, hrSmallPos,
      by rw [Φ.residual_center, show E.center - E.center = 0 by ring1, normSq_zero]; decide +kernel,
      by rw [_root_.zero_add, Φ.residual_radius]; exact hHalfLt.trans_le (Basic.min_le_left _ _)⟩
  apply allZero_of_vanishesOnSubdisk (Φ.residual E R' hR'0 hR'Lt) E.center 0 rSmall hSub'
  intro z hz ρ hρ0 hρLt hb
  have hb0 : normSq (z - (Φ.residual E R0 h0 hLt0).center) ≤ rSmall ^ 2 := by
    rw [Φ.residual_center]; exact hz
  have hEqv := eqv_symm (hAgSelf z hz rSmall hrSmallPos.le
    (by rw [Φ.residual_radius]; exact hHalfLt.trans_le (Basic.min_le_right _ _)) hb0 ρ hρ0 hρLt hb)
  exact eqv_trans hEqv (vanishesOnSubdisk_of_allZero hZero E.center rSmall z hz rSmall hrSmallPos.le
    (by rw [Φ.residual_radius]; exact hHalfLt.trans_le (Basic.min_le_right _ _)) hb0)

/-- Single-step propagation of an `AnalyticRelation` across any `DiskOverlap`, needing vanishing
at only a SINGLE radius `R0 < E1.radius`. -/
theorem AnalyticRelation.step_allZero (Φ : AnalyticRelation) {E1 E2 : AnalyticElement}
    (o : DiskOverlap E1 E2)
    (R0 : Rational) (h0 : 0 < R0) (hLt0 : R0 < E1.radius)
    (h1 : (Φ.residual E1 R0 h0 hLt0).AllZero)
    (R2 : Rational) (h20 : 0 < R2) (h2Lt : R2 < E2.radius) :
    (Φ.residual E2 R2 h20 h2Lt).AllZero := by
  let R1 := (o.dist1 + o.radius + E1.radius) / 2
  have hSub1 : o.dist1 + o.radius < R1 := mid_gt_left o.sub1.2.2.2
  have hR10 : 0 < R1 := (rat_add_nonneg o.sub1.1 o.sub1.2.1.le).trans_lt hSub1
  have hR1Lt : R1 < E1.radius := mid_lt_right o.sub1.2.2.2
  let R2' := (o.dist2 + o.radius + E2.radius) / 2
  have hSub2' : o.dist2 + o.radius < R2' := mid_gt_left o.sub2.2.2.2
  have hR2'0 : 0 < R2' := (rat_add_nonneg o.sub2.1 o.sub2.2.1.le).trans_lt hSub2'
  have hR2'Lt : R2' < E2.radius := mid_lt_right o.sub2.2.2.2
  have hRes2'Zero : (Φ.residual E2 R2' hR2'0 hR2'Lt).AllZero := by
    have hRes1Zero := Φ.allZero_of_radius R0 h0 hLt0 h1 R1 hR10 hR1Lt
    have hAg := Φ.residual_agree o R1 hR10 hR1Lt hSub1 R2' hR2'0 hR2'Lt hSub2'
    have hSubRes1 : SubdiskIn (Φ.residual E1 R1 hR10 hR1Lt) o.point o.dist1 o.radius :=
      ⟨o.sub1.1, o.sub1.2.1, by rw [Φ.residual_center]; exact o.sub1.2.2.1,
        by rw [Φ.residual_radius]; exact hSub1⟩
    have hSubRes2' : SubdiskIn (Φ.residual E2 R2' hR2'0 hR2'Lt) o.point o.dist2 o.radius :=
      ⟨o.sub2.1, o.sub2.2.1, by rw [Φ.residual_center]; exact o.sub2.2.2.1,
        by rw [Φ.residual_radius]; exact hSub2'⟩
    apply allZero_of_vanishesOnSubdisk (Φ.residual E2 R2' hR2'0 hR2'Lt) o.point o.dist2 o.radius hSubRes2'
    intro z hz ρ hρ0 hρLt hb
    have hb1 : normSq (z - (Φ.residual E1 R1 hR10 hR1Lt).center) ≤ (o.dist1 + o.radius) ^ 2 := by
      have hEq : z - (Φ.residual E1 R1 hR10 hR1Lt).center =
          (o.point - (Φ.residual E1 R1 hR10 hR1Lt).center) + (z - o.point) := by ring1
      rw [hEq]
      exact normSq_add_le_sq hSubRes1.1 hSubRes1.2.1.le hSubRes1.2.2.1 hz
    have hEqv := eqv_symm (hAg z hz (o.dist1 + o.radius) (rat_add_nonneg hSubRes1.1 hSubRes1.2.1.le)
      hSubRes1.2.2.2 hb1 ρ hρ0 hρLt hb)
    exact eqv_trans hEqv (vanishesOnSubdisk_of_allZero hRes1Zero o.point o.radius z hz
      (o.dist1 + o.radius) (rat_add_nonneg hSubRes1.1 hSubRes1.2.1.le) hSubRes1.2.2.2 hb1)
  exact Φ.allZero_of_radius R2' hR2'0 hR2'Lt hRes2'Zero R2 h20 h2Lt

/-- **Permanence of Functional Relations**: if an analytic relation `Φ` holds on `E_start` at ANY
single shrunk radius `R0 < E_start.radius`, then it holds on the terminal element `E_end` of ANY
`ContinuationChain E_start E_end` for EVERY shrunk radius `R' < E_end.radius`. -/
theorem permanence_of_relation (Φ : AnalyticRelation) {E1 E2 : AnalyticElement}
    (C : ContinuationChain E1 E2)
    (R0 : Rational) (h0 : 0 < R0) (hLt0 : R0 < E1.radius)
    (hStart : (Φ.residual E1 R0 h0 hLt0).AllZero) :
    ∀ (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E2.radius),
      (Φ.residual E2 R' hR'0 hR'Lt).AllZero := by
  induction C generalizing R0 with
  | single _ => exact fun R' hR'0 hR'Lt => Φ.allZero_of_radius R0 h0 hLt0 hStart R' hR'0 hR'Lt
  | step o rest ih =>
      rename_i A B D
      have h2Pos : (0 : Rational) < 2 := by decide +kernel
      let Rb := B.radius / 2
      have hRb0 : 0 < Rb := Field.div_pos_direct B.radius_pos h2Pos
      have hRbLt : Rb < B.radius := by
        apply (Field.div_lt_iff_pos h2Pos).mpr
        have hDiff : B.radius * 2 - B.radius = B.radius := by ring1
        exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ B.radius_pos)
      exact ih Rb hRb0 hRbLt (Φ.step_allZero o R0 h0 hLt0 hStart Rb hRb0 hRbLt)

/-- **Real-Segment Permanence of Functional Relations**: if the residual of `Φ` on `E_start`
vanishes on ANY 1D rational real segment `{w + t : 0 < t ≤ r}` inside `D(E_start.center, R0)`,
then `Φ` holds identically on `E_end` along ANY `ContinuationChain E_start E_end`. -/
theorem permanence_of_relation_of_vanishesOnRealSegment (Φ : AnalyticRelation)
    {E1 E2 : AnalyticElement} (C : ContinuationChain E1 E2)
    (R0 : Rational) (h0 : 0 < R0) (hLt0 : R0 < E1.radius)
    (w : Canonical) (δ r : Rational)
    (hSub : SubdiskIn (Φ.residual E1 R0 h0 hLt0) w δ r)
    (hVan : VanishesOnRealSegment (Φ.residual E1 R0 h0 hLt0) w r) :
    ∀ (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E2.radius),
      (Φ.residual E2 R' hR'0 hR'Lt).AllZero :=
  permanence_of_relation Φ C R0 h0 hLt0
    (allZero_of_vanishesOnRealSegment (Φ.residual E1 R0 h0 hLt0) w δ r hSub hVan)

/-- Concrete `AnalyticRelation` for the algebraic curve `f(z)² = z` (`residual := f² - z`). -/
def squareEqCoordRelation : AnalyticRelation where
  residual E R' h0 hLt :=
    AnalyticElement.sub
      (AnalyticElement.mul E E rfl R' h0 hLt hLt)
      (coordElem E.center R' h0)
      ((AnalyticElement.mul_center E E rfl R' h0 hLt hLt).trans (coordElem_center E.center R' h0).symm)
  residual_center E R' h0 hLt :=
    (AnalyticElement.sub_center _ _ _).trans (AnalyticElement.mul_center E E rfl R' h0 hLt hLt)
  residual_radius E R' h0 hLt := by
    rw [AnalyticElement.sub_radius, AnalyticElement.mul_radius, coordElem_radius, Basic.min_eq_left (Basic.le_refl R')]
  residual_agree o R1 h10 h1Lt hSub1 R2 h20 h2Lt hSub2 := by
    intro z hz ρ1 hρ10 hρ1Lt hb1 ρ2 hρ20 hρ2Lt hb2
    rename_i E1 E2
    have hρ1R1 : ρ1 < R1 := by
      have hEq : (AnalyticElement.sub (AnalyticElement.mul E1 E1 rfl R1 h10 h1Lt h1Lt)
          (coordElem E1.center R1 h10)
          ((AnalyticElement.mul_center E1 E1 rfl R1 h10 h1Lt h1Lt).trans
            (coordElem_center E1.center R1 h10).symm)).radius = R1 := by
        rw [AnalyticElement.sub_radius, AnalyticElement.mul_radius, coordElem_radius,
          Basic.min_eq_left (Basic.le_refl R1)]
      exact castLt hρ1Lt hEq
    have hρ2R2 : ρ2 < R2 := by
      have hEq : (AnalyticElement.sub (AnalyticElement.mul E2 E2 rfl R2 h20 h2Lt h2Lt)
          (coordElem E2.center R2 h20)
          ((AnalyticElement.mul_center E2 E2 rfl R2 h20 h2Lt h2Lt).trans
            (coordElem_center E2.center R2 h20).symm)).radius = R2 := by
        rw [AnalyticElement.sub_radius, AnalyticElement.mul_radius, coordElem_radius,
          Basic.min_eq_left (Basic.le_refl R2)]
      exact castLt hρ2Lt hEq
    have hb1E : normSq (z - E1.center) ≤ ρ1 ^ 2 := by
      rwa [AnalyticElement.sub_center, AnalyticElement.mul_center] at hb1
    have hb2E : normSq (z - E2.center) ≤ ρ2 ^ 2 := by
      rwa [AnalyticElement.sub_center, AnalyticElement.mul_center] at hb2
    have hb1C : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian E1.center)) ρ1 :=
      normLe_of_eqv (ofGaussian_sub z E1.center) ((normLe_ofGaussian_iff _ hρ10).mpr hb1E)
    have hb2C : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian E2.center)) ρ2 :=
      normLe_of_eqv (ofGaussian_sub z E2.center) ((normLe_ofGaussian_iff _ hρ20).mpr hb2E)
    -- Evaluate both residuals at `z`: `E1(z)^2 - z` and `E2(z)^2 - z`
    have hEvalRes : ∀ (E : AnalyticElement) (R : Rational) (hR0 : 0 < R) (hRLt : R < E.radius)
        (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρR : ρ < R)
        (hbE : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian E.center)) ρ)
        (hρRes : ρ < (AnalyticElement.sub (AnalyticElement.mul E E rfl R hR0 hRLt hRLt)
          (coordElem E.center R hR0)
          ((AnalyticElement.mul_center E E rfl R hR0 hRLt hRLt).trans (coordElem_center E.center R hR0).symm)).radius)
        (hbRes : normSq (z - (AnalyticElement.sub (AnalyticElement.mul E E rfl R hR0 hRLt hRLt)
          (coordElem E.center R hR0)
          ((AnalyticElement.mul_center E E rfl R hR0 hRLt hRLt).trans (coordElem_center E.center R hR0).symm)).center)
            ≤ ρ ^ 2),
        Eqv (AnalyticElement.evalG
              (AnalyticElement.sub (AnalyticElement.mul E E rfl R hR0 hRLt hRLt) (coordElem E.center R hR0)
                ((AnalyticElement.mul_center E E rfl R hR0 hRLt hRLt).trans (coordElem_center E.center R hR0).symm))
              z ρ hρ0 hρRes hbRes)
            (ComplexVal.sub
              (ComplexVal.mul (AnalyticElement.eval E (ofGaussian z) ρ hρ0 (hρR.trans hRLt) hbE)
                (AnalyticElement.eval E (ofGaussian z) ρ hρ0 (hρR.trans hRLt) hbE))
              (ofGaussian z)) := by
      intro E R hR0 hRLt ρ hρ0 hρR hbE hρRes hbRes
      rw [AnalyticElement.evalG_eq_eval]
      have hSub := AnalyticElement.eval_sub (AnalyticElement.mul E E rfl R hR0 hRLt hRLt)
        (coordElem E.center R hR0)
        ((AnalyticElement.mul_center E E rfl R hR0 hRLt hRLt).trans (coordElem_center E.center R hR0).symm)
        (ofGaussian z) ρ hρ0 hρRes
        (normLe_of_eqv (ofGaussian_sub z _) ((normLe_ofGaussian_iff _ hρ0).mpr hbRes))
      have hMul := AnalyticElement.eval_mul E E rfl R hR0 hRLt hRLt (ofGaussian z) ρ hρ0 hρR hbE
      have hCoord := eval_coordElem E.center R hR0 (ofGaussian z) ρ hρ0 hρR hbE
      have hEvM := AnalyticElement.eval_congr_point (AnalyticElement.mul E E rfl R hR0 hRLt hRLt)
        hρ0 ((castLt hρRes (AnalyticElement.sub_radius _ _ _)).trans_le (Basic.min_le_left _ _))
        (castCenter (normLe_of_eqv (ofGaussian_sub z _) ((normLe_ofGaussian_iff _ hρ0).mpr hbRes))
          (AnalyticElement.sub_center _ _ _))
        hρ0 (castLt hρR (AnalyticElement.mul_radius E E rfl R hR0 hRLt hRLt).symm)
        (castCenter hbE (AnalyticElement.mul_center E E rfl R hR0 hRLt hRLt).symm) (eqv_refl _)
      have hEvC := AnalyticElement.eval_congr_point (coordElem E.center R hR0)
        hρ0 ((castLt hρRes (AnalyticElement.sub_radius _ _ _)).trans_le (Basic.min_le_right _ _))
        (castCenter (normLe_of_eqv (ofGaussian_sub z _) ((normLe_ofGaussian_iff _ hρ0).mpr hbRes))
          ((AnalyticElement.sub_center _ _ _).trans
            ((AnalyticElement.mul_center E E rfl R hR0 hRLt hRLt).trans (coordElem_center E.center R hR0).symm)))
        hρ0 (castLt hρR (coordElem_radius E.center R hR0).symm)
        (castCenter hbE (coordElem_center E.center R hR0).symm) (eqv_refl _)
      exact eqv_trans hSub (sub_congr (eqv_trans hEvM hMul) (eqv_trans hEvC hCoord))
    have h1 := hEvalRes E1 R1 h10 h1Lt ρ1 hρ10 hρ1R1 hb1C hρ1Lt hb1
    have h2 := hEvalRes E2 R2 h20 h2Lt ρ2 hρ20 hρ2R2 hb2C hρ2Lt hb2
    have hAgZ := o.agree z hz ρ1 hρ10 (hρ1R1.trans h1Lt) hb1E ρ2 hρ20 (hρ2R2.trans h2Lt) hb2E
    rw [AnalyticElement.evalG_eq_eval, AnalyticElement.evalG_eq_eval] at hAgZ
    exact eqv_trans h1 (eqv_trans (sub_congr (mul_congr hAgZ hAgZ) (eqv_refl _)) (eqv_symm h2))

/-- Unfolding equation for `squareEqCoordRelation.residual`. -/
@[simp] theorem squareEqCoordRelation_residual (E : AnalyticElement)
    (R' : Rational) (h0 : 0 < R') (hLt : R' < E.radius) :
    squareEqCoordRelation.residual E R' h0 hLt =
      AnalyticElement.sub (AnalyticElement.mul E E rfl R' h0 hLt hLt)
        (coordElem E.center R' h0)
        ((AnalyticElement.mul_center E E rfl R' h0 hLt hLt).trans
          (coordElem_center E.center R' h0).symm) := by rfl

/-! ### Meromorphic continuation via functional-equation shifts `f(z) = G(z) * f(z + a)` -/

/-- One-step meromorphic continuation via a multiplicative functional equation
`f(z) = G(z) * f(z + a)`: given a multiplier `G` at `c` and a meromorphic element `F` at `c + a`,
constructs the meromorphic element for `f` at `c` on any radius `R' < min G.radius F.radius`. -/
def shiftByFunctionalEq (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) : MeromorphicElement :=
  MeromorphicElement.mul G (F.translateCenter a)
    (by
      rw [MeromorphicElement.translateCenter_center, hC]
      ring1)
    R' hR'0 hRG (castLt hRF (MeromorphicElement.translateCenter_radius F a).symm)

/-- Center of `shiftByFunctionalEq`. -/
@[simp] theorem shiftByFunctionalEq_center (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).center = G.center :=
  MeromorphicElement.mul_center _ _ _ _ _ _ _

/-- Radius of `shiftByFunctionalEq`. -/
@[simp] theorem shiftByFunctionalEq_radius (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).radius = R' :=
  MeromorphicElement.mul_radius _ _ _ _ _ _ _

/-- Pole order of `shiftByFunctionalEq`. -/
@[simp] theorem shiftByFunctionalEq_poleOrder (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).poleOrder = G.poleOrder + F.poleOrder := by
  unfold shiftByFunctionalEq
  rw [MeromorphicElement.mul_poleOrder, MeromorphicElement.translateCenter_poleOrder]

/-- Evaluation law for `shiftByFunctionalEq`: at any `z` in the punctured disk
`0 < δ ≤ |z - G.center| ≤ ρ < R'`, the shifted element evaluates to `G(z) * F(z + a)`. -/
theorem eval_shiftByFunctionalEq (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius)
    (z : ComplexVal) (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (ComplexVal.sub z (ofGaussian G.center)) δ)
    (hGeAdd : NormGe (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian F.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R')
    (hb : NormLe (ComplexVal.sub z (ofGaussian G.center)) ρ)
    (hbAdd : NormLe (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian F.center)) ρ) :
    Eqv ((shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).eval z δ hδ
          (castCenterGe hGe (shiftByFunctionalEq_center a G F hC R' hR'0 hRG hRF).symm)
          ρ hρ0 (castLt hρLt (shiftByFunctionalEq_radius a G F hC R' hR'0 hRG hRF).symm)
          (castCenter hb (shiftByFunctionalEq_center a G F hC R' hR'0 hRG hRF).symm))
        (ComplexVal.mul
          (G.eval z δ hδ hGe ρ hρ0 (hρLt.trans hRG) hb)
          (F.eval (ComplexVal.add z (ofGaussian a)) δ hδ hGeAdd ρ hρ0 (hρLt.trans hRF) hbAdd)) := by
  have hCShift : G.center = (F.translateCenter a).center := by
    rw [MeromorphicElement.translateCenter_center, hC]; ring1
  have hMul := MeromorphicElement.eval_mul G (F.translateCenter a) hCShift R' hR'0 hRG
    (castLt hRF (MeromorphicElement.translateCenter_radius F a).symm)
    z δ hδ hGe ρ hρ0 hρLt hb
  have hEqC : F.center - a = G.center := by rw [hC]; ring1
  have hTrans := MeromorphicElement.eval_translateCenter F a z δ hδ
    (castCenterGe hGe hEqC.symm) hGeAdd ρ hρ0 (hρLt.trans hRF) (castCenter hb hEqC.symm) hbAdd
  have hTransCongr := MeromorphicElement.eval_congr_point (F.translateCenter a)
    hδ (castCenterGe hGe hCShift) hρ0 (hρLt.trans (castLt hRF (MeromorphicElement.translateCenter_radius F a).symm))
    (castCenter hb hCShift)
    hδ (castCenterGe (castCenterGe hGe hEqC.symm) (MeromorphicElement.translateCenter_center F a).symm)
    hρ0 (castLt (hρLt.trans hRF) (MeromorphicElement.translateCenter_radius F a).symm)
    (castCenter (castCenter hb hEqC.symm) (MeromorphicElement.translateCenter_center F a).symm)
    (eqv_refl z)
  exact eqv_trans hMul (mul_congr (eqv_refl _) (eqv_trans hTransCongr hTrans))

/-- **General Arbitrary-Order Residue Formula** for `shiftByFunctionalEq`: whenever
`G.poleOrder + F.poleOrder = n + 1`, the residue of `shiftByFunctionalEq a G F` equals the exact
Cauchy convolution `∑_{j ≤ n} G.regular.coeff j * F.regular.coeff (n - j)`. -/
theorem residue_shiftByFunctionalEq (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius)
    {n : Nat} (hPole : G.poleOrder + F.poleOrder = n + 1) :
    Eqv (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).residue
        (prefixSum (fun j => ComplexVal.mul (G.regular.coeff j) (F.regular.coeff (n - j))) (n + 1)) := by
  have hP : (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).poleOrder = n + 1 := by
    rw [shiftByFunctionalEq_poleOrder, hPole]
  have hResL : (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).residue =
      (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).regular.coeff n := by
    unfold MeromorphicElement.residue; rw [hP]
  rw [hResL]
  unfold shiftByFunctionalEq
  rw [MeromorphicElement.mul_regular]
  have hMC := AnalyticElement.mul_coeff G.regular (F.translateCenter a).regular
    (by
      change G.center = (F.translateCenter a).center
      rw [MeromorphicElement.translateCenter_center F a, hC]
      ring1)
    R' hR'0 hRG (castLt hRF (MeromorphicElement.translateCenter_radius F a).symm) n
  rw [hMC]
  apply prefixSum_congr_lt
  intro j _
  rw [MeromorphicElement.translateCenter_regular, AnalyticElement.translateCenter_coeff]
  exact eqv_refl _

/-- Exact residue formula when `G` has a simple pole (`poleOrder = 1`) and `F` is analytic
(`poleOrder = 0`): `Res(shiftByFunctionalEq a G F) = G.residue * F.regular.coeff 0`. -/
theorem residue_shiftByFunctionalEq_simple_analytic (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius)
    (hPG : G.poleOrder = 1) (hPF : F.poleOrder = 0) :
    Eqv (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).residue
        (ComplexVal.mul G.residue (F.regular.coeff 0)) := by
  have hGen := residue_shiftByFunctionalEq a G F hC R' hR'0 hRG hRF (n := 0) (by rw [hPG, hPF])
  have hResG : G.residue = G.regular.coeff 0 := by unfold MeromorphicElement.residue; rw [hPG]
  rw [hResG]
  exact eqv_trans hGen (zero_add _)

/-- Exact residue formula when `G` is analytic (`poleOrder = 0`) and `F` has a simple pole
(`poleOrder = 1`): `Res(shiftByFunctionalEq a G F) = G.regular.coeff 0 * F.residue`. -/
theorem residue_shiftByFunctionalEq_analytic_simple (a : Canonical) (G F : MeromorphicElement)
    (hC : F.center = G.center + a) (R' : Rational)
    (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius)
    (hPG : G.poleOrder = 0) (hPF : F.poleOrder = 1) :
    Eqv (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).residue
        (ComplexVal.mul (G.regular.coeff 0) F.residue) := by
  have hGen := residue_shiftByFunctionalEq a G F hC R' hR'0 hRG hRF (n := 0) (by rw [hPG, hPF])
  have hResF : F.residue = F.regular.coeff 0 := by unfold MeromorphicElement.residue; rw [hPF]
  rw [hResF]
  exact eqv_trans hGen (zero_add _)

/-- Lifting an exact Tier 1 `RatMeromorphicElement.shiftByFunctionalEq` produces a
`MeromorphicElement` Laurent-equivalent to Tier 2 `shiftByFunctionalEq` on the lifted inputs. -/
theorem toMeromorphic_shiftByFunctionalEq_laurentEqv (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    MeromorphicElement.LaurentEqv
      (RatMeromorphicElement.shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).toMeromorphic
      (shiftByFunctionalEq a G.toMeromorphic F.toMeromorphic
        (by
          rw [RatMeromorphicElement.toMeromorphic_center, RatMeromorphicElement.toMeromorphic_center, hC]
          ring1)
        R' hR'0
        (castLt hRG (RatMeromorphicElement.toMeromorphic_radius G).symm)
        (castLt hRF (RatMeromorphicElement.toMeromorphic_radius F).symm)) := by
  have hC2 : F.toMeromorphic.center = G.toMeromorphic.center + a := by
    rw [RatMeromorphicElement.toMeromorphic_center, RatMeromorphicElement.toMeromorphic_center, hC]
    ring1
  refine ⟨by
    rw [RatMeromorphicElement.toMeromorphic_center, RatMeromorphicElement.shiftByFunctionalEq_center,
      shiftByFunctionalEq_center, RatMeromorphicElement.toMeromorphic_center], ?_⟩
  have hRegEqv : AnalyticElement.CoeffEqv
      (RatMeromorphicElement.shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).toMeromorphic.regular
      (shiftByFunctionalEq a G.toMeromorphic F.toMeromorphic hC2 R' hR'0
        (castLt hRG (RatMeromorphicElement.toMeromorphic_radius G).symm)
        (castLt hRF (RatMeromorphicElement.toMeromorphic_radius F).symm)).regular := by
    refine ⟨by
      change (RatMeromorphicElement.shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).toMeromorphic.center =
        (shiftByFunctionalEq a G.toMeromorphic F.toMeromorphic hC2 R' hR'0
          (castLt hRG (RatMeromorphicElement.toMeromorphic_radius G).symm)
          (castLt hRF (RatMeromorphicElement.toMeromorphic_radius F).symm)).center
      rw [RatMeromorphicElement.toMeromorphic_center, RatMeromorphicElement.shiftByFunctionalEq_center,
        shiftByFunctionalEq_center, RatMeromorphicElement.toMeromorphic_center], ?_⟩
    intro n
    rw [RatMeromorphicElement.toMeromorphic_regular, RatAnalyticElement.toAnalytic_coeff,
      RatMeromorphicElement.shiftByFunctionalEq_regular_coeff]
    unfold shiftByFunctionalEq
    rw [MeromorphicElement.mul_regular]
    have hMC := AnalyticElement.mul_coeff G.toMeromorphic.regular (F.toMeromorphic.translateCenter a).regular
      (by
        change G.toMeromorphic.center = (F.toMeromorphic.translateCenter a).center
        rw [MeromorphicElement.translateCenter_center, hC2]
        ring1)
      R' hR'0
      (castLt hRG (RatMeromorphicElement.toMeromorphic_radius G).symm)
      (castLt (castLt hRF (RatMeromorphicElement.toMeromorphic_radius F).symm)
        (MeromorphicElement.translateCenter_radius F.toMeromorphic a).symm) n
    rw [hMC]
    have h1 := prefixSum_ofGaussian (fun j => G.regular.coeff j * F.regular.coeff (n - j)) (n + 1)
    apply eqv_trans h1
    apply prefixSum_congr_lt
    intro j _
    rw [MeromorphicElement.translateCenter_regular, AnalyticElement.translateCenter_coeff,
      RatMeromorphicElement.toMeromorphic_regular, RatMeromorphicElement.toMeromorphic_regular,
      RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff]
    exact ofGaussian_mul (G.regular.coeff j) (F.regular.coeff (n - j))
  intro n
  have hP1 : (RatMeromorphicElement.shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).toMeromorphic.poleOrder =
      G.poleOrder + F.poleOrder := by
    rw [RatMeromorphicElement.toMeromorphic_poleOrder, RatMeromorphicElement.shiftByFunctionalEq_poleOrder]
  have hP2 : (shiftByFunctionalEq a G.toMeromorphic F.toMeromorphic hC2 R' hR'0
      (castLt hRG (RatMeromorphicElement.toMeromorphic_radius G).symm)
      (castLt hRF (RatMeromorphicElement.toMeromorphic_radius F).symm)).poleOrder =
      G.poleOrder + F.poleOrder := by
    rw [shiftByFunctionalEq_poleOrder, RatMeromorphicElement.toMeromorphic_poleOrder,
      RatMeromorphicElement.toMeromorphic_poleOrder]
  cases n with
  | ofNat m =>
      unfold MeromorphicElement.laurentCoeff
      dsimp only
      rw [hP1, hP2]
      exact hRegEqv.2 (m + (G.poleOrder + F.poleOrder))
  | negSucc j =>
      unfold MeromorphicElement.laurentCoeff
      dsimp only
      rw [hP1, hP2]
      cases Nat.lt_or_ge j (G.poleOrder + F.poleOrder) with
      | inl hlt =>
          have hT : ∀ {p : Prop} [Decidable p] {x y : ComplexVal}, p → (if p then x else y) = x := by
            intro p inst x y hp; cases inst with | isTrue _ => rfl | isFalse hn => exact (hn hp).elim
          rw [hT hlt, hT hlt]
          exact hRegEqv.2 (G.poleOrder + F.poleOrder - 1 - j)
      | inr hge =>
          have hF : ∀ {p : Prop} [Decidable p] {x y : ComplexVal}, ¬ p → (if p then x else y) = y := by
            intro p inst x y hn; cases inst with | isTrue hp => exact (hn hp).elim | isFalse _ => rfl
          rw [hF (Nat.not_lt_of_ge hge), hF (Nat.not_lt_of_ge hge)]
          exact eqv_refl zero

end

end Purelib.Calculus.Analytic
