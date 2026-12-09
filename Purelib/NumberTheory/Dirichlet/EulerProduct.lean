module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.Character
public import Purelib.NumberTheory.Dirichlet.Zeta
import Purelib.Algebra.Box
import Purelib.Algebra.Group.Negation
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Range.Nodup
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Remainder
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Dirichlet.ComplexLog
import Purelib.NumberTheory.Dirichlet.EulerBox
import Purelib.NumberTheory.Prime.Basic
import Purelib.NumberTheory.Prime.Factor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Analytic Box-Sieve Euler product and constructive non-vanishing on `Re(s) > 1`

Parallel Tier 2 sibling lifting the Tier 0 Box-Arithmetic Sieve of Eratosthenes
(`EulerBox.coeff_mobiusBox_caret_zetaTrunc`) directly to the full half-plane `Re(s) > 1`
(zero `CCL`, zero `Approximation.*`, zero quotients, zero axioms):

- `eulerProdList`, `eulerProdAntiVal`: exact complex finite Euler product
  `∏_{p ≤ P} (1 - χ(p) · p^{-s})`.
- `boxSievePartialVal`: direct Box-Sieve Dirichlet partial sum using
  `(mobiusBoxUpTo P ∧ zetaTrunc N).coeff [n]`.
- `euler_product_dirichletL`: proves
  `|(∏_{p ≤ P} (1 - χ(p) · p^{-s})) · L(s, χ) - 1| ≤ 2 · C · condBase s.re / 2^K`
  for every `P ≥ (condBase s.re)^K` and every `s` with `1 < s.re`.
- `dirichletL_nonvanishing_re_gt_one` and `riemannZeta_nonvanishing_re_gt_one`: explicit
  positive lower modulus witness `δ > 0` at every point in `Re(s) > 1`.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_one normSq_neg)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

private theorem natCast_rat_nonneg (n : Nat) : (0 : Rational) ≤ ((n : Nat) : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

private theorem ite_eq_left {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hn => exact (hn h).elim

private theorem ite_eq_right {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with
  | isTrue hp => exact (h hp).elim
  | isFalse _ => rfl

private theorem dite_eq_left {p : Prop} [Decidable p] {α : Sort u}
    {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hn => exact (hn h).elim

private theorem dite_eq_right {p : Prop} [Decidable p] {α : Sort u}
    {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by
  cases ‹Decidable p› with
  | isTrue hp => exact (h hp).elim
  | isFalse _ => rfl

private theorem add_sub_cancel_left_eqv (a b : ComplexVal) :
    Eqv (ComplexVal.sub (ComplexVal.add a b) a) b := by
  apply eqv_trans (sub_eqv_add_neg _ _)
  apply eqv_trans (add_comm _ _)
  apply eqv_trans (eqv_symm (add_assoc (ComplexVal.neg a) a b))
  exact eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero a)) (eqv_refl b)) (zero_add b)

/-- Exact complex finite Euler product `∏_{p ∈ ps} (1 - χ(p) · p^{-s})` over a list of primes. -/
public def eulerProdList {q : Nat} (χ : DirichletChar q Canonical) (ps : List Nat) (s : Canonical) :
    ComplexVal :=
  ps.foldl
    (fun acc p =>
      if h : 1 ≤ p then
        ComplexVal.mul acc (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p h (ofGaussian s))))
      else acc)
    ComplexVal.one

/-- Exact complex finite Box-Sieve Euler product `∏_{p ≤ P} (1 - χ(p) · p^{-s})`. -/
public def eulerProdAntiVal {q : Nat} (χ : DirichletChar q Canonical) (P : Nat) (s : Canonical) :
    ComplexVal :=
  eulerProdList χ (primesUpTo P) s

/-- Decidable sieve indicator: `1` if no `p ∈ ps` divides `n`, else `0`. -/
private def sieveInd (ps : List Nat) (n : Nat) : Rational :=
  if ps.all (fun p => decide (¬ p ∣ n)) then 1 else 0

private theorem bool_and_true_ep : ∀ {a b : Bool}, (a && b) = true ↔ a = true ∧ b = true
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨(fun h => by cases h), (fun h => by cases h.2)⟩
  | false, true => ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | false, false => ⟨(fun h => by cases h), (fun h => by cases h.1)⟩

private theorem sieveInd_eq_one_iff (ps : List Nat) (n : Nat) :
    ps.all (fun p => decide (¬ p ∣ n)) = true ↔ ∀ p ∈ ps, ¬ p ∣ n := by
  induction ps with
  | nil =>
      constructor
      · intro _ p hp; cases hp
      · intro _; rfl
  | cons p qs ih =>
      change (decide (¬ p ∣ n) && qs.all (fun r => decide (¬ r ∣ n))) = true ↔ _
      constructor
      · intro h r hr
        rcases bool_and_true_ep.mp h with ⟨hp, hqs⟩
        rcases Data.List.Membership.mem_cons.mp hr with rfl | hrq
        · exact of_decide_eq_true hp
        · exact ih.mp hqs r hrq
      · intro h
        have hp : decide (¬ p ∣ n) = true := decide_eq_true (h p List.mem_cons_self)
        have hqs : qs.all (fun r => decide (¬ r ∣ n)) = true :=
          ih.mpr (fun r hr => h r (List.mem_cons_of_mem p hr))
        rw [hp, hqs]; rfl

private theorem sieveInd_normLe_one (ps : List Nat) (n : Nat) :
    NormLe (ofGaussian ⟨sieveInd ps n, 0⟩) 1 := by
  unfold sieveInd
  cases h : ps.all (fun p => decide (¬ p ∣ n)) with
  | true => exact normLe_one
  | false => exact normLe_mono normLe_zero (by decide +kernel)

/-- Sieved Dirichlet partial sum `∑_{n=1}^N (sieveInd ps n) · χ(n) · n^{-s}`. -/
private def sievedPartial {q : Nat} (χ : DirichletChar q Canonical) (ps : List Nat)
    (N : Nat) (s : Canonical) : ComplexVal :=
  ComplexVal.prefixSum
    (fun j => ComplexVal.mul
      (ComplexVal.mul (ofGaussian ⟨sieveInd ps (j + 1), 0⟩) (ofGaussian (χ.val (j + 1))))
      (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N

/-- Direct Box-Sieve Dirichlet partial sum using `(mobiusBoxUpTo P ∧ zetaTrunc N).coeff [n]`. -/
public def boxSievePartialVal {q : Nat} (χ : DirichletChar q Canonical) (P N : Nat) (s : Canonical) :
    ComplexVal :=
  ComplexVal.prefixSum
    (fun j => ComplexVal.mul
      (ComplexVal.mul
        (ofGaussian
          ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc N)).coeff (Box.ofNat (j + 1)) : Int) : Rational), 0⟩)
        (ofGaussian (χ.val (j + 1))))
      (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N

private theorem sievedPartial_eqv_boxSieve {q : Nat} (χ : DirichletChar q Canonical)
    (P N : Nat) (s : Canonical) :
    Eqv (sievedPartial χ (primesUpTo P) N s) (boxSievePartialVal χ P N s) := by
  unfold sievedPartial boxSievePartialVal
  apply prefixSum_congr_lt
  intro j hj
  have hBox := coeff_mobiusBox_caret_zetaTrunc (P := P) (N := N) (n := j + 1) (Nat.succ_pos j) (by omega0)
  rw [hBox]
  have hEq : sieveInd (primesUpTo P) (j + 1) =
      (((if (primesUpTo P).all (fun p => decide (¬ p ∣ j + 1)) then (1 : Int) else 0) : Int) : Rational) := by
    unfold sieveInd
    cases (primesUpTo P).all (fun p => decide (¬ p ∣ j + 1)) <;> rfl
  rw [hEq]
  exact eqv_refl _

private theorem char_normLe_one {q : Nat} (χ : DirichletChar q Canonical) (n : Nat) :
    NormLe (ofGaussian (χ.val n)) 1 :=
  (normLe_ofGaussian_iff (χ.val n) (by decide +kernel)).mpr (by
    have h1 : (1 : Rational) ^ 2 = 1 := by ring1
    rw [h1]; exact χ.canonical_normSq_le_one n)

/-- Convergent sieved Dirichlet series `∑_{n=1}^∞ (sieveInd ps n) · χ(n) · n^{-s}` on `Re(s) > 1`. -/
private def sievedSeries {q : Nat} (χ : DirichletChar q Canonical) (ps : List Nat) (s : Canonical)
    (hRe : 1 < s.re) : ComplexVal :=
  ComplexVal.ofCauchySeq
    (fun N => sievedPartial χ ps N s)
    (fun eps _ => dirichletCutoff 1 s.re eps)
    (fun eps hEps m n hm hn =>
      dirichlet_cauchy_re_gt_one
        (fun k => ComplexVal.mul (ofGaussian ⟨sieveInd ps k, 0⟩) (ofGaussian (χ.val k)))
        (by decide +kernel)
        (fun k _ => by
          have hM := normLe_mul (sieveInd_normLe_one ps k) (char_normLe_one χ k)
          rwa [_root_.one_mul] at hM) hRe eps hEps m n hm hn)

private theorem eulerProdList_foldl_init {q : Nat} (χ : DirichletChar q Canonical) (s : Canonical)
    (init : ComplexVal) :
    ∀ ps : List Nat,
      Eqv (ps.foldl
        (fun acc p =>
          if h : 1 ≤ p then
            ComplexVal.mul acc (ComplexVal.sub ComplexVal.one
              (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p h (ofGaussian s))))
          else acc) init)
        (ComplexVal.mul init (eulerProdList χ ps s))
  | [] => eqv_symm (mul_one init)
  | p :: ps => by
      unfold eulerProdList
      simp only [List.foldl_cons]
      by_cases h1 : 1 ≤ p
      · rw [dite_eq_left h1, dite_eq_left h1]
        let fac := ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p h1 (ofGaussian s)))
        apply eqv_trans (eulerProdList_foldl_init χ s (ComplexVal.mul init fac) ps)
        apply eqv_trans (mul_assoc init fac _)
        exact mul_congr (eqv_refl init)
          (eqv_symm (eqv_trans (eulerProdList_foldl_init χ s (ComplexVal.mul ComplexVal.one fac) ps)
            (mul_congr (one_mul fac) (eqv_refl _))))
      · rw [dite_eq_right h1, dite_eq_right h1]
        exact eulerProdList_foldl_init χ s init ps

private theorem eulerProdList_cons {q : Nat} (χ : DirichletChar q Canonical) (s : Canonical)
    {p : Nat} (hp : 1 ≤ p) (ps : List Nat) :
    Eqv (eulerProdList χ (p :: ps) s)
      (ComplexVal.mul
        (ComplexVal.sub ComplexVal.one (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p hp (ofGaussian s))))
        (eulerProdList χ ps s)) := by
  unfold eulerProdList
  simp only [List.foldl_cons]
  rw [dite_eq_left hp]
  exact eqv_trans (eulerProdList_foldl_init χ s _ ps) (mul_congr (one_mul _) (eqv_refl _))

private theorem sievedPartial_step_sub {q : Nat} (χ : DirichletChar q Canonical) (s : Canonical)
    {p : Nat} (hp : NumberTheory.Prime p) {qs : List Nat}
    (hqs : ∀ r ∈ qs, NumberTheory.Prime r) (hNotMem : p ∉ qs) :
    ∀ M : Nat,
      Eqv
        (ComplexVal.sub (sievedPartial χ qs (p * M) s) (sievedPartial χ (p :: qs) (p * M) s))
        (ComplexVal.mul
          (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p (Nat.le_trans (by decide) hp.two_le) (ofGaussian s)))
          (sievedPartial χ qs M s))
  | 0 => by
      unfold sievedPartial
      rw [Nat.mul_zero, ComplexVal.prefixSum_zero, ComplexVal.prefixSum_zero]
      exact eqv_trans (sub_zero_eqv ComplexVal.zero) (eqv_symm (mul_zero _))
  | M + 1 => by
      have ih := sievedPartial_step_sub χ s hp hqs hNotMem M
      have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp.two_le
      have hp2 : 2 ≤ p := hp.two_le
      let cP := ComplexVal.mul (ofGaussian (χ.val p)) (natPow p hp1 (ofGaussian s))
      let fQ := fun j => ComplexVal.mul
        (ComplexVal.mul (ofGaussian ⟨sieveInd qs (j + 1), 0⟩) (ofGaussian (χ.val (j + 1))))
        (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))
      let fP := fun j => ComplexVal.mul
        (ComplexVal.mul (ofGaussian ⟨sieveInd (p :: qs) (j + 1), 0⟩) (ofGaussian (χ.val (j + 1))))
        (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))
      have hMulSucc : p * (M + 1) = p * M + p := Nat.mul_succ p M
      have hBlockDiff : Eqv
          (ComplexVal.sub (ComplexVal.prefixSum (fun i => fQ (p * M + i)) p)
            (ComplexVal.prefixSum (fun i => fP (p * M + i)) p))
          (ComplexVal.mul cP (fQ M)) := by
        obtain ⟨pm1, hpm1⟩ : ∃ pm1 : Nat, p = pm1 + 1 := ⟨p - 1, by omega0⟩
        have hSplitQ : ComplexVal.prefixSum (fun i => fQ (p * M + i)) p =
            ComplexVal.add (ComplexVal.prefixSum (fun i => fQ (p * M + i)) pm1) (fQ (p * M + pm1)) :=
          congrArg (ComplexVal.prefixSum (fun i => fQ (p * M + i))) hpm1
        have hSplitP : ComplexVal.prefixSum (fun i => fP (p * M + i)) p =
            ComplexVal.add (ComplexVal.prefixSum (fun i => fP (p * M + i)) pm1) (fP (p * M + pm1)) :=
          congrArg (ComplexVal.prefixSum (fun i => fP (p * M + i))) hpm1
        rw [hSplitQ, hSplitP]
        have hFirstEq : Eqv
            (ComplexVal.prefixSum (fun i => fQ (p * M + i)) pm1)
            (ComplexVal.prefixSum (fun i => fP (p * M + i)) pm1) := by
          apply prefixSum_congr_lt
          intro i hi
          have hNotDvd : ¬ p ∣ (p * M + i + 1) := by
            intro hDvd
            have hMod0 : (p * M + i + 1) % p = 0 := Divisibility.mod_eq_zero_of_dvd hDvd
            have hRem : (p * M + (i + 1)) % p = i + 1 := by
              rw [Remainder.mul_add_mod p M (i + 1), Remainder.mod_eq_of_lt (by omega0)]
            have hIdx : p * M + i + 1 = p * M + (i + 1) := Nat.add_assoc _ _ _
            rw [hIdx, hRem] at hMod0; omega0
          have hInd : sieveInd qs (p * M + i + 1) = sieveInd (p :: qs) (p * M + i + 1) := by
            unfold sieveInd
            change (if qs.all (fun r => decide (¬ r ∣ p * M + i + 1)) then (1 : Rational) else 0) =
              if (decide (¬ p ∣ p * M + i + 1) && qs.all (fun r => decide (¬ r ∣ p * M + i + 1))) then 1 else 0
            rw [decide_eq_true hNotDvd]; rfl
          dsimp only [fQ, fP]; rw [hInd]; exact eqv_refl _
        have hLastIdx : p * M + pm1 + 1 = p * (M + 1) := by
          calc p * M + pm1 + 1 = p * M + (pm1 + 1) := Nat.add_assoc _ _ _
            _ = p * M + p := by rw [← hpm1]
            _ = p * (M + 1) := (Nat.mul_succ p M).symm
        have hLastP0 : Eqv (fP (p * M + pm1)) ComplexVal.zero := by
          dsimp only [fP]
          have hDvd : p ∣ (p * M + pm1 + 1) := ⟨M + 1, hLastIdx⟩
          have hInd0 : sieveInd (p :: qs) (p * M + pm1 + 1) = 0 := by
            unfold sieveInd
            have hF : decide (¬ p ∣ p * M + pm1 + 1) = false := decide_eq_false (fun h => h hDvd)
            change (if (decide (¬ p ∣ p * M + pm1 + 1) && qs.all (fun r => decide (¬ r ∣ p * M + pm1 + 1))) then
              (1 : Rational) else 0) = 0
            rw [hF]; rfl
          have hZ0 : (⟨0, 0⟩ : Canonical) = 0 := by decide +kernel
          rw [hInd0, hZ0]
          exact eqv_trans (mul_congr (zero_mul _) (eqv_refl _)) (zero_mul _)
        have hLastQ : Eqv (fQ (p * M + pm1)) (ComplexVal.mul cP (fQ M)) := by
          dsimp only [fQ, cP]
          have hIndEq : sieveInd qs (p * M + pm1 + 1) = sieveInd qs (M + 1) := by
            rw [hLastIdx]
            unfold sieveInd
            have hEquiv : (∀ r ∈ qs, ¬ r ∣ p * (M + 1)) ↔ (∀ r ∈ qs, ¬ r ∣ M + 1) := by
              constructor
              · intro hAll r hr hDr
                apply hAll r hr
                rcases hDr with ⟨k, hk⟩
                exact ⟨p * k, by
                  rw [hk]
                  calc p * (r * k) = r * (p * k) := by rw [← Nat.mul_assoc, Nat.mul_comm p r, Nat.mul_assoc]⟩
              · intro hAll r hr hDpM
                apply hAll r hr
                have hrP := hqs r hr
                have hNe : r ≠ p := fun hEq => hNotMem (hEq ▸ hr)
                exact Prime.Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hrP
                  (Prime.not_dvd_of_ne hrP hp hNe) hDpM
            by_cases h1 : ∀ r ∈ qs, ¬ r ∣ M + 1
            · rw [(sieveInd_eq_one_iff qs (p * (M + 1))).mpr (hEquiv.mpr h1),
                (sieveInd_eq_one_iff qs (M + 1)).mpr h1]
            · have hF1 : qs.all (fun r => decide (¬ r ∣ M + 1)) = false := by
                cases hb : qs.all (fun r => decide (¬ r ∣ M + 1)) with
                | false => rfl
                | true => exact False.elim (h1 ((sieveInd_eq_one_iff qs (M + 1)).mp hb))
              have hF2 : qs.all (fun r => decide (¬ r ∣ p * (M + 1))) = false := by
                cases hb : qs.all (fun r => decide (¬ r ∣ p * (M + 1))) with
                | false => rfl
                | true => exact False.elim (h1 (hEquiv.mp ((sieveInd_eq_one_iff qs (p * (M + 1))).mp hb)))
              rw [hF1, hF2]
          rw [hIndEq]
          have hChiMul : χ.val (p * M + pm1 + 1) = χ.val p * χ.val (M + 1) := by
            rw [hLastIdx, χ.val_mul p (M + 1)]
          have hPowMul : Eqv (natPow (p * M + pm1 + 1) (Nat.succ_pos _) (ofGaussian s))
              (ComplexVal.mul (natPow p hp1 (ofGaussian s)) (natPow (M + 1) (Nat.succ_pos M) (ofGaussian s))) := by
            have hEqN : natPow (p * M + pm1 + 1) (Nat.succ_pos _) (ofGaussian s) =
                natPow (p * (M + 1)) (Nat.mul_pos hp1 (Nat.succ_pos M)) (ofGaussian s) := by congr 1
            rw [hEqN]; exact natPow_mul hp1 (Nat.succ_pos M) (ofGaussian s)
          rw [hChiMul]
          apply eqv_trans (mul_congr (mul_congr (eqv_refl _) (ofGaussian_mul _ _)) hPowMul)
          set a := ofGaussian ⟨sieveInd qs (M + 1), 0⟩
          set b := ofGaussian (χ.val p)
          set c := ofGaussian (χ.val (M + 1))
          set d := natPow p hp1 (ofGaussian s)
          set e := natPow (M + 1) (Nat.succ_pos M) (ofGaussian s)
          have hL1 : Eqv (ComplexVal.mul a (ComplexVal.mul b c)) (ComplexVal.mul b (ComplexVal.mul a c)) :=
            eqv_trans (eqv_symm (mul_assoc a b c))
              (eqv_trans (mul_congr (mul_comm a b) (eqv_refl c)) (mul_assoc b a c))
          apply eqv_trans (mul_congr hL1 (eqv_refl _))
          apply eqv_trans (mul_assoc b (ComplexVal.mul a c) (ComplexVal.mul d e))
          apply eqv_trans (mul_congr (eqv_refl b) (eqv_trans (eqv_symm (mul_assoc (ComplexVal.mul a c) d e))
            (eqv_trans (mul_congr (mul_comm (ComplexVal.mul a c) d) (eqv_refl e))
              (mul_assoc d (ComplexVal.mul a c) e))))
          exact eqv_symm (mul_assoc b d (ComplexVal.mul (ComplexVal.mul a c) e))
        exact eqv_trans
          (sub_congr (add_congr hFirstEq hLastQ)
            (eqv_trans (add_congr (eqv_refl _) hLastP0) (add_zero _)))
          (add_sub_cancel_left_eqv _ _)
      unfold sievedPartial at ih ⊢
      rw [hMulSucc, ComplexVal.prefixSum_succ]
      apply eqv_trans (sub_congr (prefixSum_append fQ (p * M) p) (prefixSum_append fP (p * M) p))
      have hAddSub : ∀ a b c d : ComplexVal,
          Eqv (ComplexVal.sub (ComplexVal.add a b) (ComplexVal.add c d))
            (ComplexVal.add (ComplexVal.sub a c) (ComplexVal.sub b d)) := by
        intro a b c d
        apply eqv_trans (sub_eqv_add_neg _ _)
        apply eqv_trans (add_congr (eqv_refl _) (neg_add c d))
        apply eqv_trans (add_assoc a b (ComplexVal.add (ComplexVal.neg c) (ComplexVal.neg d)))
        apply eqv_trans (add_congr (eqv_refl a)
          (eqv_trans (eqv_symm (add_assoc b (ComplexVal.neg c) (ComplexVal.neg d)))
          (eqv_trans (add_congr (add_comm b (ComplexVal.neg c)) (eqv_refl _))
            (add_assoc (ComplexVal.neg c) b (ComplexVal.neg d)))))
        apply eqv_trans (eqv_symm (add_assoc a (ComplexVal.neg c) (ComplexVal.add b (ComplexVal.neg d))))
        exact add_congr (eqv_symm (sub_eqv_add_neg a c)) (eqv_symm (sub_eqv_add_neg b d))
      apply eqv_trans (hAddSub _ _ _ _)
      exact eqv_trans (add_congr ih hBlockDiff) (eqv_symm (left_distrib cP _ _))

private theorem eulerFactor_mul_sievedSeries {q : Nat} (χ : DirichletChar q Canonical)
    (s : Canonical) (hRe : 1 < s.re) {p : Nat} (hp : NumberTheory.Prime p)
    {qs : List Nat} (hqs : ∀ r ∈ qs, NumberTheory.Prime r) (hNotMem : p ∉ qs) :
    Eqv
      (ComplexVal.mul
        (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p (Nat.le_trans (by decide) hp.two_le) (ofGaussian s))))
        (sievedSeries χ qs s hRe))
      (sievedSeries χ (p :: qs) s hRe) := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp.two_le
  let cP := ComplexVal.mul (ofGaussian (χ.val p)) (natPow p hp1 (ofGaussian s))
  have hcPNorm : NormLe cP 1 := by
    have hP1 : NormLe (natPow p hp1 (ofGaussian s)) 1 :=
      natPow_normLe_of_re_le p hp1 (Basic.le_trans 0 1 s.re (by decide +kernel) hRe.le)
        (normLe_of_eqv (eqv_symm (natPow_ofNat p hp1 0)) normLe_one)
    have hM := normLe_mul (char_normLe_one χ p) hP1
    rwa [_root_.mul_one] at hM
  have hFacNorm : NormLe (ComplexVal.sub ComplexVal.one cP) 2 := by
    have h := normLe_sub normLe_one hcPNorm
    rwa [show (1 : Rational) + 1 = 2 by decide +kernel] at h
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hDelta : 0 < eps / 8 := Field.div_pos_direct hEps (by decide +kernel)
  let M := dirichletCutoff 1 s.re (eps / 8)
  have hpMgeM : M ≤ p * M := by
    have h1 : 1 * M ≤ p * M := Nat.mul_le_mul_right M hp1
    rwa [Nat.one_mul] at h1
  have hTailS : ∀ k : Nat, M ≤ k →
      NormLe (ComplexVal.sub (sievedSeries χ qs s hRe) (sievedPartial χ qs k s)) (eps / 8) := by
    intro k hk
    exact ofCauchySeq_tail_bound hDelta.le (fun n hn =>
      dirichlet_cauchy_re_gt_one
        (fun i => ComplexVal.mul (ofGaussian ⟨sieveInd qs i, 0⟩) (ofGaussian (χ.val i)))
        (by decide +kernel)
        (fun i _ => by
          have hM := normLe_mul (sieveInd_normLe_one qs i) (char_normLe_one χ i)
          rwa [_root_.one_mul] at hM) hRe (eps / 8) hDelta n k
        (Nat.le_trans hk hn) hk)
  have hTailT : NormLe (ComplexVal.sub (sievedSeries χ (p :: qs) s hRe)
      (sievedPartial χ (p :: qs) (p * M) s)) (eps / 8) :=
    ofCauchySeq_tail_bound hDelta.le (fun n hn =>
      dirichlet_cauchy_re_gt_one
        (fun i => ComplexVal.mul (ofGaussian ⟨sieveInd (p :: qs) i, 0⟩) (ofGaussian (χ.val i)))
        (by decide +kernel)
        (fun i _ => by
          have hM := normLe_mul (sieveInd_normLe_one (p :: qs) i) (char_normLe_one χ i)
          rwa [_root_.one_mul] at hM) hRe (eps / 8) hDelta n (p * M)
        (Nat.le_trans hpMgeM hn) hpMgeM)
  have hDiffS : NormLe (ComplexVal.sub (sievedPartial χ qs (p * M) s) (sievedPartial χ qs M s)) (eps / 8) :=
    dirichlet_cauchy_re_gt_one
      (fun i => ComplexVal.mul (ofGaussian ⟨sieveInd qs i, 0⟩) (ofGaussian (χ.val i)))
      (by decide +kernel)
      (fun i _ => by
        have hM := normLe_mul (sieveInd_normLe_one qs i) (char_normLe_one χ i)
        rwa [_root_.one_mul] at hM) hRe (eps / 8) hDelta (p * M) M hpMgeM (Nat.le_refl M)
  have hPartEq : Eqv
      (ComplexVal.sub (ComplexVal.mul (ComplexVal.sub ComplexVal.one cP) (sievedPartial χ qs (p * M) s))
        (sievedPartial χ (p :: qs) (p * M) s))
      (ComplexVal.neg (ComplexVal.mul cP
        (ComplexVal.sub (sievedPartial χ qs (p * M) s) (sievedPartial χ qs M s)))) := by
    have hRightDistSub : ∀ a b x : ComplexVal,
        Eqv (ComplexVal.mul (ComplexVal.sub a b) x) (ComplexVal.sub (ComplexVal.mul a x) (ComplexVal.mul b x)) :=
      fun a b x => eqv_trans (mul_congr (sub_eqv_add_neg a b) (eqv_refl x))
        (eqv_trans (right_distrib a (ComplexVal.neg b) x)
          (eqv_trans (add_congr (eqv_refl _) (neg_mul b x)) (eqv_symm (sub_eqv_add_neg _ _))))
    have hStep := sievedPartial_step_sub χ s hp hqs hNotMem M
    set SpM := sievedPartial χ qs (p * M) s
    set SM := sievedPartial χ qs M s
    set TpM := sievedPartial χ (p :: qs) (p * M) s
    apply eqv_trans (sub_congr (eqv_trans (hRightDistSub ComplexVal.one cP SpM) (sub_congr (one_mul SpM) (eqv_refl _)))
      (eqv_refl TpM))
    have hSwap : Eqv (ComplexVal.sub (ComplexVal.sub SpM (ComplexVal.mul cP SpM)) TpM)
        (ComplexVal.sub (ComplexVal.sub SpM TpM) (ComplexVal.mul cP SpM)) := by
      apply eqv_trans (sub_eqv_add_neg _ _)
      apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (eqv_refl _))
      apply eqv_trans (add_assoc SpM (ComplexVal.neg (ComplexVal.mul cP SpM)) (ComplexVal.neg TpM))
      apply eqv_trans (add_congr (eqv_refl SpM) (add_comm _ _))
      apply eqv_trans (eqv_symm (add_assoc SpM (ComplexVal.neg TpM) (ComplexVal.neg (ComplexVal.mul cP SpM))))
      exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg SpM TpM)) (eqv_refl _)) (eqv_symm (sub_eqv_add_neg _ _))
    apply eqv_trans hSwap
    apply eqv_trans (sub_congr hStep (eqv_refl _))
    exact eqv_trans (eqv_symm (neg_sub (ComplexVal.mul cP SpM) (ComplexVal.mul cP SM)))
      (neg_congr (eqv_symm (ComplexVal.left_distrib_sub cP SpM SM)))
  have hTerm1 : NormLe (ComplexVal.sub
      (ComplexVal.mul (ComplexVal.sub ComplexVal.one cP) (sievedSeries χ qs s hRe))
      (ComplexVal.mul (ComplexVal.sub ComplexVal.one cP) (sievedPartial χ qs (p * M) s)))
      (2 * (eps / 8)) :=
    normLe_of_eqv (ComplexVal.left_distrib_sub _ _ _) (normLe_mul hFacNorm (hTailS (p * M) hpMgeM))
  have hTerm2 : NormLe (ComplexVal.sub
      (ComplexVal.mul (ComplexVal.sub ComplexVal.one cP) (sievedPartial χ qs (p * M) s))
      (sievedPartial χ (p :: qs) (p * M) s))
      (1 * (eps / 8)) :=
    normLe_of_eqv (eqv_symm hPartEq) (normLe_neg (normLe_mul hcPNorm hDiffS))
  have hTri := normLe_sub_trans hTerm1 (normLe_sub_trans hTerm2 (normLe_sub_symm hTailT))
  refine normLe_mono hTri ?_
  have hSimp : 2 * (eps / 8) + (1 * (eps / 8) + eps / 8) = eps / 2 := by
    apply mul_right_cancel_of_ne (by decide +kernel : (8 : Rational) ≠ 0)
    calc
      (2 * (eps / 8) + (1 * (eps / 8) + eps / 8)) * 8 = 4 * (eps / 8 * 8) := by ring1
      _ = 4 * eps := by rw [div_mul_cancel_of_ne eps 8 (by decide +kernel)]
      _ = (eps / 2 * 2) * 4 := by rw [div_mul_cancel_of_ne eps 2 (by decide +kernel)]; ring1
      _ = eps / 2 * 8 := by ring1
  rw [hSimp]
  apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
  have hD : eps * 2 - eps = eps := by ring1
  exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hEps.le)

private theorem eulerProdList_mul_dirichletL {q : Nat} (χ : DirichletChar q Canonical)
    (s : Canonical) (hRe : 1 < s.re) :
    ∀ ps : List Nat, (∀ p ∈ ps, NumberTheory.Prime p) → ps.Nodup →
      Eqv (ComplexVal.mul (eulerProdList χ ps s) (dirichletL χ s hRe))
        (sievedSeries χ ps s hRe)
  | [], _, _ => by
      apply eqv_trans (one_mul _)
      apply eqv_of_forall_normLe_sub
      intro eps hEps
      have hHalf : 0 < eps / 2 := Field.div_pos_direct hEps (by decide +kernel)
      let K := ratCeilNat (2 * ((condBase s.re : Nat) : Rational) / (eps / 2))
      let N := (condBase s.re) ^ K
      have hT1 : NormLe (ComplexVal.sub (dirichletL χ s hRe) (dirichletLPartialVal χ N s)) (eps / 2) :=
        normLe_mono (dirichletL_tail_bound χ s hRe K N (Nat.le_refl N))
          (div_two_pow_le_eps hHalf (Nat.le_refl K))
      have hT2 : NormLe (ComplexVal.sub (sievedSeries χ [] s hRe) (sievedPartial χ [] N s)) (eps / 2) :=
        ofCauchySeq_tail_bound hHalf.le (fun n hn => by
          have hT := dirichlet_tail_normLe_of_pow
            (fun k => ComplexVal.mul (ofGaussian ⟨sieveInd [] k, 0⟩) (ofGaussian (χ.val k)))
            (by decide +kernel : (0 : Rational) ≤ 1)
            (fun k _ => by
              have hM := normLe_mul (sieveInd_normLe_one [] k) (char_normLe_one χ k)
              rwa [_root_.one_mul] at hM) hRe K (Nat.le_refl N) hn
          have hSimp : 2 * (1 : Rational) * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) =
              2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) := by
            rw [_root_.mul_one]
          rw [hSimp] at hT
          exact normLe_mono hT (div_two_pow_le_eps hHalf (Nat.le_refl K)))
      have hPartEq : Eqv (dirichletLPartialVal χ N s) (sievedPartial χ [] N s) := by
        rw [dirichletLPartialVal_eq]
        unfold sievedPartial
        apply prefixSum_congr
        intro j
        have h1 : sieveInd [] (j + 1) = 1 := rfl
        have hOneC : (⟨1, 0⟩ : Canonical) = 1 := by decide +kernel
        rw [h1, hOneC]
        exact eqv_symm (mul_congr (one_mul _) (eqv_refl _))
      have hTri := normLe_sub_trans hT1
        (normLe_of_eqv (sub_congr (eqv_symm hPartEq) (eqv_refl _)) (normLe_sub_symm hT2))
      have hTwo : eps / 2 + eps / 2 = eps := Data.Rat.Fraction.Field.two_halves eps
      rwa [hTwo] at hTri
  | p :: qs, hPrimes, hNodup => by
      have hp := hPrimes p List.mem_cons_self
      have hqs : ∀ r ∈ qs, NumberTheory.Prime r := fun r hr => hPrimes r (List.mem_cons_of_mem p hr)
      have hNd := List.pairwise_cons.mp hNodup
      have hNotMem : p ∉ qs := fun hm => hNd.1 p hm rfl
      have ih := eulerProdList_mul_dirichletL χ s hRe qs hqs hNd.2
      have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp.two_le
      apply eqv_trans (mul_congr (eulerProdList_cons χ s hp1 qs) (eqv_refl _))
      apply eqv_trans (mul_assoc _ _ _)
      apply eqv_trans (mul_congr (eqv_refl _) ih)
      exact eulerFactor_mul_sievedSeries χ s hRe hp hqs hNotMem

private theorem primesUpTo_nodup_ep (P : Nat) : (primesUpTo P).Nodup := by
  have go : ∀ {xs : List Nat}, xs.Nodup → (xs.filter isPrimeBool).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.Pairwise.nil
    | cons x xs ih =>
        intro h
        rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
        cases hp : isPrimeBool x with
        | true =>
            rw [Data.List.Filter.filter_cons_of_pos hp]
            apply List.pairwise_cons.mpr
            exact ⟨fun y hy => hx y (Data.List.Filter.mem_filter.mp hy).1, ih hxs⟩
        | false =>
            rw [Data.List.Filter.filter_cons_of_neg (by rw [hp]; intro hc; cases hc)]
            exact ih hxs
  exact go (Data.List.Range.Nodup.range_nodup (P + 1))

/-- **Analytic Box-Sieve Euler product theorem on the full half-plane `Re(s) > 1`**:
for every Dirichlet character `χ`, every `s` with `1 < s.re`, and every prime cutoff
`P ≥ (condBase s.re)^K`,
`|(∏_{p ≤ P} (1 - χ(p) p^{-s})) · L(s, χ) - 1| ≤ 2 · condBase s.re / 2^K`. -/
public theorem euler_product_dirichletL {q : Nat} (χ : DirichletChar q Canonical)
    (s : Canonical) (hRe : 1 < s.re) (K P : Nat) (hP : (condBase s.re) ^ K ≤ P) :
    NormLe
      (ComplexVal.sub (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe))
        ComplexVal.one)
      (2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational)) := by
  have hP1 : 1 ≤ P := Nat.le_trans (Nat.pow_pos (by have := condBase_ge_two s.re; omega0)) hP
  have hEqSieve : Eqv (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe))
      (sievedSeries χ (primesUpTo P) s hRe) :=
    eulerProdList_mul_dirichletL χ s hRe (primesUpTo P)
      (fun _ hp => (mem_primesUpTo.mp hp).2) (primesUpTo_nodup_ep P)
  have hAtP : Eqv (sievedPartial χ (primesUpTo P) P s) ComplexVal.one := by
    apply eqv_trans (sievedPartial_eqv_boxSieve χ P P s)
    obtain ⟨Pm1, hPm1⟩ : ∃ Pm1 : Nat, P = Pm1 + 1 := ⟨P - 1, by omega0⟩
    have hFront : Eqv (boxSievePartialVal χ P P s)
        (ComplexVal.add
          (ComplexVal.mul
            (ComplexVal.mul
              (ofGaussian
                ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc P)).coeff (Box.ofNat 1) : Int) : Rational), 0⟩)
              (ofGaussian (χ.val 1)))
            (natPow 1 (Nat.succ_pos 0) (ofGaussian s)))
          (ComplexVal.prefixSum
            (fun i => ComplexVal.mul
              (ComplexVal.mul
                (ofGaussian
                  ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc P)).coeff (Box.ofNat (i + 2)) : Int) : Rational), 0⟩)
                (ofGaussian (χ.val (i + 2))))
              (natPow (i + 2) (Nat.succ_pos _) (ofGaussian s))) Pm1)) := by
      unfold boxSievePartialVal
      have hEqN : ComplexVal.prefixSum
          (fun j => ComplexVal.mul
            (ComplexVal.mul
              (ofGaussian
                ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc P)).coeff (Box.ofNat (j + 1)) : Int) : Rational), 0⟩)
              (ofGaussian (χ.val (j + 1))))
            (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) P =
          ComplexVal.prefixSum
          (fun j => ComplexVal.mul
            (ComplexVal.mul
              (ofGaussian
                ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc P)).coeff (Box.ofNat (j + 1)) : Int) : Rational), 0⟩)
              (ofGaussian (χ.val (j + 1))))
            (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) (Pm1 + 1) :=
        congrArg (ComplexVal.prefixSum _) hPm1
      rw [hEqN]
      exact prefixSum_succ_front _ Pm1
    apply eqv_trans hFront
    have hHead : Eqv
        (ComplexVal.mul
          (ComplexVal.mul
            (ofGaussian
              ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc P)).coeff (Box.ofNat 1) : Int) : Rational), 0⟩)
            (ofGaussian (χ.val 1)))
          (natPow 1 (Nat.succ_pos 0) (ofGaussian s)))
        ComplexVal.one := by
      have hC1 := coeff_mobiusBox_caret_zetaTrunc (P := P) (N := P) (n := 1) (Nat.le_refl 1) hP1
      have hAll1 : (primesUpTo P).all (fun p => decide (¬ p ∣ 1)) = true :=
        all_primesUpTo_not_dvd_iff.mpr (fun _ _ hP' => hP'.not_dvd_one)
      have hOneI : (⟨((1 : Int) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
      rw [hC1, hAll1, ite_eq_left rfl, hOneI, χ.val_one]
      exact eqv_trans (mul_congr (one_mul ComplexVal.one) (natPow_one _)) (one_mul ComplexVal.one)
    have hRest0 : Eqv
        (ComplexVal.prefixSum
          (fun i => ComplexVal.mul
            (ComplexVal.mul
              (ofGaussian
                ⟨(((Box.caret (mobiusBoxUpTo P) (zetaTrunc P)).coeff (Box.ofNat (i + 2)) : Int) : Rational), 0⟩)
              (ofGaussian (χ.val (i + 2))))
            (natPow (i + 2) (Nat.succ_pos _) (ofGaussian s))) Pm1)
        ComplexVal.zero := by
      apply prefixSum_eqv_zero
      intro i hi
      have hCi := coeff_mobiusBox_caret_zetaTrunc (P := P) (N := P) (n := i + 2) (by omega0) (by omega0)
      have hFac := Prime.Factor.compute (i + 2) (by omega0)
      have hNotAll : ¬ ((primesUpTo P).all (fun p => decide (¬ p ∣ i + 2)) = true) := fun hT =>
        all_primesUpTo_not_dvd_iff.mp hT hFac.factor
          (Nat.le_trans (Divisibility.le_of_dvd (by omega0) hFac.factorDivides) (by omega0))
          hFac.factorPrime hFac.factorDivides
      have hZeroI : (⟨((0 : Int) : Rational), 0⟩ : Canonical) = 0 := by decide +kernel
      rw [hCi, ite_eq_right hNotAll, hZeroI]
      exact eqv_trans (mul_congr (zero_mul _) (eqv_refl _)) (zero_mul _)
    exact eqv_trans (add_congr hHead hRest0) (add_zero ComplexVal.one)
  have hBndNN : 0 ≤ 2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) :=
    Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (natCast_rat_nonneg (condBase s.re)))
      (natCast_rat_nonneg (2 ^ K))
  have hTail : NormLe (ComplexVal.sub (sievedSeries χ (primesUpTo P) s hRe)
      (sievedPartial χ (primesUpTo P) P s))
      (2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational)) :=
    ofCauchySeq_tail_bound hBndNN (fun n hn => by
      have hT := dirichlet_tail_normLe_of_pow
        (fun k => ComplexVal.mul (ofGaussian ⟨sieveInd (primesUpTo P) k, 0⟩) (ofGaussian (χ.val k)))
        (by decide +kernel : (0 : Rational) ≤ 1)
        (fun k _ => by
          have hM := normLe_mul (sieveInd_normLe_one (primesUpTo P) k) (char_normLe_one χ k)
          rwa [_root_.one_mul] at hM) hRe K hP hn
      have hSimp : 2 * (1 : Rational) * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) =
          2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) := by
        rw [_root_.mul_one]
      rwa [hSimp] at hT)
  exact normLe_of_eqv (sub_congr (eqv_symm hEqSieve) hAtP) hTail

private theorem eulerProdList_normLe {q : Nat} (χ : DirichletChar q Canonical)
    (s : Canonical) (hRe : 0 ≤ s.re) :
    ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) → NormLe (eulerProdList χ ps s) ((2 : Rational) ^ ps.length)
  | [], _ => by rw [List.length_nil, pow_zero]; exact normLe_one
  | p :: qs, h1 => by
      have hp1 := h1 p List.mem_cons_self
      have hqs1 : ∀ r ∈ qs, 1 ≤ r := fun r hr => h1 r (List.mem_cons_of_mem p hr)
      have hP1 : NormLe (natPow p hp1 (ofGaussian s)) 1 :=
        natPow_normLe_of_re_le p hp1 hRe (normLe_of_eqv (eqv_symm (natPow_ofNat p hp1 0)) normLe_one)
      have hcP : NormLe (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p hp1 (ofGaussian s))) 1 := by
        have hM := normLe_mul (char_normLe_one χ p) hP1
        rwa [_root_.mul_one] at hM
      have hFac : NormLe (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian (χ.val p)) (natPow p hp1 (ofGaussian s)))) 2 := by
        have h := normLe_sub normLe_one hcP
        rwa [show (1 : Rational) + 1 = 2 by decide +kernel] at h
      have hM := normLe_mul hFac (eulerProdList_normLe χ s hRe qs hqs1)
      rw [List.length_cons, pow_succ, _root_.mul_comm ((2 : Rational) ^ qs.length) 2]
      exact normLe_of_eqv (eqv_symm (eulerProdList_cons χ s hp1 qs)) hM

/-- **Constructive non-vanishing of `dirichletL` on the full half-plane `Re(s) > 1`**:
for every Dirichlet character `χ` and every `s` with `1 < s.re`, there exists an explicit positive
rational witness `δ > 0` such that `NormGe (dirichletL χ s hRe) δ`. -/
public theorem dirichletL_nonvanishing_re_gt_one {q : Nat} (χ : DirichletChar q Canonical)
    (s : Canonical) (hRe : 1 < s.re) :
    ∃ δ : Rational, 0 < δ ∧ NormGe (dirichletL χ s hRe) δ := by
  let K := ratCeilNat (2 * ((condBase s.re : Nat) : Rational) / (1 / 2))
  let P := (condBase s.re) ^ K
  have hErrHalf : NormLe
      (ComplexVal.sub (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe)) ComplexVal.one)
      (1 / 2) :=
    normLe_mono (euler_product_dirichletL χ s hRe K P (Nat.le_refl P))
      (div_two_pow_le_eps (by decide +kernel : (0 : Rational) < 1 / 2) (Nat.le_refl K))
  have hProdGe : NormGe (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe)) (1 / 2) := by
    have hNeg := normGe_sub_of_normLe_normGe (normLe_sub_symm hErrHalf) normGe_one
      (by decide +kernel : (1 / 2 : Rational) ≤ 1)
    have hNegEq : Eqv (ComplexVal.sub (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe))) ComplexVal.one)
        (ComplexVal.neg (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe))) := by
      set X := ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe)
      apply eqv_trans (sub_eqv_add_neg _ _)
      apply eqv_trans (add_congr (sub_eqv_add_neg ComplexVal.one X) (eqv_refl _))
      apply eqv_trans (add_assoc ComplexVal.one (ComplexVal.neg X) (ComplexVal.neg ComplexVal.one))
      apply eqv_trans (add_congr (eqv_refl ComplexVal.one)
        (add_comm (ComplexVal.neg X) (ComplexVal.neg ComplexVal.one)))
      apply eqv_trans (eqv_symm (add_assoc ComplexVal.one (ComplexVal.neg ComplexVal.one) (ComplexVal.neg X)))
      exact eqv_trans (add_congr (add_neg_eqv_zero ComplexVal.one) (eqv_refl _)) (zero_add _)
    have hNegGe := normGe_of_eqv hNegEq hNeg
    have hPosGe : NormGe (ComplexVal.mul (eulerProdAntiVal χ P s) (dirichletL χ s hRe)) (1 - 1 / 2) :=
      normGe_of_neg hNegGe
    have hHalfEq : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
    rwa [hHalfEq] at hPosGe
  let U : Rational := (2 : Rational) ^ (primesUpTo P).length
  have hUPos : 0 < U := Arithmetic.pow_pos_direct (by decide +kernel : (0 : Rational) < 2) _
  have hUNorm : NormLe (eulerProdAntiVal χ P s) U :=
    eulerProdList_normLe χ s (Basic.le_trans 0 1 s.re (by decide +kernel) hRe.le)
      (primesUpTo P) (fun _ hp => Nat.le_trans (by decide) (mem_primesUpTo.mp hp).2.two_le)
  have hGe := normGe_of_mul_normGe_normLe (by decide +kernel : (0 : Rational) ≤ 1 / 2) hUPos
    (normGe_of_eqv (mul_comm _ _) hProdGe) hUNorm
  exact ⟨(1 / 2) / U, Field.div_pos_direct (by decide +kernel) hUPos, hGe⟩

/-- **Constructive non-vanishing of the Riemann zeta function on the full half-plane `Re(s) > 1`**:
for every `s` with `1 < s.re`, there exists an explicit positive rational `δ > 0` such that
`NormGe (riemannZeta s hRe) δ`. -/
public theorem riemannZeta_nonvanishing_re_gt_one (s : Canonical) (hRe : 1 < s.re) :
    ∃ δ : Rational, 0 < δ ∧ NormGe (riemannZeta s hRe) δ := by
  rcases dirichletL_nonvanishing_re_gt_one (DirichletChar.trivial (R := Canonical)) s hRe with
    ⟨δ, hδ, hGe⟩
  exact ⟨δ, hδ, normGe_of_eqv (eqv_symm (riemannZeta_eqv_dirichletL_trivial s hRe)) hGe⟩

end Purelib.NumberTheory.Dirichlet
