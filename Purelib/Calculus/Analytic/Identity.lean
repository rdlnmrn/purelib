module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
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
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive identity theorems for analytic elements

Establishes the local and global disk identity theorems for `AnalyticElement`s over Gaussian
rationals: vanishing on any accumulating sequence around the center forces all Taylor coefficients
to vanish, and vanishing on any rational sub-disk `D(w, r) ⊆ D(c, R)` propagates back to `c` along
an explicit finite rational chain of recenterings, forcing `E.AllZero` globally. Deduces uniqueness
of Taylor expansions, overlap agreement characterization, and transitivity of recentering.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_zero normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle (normSq_add_le_sq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne mul_pow_direct)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

namespace AnalyticElement

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem normSq_real_rat (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 := by
  rw [normSq_eq_canonical]
  change q * q + 0 * 0 = q ^ 2
  ring1

private theorem rat_sub_zero_eqv (x : ComplexVal) : Eqv (ComplexVal.sub zero x) (ComplexVal.neg x) :=
  eqv_trans (sub_eqv_add_neg zero x) (zero_add (ComplexVal.neg x))

public section

/-! ### Sub-disk containment and agreement predicates -/

/-- `D(w, r)` sits strictly inside `D(E.center, E.radius)` via an explicit rational center-distance
witness `δ`: `0 ≤ δ`, `0 < r`, `normSq (w - E.center) ≤ δ²`, and `δ + r < E.radius`. -/
@[expose] def SubdiskIn (E : AnalyticElement) (w : Canonical) (δ r : Rational) : Prop :=
  0 ≤ δ ∧ 0 < r ∧ normSq (w - E.center) ≤ δ ^ 2 ∧ δ + r < E.radius

/-- Any `SubdiskIn` witness certifies `δ < E.radius`. -/
theorem SubdiskIn.dist_lt_radius {E : AnalyticElement} {w : Canonical} {δ r : Rational}
    (h : SubdiskIn E w δ r) : δ < E.radius := by
  have h1 := Arithmetic.add_lt_add_left_direct h.2.1 δ
  rw [_root_.add_zero] at h1
  exact h1.trans h.2.2.2

/-- Any `SubdiskIn` witness certifies `r < E.radius - δ`. -/
theorem SubdiskIn.rad_lt_rem {E : AnalyticElement} {w : Canonical} {δ r : Rational}
    (h : SubdiskIn E w δ r) : r < E.radius - δ := by
  have h1 := Arithmetic.sub_lt_sub_right_direct h.2.2.2 δ
  have hEq : δ + r - δ = r := by ring1
  rwa [hEq] at h1

/-- `E` evaluates to `0` along the 1D rational real segment `{w + t : 0 < t ≤ r}`. -/
@[expose] def VanishesOnRealSegment (E : AnalyticElement) (w : Canonical) (r : Rational) : Prop :=
  ∀ (t : Rational), 0 < t → t ≤ r →
    ∀ (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
      (hb : normSq ((w + (⟨t, 0⟩ : Canonical)) - E.center) ≤ ρ ^ 2),
      Eqv (evalG E (w + (⟨t, 0⟩ : Canonical)) ρ hρ0 hρLt hb) zero

/-- Two analytic elements agree along the 1D rational real segment `{w + t : 0 < t ≤ r}`. -/
@[expose] def AgreeOnRealSegment (E1 E2 : AnalyticElement) (w : Canonical) (r : Rational) : Prop :=
  ∀ (t : Rational), 0 < t → t ≤ r →
    ∀ (ρ1 : Rational) (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < E1.radius)
      (hb1 : normSq ((w + (⟨t, 0⟩ : Canonical)) - E1.center) ≤ ρ1 ^ 2)
      (ρ2 : Rational) (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < E2.radius)
      (hb2 : normSq ((w + (⟨t, 0⟩ : Canonical)) - E2.center) ≤ ρ2 ^ 2),
      Eqv (evalG E1 (w + (⟨t, 0⟩ : Canonical)) ρ1 h10 h1Lt hb1)
          (evalG E2 (w + (⟨t, 0⟩ : Canonical)) ρ2 h20 h2Lt hb2)

/-- `E` evaluates to `0` at every Gaussian rational `z` in the closed sub-disk
`normSq (z - w) ≤ r²`, for every valid radius witness `ρ < E.radius`. -/
@[expose] def VanishesOnSubdisk (E : AnalyticElement) (w : Canonical) (r : Rational) : Prop :=
  ∀ (z : Canonical), normSq (z - w) ≤ r ^ 2 →
    ∀ (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
      (hb : normSq (z - E.center) ≤ ρ ^ 2),
      Eqv (evalG E z ρ hρ0 hρLt hb) zero

/-- Two analytic elements agree at every Gaussian rational `z` in the closed sub-disk
`normSq (z - w) ≤ r²`, for all valid radius witnesses in both disks. -/
@[expose] def AgreeOnSubdisk (E1 E2 : AnalyticElement) (w : Canonical) (r : Rational) : Prop :=
  ∀ (z : Canonical), normSq (z - w) ≤ r ^ 2 →
    ∀ (ρ1 : Rational) (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < E1.radius)
      (hb1 : normSq (z - E1.center) ≤ ρ1 ^ 2)
      (ρ2 : Rational) (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < E2.radius)
      (hb2 : normSq (z - E2.center) ≤ ρ2 ^ 2),
      Eqv (evalG E1 z ρ1 h10 h1Lt hb1) (evalG E2 z ρ2 h20 h2Lt hb2)

/-- `AgreeOnSubdisk` is reflexive. -/
theorem agreeOnSubdisk_refl (E : AnalyticElement) (w : Canonical) (r : Rational) :
    AgreeOnSubdisk E E w r := by
  intro z _ ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  rw [evalG_eq_eval, evalG_eq_eval]
  exact eval_congr_point E h10 h1Lt _ h20 h2Lt _ (eqv_refl _)

/-- `AgreeOnSubdisk` is symmetric. -/
theorem agreeOnSubdisk_symm {E1 E2 : AnalyticElement} {w : Canonical} {r : Rational}
    (h : AgreeOnSubdisk E1 E2 w r) : AgreeOnSubdisk E2 E1 w r := by
  intro z hz ρ2 h20 h2Lt hb2 ρ1 h10 h1Lt hb1
  exact eqv_symm (h z hz ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2)

/-- `AgreeOnSubdisk` is transitive whenever the intermediate disk contains `D(w, r)`. -/
theorem agreeOnSubdisk_trans {E1 E2 E3 : AnalyticElement} {w : Canonical} {δ2 r : Rational}
    (hSub2 : SubdiskIn E2 w δ2 r)
    (h12 : AgreeOnSubdisk E1 E2 w r) (h23 : AgreeOnSubdisk E2 E3 w r) :
    AgreeOnSubdisk E1 E3 w r := by
  intro z hz ρ1 h10 h1Lt hb1 ρ3 h30 h3Lt hb3
  have hb2 : normSq (z - E2.center) ≤ (δ2 + r) ^ 2 := by
    have hEq : z - E2.center = (w - E2.center) + (z - w) := by ring1
    rw [hEq]
    exact normSq_add_le_sq hSub2.1 hSub2.2.1.le hSub2.2.2.1 hz
  exact eqv_trans
    (h12 z hz ρ1 h10 h1Lt hb1 (δ2 + r) (rat_add_nonneg hSub2.1 hSub2.2.1.le) hSub2.2.2.2 hb2)
    (h23 z hz (δ2 + r) (rat_add_nonneg hSub2.1 hSub2.2.1.le) hSub2.2.2.2 hb2 ρ3 h30 h3Lt hb3)

/-- Coefficientwise equivalent elements agree on every rational sub-disk. -/
theorem agreeOnSubdisk_of_coeffEqv {E1 E2 : AnalyticElement} (hEq : CoeffEqv E1 E2)
    (w : Canonical) (r : Rational) : AgreeOnSubdisk E1 E2 w r := by
  intro z _ ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  rw [evalG_eq_eval, evalG_eq_eval]
  exact eval_congr_coeff hEq (ofGaussian z) h10 h1Lt _ h20 h2Lt _

/-- Shrinking the sub-disk radius preserves `AgreeOnSubdisk`. -/
theorem agreeOnSubdisk_mono_radius {E1 E2 : AnalyticElement} {w : Canonical} {r1 r2 : Rational}
    (hr1 : 0 ≤ r1) (hle : r1 ≤ r2) (h : AgreeOnSubdisk E1 E2 w r2) :
    AgreeOnSubdisk E1 E2 w r1 := by
  intro z hz
  have hz2 : normSq (z - w) ≤ r2 ^ 2 :=
    Basic.le_trans _ _ _ hz (Arithmetic.pow_le_pow_direct hr1 hle 2)
  exact h z hz2

/-- Evaluating an `AllZero` element at any interior point yields `zero`. -/
theorem eval_zero_of_allZero {E : AnalyticElement} (hZ : E.AllZero)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ) :
    Eqv (eval E z ρ hρ0 hρLt hb) zero := by
  have hEq : CoeffEqv E (const E.center E.radius E.radius_pos zero 0 normLe_zero) :=
    ⟨(const_center E.center E.radius E.radius_pos zero 0 normLe_zero).symm, fun k => by
      cases k with
      | zero => rw [const_coeff_zero]; exact hZ 0
      | succ k => rw [const_coeff_succ]; exact hZ (k + 1)⟩
  have h1 := eval_congr_coeff hEq z hρ0 hρLt hb hρ0
    (castLt hρLt (const_radius E.center E.radius E.radius_pos zero 0 normLe_zero).symm)
    (castCenter hb (const_center E.center E.radius E.radius_pos zero 0 normLe_zero).symm)
  have h2 := eval_const E.center E.radius E.radius_pos zero 0 normLe_zero z ρ hρ0 hρLt hb
  exact eqv_trans h1 h2

/-- An `AllZero` element vanishes on every sub-disk. -/
theorem vanishesOnSubdisk_of_allZero {E : AnalyticElement} (hZ : E.AllZero)
    (w : Canonical) (r : Rational) : VanishesOnSubdisk E w r := by
  intro z _ ρ hρ0 hρLt hb
  rw [evalG_eq_eval]
  exact eval_zero_of_allZero hZ (ofGaussian z) ρ hρ0 hρLt _

/-- `E` and `recenter E c' δ` agree on any sub-disk. -/
theorem agreeOnSubdisk_recenter (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2)
    (w : Canonical) (r : Rational) :
    AgreeOnSubdisk (recenter E c' δ hδ0 hδLt hDist) E w r := by
  intro z _ ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  exact evalG_recenter E c' δ hδ0 hδLt hDist z ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2

/-! ### Local identity theorem (accumulating zeros at the center) -/

/-- **Local Identity Theorem (Sequence Form)**: if `E` vanishes on a sequence `z n` approaching
`E.center` with certified two-sided distance bounds `0 < d n ≤ |z n - c| ≤ ρ n < E.radius` and
bounded eccentricity `ρ n ≤ K * d n`, then all Taylor coefficients of `E` vanish (`E.AllZero`). -/
theorem allZero_of_vanishes_seq (E : AnalyticElement)
    (z : Nat → ComplexVal) (d ρ : Nat → Rational) (K : Rational)
    (hdPos : ∀ n, 0 < d n)
    (hρLt : ∀ n, ρ n < E.radius)
    (hEcc : ∀ n, ρ n ≤ K * d n)
    (hGe : ∀ n, NormGe (ComplexVal.sub (z n) (ofGaussian E.center)) (d n))
    (hLe : ∀ n, NormLe (ComplexVal.sub (z n) (ofGaussian E.center)) (ρ n))
    (hSmall : ∀ eps : Rational, 0 < eps → ∃ n : Nat, ρ n ≤ eps)
    (hZero : ∀ n : Nat, Eqv (eval E (z n) (ρ n) (hLe n).1 (hρLt n) (hLe n)) zero) :
    E.AllZero := by
  have hdLe : ∀ n, d n ≤ ρ n := fun n => le_of_normGe_normLe (hGe n) (hLe n)
  have hK : 0 < K := by
    have hKdPos : 0 < K * d 0 := (hdPos 0).trans_le (Basic.le_trans _ _ _ (hdLe 0) (hEcc 0))
    have hDivPos : 0 < (K * d 0) / d 0 := Field.div_pos_direct hKdPos (hdPos 0)
    have hDivEq : (K * d 0) / d 0 = K := by
      apply mul_right_cancel_of_ne (hdPos 0).ne'
      exact div_mul_cancel_of_ne (K * d 0) (d 0) (hdPos 0).ne'
    rwa [hDivEq] at hDivPos
  -- Strong induction on the coefficient index `m`
  have hStrong : ∀ N : Nat, ∀ m : Nat, m < N → Eqv (E.coeff m) zero := by
    intro N
    induction N with
    | zero => intro _ hm; exact (Nat.not_lt_zero _ hm).elim
    | succ N ih =>
        intro m hm
        by_cases hLt : m < N
        · exact ih m hLt
        · have hmEq : m = N := by omega0
          subst hmEq
          apply eqv_zero_of_forall_normLe
          intro eps hEps
          have hRPos := E.radius_pos
          have h2Pos : (0 : Rational) < 2 := by decide +kernel
          let C : Rational := 2 * E.majorant * K ^ m / E.radius ^ (m + 1)
          have hCNonneg : 0 ≤ C := Field.div_nonneg_direct
            (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct h2Pos.le E.majorant_nonneg)
              (Arithmetic.pow_nonneg_direct hK.le m))
            (Arithmetic.pow_pos_direct hRPos (m + 1)).le
          have hC1Pos : 0 < C + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct hCNonneg (by decide +kernel)
          have hHalfRPos : 0 < E.radius / 2 := Field.div_pos_direct hRPos h2Pos
          have hEpsC1Pos : 0 < eps / (C + 1) := Field.div_pos_direct hEps hC1Pos
          let target : Rational := min (E.radius / 2) (eps / (C + 1))
          have hTargetPos : 0 < target := by
            dsimp only [target]
            cases Basic.le_total (E.radius / 2) (eps / (C + 1)) with
            | inl h => rw [Basic.min_eq_left h]; exact hHalfRPos
            | inr h => rw [Basic.min_eq_right h]; exact hEpsC1Pos
          obtain ⟨n, hn⟩ := hSmall target hTargetPos
          have hρHalf : ρ n ≤ E.radius / 2 := Basic.le_trans _ _ _ hn (Basic.min_le_left _ _)
          have hρEps : ρ n ≤ eps / (C + 1) := Basic.le_trans _ _ _ hn (Basic.min_le_right _ _)
          have hρ0 : 0 ≤ ρ n := Basic.le_trans _ _ _ (hdPos n).le (hdLe n)
          -- `partialSum E (z n) (m + 1) ≈ E.coeff m * (z n - c)^m`
          have hHeadZero : Eqv (partialSum E (z n) m) zero := by
            apply prefixSum_eqv_zero
            intro k hk
            exact eqv_trans (mul_congr (ih k hk) (eqv_refl _)) (zero_mul _)
          have hPartEq : Eqv (partialSum E (z n) (m + 1))
              (ComplexVal.mul (E.coeff m) (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m)) := by
            change Eqv (ComplexVal.add (partialSum E (z n) m)
              (ComplexVal.mul (E.coeff m) (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m))) _
            exact eqv_trans (add_congr hHeadZero (eqv_refl _)) (zero_add _)
          -- Tail bound at `m + 1` gives norm bound on `E.coeff m * (z n - c)^m`
          have hTail := eval_tail_bound E (z n) (ρ n) hρ0 (hρLt n) (hLe n) (m + 1)
          have hProdEqv : Eqv (ComplexVal.neg (ComplexVal.sub
              (eval E (z n) (ρ n) hρ0 (hρLt n) (hLe n)) (partialSum E (z n) (m + 1))))
              (ComplexVal.mul (E.coeff m) (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m)) :=
            eqv_trans (neg_congr (eqv_trans (sub_congr (hZero n) hPartEq) (rat_sub_zero_eqv _)))
              (neg_neg_eqv _)
          have hProdNorm : NormLe
              (ComplexVal.mul (E.coeff m) (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m))
              (E.majorant * (ρ n / E.radius) ^ (m + 1) / (1 - ρ n / E.radius)) :=
            normLe_of_eqv hProdEqv (normLe_neg hTail)
          -- Divide out `(z n - c)^m` using `NormGe (z n - c)^m (d n ^ m)`
          have hPowGe : NormGe (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m) (d n ^ m) :=
            normGe_pow (hGe n) m
          have hDPos : 0 < d n ^ m := Arithmetic.pow_pos_direct (hdPos n) m
          let wInv := ComplexVal.inv (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m)
            (d n ^ m) hDPos hPowGe
          have hInvNorm : NormLe wInv (1 / d n ^ m) := normLe_inv hDPos hPowGe
          have hCoeffEqv : Eqv
              (ComplexVal.mul
                (ComplexVal.mul (E.coeff m) (ComplexVal.pow (ComplexVal.sub (z n) (ofGaussian E.center)) m))
                wInv)
              (E.coeff m) :=
            eqv_trans (mul_assoc _ _ _)
              (eqv_trans (mul_congr (eqv_refl _) (mul_inv_eqv_one hDPos hPowGe)) (mul_one _))
          have hCoeffNorm : NormLe (E.coeff m)
              ((E.majorant * (ρ n / E.radius) ^ (m + 1) / (1 - ρ n / E.radius)) * (1 / d n ^ m)) :=
            normLe_of_eqv hCoeffEqv (normLe_mul hProdNorm hInvNorm)
          -- Bound the rational RHS by `C * ρ n ≤ eps`
          have hqLtHalf : ρ n / E.radius ≤ 1 / 2 := by
            apply (Field.div_le_iff_pos hRPos).mpr
            have hEq : 1 / 2 * E.radius = E.radius / 2 := by
              apply mul_right_cancel_of_ne h2Pos.ne'
              rw [div_mul_cancel_of_ne E.radius 2 h2Pos.ne']
              calc 1 / 2 * E.radius * 2 = (1 / 2 * 2) * E.radius := by ring1
                _ = 1 * E.radius := by rw [div_mul_cancel_of_ne 1 2 h2Pos.ne']
                _ = E.radius := _root_.one_mul _
            rwa [hEq]
          have h1qGeHalf : 1 / 2 ≤ 1 - ρ n / E.radius := by
            have h1 := Arithmetic.sub_le_sub_left_direct hqLtHalf 1
            have hEq : (1 : Rational) - 1 / 2 = 1 / 2 := by
              apply mul_right_cancel_of_ne h2Pos.ne'
              calc ((1 : Rational) - 1 / 2) * 2 = 2 - ((1 : Rational) / 2 * 2) := by ring1
                _ = 2 - 1 := by rw [div_mul_cancel_of_ne (1 : Rational) 2 h2Pos.ne']
                _ = 1 := by ring1
                _ = (1 : Rational) / 2 * 2 := (div_mul_cancel_of_ne (1 : Rational) 2 h2Pos.ne').symm
            rwa [hEq] at h1
          have hHalfPos : (0 : Rational) < 1 / 2 := Field.div_pos_direct (by decide +kernel) h2Pos
          have h1qPos : 0 < 1 - ρ n / E.radius := hHalfPos.trans_le h1qGeHalf
          have hBoundLeC :
              E.majorant * (ρ n / E.radius) ^ (m + 1) / (1 - ρ n / E.radius) * (1 / d n ^ m) ≤
                C * ρ n := by
            have hStep1 : E.majorant * (ρ n / E.radius) ^ (m + 1) / (1 - ρ n / E.radius) ≤
                2 * E.majorant * (ρ n / E.radius) ^ (m + 1) := by
              apply (Field.div_le_iff_pos h1qPos).mpr
              have hNumNonneg : 0 ≤ E.majorant * (ρ n / E.radius) ^ (m + 1) :=
                Arithmetic.mul_nonneg_direct E.majorant_nonneg
                  (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct hρ0 hRPos.le) (m + 1))
              have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct h1qGeHalf
                (Arithmetic.mul_nonneg_direct h2Pos.le hNumNonneg)
              have hL : 2 * (E.majorant * (ρ n / E.radius) ^ (m + 1)) * (1 / 2) =
                  E.majorant * (ρ n / E.radius) ^ (m + 1) := by
                generalize (ρ n / E.radius) ^ (m + 1) = p
                calc 2 * (E.majorant * p) * (1 / 2) = (1 / 2 * 2) * (E.majorant * p) := by ring1
                  _ = 1 * (E.majorant * p) := by rw [div_mul_cancel_of_ne 1 2 h2Pos.ne']
                  _ = E.majorant * p := _root_.one_mul _
              have hR : 2 * (E.majorant * (ρ n / E.radius) ^ (m + 1)) * (1 - ρ n / E.radius) =
                  2 * E.majorant * (ρ n / E.radius) ^ (m + 1) * (1 - ρ n / E.radius) := by
                generalize (ρ n / E.radius) ^ (m + 1) = p; ring1
              rw [hL, hR] at hM
              exact hM
            have hStep2 := Arithmetic.mul_le_mul_of_nonneg_right_direct hStep1
              (Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) hDPos.le)
            have hPowEcc : ρ n ^ m ≤ K ^ m * d n ^ m := by
              rw [← mul_pow_direct]
              exact Arithmetic.pow_le_pow_direct hρ0 (hEcc n) m
            have hStep3 : 2 * E.majorant * (ρ n / E.radius) ^ (m + 1) * (1 / d n ^ m) ≤ C * ρ n := by
              rw [div_pow_rat (ρ n) E.radius hRPos.ne' (m + 1), pow_succ (ρ n) m]
              have hRm1Pos := Arithmetic.pow_pos_direct hRPos (m + 1)
              have hDenPos := Arithmetic.mul_pos_direct hRm1Pos hDPos
              have hLhsMul : 2 * E.majorant * (ρ n ^ m * ρ n / E.radius ^ (m + 1)) * (1 / d n ^ m) *
                  (E.radius ^ (m + 1) * d n ^ m) = 2 * E.majorant * ρ n ^ m * ρ n := by
                have hRm1Ne : E.radius ^ (m + 1) ≠ 0 := hRm1Pos.ne'
                have hDNe : d n ^ m ≠ 0 := hDPos.ne'
                generalize E.radius ^ (m + 1) = r1 at hRm1Ne ⊢
                generalize d n ^ m = dm at hDNe ⊢
                generalize ρ n ^ m = pm
                calc 2 * E.majorant * (pm * ρ n / r1) * (1 / dm) * (r1 * dm)
                    = 2 * E.majorant * (pm * ρ n / r1 * r1) * (1 / dm * dm) := by ring1
                  _ = 2 * E.majorant * (pm * ρ n) * 1 := by
                      rw [div_mul_cancel_of_ne _ r1 hRm1Ne, div_mul_cancel_of_ne 1 dm hDNe]
                  _ = 2 * E.majorant * pm * ρ n := by ring1
              have hRhsMul : C * ρ n * (E.radius ^ (m + 1) * d n ^ m) =
                  2 * E.majorant * (K ^ m * d n ^ m) * ρ n := by
                change (2 * E.majorant * K ^ m / E.radius ^ (m + 1)) * ρ n * (E.radius ^ (m + 1) * d n ^ m) = _
                have hRm1Ne : E.radius ^ (m + 1) ≠ 0 := hRm1Pos.ne'
                generalize E.radius ^ (m + 1) = r1 at hRm1Ne ⊢
                generalize d n ^ m = dm
                generalize K ^ m = km
                calc 2 * E.majorant * km / r1 * ρ n * (r1 * dm)
                    = (2 * E.majorant * km / r1 * r1) * dm * ρ n := by ring1
                  _ = 2 * E.majorant * km * dm * ρ n := by
                      rw [div_mul_cancel_of_ne _ r1 hRm1Ne]
                  _ = 2 * E.majorant * (km * dm) * ρ n := by ring1
              have hMulLe : 2 * E.majorant * ρ n ^ m * ρ n ≤
                  2 * E.majorant * (K ^ m * d n ^ m) * ρ n :=
                Arithmetic.mul_le_mul_of_nonneg_right_direct
                  (Arithmetic.mul_le_mul_of_nonneg_left_direct hPowEcc
                    (Arithmetic.mul_nonneg_direct h2Pos.le E.majorant_nonneg))
                  hρ0
              rw [← hLhsMul, ← hRhsMul] at hMulLe
              have hInvNonneg : 0 ≤ 1 / (E.radius ^ (m + 1) * d n ^ m) :=
                Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) hDenPos.le
              have hDivLe := Arithmetic.mul_le_mul_of_nonneg_right_direct hMulLe hInvNonneg
              have hCancelR : ∀ x : Rational,
                  x * (E.radius ^ (m + 1) * d n ^ m) * (1 / (E.radius ^ (m + 1) * d n ^ m)) = x := fun x => by
                have hDenNe : E.radius ^ (m + 1) * d n ^ m ≠ 0 := hDenPos.ne'
                generalize E.radius ^ (m + 1) * d n ^ m = den at hDenNe ⊢
                calc x * den * (1 / den) = x * (1 / den * den) := by ring1
                  _ = x * 1 := by rw [div_mul_cancel_of_ne 1 den hDenNe]
                  _ = x := _root_.mul_one x
              rwa [hCancelR, hCancelR] at hDivLe
            exact Basic.le_trans _ _ _ hStep2 hStep3
          have hCLeEps : C * ρ n ≤ eps := by
            have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hρEps hCNonneg
            have h2 : C * (eps / (C + 1)) ≤ eps := by
              have hEq : C * (eps / (C + 1)) = eps * (C / (C + 1)) := by
                apply mul_right_cancel_of_ne hC1Pos.ne'
                calc C * (eps / (C + 1)) * (C + 1) = C * (eps / (C + 1) * (C + 1)) := by ring1
                  _ = C * eps := by rw [div_mul_cancel_of_ne eps (C + 1) hC1Pos.ne']
                  _ = eps * (C / (C + 1) * (C + 1)) := by
                      rw [div_mul_cancel_of_ne C (C + 1) hC1Pos.ne']; ring1
                  _ = eps * (C / (C + 1)) * (C + 1) := by ring1
              rw [hEq]
              have hFrac : C / (C + 1) ≤ 1 := by
                apply (Field.div_le_iff_pos hC1Pos).mpr
                rw [_root_.one_mul]
                have h := Arithmetic.add_le_add_direct (Basic.le_refl C) (by decide +kernel : (0 : Rational) ≤ 1)
                rwa [_root_.add_zero] at h
              have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hFrac hEps.le
              rwa [_root_.mul_one] at hM
            exact Basic.le_trans _ _ _ h1 h2
          exact normLe_mono hCoeffNorm (Basic.le_trans _ _ _ hBoundLeC hCLeEps)
  intro m
  exact hStrong (m + 1) m (Nat.lt_succ_self m)

/-- **Local Identity Theorem (1D Real Segment at Center)**: if `E` vanishes on any positive
rational real segment `{E.center + t : 0 < t ≤ r}` with `0 < r < E.radius`, then `E.AllZero`. -/
theorem allZero_of_vanishesOnRealSegment_at_center (E : AnalyticElement) (r : Rational)
    (hr0 : 0 < r) (hrLt : r < E.radius) (hV : VanishesOnRealSegment E E.center r) :
    E.AllZero := by
  let step : Nat → Rational := fun n => r / ((n + 1 : Nat) : Rational)
  let pt : Nat → Canonical := fun n => E.center + ⟨step n, 0⟩
  have hStepPos : ∀ n, 0 < step n := fun n =>
    Field.div_pos_direct hr0 (natCast_pos_direct (Nat.succ_pos n))
  have hStepLe : ∀ n, step n ≤ r := fun n => by
    have hnPos : (0 : Rational) < ((n + 1 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos n)
    have hnGe1 : (1 : Rational) ≤ ((n + 1 : Nat) : Rational) := by
      have h := natCast_le_direct (Nat.succ_le_succ (Nat.zero_le n))
      rwa [Nat.cast_one] at h
    apply (Field.div_le_iff_pos hnPos).mpr
    have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hnGe1 hr0.le
    rwa [_root_.mul_one] at hM
  have hDiff : ∀ n, pt n - E.center = ⟨step n, 0⟩ := fun n => by
    show E.center + ⟨step n, 0⟩ - E.center = ⟨step n, 0⟩; ring1
  apply allZero_of_vanishes_seq E (fun n => ofGaussian (pt n)) step step 1
    hStepPos
    (fun n => (hStepLe n).trans_lt hrLt)
    (fun n => by rw [_root_.one_mul])
    (fun n => by
      apply normGe_of_eqv (ofGaussian_sub (pt n) E.center)
      apply (normGe_ofGaussian_iff _ (hStepPos n).le).mpr
      rw [hDiff n, normSq_real_rat])
    (fun n => by
      apply normLe_of_eqv (ofGaussian_sub (pt n) E.center)
      apply (normLe_ofGaussian_iff _ (hStepPos n).le).mpr
      rw [hDiff n, normSq_real_rat])
    (fun eps hEps => by
      refine ⟨ratCeilNat (r / eps), ?_⟩
      have hnPos : (0 : Rational) < ((ratCeilNat (r / eps) + 1 : Nat) : Rational) :=
        natCast_pos_direct (Nat.succ_pos _)
      apply (Field.div_le_iff_pos hnPos).mpr
      have hCeil : r / eps ≤ (ratCeilNat (r / eps) : Rational) := le_ratCeilNat (r / eps)
      have hCeil1 : r / eps ≤ ((ratCeilNat (r / eps) + 1 : Nat) : Rational) := by
        have hSucc : (ratCeilNat (r / eps) : Rational) ≤ ((ratCeilNat (r / eps) + 1 : Nat) : Rational) :=
          natCast_le_direct (Nat.le_succ _)
        exact Basic.le_trans _ _ _ hCeil hSucc
      have hR := (Field.div_le_iff_pos hEps).mp hCeil1
      rwa [_root_.mul_comm] at hR)
    (fun n => by
      have hNormStep : normSq (pt n - E.center) ≤ step n ^ 2 := by
        rw [hDiff n, normSq_real_rat]
      have hZ := hV (step n) (hStepPos n) (hStepLe n) (step n) (hStepPos n).le ((hStepLe n).trans_lt hrLt) hNormStep
      rw [evalG_eq_eval] at hZ
      exact eqv_trans (eval_congr_point E (hStepPos n).le ((hStepLe n).trans_lt hrLt) _
        (hStepPos n).le ((hStepLe n).trans_lt hrLt) _ (eqv_refl _)) hZ)

/-- **Local Identity Theorem (Sub-disk at Center)**: if `E` vanishes on any positive rational
sub-disk `D(E.center, r)` with `0 < r < E.radius`, then `E.AllZero`. -/
theorem allZero_of_vanishes_at_center (E : AnalyticElement) (r : Rational)
    (hr0 : 0 < r) (hrLt : r < E.radius) (hV : VanishesOnSubdisk E E.center r) :
    E.AllZero := by
  apply allZero_of_vanishesOnRealSegment_at_center E r hr0 hrLt
  intro t ht0 htr ρ hρ0 hρLt hb
  have hNorm : normSq ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ≤ r ^ 2 := by
    have hDiff : E.center + (⟨t, 0⟩ : Canonical) - E.center = (⟨t, 0⟩ : Canonical) := by ring1
    rw [hDiff, normSq_real_rat]
    exact Arithmetic.pow_le_pow_direct ht0.le htr 2
  exact hV (E.center + (⟨t, 0⟩ : Canonical)) hNorm ρ hρ0 hρLt hb

/-! ### Global disk identity theorem (propagation along a rational recentering chain) -/

/-- **Global 1D Real-Segment Identity Theorem**: if `E` vanishes on any rational real segment
`{w + t : 0 < t ≤ r}` strictly inside `D(E.center, E.radius)` (`SubdiskIn E w δ r`), then all
Taylor coefficients of `E` vanish (`E.AllZero`). -/
theorem allZero_of_vanishesOnRealSegment (E : AnalyticElement) (w : Canonical) (δ r : Rational)
    (hSub : SubdiskIn E w δ r) (hV : VanishesOnRealSegment E w r) :
    E.AllZero := by
  have hδ0 : 0 ≤ δ := hSub.1
  have hr0 : 0 < r := hSub.2.1
  have hDistW : normSq (w - E.center) ≤ δ ^ 2 := hSub.2.2.1
  have hδrLt : δ + r < E.radius := hSub.2.2.2
  have hδLt : δ < E.radius := by
    have h1 : δ < δ + r := by
      have h := Arithmetic.add_lt_add_left_direct hr0 δ
      rwa [_root_.add_zero] at h
    exact h1.trans hδrLt
  have hRemPos : 0 < E.radius - δ := Arithmetic.sub_pos_direct hδLt
  have hrLtRem : r < E.radius - δ := by
    have h1 := Arithmetic.sub_lt_sub_right_direct hδrLt δ
    have hEq : δ + r - δ = r := by ring1
    rwa [hEq] at h1
  -- Walk along the rational segment `p j = w + (j / K) * (c - w)` from `w` to `c`
  let K : Nat := ratCeilNat (2 * δ / (E.radius - δ))
  have hKPos : (0 : Rational) < (K : Rational) := natCast_pos_direct (Nat.succ_pos _)
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have h4Pos : (0 : Rational) < 4 := by decide +kernel
  let step : Rational := δ / (K : Rational)
  have hStep0 : 0 ≤ step := Field.div_nonneg_direct hδ0 hKPos.le
  have hStepHalf : step ≤ (E.radius - δ) / 2 := by
    have hCeil : 2 * δ / (E.radius - δ) ≤ (K : Rational) := le_ratCeilNat _
    have hMul := (Field.div_le_iff_pos hRemPos).mp hCeil
    apply (Field.div_le_iff_pos hKPos).mpr
    have hEq : (E.radius - δ) / 2 * (K : Rational) = (K : Rational) * (E.radius - δ) / 2 := by
      apply mul_right_cancel_of_ne h2Pos.ne'
      rw [div_mul_cancel_of_ne _ 2 h2Pos.ne']
      calc (E.radius - δ) / 2 * (K : Rational) * 2 = ((E.radius - δ) / 2 * 2) * (K : Rational) := by ring1
        _ = (E.radius - δ) * (K : Rational) := by rw [div_mul_cancel_of_ne _ 2 h2Pos.ne']
        _ = (K : Rational) * (E.radius - δ) := by ring1
    rw [hEq]
    apply (Field.le_div_iff_pos h2Pos).mpr
    rw [_root_.mul_comm]
    exact hMul
  have hStepLt : step < E.radius - δ := by
    have hHalfLt : (E.radius - δ) / 2 < E.radius - δ := by
      apply (Field.div_lt_iff_pos h2Pos).mpr
      have hDiff : (E.radius - δ) * 2 - (E.radius - δ) = E.radius - δ := by ring1
      exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hRemPos)
    exact hStepHalf.trans_lt hHalfLt
  let p : Nat → Canonical := fun j =>
    w + ⟨(j : Rational) / (K : Rational), 0⟩ * (E.center - w)
  have hpDist : ∀ j : Nat, j ≤ K → normSq (p j - E.center) ≤ δ ^ 2 := by
    intro j hj
    have hFrac0 : 0 ≤ (j : Rational) / (K : Rational) :=
      Field.div_nonneg_direct (by have h := natCast_le_direct (Nat.zero_le j); rwa [Nat.cast_zero] at h) hKPos.le
    have hFrac1 : (j : Rational) / (K : Rational) ≤ 1 := by
      apply (Field.div_le_iff_pos hKPos).mpr
      rw [_root_.one_mul]
      exact natCast_le_direct hj
    have h1Sub0 : 0 ≤ 1 - (j : Rational) / (K : Rational) := Arithmetic.sub_nonneg_direct hFrac1
    have h1Sub1 : 1 - (j : Rational) / (K : Rational) ≤ 1 := by
      have hDiff : 1 - (1 - (j : Rational) / (K : Rational)) = (j : Rational) / (K : Rational) := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸ hFrac0)
    have hEq : p j - E.center = ⟨1 - (j : Rational) / (K : Rational), 0⟩ * (w - E.center) := by
      show w + ⟨(j : Rational) / (K : Rational), 0⟩ * (E.center - w) - E.center = _
      have hOne : (1 : Canonical) = ⟨1, 0⟩ := rfl
      have hSubG : (⟨1, 0⟩ : Canonical) - ⟨(j : Rational) / (K : Rational), 0⟩ =
          ⟨1 - (j : Rational) / (K : Rational), 0⟩ := by
        apply Purelib.Data.Gaussian.Basic.ext
        · rfl
        · change (0 : Rational) - 0 = 0; ring1
      rw [← hSubG, ← hOne]
      ring1
    rw [hEq, normSq_mul, normSq_real_rat]
    have hSq1 : (1 - (j : Rational) / (K : Rational)) ^ 2 ≤ 1 := by
      have h := Arithmetic.pow_le_pow_direct h1Sub0 h1Sub1 2
      have h1 : (1 : Rational) ^ 2 = 1 := by ring1
      rwa [h1] at h
    have hM := Arithmetic.mul_le_mul_direct hSq1 hDistW (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _)
      (by decide +kernel)
    rwa [_root_.one_mul] at hM
  -- Inductive propagation: `(recenter E (p j) δ ...).AllZero` for all `j ≤ K`
  have hStepProp : ∀ j : Nat, (hj : j ≤ K) →
      (recenter E (p j) δ hδ0 hδLt (hpDist j hj)).AllZero := by
    intro j
    induction j with
    | zero =>
        intro hj
        have hp0 : p 0 = w := by
          show w + ⟨((0 : Nat) : Rational) / (K : Rational), 0⟩ * (E.center - w) = w
          rw [Nat.cast_zero, Purelib.Data.Rat.Fraction.Field.zero_div_direct]
          change w + 0 * (E.center - w) = w
          ring1
        apply allZero_of_vanishesOnRealSegment_at_center (recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj)) r hr0
          (castLt hrLtRem (recenter_radius _ _ _ _ _ _).symm)
        intro t ht0 htr ρ hρ0 hρLt hb
        have hCenterEq : (recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj)).center = w := by
          rw [recenter_center, hp0]
        have hzw : normSq ((w + (⟨t, 0⟩ : Canonical)) - w) ≤ r ^ 2 := by
          have hDiff : w + (⟨t, 0⟩ : Canonical) - w = (⟨t, 0⟩ : Canonical) := by ring1
          rw [hDiff, normSq_real_rat]
          exact Arithmetic.pow_le_pow_direct ht0.le htr 2
        have hbE : normSq ((w + (⟨t, 0⟩ : Canonical)) - E.center) ≤ (δ + r) ^ 2 := by
          have hEq2 : (w + (⟨t, 0⟩ : Canonical)) - E.center =
              (w - E.center) + ((w + (⟨t, 0⟩ : Canonical)) - w) := by ring1
          rw [hEq2]
          exact normSq_add_le_sq hδ0 hr0.le hDistW hzw
        have hbW : normSq ((w + (⟨t, 0⟩ : Canonical)) -
            (recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj)).center) ≤ ρ ^ 2 := by
          have h1 := hb
          rw [hCenterEq] at h1
          rw [hCenterEq]
          exact h1
        have hRec := evalG_recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj) (w + (⟨t, 0⟩ : Canonical)) ρ hρ0 hρLt
          hbW (δ + r) (rat_add_nonneg hδ0 hr0.le) hδrLt hbE
        have hCon : Eqv (evalG (recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj))
            ((recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj)).center + (⟨t, 0⟩ : Canonical)) ρ hρ0 hρLt hb)
            (evalG (recenter E (p 0) δ hδ0 hδLt (hpDist 0 hj))
              (w + (⟨t, 0⟩ : Canonical)) ρ hρ0 hρLt hbW) := by
          rw [evalG_eq_eval, evalG_eq_eval]
          exact eval_congr_point _ hρ0 hρLt _ hρ0 hρLt _ (by rw [hCenterEq]; exact eqv_refl _)
        exact eqv_trans (eqv_trans hCon hRec) (hV t ht0 htr (δ + r) (rat_add_nonneg hδ0 hr0.le) hδrLt hbE)
    | succ j ih =>
        intro hj
        have hjPrev : j ≤ K := Nat.le_of_succ_le hj
        let Ej := recenter E (p j) δ hδ0 hδLt (hpDist j hjPrev)
        let Ej1 := recenter E (p (j + 1)) δ hδ0 hδLt (hpDist (j + 1) hj)
        have hEjZero : Ej.AllZero := ih hjPrev
        -- Distance `|p (j + 1) - p j| ≤ step`
        have hStepDist : normSq (p (j + 1) - Ej.center) ≤ step ^ 2 := by
          rw [recenter_center]
          have hDiff : p (j + 1) - p j = ⟨1 / (K : Rational), 0⟩ * (E.center - w) := by
            show w + ⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ * (E.center - w) -
              (w + ⟨(j : Rational) / (K : Rational), 0⟩ * (E.center - w)) = _
            have hFracDiff : ((j + 1 : Nat) : Rational) / (K : Rational) - (j : Rational) / (K : Rational) =
                1 / (K : Rational) := by
              apply mul_right_cancel_of_ne hKPos.ne'
              rw [NatCast.add, Nat.cast_one]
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
            calc w + ⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ * (E.center - w) -
                  (w + ⟨(j : Rational) / (K : Rational), 0⟩ * (E.center - w))
                = (⟨((j + 1 : Nat) : Rational) / (K : Rational), 0⟩ -
                    ⟨(j : Rational) / (K : Rational), 0⟩) * (E.center - w) := by ring1
              _ = ⟨1 / (K : Rational), 0⟩ * (E.center - w) := by rw [hSubG]
          rw [hDiff, normSq_mul, normSq_real_rat]
          have hDistNeg : normSq (E.center - w) ≤ δ ^ 2 := by
            have hNeg : E.center - w = -(w - E.center) := by ring1
            rw [hNeg, Purelib.Data.Gaussian.Norm.Basic.normSq_neg]
            exact hDistW
          have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hDistNeg
            (Arithmetic.sq_nonneg_direct (1 / (K : Rational)))
          have hEq : (1 / (K : Rational)) ^ 2 * δ ^ 2 = step ^ 2 := by
            rw [← mul_pow_direct]
            have hS : 1 / (K : Rational) * δ = step := by
              apply mul_right_cancel_of_ne hKPos.ne'
              rw [div_mul_cancel_of_ne δ _ hKPos.ne']
              calc 1 / (K : Rational) * δ * (K : Rational) = (1 / (K : Rational) * (K : Rational)) * δ := by ring1
                _ = 1 * δ := by rw [div_mul_cancel_of_ne 1 _ hKPos.ne']
                _ = δ := _root_.one_mul δ
            rw [hS]
          rwa [hEq] at hM
        -- Recenter `Ej` at `p (j + 1)`; it is `AllZero` and has radius `(R - δ) - step ≥ (R - δ) / 2 > (R - δ) / 4`
        let Fj := recenter Ej (p (j + 1)) step hStep0
          (castLt hStepLt (recenter_radius E (p j) δ hδ0 hδLt (hpDist j hjPrev)).symm) hStepDist
        have hFjZero : Fj.AllZero := recenter_allZero Ej hEjZero (p (j + 1)) step hStep0 _ hStepDist
        let rSmall : Rational := (E.radius - δ) / 4
        have hrSmallPos : 0 < rSmall := Field.div_pos_direct hRemPos h4Pos
        have hrSmallLtFj : rSmall < Fj.radius := by
          rw [recenter_radius, recenter_radius]
          have h1 : (E.radius - δ) / 2 ≤ E.radius - δ - step := by
            have hSub := Arithmetic.sub_le_sub_left_direct hStepHalf (E.radius - δ)
            have hEq : E.radius - δ - (E.radius - δ) / 2 = (E.radius - δ) / 2 := by
              apply mul_right_cancel_of_ne h2Pos.ne'
              calc (E.radius - δ - (E.radius - δ) / 2) * 2
                  = 2 * (E.radius - δ) - ((E.radius - δ) / 2 * 2) := by ring1
                _ = 2 * (E.radius - δ) - (E.radius - δ) := by rw [div_mul_cancel_of_ne _ 2 h2Pos.ne']
                _ = E.radius - δ := by ring1
                _ = (E.radius - δ) / 2 * 2 := (div_mul_cancel_of_ne _ 2 h2Pos.ne').symm
            rwa [hEq] at hSub
          have hQtrLtHalf : rSmall < (E.radius - δ) / 2 := by
            apply (Field.div_lt_iff_pos h4Pos).mpr
            have hEq : (E.radius - δ) / 2 * 4 = 2 * (E.radius - δ) := by
              calc (E.radius - δ) / 2 * 4 = 2 * ((E.radius - δ) / 2 * 2) := by ring1
                _ = 2 * (E.radius - δ) := by rw [div_mul_cancel_of_ne _ 2 h2Pos.ne']
            rw [hEq]
            have hDiff : 2 * (E.radius - δ) - (E.radius - δ) = E.radius - δ := by ring1
            exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hRemPos)
          exact hQtrLtHalf.trans_le h1
        have hrSmallLtEj1 : rSmall < Ej1.radius := by
          rw [recenter_radius]
          apply (Field.div_lt_iff_pos h4Pos).mpr
          have hDiff : (E.radius - δ) * 4 - (E.radius - δ) = 3 * (E.radius - δ) := by ring1
          exact Arithmetic.lt_of_sub_pos_direct
            (hDiff.symm ▸ Arithmetic.mul_pos_direct (by decide +kernel) hRemPos)
        apply allZero_of_vanishes_at_center Ej1 rSmall hrSmallPos hrSmallLtEj1
        intro z hz ρ hρ0 hρLt hb
        have hzCenter : normSq (z - p (j + 1)) ≤ rSmall ^ 2 := by
          rwa [recenter_center] at hz
        have hzFj : normSq (z - Fj.center) ≤ rSmall ^ 2 := by
          rw [recenter_center]; exact hzCenter
        have hzEj : normSq (z - Ej.center) ≤ (rSmall + step) ^ 2 := by
          have hEq : z - Ej.center = (z - p (j + 1)) + (p (j + 1) - Ej.center) := by ring1
          rw [hEq]
          exact normSq_add_le_sq hrSmallPos.le hStep0 hzCenter hStepDist
        have hRsStepLtEj : rSmall + step < Ej.radius := by
          rw [recenter_radius]
          have hSumLe : rSmall + step ≤ 3 * (E.radius - δ) / 4 := by
            have hHalfEq : (E.radius - δ) / 2 = 2 * (E.radius - δ) / 4 := by
              apply mul_right_cancel_of_ne h4Pos.ne'
              rw [div_mul_cancel_of_ne _ 4 h4Pos.ne']
              calc (E.radius - δ) / 2 * 4 = 2 * ((E.radius - δ) / 2 * 2) := by ring1
                _ = 2 * (E.radius - δ) := by rw [div_mul_cancel_of_ne _ 2 h2Pos.ne']
            have hSum := Arithmetic.add_le_add_direct (Basic.le_refl rSmall) hStepHalf
            have hRhs : rSmall + (E.radius - δ) / 2 = 3 * (E.radius - δ) / 4 := by
              apply mul_right_cancel_of_ne h4Pos.ne'
              rw [div_mul_cancel_of_ne _ 4 h4Pos.ne']
              calc ((E.radius - δ) / 4 + (E.radius - δ) / 2) * 4
                  = ((E.radius - δ) / 4 * 4) + 2 * ((E.radius - δ) / 2 * 2) := by ring1
                _ = (E.radius - δ) + 2 * (E.radius - δ) := by
                    rw [div_mul_cancel_of_ne _ 4 h4Pos.ne', div_mul_cancel_of_ne _ 2 h2Pos.ne']
                _ = 3 * (E.radius - δ) := by ring1
            rwa [hRhs] at hSum
          have h34Lt : 3 * (E.radius - δ) / 4 < E.radius - δ := by
            apply (Field.div_lt_iff_pos h4Pos).mpr
            have hDiff : (E.radius - δ) * 4 - 3 * (E.radius - δ) = E.radius - δ := by ring1
            exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hRemPos)
          exact hSumLe.trans_lt h34Lt
        have hzE : normSq (z - E.center) ≤ (rSmall + δ) ^ 2 := by
          have hEq : z - E.center = (z - p (j + 1)) + (p (j + 1) - E.center) := by ring1
          rw [hEq]
          exact normSq_add_le_sq hrSmallPos.le hδ0 hzCenter (hpDist (j + 1) hj)
        have hRsDeltaLtE : rSmall + δ < E.radius := by
          have h1 := Arithmetic.add_lt_add_right_direct
            (castLt hrSmallLtEj1 (recenter_radius _ _ _ _ _ _)) δ
          have hEq : E.radius - δ + δ = E.radius := by ring1
          rwa [hEq] at h1
        -- `evalG Ej1 z ≈ evalG E z ≈ evalG Ej z ≈ evalG Fj z ≈ zero`
        have h1 := evalG_recenter E (p (j + 1)) δ hδ0 hδLt (hpDist (j + 1) hj) z ρ hρ0 hρLt hb
          (rSmall + δ) (rat_add_nonneg hrSmallPos.le hδ0) hRsDeltaLtE hzE
        have h2 := eqv_symm (evalG_recenter E (p j) δ hδ0 hδLt (hpDist j hjPrev) z
          (rSmall + step) (rat_add_nonneg hrSmallPos.le hStep0) hRsStepLtEj hzEj
          (rSmall + δ) (rat_add_nonneg hrSmallPos.le hδ0) hRsDeltaLtE hzE)
        have h3 := eqv_symm (evalG_recenter Ej (p (j + 1)) step hStep0 _ hStepDist z
          rSmall hrSmallPos.le hrSmallLtFj hzFj
          (rSmall + step) (rat_add_nonneg hrSmallPos.le hStep0) hRsStepLtEj hzEj)
        have h4 := vanishesOnSubdisk_of_allZero hFjZero (p (j + 1)) rSmall z hzCenter
          rSmall hrSmallPos.le hrSmallLtFj hzFj
        exact eqv_trans h1 (eqv_trans h2 (eqv_trans h3 h4))
  -- Step 3: At `j = K`, `p K = E.center`, so `EK` vanishes on `D(E.center, (R - δ) / 2)`, hence `E` does!
  have hpK : p K = E.center := by
    show w + ⟨(K : Rational) / (K : Rational), 0⟩ * (E.center - w) = E.center
    have hDivSelf : (K : Rational) / (K : Rational) = 1 := by
      apply mul_right_cancel_of_ne hKPos.ne'
      rw [div_mul_cancel_of_ne _ _ hKPos.ne', _root_.one_mul]
    rw [hDivSelf]
    change w + 1 * (E.center - w) = E.center
    ring1
  let EK := recenter E (p K) δ hδ0 hδLt (hpDist K (Nat.le_refl K))
  have hEKZero : EK.AllZero := hStepProp K (Nat.le_refl K)
  let rFinal : Rational := (E.radius - δ) / 2
  have hrFinalPos : 0 < rFinal := Field.div_pos_direct hRemPos h2Pos
  have hrFinalLtEK : rFinal < EK.radius := by
    rw [recenter_radius]
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have hDiff : (E.radius - δ) * 2 - (E.radius - δ) = E.radius - δ := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hRemPos)
  have hrFinalLtE : rFinal < E.radius := by
    have h1 : E.radius - δ ≤ E.radius := by
      have hDiff : E.radius - (E.radius - δ) = δ := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸ hδ0)
    exact (castLt hrFinalLtEK (recenter_radius _ _ _ _ _ _)).trans_le h1
  apply allZero_of_vanishes_at_center E rFinal hrFinalPos hrFinalLtE
  intro z hz ρ hρ0 hρLt hb
  have hzEK : normSq (z - EK.center) ≤ rFinal ^ 2 := by
    rw [recenter_center, hpK]; exact hz
  have h1 := eqv_symm (evalG_recenter E (p K) δ hδ0 hδLt (hpDist K (Nat.le_refl K)) z
    rFinal hrFinalPos.le hrFinalLtEK hzEK ρ hρ0 hρLt hb)
  have h2 := vanishesOnSubdisk_of_allZero hEKZero E.center rFinal z hz rFinal hrFinalPos.le hrFinalLtEK hzEK
  exact eqv_trans h1 h2

/-- **Global Disk Identity Theorem**: if `E` vanishes on any rational sub-disk
`D(w, r)` strictly inside `D(E.center, E.radius)` (`SubdiskIn E w δ r`), then all Taylor
coefficients of `E` vanish (`E.AllZero`). -/
theorem allZero_of_vanishesOnSubdisk (E : AnalyticElement) (w : Canonical) (δ r : Rational)
    (hSub : SubdiskIn E w δ r) (hV : VanishesOnSubdisk E w r) :
    E.AllZero := by
  apply allZero_of_vanishesOnRealSegment E w δ r hSub
  intro t ht0 htr ρ hρ0 hρLt hb
  have hNorm : normSq ((w + (⟨t, 0⟩ : Canonical)) - w) ≤ r ^ 2 := by
    have hDiff : w + (⟨t, 0⟩ : Canonical) - w = (⟨t, 0⟩ : Canonical) := by ring1
    rw [hDiff, normSq_real_rat]
    exact Arithmetic.pow_le_pow_direct ht0.le htr 2
  exact hV (w + (⟨t, 0⟩ : Canonical)) hNorm ρ hρ0 hρLt hb

/-! ### Uniqueness corollaries and transitivity of recentering -/

/-- Two co-centered analytic elements agreeing on any 1D rational real segment `{w + t : 0 < t ≤ r}`
inside both disks have equivalent Taylor coefficients (`CoeffEqv`). -/
theorem coeffEqv_of_agreeOnRealSegment {E1 E2 : AnalyticElement} (hC : E1.center = E2.center)
    (w : Canonical) (δ1 δ2 r : Rational)
    (hSub1 : SubdiskIn E1 w δ1 r) (hSub2 : SubdiskIn E2 w δ2 r)
    (hAgree : AgreeOnRealSegment E1 E2 w r) :
    CoeffEqv E1 E2 := by
  let D := AnalyticElement.sub E1 E2 hC
  let δ := min δ1 δ2
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]
    cases Basic.le_total δ1 δ2 with
    | inl h => rw [Basic.min_eq_left h]; exact hSub1.1
    | inr h => rw [Basic.min_eq_right h]; exact hSub2.1
  have hDistD : normSq (w - D.center) ≤ δ ^ 2 := by
    rw [sub_center]
    dsimp only [δ]
    cases Basic.le_total δ1 δ2 with
    | inl h => rw [Basic.min_eq_left h]; exact hSub1.2.2.1
    | inr h => rw [Basic.min_eq_right h, hC]; exact hSub2.2.2.1
  have hδrLtD : δ + r < D.radius := by
    rw [sub_radius]
    have h1 : δ + r < E1.radius :=
      (Arithmetic.add_le_add_right_direct (Basic.min_le_left δ1 δ2) r).trans_lt hSub1.2.2.2
    have h2 : δ + r < E2.radius :=
      (Arithmetic.add_le_add_right_direct (Basic.min_le_right δ1 δ2) r).trans_lt hSub2.2.2.2
    cases Basic.le_total E1.radius E2.radius with
    | inl h => rw [Basic.min_eq_left h]; exact h1
    | inr h => rw [Basic.min_eq_right h]; exact h2
  have hSubD : SubdiskIn D w δ r := ⟨hδ0, hSub1.2.1, hDistD, hδrLtD⟩
  have hVanD : VanishesOnRealSegment D w r := by
    intro t ht0 htr ρ hρ0 hρLt hb
    rw [evalG_eq_eval]
    have hbC : NormLe (ComplexVal.sub (ofGaussian (w + (⟨t, 0⟩ : Canonical))) (ofGaussian D.center)) ρ :=
      normLe_of_eqv (ofGaussian_sub (w + (⟨t, 0⟩ : Canonical)) D.center) ((normLe_ofGaussian_iff _ hρ0).mpr hb)
    have hSubEv := eval_sub E1 E2 hC (ofGaussian (w + (⟨t, 0⟩ : Canonical))) ρ hρ0 hρLt hbC
    have h1Lt : ρ < E1.radius := (castLt hρLt (sub_radius E1 E2 hC)).trans_le (Basic.min_le_left _ _)
    have h2Lt : ρ < E2.radius := (castLt hρLt (sub_radius E1 E2 hC)).trans_le (Basic.min_le_right _ _)
    have hb1 : normSq ((w + (⟨t, 0⟩ : Canonical)) - E1.center) ≤ ρ ^ 2 := by rwa [sub_center] at hb
    have hb2 : normSq ((w + (⟨t, 0⟩ : Canonical)) - E2.center) ≤ ρ ^ 2 := by rw [← hC]; exact hb1
    have hAgreeZ := hAgree t ht0 htr ρ hρ0 h1Lt hb1 ρ hρ0 h2Lt hb2
    rw [evalG_eq_eval, evalG_eq_eval] at hAgreeZ
    exact eqv_trans hSubEv (eqv_trans (sub_congr hAgreeZ (eqv_refl _)) (sub_self_eqv_zero _))
  have hDZero : D.AllZero := allZero_of_vanishesOnRealSegment D w δ r hSubD hVanD
  refine ⟨hC, ?_⟩
  intro k
  have hk : Eqv (ComplexVal.add (E1.coeff k) (ComplexVal.neg (E2.coeff k))) zero := by
    have h0 := hDZero k
    rw [sub_coeff] at h0
    exact h0
  have h1 := eqv_trans (add_congr hk (eqv_refl (E2.coeff k))) (zero_add (E2.coeff k))
  have h2 := eqv_trans (add_assoc (E1.coeff k) (ComplexVal.neg (E2.coeff k)) (E2.coeff k))
    (eqv_trans (add_congr (eqv_refl _)
      (eqv_trans (add_comm _ _) (add_neg_eqv_zero (E2.coeff k)))) (add_zero (E1.coeff k)))
  exact eqv_trans (eqv_symm h2) h1

/-- Two co-centered analytic elements agreeing on any rational sub-disk inside both have
equivalent Taylor coefficients (`CoeffEqv`). -/
theorem coeffEqv_of_agreeOnSubdisk {E1 E2 : AnalyticElement} (hC : E1.center = E2.center)
    (w : Canonical) (δ1 δ2 r : Rational)
    (hSub1 : SubdiskIn E1 w δ1 r) (hSub2 : SubdiskIn E2 w δ2 r)
    (hAgree : AgreeOnSubdisk E1 E2 w r) :
    CoeffEqv E1 E2 := by
  apply coeffEqv_of_agreeOnRealSegment hC w δ1 δ2 r hSub1 hSub2
  intro t ht0 htr ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  have hNorm : normSq ((w + (⟨t, 0⟩ : Canonical)) - w) ≤ r ^ 2 := by
    have hDiff : w + (⟨t, 0⟩ : Canonical) - w = (⟨t, 0⟩ : Canonical) := by ring1
    rw [hDiff, normSq_real_rat]
    exact Arithmetic.pow_le_pow_direct ht0.le htr 2
  exact hAgree (w + (⟨t, 0⟩ : Canonical)) hNorm ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2

/-- Two co-centered analytic elements agreeing on any rational sub-disk inside both agree at every
point `z : ComplexVal` in the intersection of their disks. -/
theorem agreeOnDisk_of_agreeOnSubdisk {E1 E2 : AnalyticElement} (hC : E1.center = E2.center)
    (w : Canonical) (δ1 δ2 r : Rational)
    (hSub1 : SubdiskIn E1 w δ1 r) (hSub2 : SubdiskIn E2 w δ2 r)
    (hAgree : AgreeOnSubdisk E1 E2 w r)
    (z : ComplexVal) (ρ1 ρ2 : Rational)
    (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < E1.radius) (hb1 : NormLe (ComplexVal.sub z (ofGaussian E1.center)) ρ1)
    (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < E2.radius) (hb2 : NormLe (ComplexVal.sub z (ofGaussian E2.center)) ρ2) :
    Eqv (eval E1 z ρ1 h10 h1Lt hb1) (eval E2 z ρ2 h20 h2Lt hb2) :=
  eval_congr_coeff (coeffEqv_of_agreeOnSubdisk hC w δ1 δ2 r hSub1 hSub2 hAgree)
    z h10 h1Lt hb1 h20 h2Lt hb2

/-- Two analytic elements agree on an overlap sub-disk `D(w, r)` iff their recenterings at `w`
have equivalent Taylor coefficients. -/
theorem recenter_coeffEqv_of_agreeOnSubdisk {E1 E2 : AnalyticElement}
    (w : Canonical) (δ1 δ2 r : Rational)
    (hSub1 : SubdiskIn E1 w δ1 r) (hSub2 : SubdiskIn E2 w δ2 r)
    (hAgree : AgreeOnSubdisk E1 E2 w r) :
    CoeffEqv
      (recenter E1 w δ1 hSub1.1 hSub1.dist_lt_radius hSub1.2.2.1)
      (recenter E2 w δ2 hSub2.1 hSub2.dist_lt_radius hSub2.2.2.1) := by
  let R1 := recenter E1 w δ1 hSub1.1 hSub1.dist_lt_radius hSub1.2.2.1
  let R2 := recenter E2 w δ2 hSub2.1 hSub2.dist_lt_radius hSub2.2.2.1
  have hrLt1 : r < R1.radius := castLt hSub1.rad_lt_rem (recenter_radius _ _ _ _ _ _).symm
  have hrLt2 : r < R2.radius := castLt hSub2.rad_lt_rem (recenter_radius _ _ _ _ _ _).symm
  have hSubR1 : SubdiskIn R1 w 0 r := ⟨Basic.le_refl 0, hSub1.2.1,
    by rw [recenter_center, show w - w = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add]; exact hrLt1⟩
  have hSubR2 : SubdiskIn R2 w 0 r := ⟨Basic.le_refl 0, hSub2.2.1,
    by rw [recenter_center, show w - w = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add]; exact hrLt2⟩
  apply coeffEqv_of_agreeOnSubdisk
    ((recenter_center E1 w δ1 hSub1.1 hSub1.dist_lt_radius hSub1.2.2.1).trans
      (recenter_center E2 w δ2 hSub2.1 hSub2.dist_lt_radius hSub2.2.2.1).symm)
    w 0 0 r hSubR1 hSubR2
  exact agreeOnSubdisk_trans hSub1 (agreeOnSubdisk_recenter E1 w δ1 hSub1.1 hSub1.dist_lt_radius hSub1.2.2.1 w r)
    (agreeOnSubdisk_trans hSub2 hAgree
      (agreeOnSubdisk_symm (agreeOnSubdisk_recenter E2 w δ2 hSub2.1 hSub2.dist_lt_radius hSub2.2.2.1 w r)))

/-- **Generalized Transitivity of Recentering**: recentering `E` to `c1` (`≤ δ1`) and then to `c2`
(`≤ δ2`) produces the same Taylor coefficients as recentering `E` directly to `c2` with ANY valid
distance bound `0 ≤ δ12 < E.radius` (`normSq (c2 - E.center) ≤ δ12²`). -/
theorem recenter_recenter_of_dist (E : AnalyticElement)
    (c1 : Canonical) (δ1 : Rational) (hδ10 : 0 ≤ δ1) (hδ1Lt : δ1 < E.radius)
    (hDist1 : normSq (c1 - E.center) ≤ δ1 ^ 2)
    (c2 : Canonical) (δ2 : Rational) (hδ20 : 0 ≤ δ2)
    (hδ2Lt : δ2 < (recenter E c1 δ1 hδ10 hδ1Lt hDist1).radius)
    (hDist2 : normSq (c2 - (recenter E c1 δ1 hδ10 hδ1Lt hDist1).center) ≤ δ2 ^ 2)
    (δ12 : Rational) (hδ120 : 0 ≤ δ12) (hδ12Lt : δ12 < E.radius)
    (hDist12 : normSq (c2 - E.center) ≤ δ12 ^ 2) :
    CoeffEqv
      (recenter (recenter E c1 δ1 hδ10 hδ1Lt hDist1) c2 δ2 hδ20 hδ2Lt hDist2)
      (recenter E c2 δ12 hδ120 hδ12Lt hDist12) := by
  let E1 := recenter E c1 δ1 hδ10 hδ1Lt hDist1
  let E12 := recenter E1 c2 δ2 hδ20 hδ2Lt hDist2
  let E2 := recenter E c2 δ12 hδ120 hδ12Lt hDist12
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hMinPos : 0 < min E12.radius E2.radius := Basic.lt_min E12.radius_pos E2.radius_pos
  let r := min E12.radius E2.radius / 2
  have hrPos : 0 < r := Field.div_pos_direct hMinPos h2Pos
  have hrLtMin : r < min E12.radius E2.radius := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have hDiff : min E12.radius E2.radius * 2 - min E12.radius E2.radius = min E12.radius E2.radius := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ hMinPos)
  have hSub12 : SubdiskIn E12 c2 0 r := ⟨Basic.le_refl 0, hrPos,
    by rw [recenter_center, show c2 - c2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add]; exact hrLtMin.trans_le (Basic.min_le_left _ _)⟩
  have hSub2 : SubdiskIn E2 c2 0 r := ⟨Basic.le_refl 0, hrPos,
    by rw [recenter_center, show c2 - c2 = 0 by ring1, normSq_zero]; decide +kernel,
    by rw [_root_.zero_add]; exact hrLtMin.trans_le (Basic.min_le_right _ _)⟩
  have hSubE1 : SubdiskIn E1 c2 δ2 r := ⟨hδ20, hrPos, hDist2, by
    have hLt := hrLtMin.trans_le (Basic.min_le_left _ _)
    rw [recenter_radius] at hLt
    have h1 := Arithmetic.add_lt_add_left_direct hLt δ2
    have hEq : δ2 + (E1.radius - δ2) = E1.radius := by ring1
    rwa [hEq] at h1⟩
  have hSubE : SubdiskIn E c2 δ12 r := ⟨hδ120, hrPos, hDist12, by
    have hLt := hrLtMin.trans_le (Basic.min_le_right _ _)
    rw [recenter_radius] at hLt
    have h1 := Arithmetic.add_lt_add_left_direct hLt δ12
    have hEq : δ12 + (E.radius - δ12) = E.radius := by ring1
    rwa [hEq] at h1⟩
  apply coeffEqv_of_agreeOnSubdisk
    ((recenter_center E1 c2 δ2 hδ20 hδ2Lt hDist2).trans (recenter_center E c2 δ12 hδ120 hδ12Lt hDist12).symm)
    c2 0 0 r hSub12 hSub2
  exact agreeOnSubdisk_trans hSubE1 (agreeOnSubdisk_recenter E1 c2 δ2 hδ20 hδ2Lt hDist2 c2 r)
    (agreeOnSubdisk_trans hSubE (agreeOnSubdisk_recenter E c1 δ1 hδ10 hδ1Lt hDist1 c2 r)
      (agreeOnSubdisk_symm (agreeOnSubdisk_recenter E c2 δ12 hδ120 hδ12Lt hDist12 c2 r)))

/-- **Transitivity of Recentering**: recentering `E` first to `c1` (distance `≤ δ1`) and then to
`c2` (distance `≤ δ2`) produces the same Taylor coefficients as recentering `E` directly to `c2`
with combined distance bound `δ1 + δ2`. -/
theorem recenter_recenter (E : AnalyticElement)
    (c1 : Canonical) (δ1 : Rational) (hδ10 : 0 ≤ δ1) (hδ1Lt : δ1 < E.radius)
    (hDist1 : normSq (c1 - E.center) ≤ δ1 ^ 2)
    (c2 : Canonical) (δ2 : Rational) (hδ20 : 0 ≤ δ2)
    (hδ2Lt : δ2 < (recenter E c1 δ1 hδ10 hδ1Lt hDist1).radius)
    (hDist2 : normSq (c2 - (recenter E c1 δ1 hδ10 hδ1Lt hDist1).center) ≤ δ2 ^ 2) :
    CoeffEqv
      (recenter (recenter E c1 δ1 hδ10 hδ1Lt hDist1) c2 δ2 hδ20 hδ2Lt hDist2)
      (recenter E c2 (δ1 + δ2)
        (by
          have h := Arithmetic.add_le_add_direct hδ10 hδ20
          rwa [_root_.zero_add] at h)
        (by
          have h := Arithmetic.add_lt_add_left_direct (castLt hδ2Lt (recenter_radius _ _ _ _ _ _)) δ1
          have hEq : δ1 + (E.radius - δ1) = E.radius := by ring1
          rwa [hEq] at h)
        (by
          have hEq : c2 - E.center = (c1 - E.center) + (c2 - c1) := by ring1
          rw [hEq]
          exact normSq_add_le_sq hδ10 hδ20 hDist1 (by rwa [recenter_center] at hDist2))) :=
  recenter_recenter_of_dist E c1 δ1 hδ10 hδ1Lt hDist1 c2 δ2 hδ20 hδ2Lt hDist2 (δ1 + δ2) _ _ _

/-- **Round-trip Recentering**: recentering `E` to `c1` (`≤ δ1`) and back to `E.center` (`≤ δ2`
with `δ1 + δ2 < E.radius`) recovers `E`'s exact Taylor expansion. -/
theorem recenter_roundtrip (E : AnalyticElement)
    (c1 : Canonical) (δ1 : Rational) (hδ10 : 0 ≤ δ1) (hδ1Lt : δ1 < E.radius)
    (hDist1 : normSq (c1 - E.center) ≤ δ1 ^ 2)
    (δ2 : Rational) (hδ20 : 0 ≤ δ2)
    (hδ2Lt : δ2 < (recenter E c1 δ1 hδ10 hδ1Lt hDist1).radius)
    (hDist2 : normSq (E.center - (recenter E c1 δ1 hδ10 hδ1Lt hDist1).center) ≤ δ2 ^ 2) :
    CoeffEqv
      (recenter (recenter E c1 δ1 hδ10 hδ1Lt hDist1) E.center δ2 hδ20 hδ2Lt hDist2) E := by
  have hDist0 : normSq (E.center - E.center) ≤ (0 : Rational) ^ 2 := by
    have h0 : E.center - E.center = 0 := by ring1
    rw [h0, normSq_zero]; decide +kernel
  have h1 := recenter_recenter_of_dist E c1 δ1 hδ10 hδ1Lt hDist1 E.center δ2 hδ20 hδ2Lt hDist2
    0 (Basic.le_refl 0) E.radius_pos hDist0
  have h2 := recenter_same_center E 0 (Basic.le_refl 0) E.radius_pos hDist0
  exact coeffEqv_trans h1 h2

end

end AnalyticElement

end Purelib.Calculus.Analytic
