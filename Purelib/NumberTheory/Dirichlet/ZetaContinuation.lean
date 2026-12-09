module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.ComplexLog
public import Purelib.NumberTheory.Dirichlet.Zeta
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Element
import Purelib.Calculus.Analytic.Majorant
import Purelib.Calculus.Analytic.RatElement
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Dirichlet.ComplexExp
import Purelib.NumberTheory.Dirichlet.RatSeries
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Unconditional critical-strip continuation and simple-pole residue of `ζ(s)`

Parallel Tier 2 sibling proving the unconditional critical-strip continuation of `ζ(s)` to all
`0 < Re(s) < 1` (including the entire critical line `Re(s) = 1/2`) and the exact simple-pole
residue at `s = 1` without integrals, derivatives, or `CCL` imports:

- `eta_factor_normGe_of_re_lt_one`: proves `|1 - 2 · 2^{-s}| ≥ (1 - s.re) · (2 / 3) > 0` for
  every `s` with `s.re < 1`.
- `riemannZetaStrip`: unconditional continuation of `ζ(s)` across the entire critical strip
  `0 < s.re < 1`.
- `riemannZeta_simple_pole_residue`: proves `|(σ - 1) · ζ(σ) - 1| ≤ σ - 1` for every rational
  `1 < σ < 2` by elementary telescoping of `n^{-r} - (n + 1)^{-r}`.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_neg)
open Purelib.Data.Gaussian.Norm.SharpTriangle (rat_le_of_sq_le_sq)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne two_halves)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

/-! ### Elementary rational, Gaussian, and `ComplexVal` helpers -/

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  Arithmetic.add_le_add_direct (Basic.le_refl c) h

private theorem natCast_rat_pos {n : Nat} (hn : 1 ≤ n) : (0 : Rational) < ((n : Nat) : Rational) :=
  natCast_pos_direct (by omega0)

private theorem half_pos {e : Rational} (he : 0 < e) : 0 < e / 2 :=
  Field.div_pos_direct he (by decide +kernel)

private theorem normSq_real (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 := by
  rw [normSq_eq_canonical]
  change q * q + 0 * 0 = q ^ 2
  ring1

private theorem real_mul_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) * (⟨b, 0⟩ : Canonical) = ⟨a * b, 0⟩ := by
  apply ext
  · change a * b - 0 * 0 = a * b; ring1
  · change a * 0 + 0 * b = 0; ring1

private theorem real_add_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) + (⟨b, 0⟩ : Canonical) = ⟨a + b, 0⟩ := by
  apply ext
  · rfl
  · change (0 : Rational) + 0 = 0; ring1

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

private theorem sub_sub_sub_eqv (a b c d : ComplexVal) :
    Eqv (ComplexVal.sub (ComplexVal.sub a b) (ComplexVal.sub c d))
      (ComplexVal.sub (ComplexVal.sub a c) (ComplexVal.sub b d)) := by
  have h1 : Eqv (ComplexVal.sub (ComplexVal.sub a b) (ComplexVal.sub c d))
      (ComplexVal.add (ComplexVal.add a (ComplexVal.neg c)) (ComplexVal.add (ComplexVal.neg b) d)) := by
    apply eqv_trans (sub_eqv_add_neg _ _)
    apply eqv_trans (add_congr (sub_eqv_add_neg a b) (eqv_trans (neg_sub c d)
      (eqv_trans (sub_eqv_add_neg d c) (add_comm d (ComplexVal.neg c)))))
    apply eqv_trans (add_assoc a (ComplexVal.neg b) _)
    apply eqv_trans (add_congr (eqv_refl a) (eqv_symm (add_assoc (ComplexVal.neg b) (ComplexVal.neg c) d)))
    apply eqv_trans (add_congr (eqv_refl a) (add_congr (add_comm (ComplexVal.neg b) (ComplexVal.neg c)) (eqv_refl d)))
    apply eqv_trans (add_congr (eqv_refl a) (add_assoc (ComplexVal.neg c) (ComplexVal.neg b) d))
    exact eqv_symm (add_assoc a (ComplexVal.neg c) (ComplexVal.add (ComplexVal.neg b) d))
  have h2 : Eqv (ComplexVal.sub (ComplexVal.sub a c) (ComplexVal.sub b d))
      (ComplexVal.add (ComplexVal.add a (ComplexVal.neg c)) (ComplexVal.add (ComplexVal.neg b) d)) := by
    apply eqv_trans (sub_eqv_add_neg _ _)
    exact add_congr (sub_eqv_add_neg a c)
      (eqv_trans (neg_sub b d) (eqv_trans (sub_eqv_add_neg d b) (add_comm d (ComplexVal.neg b))))
  exact eqv_trans h1 (eqv_symm h2)

private theorem right_distrib_sub (a b x : ComplexVal) :
    Eqv (ComplexVal.mul (ComplexVal.sub a b) x) (ComplexVal.sub (ComplexVal.mul a x) (ComplexVal.mul b x)) :=
  eqv_trans (mul_congr (sub_eqv_add_neg a b) (eqv_refl x))
    (eqv_trans (right_distrib a (ComplexVal.neg b) x)
      (eqv_trans (add_congr (eqv_refl _) (neg_mul b x)) (eqv_symm (sub_eqv_add_neg _ _))))

private theorem mul_sub_mul_split (x y u v : ComplexVal) :
    Eqv (ComplexVal.sub (ComplexVal.mul x y) (ComplexVal.mul u v))
      (ComplexVal.add (ComplexVal.mul x (ComplexVal.sub y v)) (ComplexVal.mul (ComplexVal.sub x u) v)) := by
  apply eqv_trans _ (eqv_symm (add_congr (ComplexVal.left_distrib_sub x y v) (right_distrib_sub x u v)))
  apply eqv_trans (sub_eqv_add_neg _ _)
  apply eqv_trans (eqv_symm (add_zero _))
  apply eqv_trans (add_congr (eqv_refl _)
    (eqv_trans (eqv_symm (add_neg_eqv_zero (ComplexVal.mul x v))) (add_comm _ _)))
  apply eqv_trans (add_assoc (ComplexVal.mul x y) (ComplexVal.neg (ComplexVal.mul u v)) _)
  apply eqv_trans (add_congr (eqv_refl _) (add_comm (ComplexVal.neg (ComplexVal.mul u v)) _))
  apply eqv_trans (add_congr (eqv_refl _)
    (add_assoc (ComplexVal.neg (ComplexVal.mul x v)) (ComplexVal.mul x v) (ComplexVal.neg (ComplexVal.mul u v))))
  apply eqv_trans (eqv_symm (add_assoc (ComplexVal.mul x y) (ComplexVal.neg (ComplexVal.mul x v)) _))
  exact add_congr (eqv_symm (sub_eqv_add_neg _ _)) (eqv_symm (sub_eqv_add_neg _ _))

/-! ### Pure `NormLe`-based nonnegativity predicate (`RealNonneg`) -/

/-- A `ComplexVal` is constructively real-nonnegative iff it is approximated arbitrarily closely
by nonnegative rationals `r ≥ 0`. -/
private def RealNonneg (x : ComplexVal) : Prop :=
  ∀ (eps : Rational), 0 < eps → ∃ r : Rational, 0 ≤ r ∧ NormLe (ComplexVal.sub x (ofGaussian ⟨r, 0⟩)) eps

private theorem realNonneg_of_eqv {x y : ComplexVal} (h : Eqv x y) (hx : RealNonneg x) :
    RealNonneg y := by
  intro eps hEps
  rcases hx eps hEps with ⟨r, hr0, hr⟩
  exact ⟨r, hr0, normLe_of_eqv (sub_congr h (eqv_refl _)) hr⟩

private theorem realNonneg_ofGaussian {a : Rational} (ha : 0 ≤ a) :
    RealNonneg (ofGaussian ⟨a, 0⟩) :=
  fun _ hEps => ⟨a, ha, normLe_mono (normLe_of_eqv (eqv_symm (sub_self_eqv_zero _)) normLe_zero) hEps.le⟩

private theorem realNonneg_add {x y : ComplexVal} (hx : RealNonneg x) (hy : RealNonneg y) :
    RealNonneg (ComplexVal.add x y) := by
  intro eps hEps
  rcases hx (eps / 2) (half_pos hEps) with ⟨r1, hr1, h1⟩
  rcases hy (eps / 2) (half_pos hEps) with ⟨r2, hr2, h2⟩
  refine ⟨r1 + r2, rat_add_nonneg hr1 hr2, ?_⟩
  have hEq : Eqv
      (ComplexVal.add (ComplexVal.sub x (ofGaussian ⟨r1, 0⟩)) (ComplexVal.sub y (ofGaussian ⟨r2, 0⟩)))
      (ComplexVal.sub (ComplexVal.add x y) (ofGaussian ⟨r1 + r2, 0⟩)) := by
    rw [← real_add_real]
    apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (sub_eqv_add_neg _ _))
    apply eqv_trans (add_assoc x (ComplexVal.neg (ofGaussian ⟨r1, 0⟩)) _)
    apply eqv_trans (add_congr (eqv_refl x) (eqv_symm (add_assoc (ComplexVal.neg (ofGaussian ⟨r1, 0⟩)) y _)))
    apply eqv_trans (add_congr (eqv_refl x) (add_congr (add_comm (ComplexVal.neg (ofGaussian ⟨r1, 0⟩)) y) (eqv_refl _)))
    apply eqv_trans (add_congr (eqv_refl x) (add_assoc y (ComplexVal.neg (ofGaussian ⟨r1, 0⟩)) _))
    apply eqv_trans (eqv_symm (add_assoc x y _))
    apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (neg_add _ _)))
    exact eqv_trans (eqv_symm (sub_eqv_add_neg _ _)) (sub_congr (eqv_refl _) (eqv_symm (ofGaussian_add _ _)))
  have hSum := normLe_of_eqv hEq (normLe_add h1 h2)
  rwa [two_halves eps] at hSum

private theorem realNonneg_prefixSum (f : Nat → ComplexVal) :
    ∀ n : Nat, (∀ j, j < n → RealNonneg (f j)) → RealNonneg (ComplexVal.prefixSum f n)
  | 0, _ => realNonneg_ofGaussian (Basic.le_refl 0)
  | n + 1, h =>
      realNonneg_add (realNonneg_prefixSum f n (fun j hj => h j (by omega0))) (h n (Nat.lt_succ_self n))

private theorem realNonneg_mul {x y : ComplexVal} (hx : RealNonneg x) (hy : RealNonneg y) :
    RealNonneg (ComplexVal.mul x y) := by
  intro eps hEps
  have hDenPos : 0 < boundOf x + boundOf y + 2 := by
    have hBx := boundOf_ge_two x
    have hBy := boundOf_ge_two y
    exact (by decide +kernel : (0 : Rational) < 2 + 2 + 2).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hBx hBy) (Basic.le_refl 2))
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / (boundOf x + boundOf y + 2)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by rw [hδEq]; exact Basic.lt_min (by decide +kernel) (Field.div_pos_direct hEps hDenPos)
  have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
  rcases hx δ hδPos with ⟨r1, hr1, h1⟩
  rcases hy δ hδPos with ⟨r2, hr2, h2⟩
  refine ⟨r1 * r2, Arithmetic.mul_nonneg_direct hr1 hr2, ?_⟩
  have hR2B : NormLe (ofGaussian ⟨r2, 0⟩) (boundOf y + 1) :=
    normLe_mono (normLe_of_eqv (add_sub_cancel_eqv y (ofGaussian ⟨r2, 0⟩))
      (normLe_add (normLe_boundOf y) (normLe_sub_symm h2)))
      (add_le_add_left_rat hδLe1 (boundOf y))
  have hDiff : NormLe (ComplexVal.sub (ComplexVal.mul x y) (ofGaussian ⟨r1 * r2, 0⟩))
      (boundOf x * δ + δ * (boundOf y + 1)) := by
    rw [← real_mul_real]
    exact normLe_of_eqv
      (eqv_trans (eqv_symm (mul_sub_mul_split x y (ofGaussian ⟨r1, 0⟩) (ofGaussian ⟨r2, 0⟩)))
        (sub_congr (eqv_refl _) (eqv_symm (ofGaussian_mul _ _))))
      (normLe_add (normLe_mul (normLe_boundOf x) h2) (normLe_mul h1 hR2B))
  refine normLe_mono hDiff ?_
  have hLe : δ ≤ eps / (boundOf x + boundOf y + 2) := by rw [hδEq]; exact Basic.min_le_right _ _
  have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hDenPos.le
  rw [div_mul_cancel_of_ne eps _ hDenPos.ne'] at hM
  have hStep : boundOf x * δ + δ * (boundOf y + 1) ≤ δ * (boundOf x + boundOf y + 2) := by
    have hD : δ * (boundOf x + boundOf y + 2) - (boundOf x * δ + δ * (boundOf y + 1)) = δ := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hδPos.le)
  exact Basic.le_trans _ _ _ hStep hM

private theorem realNonneg_of_approx {x : ComplexVal}
    (h : ∀ eps : Rational, 0 < eps → ∃ y : ComplexVal, RealNonneg y ∧ NormLe (ComplexVal.sub x y) eps) :
    RealNonneg x := by
  intro eps hEps
  rcases h (eps / 2) (half_pos hEps) with ⟨y, hy, hxy⟩
  rcases hy (eps / 2) (half_pos hEps) with ⟨r, hr0, hry⟩
  refine ⟨r, hr0, ?_⟩
  have hTri := normLe_sub_trans hxy hry
  rwa [two_halves eps] at hTri

private theorem normGe_of_realNonneg_sub {x : ComplexVal} {a : Rational} (ha : 0 ≤ a)
    (h : RealNonneg (ComplexVal.sub x (ofGaussian ⟨a, 0⟩))) : NormGe x a := by
  refine ⟨ha, fun e he hea => ?_⟩
  cases Basic.le_total ((a - e) ^ 2) (normSq (x.approx e he)) with
  | inl hle => exact hle
  | inr hgt =>
      by_cases hEq : normSq (x.approx e he) = (a - e) ^ 2
      · rw [hEq]
      · have hLt : normSq (x.approx e he) < (a - e) ^ 2 :=
          ⟨hgt, fun h1 => hEq (Basic.le_antisymm _ _ hgt h1)⟩
        have hSubPos : 0 < a - e := by
          by_cases h0 : a - e = 0
          · rw [h0] at hLt
            have h0sq : (0 : Rational) ^ 2 = 0 := by ring1
            rw [h0sq] at hLt
            exact False.elim (hLt.2 (Data.Gaussian.Norm.Basic.normSq_nonneg _))
          · exact ⟨Arithmetic.sub_nonneg_direct hea,
              fun h1 => h0 (Basic.le_antisymm _ _ h1 (Arithmetic.sub_nonneg_direct hea))⟩
        let gap := (a - e) ^ 2 - normSq (x.approx e he)
        have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hLt
        let δ := min (a - e) (gap / (2 * (a - e)))
        have hδPos : 0 < δ := Basic.lt_min hSubPos
          (Field.div_pos_direct hGapPos (Arithmetic.mul_pos_direct (by decide +kernel) hSubPos))
        have hδLe1 : δ ≤ a - e := Basic.min_le_left _ _
        have hδLe2 : δ ≤ gap / (2 * (a - e)) := Basic.min_le_right _ _
        have hSqBound : normSq (x.approx e he) ≤ (a - e - δ) ^ 2 := by
          have hMul : 2 * (a - e) * δ ≤ gap := by
            have hM1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hδLe2
              (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hSubPos).le
            have hL : 2 * (a - e) * (gap / (2 * (a - e))) = gap := by
              rw [_root_.mul_comm]
              exact div_mul_cancel_of_ne gap _ (Arithmetic.mul_pos_direct (by decide +kernel) hSubPos).ne'
            rwa [hL] at hM1
          have hD : (a - e - δ) ^ 2 - normSq (x.approx e he) = (gap - 2 * (a - e) * δ) + δ ^ 2 := by unfold gap; ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
            rat_add_nonneg (Arithmetic.sub_nonneg_direct hMul) (Arithmetic.sq_nonneg_direct δ))
        have hXLe : NormLe x (a - δ) := by
          have hA : NormLe (ofGaussian (x.approx e he)) (a - e - δ) :=
            (normLe_ofGaussian_iff _ (Arithmetic.sub_nonneg_direct hδLe1)).mpr hSqBound
          have hS := normLe_of_eqv (add_sub_cancel_eqv (ofGaussian (x.approx e he)) x)
            (normLe_add hA (normLe_sub_symm (normLe_approx_sub x e he)))
          have hE : a - e - δ + e = a - δ := by ring1
          rwa [hE] at hS
        rcases h (δ / 2) (half_pos hδPos) with ⟨r, hr0, hr⟩
        have hXGe : NormGe x (a + r - δ / 2) := by
          have hAR : NormGe (ofGaussian ⟨a + r, 0⟩) (a + r) :=
            (normGe_ofGaussian_iff _ (rat_add_nonneg ha hr0)).mpr (by rw [normSq_real])
          have hXSub : NormLe (ComplexVal.sub (ofGaussian ⟨a + r, 0⟩) x) (δ / 2) := by
            have hEq2 : Eqv (ComplexVal.sub (ofGaussian ⟨a + r, 0⟩) x)
                (ComplexVal.neg (ComplexVal.sub (ComplexVal.sub x (ofGaussian ⟨a, 0⟩)) (ofGaussian ⟨r, 0⟩))) := by
              rw [← real_add_real]
              apply eqv_trans (sub_congr (ofGaussian_add ⟨a, 0⟩ ⟨r, 0⟩) (eqv_refl x))
              apply eqv_trans (eqv_symm (neg_sub x _))
              apply neg_congr
              apply eqv_trans (sub_eqv_add_neg _ _)
              apply eqv_trans (add_congr (eqv_refl x) (neg_add (ofGaussian ⟨a, 0⟩) (ofGaussian ⟨r, 0⟩)))
              apply eqv_trans (eqv_symm (add_assoc x (ComplexVal.neg (ofGaussian ⟨a, 0⟩)) _))
              exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg x _)) (eqv_refl _)) (eqv_symm (sub_eqv_add_neg _ _))
            exact normLe_of_eqv (eqv_symm hEq2) (normLe_neg hr)
          have hSub := normGe_sub_of_normLe_normGe hXSub hAR (by
            have hHalf : δ / 2 ≤ δ := by
              apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
              have hD : δ * 2 - δ = δ := by ring1
              exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hδPos.le)
            have hδA : δ ≤ a := Basic.le_trans _ _ _ hδLe1 (by
              have hD : a - (a - e) = e := by ring1
              exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ he.le))
            exact Basic.le_trans _ _ _ hHalf (Basic.le_trans _ _ _ hδA (by
              have hA := add_le_add_left_rat hr0 a; rwa [_root_.add_zero] at hA)))
          have hNegX : Eqv (ComplexVal.sub (ComplexVal.sub (ofGaussian ⟨a + r, 0⟩) x) (ofGaussian ⟨a + r, 0⟩))
              (ComplexVal.neg x) := by
            apply eqv_trans (sub_eqv_add_neg _ _)
            apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (eqv_refl _))
            apply eqv_trans (add_assoc _ (ComplexVal.neg x) _)
            apply eqv_trans (add_congr (eqv_refl _) (add_comm (ComplexVal.neg x) _))
            apply eqv_trans (eqv_symm (add_assoc _ _ (ComplexVal.neg x)))
            exact eqv_trans (add_congr (add_neg_eqv_zero _) (eqv_refl _)) (zero_add _)
          have hG := normGe_of_eqv hNegX hSub
          exact normGe_of_neg hG
        have hContra := le_of_normGe_normLe hXGe hXLe
        have hDiffPos : 0 < r + δ / 2 := Arithmetic.add_pos_of_nonneg_of_pos_direct hr0 (half_pos hδPos)
        have hS := Arithmetic.sub_le_sub_right_direct hContra (a - δ)
        have hL : a + r - δ / 2 - (a - δ) = r + δ / 2 := by
          have h2 : δ - δ / 2 = δ / 2 := by
            have hE : δ = δ / 2 + δ / 2 := (two_halves δ).symm
            conv_lhs => rw [← _root_.add_zero (δ - δ / 2)]
            apply mul_right_cancel_of_ne (by decide +kernel : (2 : Rational) ≠ 0)
            calc
              (δ - δ / 2 + 0) * 2 = δ * 2 - (δ / 2 * 2) := by ring1
              _ = δ * 2 - δ := by rw [div_mul_cancel_of_ne δ 2 (by decide +kernel)]
              _ = δ / 2 * 2 := by rw [div_mul_cancel_of_ne δ 2 (by decide +kernel)]; ring1
          calc a + r - δ / 2 - (a - δ) = r + (δ - δ / 2) := by ring1
            _ = r + δ / 2 := by rw [h2]
        have hR : a - δ - (a - δ) = 0 := by ring1
        rw [hL, hR] at hS
        exact False.elim (hDiffPos.2 hS)

private theorem normLe_of_real_sandwich {x : ComplexVal} {a r : Rational} (hr : 0 ≤ r)
    (hLo : RealNonneg (ComplexVal.sub x (ofGaussian ⟨a, 0⟩)))
    (hHi : RealNonneg (ComplexVal.sub (ofGaussian ⟨a + r, 0⟩) x)) :
    NormLe (ComplexVal.sub x (ofGaussian ⟨a, 0⟩)) r := by
  apply normLe_of_forall_add hr
  intro eps hEps
  have hThird : 0 < eps / 3 := Field.div_pos_direct hEps (by decide +kernel)
  rcases hLo (eps / 3) hThird with ⟨r1, hr1, h1⟩
  rcases hHi (eps / 3) hThird with ⟨r2, hr2, h2⟩
  -- `|(r1 + r2) - r| = |(x - a - r1) + (a + r - x - r2)| ≤ 2 * eps / 3`, so `r1 ≤ r + 2 * eps / 3`!
  have hSumNorm : NormLe (ofGaussian ⟨r - (r1 + r2), 0⟩) (eps / 3 + eps / 3) := by
    have hEq : Eqv
        (ComplexVal.add
          (ComplexVal.sub (ComplexVal.sub x (ofGaussian ⟨a, 0⟩)) (ofGaussian ⟨r1, 0⟩))
          (ComplexVal.sub (ComplexVal.sub (ofGaussian ⟨a + r, 0⟩) x) (ofGaussian ⟨r2, 0⟩)))
        (ofGaussian ⟨r - (r1 + r2), 0⟩) := by
      have hCancelX : Eqv (ComplexVal.add (ComplexVal.sub x (ofGaussian ⟨a, 0⟩))
          (ComplexVal.sub (ofGaussian ⟨a + r, 0⟩) x)) (ofGaussian ⟨r, 0⟩) := by
        apply eqv_trans (add_comm _ _)
        apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (sub_eqv_add_neg _ _))
        apply eqv_trans (add_assoc (ofGaussian ⟨a + r, 0⟩) (ComplexVal.neg x) _)
        apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (add_assoc (ComplexVal.neg x) x _)))
        apply eqv_trans (add_congr (eqv_refl _)
          (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero x)) (eqv_refl _)))
        apply eqv_trans (add_congr (eqv_refl _) (zero_add _))
        apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (ofGaussian_neg _)))
        apply eqv_trans (eqv_symm (ofGaussian_add _ _))
        have hAr : (⟨a + r, 0⟩ : Canonical) + -(⟨a, 0⟩ : Canonical) = ⟨r, 0⟩ := by
          apply ext
          · change a + r + -a = r; ring1
          · change (0 : Rational) + -0 = 0; ring1
        rw [hAr]; exact eqv_refl _
      have hGroup : ∀ u v c d : ComplexVal,
          Eqv (ComplexVal.add (ComplexVal.sub u c) (ComplexVal.sub v d))
            (ComplexVal.sub (ComplexVal.add u v) (ComplexVal.add c d)) := by
        intro u v c d
        apply eqv_trans (add_congr (sub_eqv_add_neg u c) (sub_eqv_add_neg v d))
        apply eqv_trans (add_assoc u (ComplexVal.neg c) (ComplexVal.add v (ComplexVal.neg d)))
        apply eqv_trans (add_congr (eqv_refl u) (eqv_symm (add_assoc (ComplexVal.neg c) v (ComplexVal.neg d))))
        apply eqv_trans (add_congr (eqv_refl u) (add_congr (add_comm (ComplexVal.neg c) v) (eqv_refl _)))
        apply eqv_trans (add_congr (eqv_refl u) (add_assoc v (ComplexVal.neg c) (ComplexVal.neg d)))
        apply eqv_trans (eqv_symm (add_assoc u v (ComplexVal.add (ComplexVal.neg c) (ComplexVal.neg d))))
        exact eqv_trans (add_congr (eqv_refl _) (eqv_symm (neg_add c d))) (eqv_symm (sub_eqv_add_neg _ _))
      apply eqv_trans (hGroup _ _ _ _)
      apply eqv_trans (sub_congr hCancelX
        (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [real_add_real]; exact eqv_refl _)))
      apply eqv_trans (eqv_symm (ofGaussian_sub _ _))
      have hS : (⟨r, 0⟩ : Canonical) - ⟨r1 + r2, 0⟩ = ⟨r - (r1 + r2), 0⟩ := by
        apply ext
        · rfl
        · change (0 : Rational) - 0 = 0; ring1
      rw [hS]; exact eqv_refl _
    exact normLe_of_eqv hEq (normLe_add h1 h2)
  have hDiffSq : (r - (r1 + r2)) ^ 2 ≤ (eps / 3 + eps / 3) ^ 2 := by
    have hG := (normLe_ofGaussian_iff _ (rat_add_nonneg hThird.le hThird.le)).mp hSumNorm
    rwa [normSq_real] at hG
  have hR1Le : r1 ≤ r + (eps / 3 + eps / 3) := by
    have hNegSq : ((r1 + r2) - r) ^ 2 ≤ (eps / 3 + eps / 3) ^ 2 := by
      have hE : ((r1 + r2) - r) ^ 2 = (r - (r1 + r2)) ^ 2 := by ring1
      rwa [hE]
    have hSubLe : (r1 + r2) - r ≤ eps / 3 + eps / 3 := by
      cases Basic.le_total 0 ((r1 + r2) - r) with
      | inl hNN => exact rat_le_of_sq_le_sq hNegSq (rat_add_nonneg hThird.le hThird.le)
      | inr hNP => exact Basic.le_trans _ _ _ hNP (rat_add_nonneg hThird.le hThird.le)
    have hAddR := Arithmetic.add_le_add_right_direct hSubLe r
    have hL : (r1 + r2) - r + r = r1 + r2 := by ring1
    have hR : eps / 3 + eps / 3 + r = r + (eps / 3 + eps / 3) := by ring1
    rw [hL, hR] at hAddR
    have hR1LeSum : r1 ≤ r1 + r2 := by
      have hA := add_le_add_left_rat hr2 r1; rwa [_root_.add_zero] at hA
    exact Basic.le_trans _ _ _ hR1LeSum hAddR
  have hR1Norm : NormLe (ofGaussian ⟨r1, 0⟩) r1 :=
    (normLe_ofGaussian_iff _ hr1).mpr (by rw [normSq_real])
  have hMain := normLe_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨r1, 0⟩) (ComplexVal.sub x (ofGaussian ⟨a, 0⟩)))
    (normLe_add hR1Norm h1)
  refine normLe_mono hMain ?_
  have h3 : eps / 3 + eps / 3 + eps / 3 = eps := by
    apply mul_right_cancel_of_ne (by decide +kernel : (3 : Rational) ≠ 0)
    calc
      (eps / 3 + eps / 3 + eps / 3) * 3 = eps / 3 * 3 + eps / 3 * 3 + eps / 3 * 3 := by ring1
      _ = eps + eps + eps := by rw [div_mul_cancel_of_ne eps 3 (by decide +kernel)]
      _ = eps * 3 := by ring1
  have hSum := Arithmetic.add_le_add_right_direct hR1Le (eps / 3)
  have hEq : r + (eps / 3 + eps / 3) + eps / 3 = r + eps := by
    calc _ = r + (eps / 3 + eps / 3 + eps / 3) := by ring1
      _ = r + eps := by rw [h3]
  rwa [hEq] at hSum

private theorem realNonneg_twoAtanhVal_sub_two_mul {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    RealNonneg (ComplexVal.sub (twoAtanhVal x hx0 hx1) (ofGaussian ⟨2 * x, 0⟩)) := by
  intro eps hEps
  have hR0 : 0 < (1 + x) / 2 :=
    Field.div_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0) (by decide +kernel)
  have hR1 : (1 + x) / 2 < 1 := by
    have hM := mid_lt_right hx1
    have hC : (x + 1) / 2 = (1 + x) / 2 := by congr 1; ring1
    rwa [hC] at hM
  let E := (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic
  have hLt : x < E.radius := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]
    have hM := mid_gt_left hx1
    have hC : (x + 1) / 2 = (1 + x) / 2 := by congr 1; ring1
    rwa [hC] at hM
  have hC : NormLe (ComplexVal.sub (ofGaussian ⟨x, 0⟩) (ofGaussian E.center)) x := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real]))
  let N := Nat.max 2 (E.evalCutoff x eps)
  have hTail : NormLe (ComplexVal.sub (twoAtanhVal x hx0 hx1)
      (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) N)) eps := by
    have hEq := twoAtanhVal_eqv_eval x ((1 + x) / 2) hx0 (by
      have hM := mid_gt_left hx1
      have hC1 : (x + 1) / 2 = (1 + x) / 2 := by congr 1; ring1
      rwa [hC1] at hM) hR1
    exact normLe_of_eqv (sub_congr (eqv_symm hEq) (eqv_refl _))
      (AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨x, 0⟩) x hx0 hLt hC eps hEps N (Order.le_max_right _ _))
  have hPartGe : ∀ m : Nat, 2 ≤ m → ∃ r : Rational, 0 ≤ r ∧
      Eqv (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) m) (ofGaussian ⟨2 * x + r, 0⟩) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero =>
        refine ⟨0, Basic.le_refl 0, ?_⟩
        rw [Nat.add_zero, _root_.add_zero]
        change Eqv (ComplexVal.add (ComplexVal.add ComplexVal.zero
          (ComplexVal.mul (E.coeff 0) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨x, 0⟩) (ofGaussian E.center)) 0)))
          (ComplexVal.mul (E.coeff 1) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨x, 0⟩) (ofGaussian E.center)) 1)))
          (ofGaussian ⟨2 * x, 0⟩)
        dsimp only [E]
        rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff,
          twoAtanhRat_coeff, twoAtanhRat_coeff, RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        have h21 : (2 : Rational) / ((1 : Nat) : Rational) = 2 := by decide +kernel
        rw [h21]
        apply eqv_trans (add_congr (eqv_trans (zero_add _) (zero_mul _)) (eqv_refl _))
        apply eqv_trans (zero_add _)
        apply eqv_trans (mul_congr (eqv_refl _) (eqv_trans (one_mul _) (sub_zero_eqv _)))
        exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)
    | succ t ih =>
        rcases ih with ⟨r, hr0, hr⟩
        have hIdx : 2 + (t + 1) = (2 + t) + 1 := by omega0
        rw [hIdx]
        by_cases hOdd : (2 + t) % 2 = 1
        · refine ⟨r + 2 / ((2 + t : Nat) : Rational) * x ^ (2 + t), ?_, ?_⟩
          · exact rat_add_nonneg hr0 (Arithmetic.mul_nonneg_direct
              (Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (by omega0)).le)
              (Arithmetic.pow_nonneg_direct hx0 (2 + t)))
          · change Eqv (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) (2 + t)) _) _
            have hAddEq : 2 * x + (r + 2 / ((2 + t : Nat) : Rational) * x ^ (2 + t)) =
                (2 * x + r) + 2 / ((2 + t : Nat) : Rational) * x ^ (2 + t) := by ring1
            rw [hAddEq, ← real_add_real]
            apply eqv_trans (add_congr hr (eqv_refl _))
            apply eqv_trans _ (eqv_symm (ofGaussian_add _ _))
            apply add_congr (eqv_refl _)
            dsimp only [E]
            rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff, ite_eq_left hOdd,
              RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
            apply eqv_trans (mul_congr (eqv_refl _)
              (eqv_trans (pow_congr (sub_zero_eqv _) _) (eqv_symm (ofGaussian_pow ⟨x, 0⟩ _))))
            have hRPow : ∀ s : Nat, (⟨x, 0⟩ : Canonical) ^ s = ⟨x ^ s, 0⟩ := by
              intro s; induction s with
              | zero => rfl
              | succ u ihu => rw [pow_succ, pow_succ, ihu, real_mul_real]
            rw [hRPow]
            exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)
        · refine ⟨r, hr0, ?_⟩
          change Eqv (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) (2 + t)) _) _
          dsimp only [E]
          rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff, ite_eq_right (fun h => absurd h hOdd)]
          exact eqv_trans (add_congr hr (zero_mul _)) (add_zero _)
  rcases hPartGe N (Order.le_max_left _ _) with ⟨r, hr0, hr⟩
  refine ⟨r, hr0, ?_⟩
  have hEq : Eqv (ComplexVal.sub (twoAtanhVal x hx0 hx1) (ofGaussian ⟨2 * x + r, 0⟩))
      (ComplexVal.sub (ComplexVal.sub (twoAtanhVal x hx0 hx1) (ofGaussian ⟨2 * x, 0⟩)) (ofGaussian ⟨r, 0⟩)) := by
    rw [← real_add_real]
    apply eqv_trans (sub_congr (eqv_refl _) (ofGaussian_add _ _))
    apply eqv_trans (sub_eqv_add_neg _ _)
    apply eqv_trans (add_congr (eqv_refl _) (neg_add _ _))
    apply eqv_trans (eqv_symm (add_assoc _ _ _))
    exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg _ _)) (eqv_refl _)) (eqv_symm (sub_eqv_add_neg _ _))
  exact normLe_of_eqv hEq (normLe_of_eqv (sub_congr (eqv_refl _) hr) hTail)

private theorem realNonneg_expVal_sub_one_add {t : Rational} (ht : 0 ≤ t) :
    RealNonneg (ComplexVal.sub (expVal (ofGaussian ⟨t, 0⟩)) (ofGaussian ⟨1 + t, 0⟩)) := by
  intro eps hEps
  have hRPos : 0 < t + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct ht (by decide +kernel)
  have hLt : t < t + 1 := by
    have hD : (t + 1) - t = 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) < 1))
  let E := (expRat (t + 1) hRPos).toAnalytic
  have hC : NormLe (ComplexVal.sub (ofGaussian ⟨t, 0⟩) (ofGaussian E.center)) t := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨t, 0⟩ ht).mpr (by rw [normSq_real]))
  let N := Nat.max 2 (E.evalCutoff t eps)
  have hTail : NormLe (ComplexVal.sub (expVal (ofGaussian ⟨t, 0⟩))
      (AnalyticElement.partialSum E (ofGaussian ⟨t, 0⟩) N)) eps := by
    have hEq := expVal_eqv_eval (ofGaussian ⟨t, 0⟩) (t + 1) t hRPos ht hLt
      ((normLe_ofGaussian_iff ⟨t, 0⟩ ht).mpr (by rw [normSq_real]))
    exact normLe_of_eqv (sub_congr (eqv_symm hEq) (eqv_refl _))
      (AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨t, 0⟩) t ht
        (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt)
        hC eps hEps N (Order.le_max_right _ _))
  have hPartGe : ∀ m : Nat, 2 ≤ m → ∃ r : Rational, 0 ≤ r ∧
      Eqv (AnalyticElement.partialSum E (ofGaussian ⟨t, 0⟩) m) (ofGaussian ⟨1 + t + r, 0⟩) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero =>
        refine ⟨0, Basic.le_refl 0, ?_⟩
        rw [Nat.add_zero, _root_.add_zero]
        change Eqv (ComplexVal.add (ComplexVal.add ComplexVal.zero
          (ComplexVal.mul (E.coeff 0) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨t, 0⟩) (ofGaussian E.center)) 0)))
          (ComplexVal.mul (E.coeff 1) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨t, 0⟩) (ofGaussian E.center)) 1)))
          (ofGaussian ⟨1 + t, 0⟩)
        dsimp only [E]
        rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff,
          expRat_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
        have hF0 : (⟨1 / ((Nat.factorial 0 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
        have hF1 : (⟨1 / ((Nat.factorial 1 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
        rw [hF0, hF1, ← real_add_real]
        apply eqv_trans (add_congr (eqv_trans (zero_add _) (mul_one ComplexVal.one))
          (eqv_trans (one_mul _) (eqv_trans (one_mul _) (sub_zero_eqv _))))
        exact eqv_symm (ofGaussian_add ⟨1, 0⟩ ⟨t, 0⟩)
    | succ s ih =>
        rcases ih with ⟨r, hr0, hr⟩
        have hIdx : 2 + (s + 1) = (2 + s) + 1 := by omega0
        rw [hIdx]
        refine ⟨r + 1 / ((Nat.factorial (2 + s) : Nat) : Rational) * t ^ (2 + s), ?_, ?_⟩
        · exact rat_add_nonneg hr0 (Arithmetic.mul_nonneg_direct
            (Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (Nat.factorial_pos (2 + s))).le)
            (Arithmetic.pow_nonneg_direct ht (2 + s)))
        · change Eqv (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨t, 0⟩) (2 + s)) _) _
          have hAddEq : 1 + t + (r + 1 / ((Nat.factorial (2 + s) : Nat) : Rational) * t ^ (2 + s)) =
              (1 + t + r) + 1 / ((Nat.factorial (2 + s) : Nat) : Rational) * t ^ (2 + s) := by ring1
          rw [hAddEq, ← real_add_real]
          apply eqv_trans (add_congr hr (eqv_refl _))
          apply eqv_trans _ (eqv_symm (ofGaussian_add _ _))
          apply add_congr (eqv_refl _)
          dsimp only [E]
          rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
          apply eqv_trans (mul_congr (eqv_refl _)
            (eqv_trans (pow_congr (sub_zero_eqv _) _) (eqv_symm (ofGaussian_pow ⟨t, 0⟩ _))))
          have hRPow : ∀ u : Nat, (⟨t, 0⟩ : Canonical) ^ u = ⟨t ^ u, 0⟩ := by
            intro u; induction u with
            | zero => rfl
            | succ w ihw => rw [pow_succ, pow_succ, ihw, real_mul_real]
          rw [hRPow]
          exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)
  rcases hPartGe N (Order.le_max_left _ _) with ⟨r, hr0, hr⟩
  refine ⟨r, hr0, ?_⟩
  have hEq : Eqv (ComplexVal.sub (expVal (ofGaussian ⟨t, 0⟩)) (ofGaussian ⟨1 + t + r, 0⟩))
      (ComplexVal.sub (ComplexVal.sub (expVal (ofGaussian ⟨t, 0⟩)) (ofGaussian ⟨1 + t, 0⟩)) (ofGaussian ⟨r, 0⟩)) := by
    rw [← real_add_real]
    apply eqv_trans (sub_congr (eqv_refl _) (ofGaussian_add _ _))
    apply eqv_trans (sub_eqv_add_neg _ _)
    apply eqv_trans (add_congr (eqv_refl _) (neg_add _ _))
    apply eqv_trans (eqv_symm (add_assoc _ _ _))
    exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg _ _)) (eqv_refl _)) (eqv_symm (sub_eqv_add_neg _ _))
  exact normLe_of_eqv hEq (normLe_of_eqv (sub_congr (eqv_refl _) hr) hTail)

private theorem realNonneg_expVal_neg_sub_one_sub {t : Rational} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    RealNonneg (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t, 0⟩)) := by
  intro eps hEps
  let E := (expRat 2 (by decide +kernel)).toAnalytic
  have hNegSq : (-t) ^ 2 = t ^ 2 := by ring1
  have hC : NormLe (ComplexVal.sub (ofGaussian ⟨-t, 0⟩) (ofGaussian E.center)) t := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff _ ht0).mpr (by rw [normSq_real, hNegSq]))
  let m := Nat.max 1 (E.evalCutoff t eps)
  let N := 2 * m
  have hTail : NormLe (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩))
      (AnalyticElement.partialSum E (ofGaussian ⟨-t, 0⟩) N)) eps := by
    have hLt : t < 2 := ht1.trans_lt (by decide +kernel)
    have hEq := expVal_eqv_eval (ofGaussian ⟨-t, 0⟩) 2 t (by decide +kernel) ht0 hLt
      ((normLe_ofGaussian_iff _ ht0).mpr (by rw [normSq_real, hNegSq]))
    exact normLe_of_eqv (sub_congr (eqv_symm hEq) (eqv_refl _))
      (AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨-t, 0⟩) t ht0
        (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt)
        hC eps hEps N (Nat.le_trans (Order.le_max_right 1 _) (Nat.le_mul_of_pos_left m (by decide : 0 < 2))))
  have hPairGe : ∀ k : Nat, 1 ≤ k → ∃ r : Rational, 0 ≤ r ∧
      Eqv (AnalyticElement.partialSum E (ofGaussian ⟨-t, 0⟩) (2 * k)) (ofGaussian ⟨1 - t + r, 0⟩) := by
    intro k hk
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction s with
    | zero =>
        refine ⟨0, Basic.le_refl 0, ?_⟩
        rw [Nat.add_zero, _root_.add_zero]
        change Eqv (ComplexVal.add (ComplexVal.add ComplexVal.zero
          (ComplexVal.mul (E.coeff 0) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨-t, 0⟩) (ofGaussian E.center)) 0)))
          (ComplexVal.mul (E.coeff 1) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨-t, 0⟩) (ofGaussian E.center)) 1)))
          (ofGaussian ⟨1 - t, 0⟩)
        dsimp only [E]
        rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff,
          expRat_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
        have hF0 : (⟨1 / ((Nat.factorial 0 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
        have hF1 : (⟨1 / ((Nat.factorial 1 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
        rw [hF0, hF1]
        have hSubEq : (⟨1 - t, 0⟩ : Canonical) = ⟨1, 0⟩ + ⟨-t, 0⟩ := by
          rw [real_add_real]; apply ext
          · change 1 - t = 1 + -t; ring1
          · rfl
        rw [hSubEq]
        apply eqv_trans (add_congr (eqv_trans (zero_add _) (mul_one ComplexVal.one))
          (eqv_trans (one_mul _) (eqv_trans (one_mul _) (sub_zero_eqv _))))
        exact eqv_symm (ofGaussian_add ⟨1, 0⟩ ⟨-t, 0⟩)
    | succ u ih =>
        rcases ih with ⟨r, hr0, hr⟩
        have hIdx : 2 * (1 + (u + 1)) = (2 * (1 + u) + 1) + 1 := by omega0
        rw [hIdx]
        let p := 2 * (1 + u)
        let pairVal : Rational :=
          1 / ((Nat.factorial p : Nat) : Rational) * (-t) ^ p +
          1 / ((Nat.factorial (p + 1) : Nat) : Rational) * (-t) ^ (p + 1)
        have hPairNN : 0 ≤ pairVal := by
          have hEvenPow : (-t) ^ p = t ^ p := by
            have go : ∀ n : Nat, (-t) ^ (2 * n) = t ^ (2 * n) := by
              intro n; induction n with
              | zero => rfl
              | succ w ihw =>
                  have hW : 2 * (w + 1) = (2 * w + 1) + 1 := by omega0
                  rw [hW, pow_succ, pow_succ, pow_succ, pow_succ, ihw]; ring1
            exact go (1 + u)
          have hOddPow : (-t) ^ (p + 1) = -(t ^ p * t) := by
            rw [pow_succ, hEvenPow]; ring1
          have hFacStep : ((Nat.factorial (p + 1) : Nat) : Rational) =
              ((p + 1 : Nat) : Rational) * ((Nat.factorial p : Nat) : Rational) := by
            rw [Nat.factorial_succ, NatCast.mul]
          have hFpPos : (0 : Rational) < ((Nat.factorial p : Nat) : Rational) :=
            natCast_rat_pos (Nat.factorial_pos p)
          have hDenPos : (0 : Rational) < ((Nat.factorial (p + 1) : Nat) : Rational) :=
            natCast_rat_pos (Nat.factorial_pos (p + 1))
          have hPairEq : pairVal = (t ^ p / ((Nat.factorial (p + 1) : Nat) : Rational)) *
              (((p + 1 : Nat) : Rational) - t) := by
            unfold pairVal
            rw [hEvenPow, hOddPow]
            apply mul_right_cancel_of_ne hDenPos.ne'
            rw [_root_.add_mul]
            have hT1 : 1 / ((Nat.factorial p : Nat) : Rational) * t ^ p *
                ((Nat.factorial (p + 1) : Nat) : Rational) = t ^ p * ((p + 1 : Nat) : Rational) := by
              rw [hFacStep]
              calc
                _ = (1 / ((Nat.factorial p : Nat) : Rational) * ((Nat.factorial p : Nat) : Rational)) *
                      (t ^ p * ((p + 1 : Nat) : Rational)) := by ring1
                _ = 1 * (t ^ p * ((p + 1 : Nat) : Rational)) := by rw [div_mul_cancel_of_ne 1 _ hFpPos.ne']
                _ = _ := _root_.one_mul _
            have hT2 : 1 / ((Nat.factorial (p + 1) : Nat) : Rational) * -(t ^ p * t) *
                ((Nat.factorial (p + 1) : Nat) : Rational) = -(t ^ p * t) := by
              calc
                _ = (1 / ((Nat.factorial (p + 1) : Nat) : Rational) * ((Nat.factorial (p + 1) : Nat) : Rational)) *
                      (-(t ^ p * t)) := by ring1
                _ = 1 * (-(t ^ p * t)) := by rw [div_mul_cancel_of_ne 1 _ hDenPos.ne']
                _ = _ := _root_.one_mul _
            have hR : t ^ p / ((Nat.factorial (p + 1) : Nat) : Rational) *
                (((p + 1 : Nat) : Rational) - t) * ((Nat.factorial (p + 1) : Nat) : Rational) =
                t ^ p * (((p + 1 : Nat) : Rational) - t) := by
              calc
                _ = (t ^ p / ((Nat.factorial (p + 1) : Nat) : Rational) * ((Nat.factorial (p + 1) : Nat) : Rational)) *
                      (((p + 1 : Nat) : Rational) - t) := by ring1
                _ = t ^ p * (((p + 1 : Nat) : Rational) - t) := by rw [div_mul_cancel_of_ne _ _ hDenPos.ne']
            rw [hT1, hT2, hR]; ring1
          rw [hPairEq]
          have h1LeP1 : (1 : Rational) ≤ ((p + 1 : Nat) : Rational) := by
            have h := natCast_le_direct (m := 1) (n := p + 1) (by omega0)
            rwa [Nat.cast_one] at h
          exact Arithmetic.mul_nonneg_direct
            (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct ht0 p) hDenPos.le)
            (Arithmetic.sub_nonneg_direct (Basic.le_trans _ _ _ ht1 h1LeP1))
        refine ⟨r + pairVal, rat_add_nonneg hr0 hPairNN, ?_⟩
        change Eqv (ComplexVal.add (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨-t, 0⟩) p) _) _) _
        have hTermEq : ∀ s : Nat, Eqv
            (ComplexVal.mul (E.coeff s) (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨-t, 0⟩) (ofGaussian E.center)) s))
            (ofGaussian ⟨1 / ((Nat.factorial s : Nat) : Rational) * (-t) ^ s, 0⟩) := by
          intro s; dsimp only [E]
          rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
          apply eqv_trans (mul_congr (eqv_refl _)
            (eqv_trans (pow_congr (sub_zero_eqv _) s) (eqv_symm (ofGaussian_pow ⟨-t, 0⟩ s))))
          have hRPow : ∀ w : Nat, (⟨-t, 0⟩ : Canonical) ^ w = ⟨(-t) ^ w, 0⟩ := by
            intro w; induction w with
            | zero => rfl
            | succ z ihz => rw [pow_succ, pow_succ, ihz, real_mul_real]
          rw [hRPow]
          exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)
        apply eqv_trans (add_congr (add_congr hr (hTermEq p)) (hTermEq (p + 1)))
        apply eqv_trans (add_assoc _ _ _)
        apply eqv_trans (add_congr (eqv_refl _)
          (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [real_add_real]; exact eqv_refl _)))
        apply eqv_trans (eqv_symm (ofGaussian_add _ _))
        rw [real_add_real]
        have hEq : 1 - t + r + pairVal = 1 - t + (r + pairVal) := by ring1
        rw [hEq]; exact eqv_refl _
  rcases hPairGe m (Order.le_max_left _ _) with ⟨r, hr0, hr⟩
  refine ⟨r, hr0, ?_⟩
  have hEq : Eqv (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t + r, 0⟩))
      (ComplexVal.sub (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t, 0⟩)) (ofGaussian ⟨r, 0⟩)) := by
    rw [← real_add_real]
    apply eqv_trans (sub_congr (eqv_refl _) (ofGaussian_add _ _))
    apply eqv_trans (sub_eqv_add_neg _ _)
    apply eqv_trans (add_congr (eqv_refl _) (neg_add _ _))
    apply eqv_trans (eqv_symm (add_assoc _ _ _))
    exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg _ _)) (eqv_refl _)) (eqv_symm (sub_eqv_add_neg _ _))
  exact normLe_of_eqv hEq (normLe_of_eqv (sub_congr (eqv_refl _) hr) hTail)

private theorem realNonneg_expVal_ge_one_add_val {v : ComplexVal} (hvNN : RealNonneg v) :
    RealNonneg (ComplexVal.sub (expVal v) (ComplexVal.add ComplexVal.one v)) := by
  apply realNonneg_of_approx
  intro eps hEps
  obtain ⟨B, hBEq⟩ : ∃ B : Rational, B = boundOf v + 1 := ⟨_, rfl⟩
  have hBNN : 0 ≤ B := by
    rw [hBEq]
    exact rat_add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two v)) (by decide +kernel)
  obtain ⟨L, hLEq⟩ : ∃ L : Rational, L = expLipConst B := ⟨_, rfl⟩
  have hLPos : 0 < L := by rw [hLEq]; exact expLipConst_pos B
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / (L + 1)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct hEps (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel)))
  have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
  rcases hvNN δ hδPos with ⟨t, ht0, ht⟩
  refine ⟨ComplexVal.sub (expVal (ofGaussian ⟨t, 0⟩)) (ofGaussian ⟨1 + t, 0⟩),
    realNonneg_expVal_sub_one_add ht0, ?_⟩
  have hVB : NormLe v B := normLe_mono (normLe_boundOf v) (by
    rw [hBEq]; have hD : boundOf v + 1 - boundOf v = 1 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1)))
  have hTB : NormLe (ofGaussian ⟨t, 0⟩) B :=
    normLe_mono (normLe_of_eqv (add_sub_cancel_eqv v (ofGaussian ⟨t, 0⟩))
      (normLe_add (normLe_boundOf v) (normLe_sub_symm ht)))
      (by rw [hBEq]; exact add_le_add_left_rat hδLe1 (boundOf v))
  have hLip : NormLe (ComplexVal.sub (expVal v) (expVal (ofGaussian ⟨t, 0⟩))) (δ * L) := by
    rw [hLEq]; exact expVal_lipschitz hBNN hVB hTB ht
  have hEq : Eqv
      (ComplexVal.sub (ComplexVal.sub (expVal v) (ComplexVal.add ComplexVal.one v))
        (ComplexVal.sub (expVal (ofGaussian ⟨t, 0⟩)) (ofGaussian ⟨1 + t, 0⟩)))
      (ComplexVal.sub (ComplexVal.sub (expVal v) (expVal (ofGaussian ⟨t, 0⟩)))
        (ComplexVal.sub v (ofGaussian ⟨t, 0⟩))) := by
    have h1t : Eqv (ofGaussian ⟨1 + t, 0⟩) (ComplexVal.add ComplexVal.one (ofGaussian ⟨t, 0⟩)) := by
      rw [← real_add_real]; exact ofGaussian_add ⟨1, 0⟩ ⟨t, 0⟩
    have hSub1 : Eqv (ComplexVal.sub (ComplexVal.add ComplexVal.one v) (ofGaussian ⟨1 + t, 0⟩))
        (ComplexVal.sub v (ofGaussian ⟨t, 0⟩)) := by
      apply eqv_trans (sub_congr (eqv_refl _) h1t)
      apply eqv_trans (sub_eqv_add_neg _ _)
      apply eqv_trans (add_congr (eqv_refl _) (neg_add ComplexVal.one (ofGaussian ⟨t, 0⟩)))
      apply eqv_trans (add_assoc ComplexVal.one v _)
      apply eqv_trans (add_congr (eqv_refl ComplexVal.one) (eqv_symm (add_assoc v (ComplexVal.neg ComplexVal.one) _)))
      apply eqv_trans (add_congr (eqv_refl ComplexVal.one)
        (add_congr (add_comm v (ComplexVal.neg ComplexVal.one)) (eqv_refl _)))
      apply eqv_trans (add_congr (eqv_refl ComplexVal.one) (add_assoc (ComplexVal.neg ComplexVal.one) v _))
      apply eqv_trans (eqv_symm (add_assoc ComplexVal.one (ComplexVal.neg ComplexVal.one) _))
      exact eqv_trans (add_congr (add_neg_eqv_zero ComplexVal.one) (eqv_refl _))
        (eqv_trans (zero_add _) (eqv_symm (sub_eqv_add_neg v (ofGaussian ⟨t, 0⟩))))
    exact eqv_trans (sub_sub_sub_eqv _ _ _ _) (sub_congr (eqv_refl _) hSub1)
  refine normLe_mono (normLe_of_eqv (eqv_symm hEq) (normLe_sub hLip ht)) ?_
  have hLe : δ ≤ eps / (L + 1) := by rw [hδEq]; exact Basic.min_le_right _ _
  have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe
    (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel : (0 : Rational) ≤ 1)).le
  rw [div_mul_cancel_of_ne eps _
    (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel : (0 : Rational) ≤ 1)).ne'] at hM
  have hEq2 : δ * L + δ = δ * (L + 1) := by ring1
  rwa [hEq2]

private theorem realNonneg_pow_aux {x : ComplexVal} (hx : RealNonneg x) :
    ∀ m : Nat, RealNonneg (ComplexVal.pow x m)
  | 0 => realNonneg_ofGaussian (by decide +kernel)
  | m + 1 => realNonneg_mul (realNonneg_pow_aux hx m) hx

private theorem realNonneg_expVal_real (x : Rational) : RealNonneg (expVal (ofGaussian ⟨x, 0⟩)) := by
  cases Basic.le_total 0 x with
  | inl hx0 =>
      have h1 := realNonneg_expVal_sub_one_add hx0
      exact realNonneg_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨1 + x, 0⟩) _)
        (realNonneg_add (realNonneg_ofGaussian (rat_add_nonneg (by decide +kernel) hx0)) h1)
  | inr hx0 =>
      have hNegNN : 0 ≤ -x := by
        have hN := Arithmetic.neg_le_neg_direct hx0
        have h0 : -(0 : Rational) = 0 := by ring1
        rwa [h0] at hN
      let k := ratCeilNat (-x)
      have hk1 : 1 ≤ k := by unfold k ratCeilNat; exact Nat.succ_pos _
      have hkPos : (0 : Rational) < ((k : Nat) : Rational) := natCast_rat_pos hk1
      have hu0 : 0 ≤ (-x) / ((k : Nat) : Rational) := Field.div_nonneg_direct hNegNN hkPos.le
      have hu1 : (-x) / ((k : Nat) : Rational) ≤ 1 := by
        apply (Field.div_le_iff_pos hkPos).mpr
        rw [_root_.one_mul]; exact le_ratCeilNat (-x)
      have hStepNN : RealNonneg (expVal (ofGaussian ⟨-((-x) / ((k : Nat) : Rational)), 0⟩)) :=
        realNonneg_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨1 - (-x) / ((k : Nat) : Rational), 0⟩) _)
          (realNonneg_add (realNonneg_ofGaussian (Arithmetic.sub_nonneg_direct hu1))
            (realNonneg_expVal_neg_sub_one_sub hu0 hu1))
      have hEqPow : Eqv (ComplexVal.pow (expVal (ofGaussian ⟨-((-x) / ((k : Nat) : Rational)), 0⟩)) k)
          (expVal (ofGaussian ⟨x, 0⟩)) := by
        apply eqv_trans (expVal_pow _ k)
        apply expVal_congr
        apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
        rw [real_mul_real]
        have hCancel : ((k : Nat) : Rational) * -((-x) / ((k : Nat) : Rational)) = x := by
          have h1 : ((k : Nat) : Rational) * -((-x) / ((k : Nat) : Rational)) =
              -((-x) / ((k : Nat) : Rational) * ((k : Nat) : Rational)) := by ring1
          rw [h1, div_mul_cancel_of_ne (-x) _ hkPos.ne']; ring1
        rw [hCancel]; exact eqv_refl _
      exact realNonneg_of_eqv hEqPow (realNonneg_pow_aux hStepNN k)

private theorem realNonneg_expVal_neg_sub_one_sub_all {t : Rational} (ht0 : 0 ≤ t) :
    RealNonneg (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t, 0⟩)) := by
  cases Basic.le_total t 1 with
  | inl ht1 => exact realNonneg_expVal_neg_sub_one_sub ht0 ht1
  | inr h1t =>
      have hSum := realNonneg_add (realNonneg_expVal_real (-t))
        (realNonneg_ofGaussian (Arithmetic.sub_nonneg_direct h1t))
      have hEq : Eqv (ComplexVal.add (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨t - 1, 0⟩))
          (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t, 0⟩)) := by
        apply eqv_trans (add_congr (eqv_refl _) (by
          have hNeg : (⟨t - 1, 0⟩ : Canonical) = -(⟨1 - t, 0⟩ : Canonical) := by
            apply ext
            · change t - 1 = -(1 - t); ring1
            · change (0 : Rational) = -0; ring1
          rw [hNeg]; exact ofGaussian_neg _))
        exact eqv_symm (sub_eqv_add_neg _ _)
      exact realNonneg_of_eqv hEq hSum

private theorem realNonneg_expVal_neg_ge_one_sub_val {v : ComplexVal} (hvNN : RealNonneg v) :
    RealNonneg (ComplexVal.sub (expVal (ComplexVal.neg v)) (ComplexVal.sub ComplexVal.one v)) := by
  apply realNonneg_of_approx
  intro eps hEps
  obtain ⟨B, hBEq⟩ : ∃ B : Rational, B = boundOf v + 1 := ⟨_, rfl⟩
  have hBNN : 0 ≤ B := by
    rw [hBEq]
    exact rat_add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two v)) (by decide +kernel)
  obtain ⟨L, hLEq⟩ : ∃ L : Rational, L = expLipConst B := ⟨_, rfl⟩
  have hLPos : 0 < L := by rw [hLEq]; exact expLipConst_pos B
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / (L + 1)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct hEps (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel)))
  have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
  rcases hvNN δ hδPos with ⟨t, ht0, hVT⟩
  refine ⟨ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t, 0⟩),
    realNonneg_expVal_neg_sub_one_sub_all ht0, ?_⟩
  have hNegT : Eqv (ComplexVal.neg (ofGaussian ⟨t, 0⟩)) (ofGaussian ⟨-t, 0⟩) := by
    have hN : (⟨-t, 0⟩ : Canonical) = -(⟨t, 0⟩ : Canonical) := by
      apply ext
      · rfl
      · change (0 : Rational) = -0; ring1
    rw [hN]; exact eqv_symm (ofGaussian_neg _)
  have hNegVT : NormLe (ComplexVal.sub (ComplexVal.neg v) (ofGaussian ⟨-t, 0⟩)) δ := by
    have hEq : Eqv (ComplexVal.neg (ComplexVal.sub v (ofGaussian ⟨t, 0⟩)))
        (ComplexVal.sub (ComplexVal.neg v) (ofGaussian ⟨-t, 0⟩)) :=
      eqv_trans (neg_sub _ _)
        (eqv_trans (sub_eqv_add_neg _ _)
          (eqv_trans (add_comm _ _)
            (eqv_trans (add_congr (eqv_refl _) (eqv_symm (neg_neg_eqv _)))
              (eqv_trans (eqv_symm (sub_eqv_add_neg _ _)) (sub_congr (eqv_refl _) hNegT)))))
    exact normLe_of_eqv hEq (normLe_neg hVT)
  have hVB : NormLe (ComplexVal.neg v) B := normLe_neg (normLe_mono (normLe_boundOf v) (by
    rw [hBEq]; have hD : boundOf v + 1 - boundOf v = 1 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))))
  have hTB : NormLe (ofGaussian ⟨-t, 0⟩) B := by
    have hT : NormLe (ofGaussian ⟨t, 0⟩) B :=
      normLe_mono (normLe_of_eqv (add_sub_cancel_eqv v (ofGaussian ⟨t, 0⟩))
        (normLe_add (normLe_boundOf v) (normLe_sub_symm hVT)))
        (by rw [hBEq]; exact add_le_add_left_rat hδLe1 (boundOf v))
    exact normLe_of_eqv hNegT (normLe_neg hT)
  have hLip : NormLe (ComplexVal.sub (expVal (ComplexVal.neg v)) (expVal (ofGaussian ⟨-t, 0⟩))) (δ * L) := by
    rw [hLEq]; exact expVal_lipschitz hBNN hVB hTB hNegVT
  have hEq : Eqv
      (ComplexVal.sub (ComplexVal.sub (expVal (ComplexVal.neg v)) (ComplexVal.sub ComplexVal.one v))
        (ComplexVal.sub (expVal (ofGaussian ⟨-t, 0⟩)) (ofGaussian ⟨1 - t, 0⟩)))
      (ComplexVal.add (ComplexVal.sub (expVal (ComplexVal.neg v)) (expVal (ofGaussian ⟨-t, 0⟩)))
        (ComplexVal.sub v (ofGaussian ⟨t, 0⟩))) := by
    have h1t : Eqv (ofGaussian ⟨1 - t, 0⟩) (ComplexVal.sub ComplexVal.one (ofGaussian ⟨t, 0⟩)) := by
      have hS : (⟨1 - t, 0⟩ : Canonical) = ⟨1, 0⟩ - ⟨t, 0⟩ := by
        apply ext
        · rfl
        · change (0 : Rational) = 0 - 0; ring1
      rw [hS]; exact ofGaussian_sub ⟨1, 0⟩ ⟨t, 0⟩
    have hSub1 : Eqv (ComplexVal.sub (ComplexVal.sub ComplexVal.one v) (ofGaussian ⟨1 - t, 0⟩))
        (ComplexVal.neg (ComplexVal.sub v (ofGaussian ⟨t, 0⟩))) := by
      apply eqv_trans (sub_congr (eqv_refl _) h1t)
      apply eqv_trans (sub_sub_sub_eqv ComplexVal.one v ComplexVal.one (ofGaussian ⟨t, 0⟩))
      apply eqv_trans (sub_congr (sub_self_eqv_zero ComplexVal.one) (eqv_refl _))
      exact eqv_trans (sub_eqv_add_neg ComplexVal.zero _) (zero_add _)
    apply eqv_trans (sub_sub_sub_eqv _ _ _ _)
    apply eqv_trans (sub_congr (eqv_refl _) hSub1)
    exact eqv_trans (sub_eqv_add_neg _ _) (add_congr (eqv_refl _) (neg_neg_eqv _))
  refine normLe_mono (normLe_of_eqv (eqv_symm hEq) (normLe_add hLip hVT)) ?_
  have hLe : δ ≤ eps / (L + 1) := by rw [hδEq]; exact Basic.min_le_right _ _
  have hDenPos : 0 < L + 1 := Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel)
  have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hDenPos.le
  rw [div_mul_cancel_of_ne eps _ hDenPos.ne'] at hM
  have hE : δ * L + δ = δ * (L + 1) := by ring1
  rwa [hE]

/-! ### Unconditional critical-strip continuation (`0 < Re(s) < 1`) -/

/-- **Unconditional critical-strip denominator lower bound**:
for every `s` with `s.re < 1`, `|1 - 2 · 2^{-s}| ≥ (1 - s.re) · (2 / 3) > 0`. -/
public theorem eta_factor_normGe_of_re_lt_one {s : Canonical} (hLt : s.re < 1) :
    NormGe
      (ComplexVal.sub ComplexVal.one
        (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s))))
      ((1 - s.re) * (2 / 3)) := by
  have hrPos : 0 < 1 - s.re := Arithmetic.sub_pos_direct hLt
  have hFactor : Eqv
      (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))
      (ComplexVal.mul
        (expVal (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0))))
        (expVal (ComplexVal.mul (ofGaussian ⟨0, -s.im⟩) (logNat 2 (by omega0))))) := by
    have h2Exp : Eqv (ofGaussian ⟨2, 0⟩) (expVal (logNat 2 (by omega0))) :=
      eqv_symm (expVal_logNat 2 (by omega0))
    have hSplit : (⟨1, 0⟩ : Canonical) + (-s) = ⟨1 - s.re, 0⟩ + ⟨0, -s.im⟩ := by
      apply ext
      · change 1 + -s.re = (1 - s.re) + 0; ring1
      · change 0 + -s.im = 0 + -s.im; ring1
    rw [natPow_eq_expVal]
    apply eqv_trans (mul_congr h2Exp (eqv_refl _))
    apply eqv_trans (eqv_symm (expVal_add _ _))
    apply eqv_trans (expVal_congr (by
      apply eqv_trans (add_congr (eqv_symm (one_mul _)) (mul_congr (eqv_symm (ofGaussian_neg s)) (eqv_refl _)))
      apply eqv_trans (eqv_symm (right_distrib _ _ _))
      apply eqv_trans (mul_congr
        (eqv_trans (eqv_symm (ofGaussian_add ⟨1, 0⟩ (-s))) (by rw [hSplit]; exact ofGaussian_add _ _)) (eqv_refl _))
      exact right_distrib _ _ _))
    exact expVal_add _ _
  have hLog2Ge : RealNonneg (ComplexVal.sub (logNat 2 (by omega0)) (ofGaussian ⟨2 / 3, 0⟩)) := by
    rw [logNat_eq_twoAtanhVal]
    have h23 : 2 * natLogArg 2 = 2 / 3 := by decide +kernel
    rw [← h23]
    exact realNonneg_twoAtanhVal_sub_two_mul (natLogArg_bounds (by omega0 : 1 ≤ 2)).1
      (natLogArg_bounds (by omega0 : 1 ≤ 2)).2
  have hLog2NN : RealNonneg (logNat 2 (by omega0)) :=
    realNonneg_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨2 / 3, 0⟩) (logNat 2 (by omega0)))
      (realNonneg_add (realNonneg_ofGaussian (by decide +kernel)) hLog2Ge)
  have hArgNN : RealNonneg (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0))) :=
    realNonneg_mul (realNonneg_ofGaussian hrPos.le) hLog2NN
  have hArgGe : RealNonneg (ComplexVal.sub
      (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0)))
      (ofGaussian ⟨(1 - s.re) * (2 / 3), 0⟩)) := by
    have hEq : Eqv (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩)
        (ComplexVal.sub (logNat 2 (by omega0)) (ofGaussian ⟨2 / 3, 0⟩)))
        (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0)))
          (ofGaussian ⟨(1 - s.re) * (2 / 3), 0⟩)) :=
      eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        (sub_congr (eqv_refl _) (eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)))
    exact realNonneg_of_eqv hEq (realNonneg_mul (realNonneg_ofGaussian hrPos.le) hLog2Ge)
  have hExpGe : NormGe (expVal (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0))))
      (1 + (1 - s.re) * (2 / 3)) := by
    apply normGe_of_realNonneg_sub
      (rat_add_nonneg (by decide +kernel) (Arithmetic.mul_nonneg_direct hrPos.le (by decide +kernel)))
    have hSum := realNonneg_add (realNonneg_expVal_ge_one_add_val hArgNN) hArgGe
    have hEq : Eqv
        (ComplexVal.add
          (ComplexVal.sub (expVal (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0))))
            (ComplexVal.add ComplexVal.one (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0)))))
          (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0)))
            (ofGaussian ⟨(1 - s.re) * (2 / 3), 0⟩)))
        (ComplexVal.sub (expVal (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0))))
          (ofGaussian ⟨1 + (1 - s.re) * (2 / 3), 0⟩)) := by
      rw [← real_add_real]
      apply eqv_trans _ (sub_congr (eqv_refl _) (eqv_symm (ofGaussian_add ⟨1, 0⟩ ⟨(1 - s.re) * (2 / 3), 0⟩)))
      set A := expVal (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0)))
      set B := ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0))
      set C := ofGaussian ⟨(1 - s.re) * (2 / 3), 0⟩
      apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (sub_eqv_add_neg _ _))
      apply eqv_trans (add_congr (add_congr (eqv_refl A) (neg_add ComplexVal.one B)) (eqv_refl _))
      apply eqv_trans (add_assoc A (ComplexVal.add (ComplexVal.neg ComplexVal.one) (ComplexVal.neg B)) _)
      apply eqv_trans (add_congr (eqv_refl A) (by
        apply eqv_trans (add_assoc (ComplexVal.neg ComplexVal.one) (ComplexVal.neg B)
          (ComplexVal.add B (ComplexVal.neg C)))
        apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (add_assoc (ComplexVal.neg B) B (ComplexVal.neg C))))
        apply eqv_trans (add_congr (eqv_refl _)
          (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero B)) (eqv_refl _)))
        apply eqv_trans (add_congr (eqv_refl _) (zero_add _))
        exact eqv_symm (neg_add ComplexVal.one C)))
      exact eqv_symm (sub_eqv_add_neg A (ComplexVal.add ComplexVal.one C))
    exact realNonneg_of_eqv hEq hSum
  have hUnitInvLe : NormLe (expVal (ComplexVal.mul (ofGaussian ⟨0, s.im⟩) (logNat 2 (by omega0)))) 1 := by
    have h0 : NormLe (natPow 2 (by omega0) (ofGaussian ⟨0, 0⟩)) 1 :=
      normLe_of_eqv (eqv_symm (natPow_ofNat 2 (by omega0) 0)) normLe_one
    have hS := natPow_normLe_of_re_le 2 (by omega0) (s1 := ⟨0, 0⟩) (s2 := ⟨0, -s.im⟩) (Basic.le_refl 0) h0
    rw [natPow_eq_expVal] at hS
    have hNeg : -(⟨0, -s.im⟩ : Canonical) = ⟨0, s.im⟩ := by
      apply ext
      · change -(0 : Rational) = 0; ring1
      · change -(-s.im) = s.im; ring1
    exact normLe_of_eqv (expVal_congr (mul_congr
      (eqv_trans (eqv_symm (ofGaussian_neg _)) (by rw [hNeg]; exact eqv_refl _)) (eqv_refl _))) hS
  have hTwoPowGe : NormGe (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))
      (1 + (1 - s.re) * (2 / 3)) := by
    have hCancel : Eqv
        (ComplexVal.mul
          (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))
          (expVal (ComplexVal.mul (ofGaussian ⟨0, s.im⟩) (logNat 2 (by omega0)))))
        (expVal (ComplexVal.mul (ofGaussian ⟨1 - s.re, 0⟩) (logNat 2 (by omega0)))) := by
      apply eqv_trans (mul_congr hFactor (eqv_refl _))
      apply eqv_trans (mul_assoc _ _ _)
      have hOne : Eqv
          (ComplexVal.mul
            (expVal (ComplexVal.mul (ofGaussian ⟨0, -s.im⟩) (logNat 2 (by omega0))))
            (expVal (ComplexVal.mul (ofGaussian ⟨0, s.im⟩) (logNat 2 (by omega0)))))
          ComplexVal.one := by
        apply eqv_trans (eqv_symm (expVal_add _ _))
        have hZ : Eqv
            (ComplexVal.add
              (ComplexVal.mul (ofGaussian ⟨0, -s.im⟩) (logNat 2 (by omega0)))
              (ComplexVal.mul (ofGaussian ⟨0, s.im⟩) (logNat 2 (by omega0))))
            ComplexVal.zero := by
          apply eqv_trans (eqv_symm (right_distrib _ _ _))
          have hSum0 : (⟨0, -s.im⟩ : Canonical) + ⟨0, s.im⟩ = 0 := by
            apply ext
            · change (0 : Rational) + 0 = 0; ring1
            · change -s.im + s.im = 0; ring1
          apply eqv_trans (mul_congr
            (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [hSum0]; exact eqv_refl _)) (eqv_refl _))
          exact zero_mul _
        exact eqv_trans (expVal_congr hZ) expVal_zero
      exact eqv_trans (mul_congr (eqv_refl _) hOne) (mul_one _)
    have hG := normGe_of_mul_normGe_normLe
      (rat_add_nonneg (by decide +kernel) (Arithmetic.mul_nonneg_direct hrPos.le (by decide +kernel)))
      (by decide +kernel : (0 : Rational) < 1)
      (normGe_of_eqv (eqv_symm hCancel) hExpGe) hUnitInvLe
    have hDiv1 : (1 + (1 - s.re) * (2 / 3)) / 1 = 1 + (1 - s.re) * (2 / 3) := by
      have h := div_mul_cancel_of_ne (1 + (1 - s.re) * (2 / 3)) 1 (by decide +kernel)
      rwa [_root_.mul_one] at h
    rwa [hDiv1] at hG
  have hSub := normGe_sub_of_normLe_normGe normLe_one hTwoPowGe (by
    have hA := add_le_add_left_rat
      (Arithmetic.mul_nonneg_direct hrPos.le (by decide +kernel : (0 : Rational) ≤ 2 / 3)) 1
    rwa [_root_.add_zero] at hA)
  have hSimp : 1 + (1 - s.re) * (2 / 3) - 1 = (1 - s.re) * (2 / 3) := by ring1
  rwa [hSimp] at hSub

/-- **Unconditional Riemann zeta function on the entire critical strip `0 < Re(s) < 1`**
(including the entire critical line `Re(s) = 1/2`), requiring zero external denominator proofs. -/
public def riemannZetaStrip (s : Canonical) (h0 : 0 < s.re) (h1 : s.re < 1) : ComplexVal :=
  riemannZetaCont s h0
    (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct h1) (by decide +kernel))
    (eta_factor_normGe_of_re_lt_one h1)

/-- `riemannZetaStrip` satisfies `(1 - 2 · 2^{-s}) · ζ(s) ≈ η(s)` everywhere on `0 < Re(s) < 1`. -/
public theorem riemannZetaStrip_mul_factor (s : Canonical) (h0 : 0 < s.re) (h1 : s.re < 1) :
    Eqv (ComplexVal.mul
          (ComplexVal.sub ComplexVal.one
            (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s))))
          (riemannZetaStrip s h0 h1))
        (dirichletEta s h0) :=
  riemannZetaCont_mul_factor s h0 _ (eta_factor_normGe_of_re_lt_one h1)

/-! ### Exact simple-pole residue theorem at `s = 1` (zero integrals) -/

private theorem realNonneg_natPow_real (n : Nat) (hn : 1 ≤ n) (a : Rational) :
    RealNonneg (natPow n hn (ofGaussian ⟨a, 0⟩)) := by
  -- `natPow n a = exp(-a * log n)`; for any `δ > 0`, approximate `log n` by `r ≥ 0` and apply `expVal_lipschitz`!
  apply realNonneg_of_approx
  intro eps hEps
  obtain ⟨B, hBEq⟩ : ∃ B : Rational, B = (1 + a ^ 2) * (boundOf (logNat n hn) + 1) := ⟨_, rfl⟩
  have h1a : 0 < 1 + a ^ 2 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct a)
  have hBNN : 0 ≤ B := by
    rw [hBEq]
    exact Arithmetic.mul_nonneg_direct h1a.le
      (rat_add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _)) (by decide +kernel))
  obtain ⟨L, hLEq⟩ : ∃ L : Rational, L = expLipConst B := ⟨_, rfl⟩
  have hLPos : 0 < L := by rw [hLEq]; exact expLipConst_pos B
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / ((1 + a ^ 2) * L)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel) (Field.div_pos_direct hEps (Arithmetic.mul_pos_direct h1a hLPos))
  have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
  have hLogNN : RealNonneg (logNat n hn) := by
    rw [logNat_eq_twoAtanhVal]
    have h2 := realNonneg_twoAtanhVal_sub_two_mul (natLogArg_bounds hn).1 (natLogArg_bounds hn).2
    exact realNonneg_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨2 * natLogArg n, 0⟩) _)
      (realNonneg_add (realNonneg_ofGaussian
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (natLogArg_bounds hn).1)) h2)
  rcases hLogNN δ hδPos with ⟨r, _, hr⟩
  refine ⟨expVal (ofGaussian ⟨(-a) * r, 0⟩), realNonneg_expVal_real ((-a) * r), ?_⟩
  have hANorm : NormLe (ofGaussian ⟨-a, 0⟩) (1 + a ^ 2) := by
    refine (normLe_ofGaussian_iff _ h1a.le).mpr ?_
    rw [normSq_real]
    have hD : (1 + a ^ 2) ^ 2 - (-a) ^ 2 = 1 + a ^ 2 + a ^ 2 * a ^ 2 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
      rat_add_nonneg (rat_add_nonneg (by decide +kernel) (Arithmetic.sq_nonneg_direct a))
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct a) (Arithmetic.sq_nonneg_direct a)))
  have hArgEq : Eqv (ComplexVal.mul (ComplexVal.neg (ofGaussian ⟨a, 0⟩)) (logNat n hn))
      (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn)) := by
    have hNegA : -(⟨a, 0⟩ : Canonical) = ⟨-a, 0⟩ := by
      apply ext
      · rfl
      · change -(0 : Rational) = 0; ring1
    exact mul_congr (eqv_trans (eqv_symm (ofGaussian_neg _)) (by rw [hNegA]; exact eqv_refl _)) (eqv_refl _)
  have hProdDiff : NormLe (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn))
      (ofGaussian ⟨(-a) * r, 0⟩)) ((1 + a ^ 2) * δ) := by
    rw [← real_mul_real]
    exact normLe_of_eqv (eqv_trans (ComplexVal.left_distrib_sub _ _ _)
      (sub_congr (eqv_refl _) (eqv_symm (ofGaussian_mul _ _)))) (normLe_mul hANorm hr)
  have h1B : NormLe (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn)) B :=
    normLe_mono (normLe_mul hANorm (normLe_boundOf _)) (by
      rw [hBEq]
      have hD : (1 + a ^ 2) * (boundOf (logNat n hn) + 1) - (1 + a ^ 2) * boundOf (logNat n hn) = 1 + a ^ 2 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ h1a.le))
  have h2B : NormLe (ofGaussian ⟨(-a) * r, 0⟩) B := by
    have hrB : NormLe (ofGaussian ⟨r, 0⟩) (boundOf (logNat n hn) + 1) :=
      normLe_mono (normLe_of_eqv (add_sub_cancel_eqv (logNat n hn) (ofGaussian ⟨r, 0⟩))
        (normLe_add (normLe_boundOf _) (normLe_sub_symm hr))) (add_le_add_left_rat hδLe1 _)
    rw [← real_mul_real, hBEq]
    exact normLe_of_eqv (eqv_symm (ofGaussian_mul _ _)) (normLe_mul hANorm hrB)
  have hLip : NormLe (ComplexVal.sub (expVal (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn)))
      (expVal (ofGaussian ⟨(-a) * r, 0⟩))) ((1 + a ^ 2) * δ * L) := by
    rw [hLEq]; exact expVal_lipschitz hBNN h1B h2B hProdDiff
  have hFinal : NormLe (ComplexVal.sub (natPow n hn (ofGaussian ⟨a, 0⟩))
      (expVal (ofGaussian ⟨(-a) * r, 0⟩))) ((1 + a ^ 2) * δ * L) := by
    rw [natPow_eq_expVal]
    exact normLe_of_eqv (sub_congr (eqv_symm (expVal_congr hArgEq)) (eqv_refl _)) hLip
  refine normLe_mono hFinal ?_
  have hLe : δ ≤ eps / ((1 + a ^ 2) * L) := by rw [hδEq]; exact Basic.min_le_right _ _
  have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe (Arithmetic.mul_pos_direct h1a hLPos).le
  rw [div_mul_cancel_of_ne eps _ (Arithmetic.mul_pos_direct h1a hLPos).ne'] at hM
  have hE : δ * ((1 + a ^ 2) * L) = (1 + a ^ 2) * δ * L := by ring1
  rwa [hE] at hM

/-- **Global integral-test bound and exact simple-pole residue of `ζ(s)` at `s = 1`**:
for every rational `σ > 1`, `|(σ - 1) · ζ(σ) - 1| ≤ σ - 1`, giving `1 ≤ (σ - 1) · ζ(σ) ≤ σ`
globally and `lim_{σ → 1⁺} (σ - 1) · ζ(σ) = 1` constructively with zero integrals or derivatives. -/
public theorem riemannZeta_simple_pole_residue {σ : Rational} (h1 : 1 < σ) :
    NormLe (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨σ - 1, 0⟩) (riemannZeta ⟨σ, 0⟩ h1)) ComplexVal.one)
      (σ - 1) := by
  let r : Rational := σ - 1
  have hrPos : 0 < r := Arithmetic.sub_pos_direct h1
  have hSigmaEq : (⟨σ, 0⟩ : Canonical) = ⟨1 + r, 0⟩ := by
    apply ext
    · change σ = 1 + (σ - 1); ring1
    · rfl
  have hStepBounds : ∀ (n : Nat) (hn : 1 ≤ n),
      RealNonneg (ComplexVal.sub
        (ComplexVal.sub (natPow n hn (ofGaussian ⟨r, 0⟩)) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩)))
        (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨σ, 0⟩)))) ∧
      RealNonneg (ComplexVal.sub
        (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow n hn (ofGaussian ⟨σ, 0⟩)))
        (ComplexVal.sub (natPow n hn (ofGaussian ⟨r, 0⟩)) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩)))) := by
    intro n hn
    let u := ComplexVal.sub (logNat (n + 1) (Nat.succ_pos n)) (logNat n hn)
    have hArgEq : (((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
        (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational)) = 1 / (2 * ((n : Nat) : Rational) + 1) := by
      rw [NatCast.add, Nat.cast_one]
      have h1' : ((n : Nat) : Rational) + 1 - ((n : Nat) : Rational) = 1 := by ring1
      have h2' : ((n : Nat) : Rational) + 1 + ((n : Nat) : Rational) = 2 * ((n : Nat) : Rational) + 1 := by ring1
      rw [h1', h2']
    have huEq := logNat_sub_eqv_twoAtanhVal hn (Nat.le_succ n)
    have huGe : RealNonneg (ComplexVal.sub u (ofGaussian ⟨1 / ((n + 1 : Nat) : Rational), 0⟩)) := by
      have h2x := realNonneg_twoAtanhVal_sub_two_mul
        (natRatioArg_bounds hn (Nat.le_succ n)).1 (natRatioArg_bounds hn (Nat.le_succ n)).2
      have h2xGe : 1 / ((n + 1 : Nat) : Rational) ≤
          2 * ((((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
            (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))) := by
        rw [hArgEq]
        have hN1Pos : (0 : Rational) < ((n + 1 : Nat) : Rational) := natCast_rat_pos (Nat.succ_pos n)
        have h2n1Pos : (0 : Rational) < 2 * ((n : Nat) : Rational) + 1 :=
          Arithmetic.add_pos_of_pos_of_nonneg_direct
            (Arithmetic.mul_pos_direct (by decide +kernel) (natCast_rat_pos hn)) (by decide +kernel)
        have hProdPos : 0 < ((n + 1 : Nat) : Rational) * (2 * ((n : Nat) : Rational) + 1) :=
          Arithmetic.mul_pos_direct hN1Pos h2n1Pos
        apply Arithmetic.le_of_mul_le_mul_right_direct _ hProdPos
        have hL : 1 / ((n + 1 : Nat) : Rational) * (((n + 1 : Nat) : Rational) * (2 * ((n : Nat) : Rational) + 1)) =
            2 * ((n : Nat) : Rational) + 1 := by
          calc _ = (1 / ((n + 1 : Nat) : Rational) * ((n + 1 : Nat) : Rational)) *
                (2 * ((n : Nat) : Rational) + 1) := by ring1
            _ = 1 * (2 * ((n : Nat) : Rational) + 1) := by rw [div_mul_cancel_of_ne 1 _ hN1Pos.ne']
            _ = _ := _root_.one_mul _
        have hR : 2 * (1 / (2 * ((n : Nat) : Rational) + 1)) *
            (((n + 1 : Nat) : Rational) * (2 * ((n : Nat) : Rational) + 1)) = 2 * ((n + 1 : Nat) : Rational) := by
          calc _ = 2 * ((n + 1 : Nat) : Rational) *
                (1 / (2 * ((n : Nat) : Rational) + 1) * (2 * ((n : Nat) : Rational) + 1)) := by ring1
            _ = 2 * ((n + 1 : Nat) : Rational) * 1 := by rw [div_mul_cancel_of_ne 1 _ h2n1Pos.ne']
            _ = _ := _root_.mul_one _
        rw [hL, hR, NatCast.add, Nat.cast_one]
        have hD : 2 * (((n : Nat) : Rational) + 1) - (2 * ((n : Nat) : Rational) + 1) = 1 := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))
      have hSum := realNonneg_add (realNonneg_of_eqv (sub_congr (eqv_symm huEq) (eqv_refl _)) h2x)
        (realNonneg_ofGaussian (Arithmetic.sub_nonneg_direct h2xGe))
      have hRearr : Eqv
          (ComplexVal.add
            (ComplexVal.sub u (ofGaussian ⟨2 * ((((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
              (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))), 0⟩))
            (ofGaussian ⟨2 * ((((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
              (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))) - 1 / ((n + 1 : Nat) : Rational), 0⟩))
          (ComplexVal.sub u (ofGaussian ⟨1 / ((n + 1 : Nat) : Rational), 0⟩)) := by
        apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (eqv_refl _))
        apply eqv_trans (add_assoc _ _ _)
        apply eqv_trans (add_congr (eqv_refl u) (by
          apply eqv_trans (add_congr (eqv_symm (ofGaussian_neg _)) (eqv_refl _))
          apply eqv_trans (eqv_symm (ofGaussian_add _ _))
          have hC : -(⟨2 * ((((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
              (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))), 0⟩ : Canonical) +
              ⟨2 * ((((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
              (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))) - 1 / ((n + 1 : Nat) : Rational), 0⟩ =
              -(⟨1 / ((n + 1 : Nat) : Rational), 0⟩ : Canonical) := by
            apply ext
            · change -(2 * _) + (2 * _ - 1 / ((n + 1 : Nat) : Rational)) = -(1 / ((n + 1 : Nat) : Rational)); ring1
            · change -(0 : Rational) + 0 = -0; ring1
          rw [hC]; exact ofGaussian_neg _))
        exact eqv_symm (sub_eqv_add_neg _ _)
      exact realNonneg_of_eqv hRearr hSum
    have huNN : RealNonneg u :=
      realNonneg_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨1 / ((n + 1 : Nat) : Rational), 0⟩) u)
        (realNonneg_add (realNonneg_ofGaussian
          (Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (Nat.succ_pos n)).le)) huGe)
    have hExpU : Eqv (expVal u) (ofGaussian ⟨1 + 1 / ((n : Nat) : Rational), 0⟩) := by
      apply eqv_trans (expVal_congr huEq)
      apply eqv_trans (expVal_twoAtanhVal (natRatioArg_bounds hn (Nat.le_succ n)).1
        (natRatioArg_bounds hn (Nat.le_succ n)).2)
      have hSimp : (1 + (((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
            (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))) /
          (1 - (((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
            (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational))) =
          1 + 1 / ((n : Nat) : Rational) := by
        rw [hArgEq]
        have hnPos : (0 : Rational) < ((n : Nat) : Rational) := natCast_rat_pos hn
        have h2n1Pos : (0 : Rational) < 2 * ((n : Nat) : Rational) + 1 :=
          Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.mul_pos_direct (by decide +kernel) hnPos)
            (by decide +kernel)
        have hNum : 1 + 1 / (2 * ((n : Nat) : Rational) + 1) =
            (2 * ((n : Nat) : Rational) + 2) / (2 * ((n : Nat) : Rational) + 1) := by
          apply mul_right_cancel_of_ne h2n1Pos.ne'
          rw [_root_.add_mul, _root_.one_mul, div_mul_cancel_of_ne 1 _ h2n1Pos.ne',
            div_mul_cancel_of_ne _ _ h2n1Pos.ne']; ring1
        have hDen : 1 - 1 / (2 * ((n : Nat) : Rational) + 1) =
            (2 * ((n : Nat) : Rational)) / (2 * ((n : Nat) : Rational) + 1) := by
          apply mul_right_cancel_of_ne h2n1Pos.ne'
          rw [_root_.sub_mul, _root_.one_mul, div_mul_cancel_of_ne 1 _ h2n1Pos.ne',
            div_mul_cancel_of_ne _ _ h2n1Pos.ne']; ring1
        rw [hNum, hDen]
        have hDenPos : 0 < (2 * ((n : Nat) : Rational)) / (2 * ((n : Nat) : Rational) + 1) :=
          Field.div_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hnPos) h2n1Pos
        apply mul_right_cancel_of_ne hDenPos.ne'
        rw [div_mul_cancel_of_ne _ _ hDenPos.ne']
        apply mul_right_cancel_of_ne h2n1Pos.ne'
        rw [div_mul_cancel_of_ne _ _ h2n1Pos.ne']
        symm
        calc
          (1 + 1 / ((n : Nat) : Rational)) * (2 * ((n : Nat) : Rational) / (2 * ((n : Nat) : Rational) + 1)) *
              (2 * ((n : Nat) : Rational) + 1) =
            (1 + 1 / ((n : Nat) : Rational)) * (2 * ((n : Nat) : Rational) / (2 * ((n : Nat) : Rational) + 1) *
              (2 * ((n : Nat) : Rational) + 1)) := by ring1
          _ = (1 + 1 / ((n : Nat) : Rational)) * (2 * ((n : Nat) : Rational)) := by
                rw [div_mul_cancel_of_ne _ _ h2n1Pos.ne']
          _ = 2 * ((n : Nat) : Rational) + 2 * (1 / ((n : Nat) : Rational) * ((n : Nat) : Rational)) := by ring1
          _ = 2 * ((n : Nat) : Rational) + 2 := by rw [div_mul_cancel_of_ne 1 _ hnPos.ne']; ring1
      rw [hSimp]; exact eqv_refl _
    have huLe : RealNonneg (ComplexVal.sub (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) u) := by
      have h1 := realNonneg_expVal_ge_one_add_val huNN
      have hEq : Eqv (ComplexVal.sub (expVal u) (ComplexVal.add ComplexVal.one u))
          (ComplexVal.sub (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) u) := by
        apply eqv_trans (sub_congr hExpU (eqv_refl _))
        rw [← real_add_real]
        apply eqv_trans (sub_congr (ofGaussian_add ⟨1, 0⟩ ⟨1 / ((n : Nat) : Rational), 0⟩) (eqv_refl _))
        apply eqv_trans (sub_eqv_add_neg _ _)
        apply eqv_trans (add_congr (eqv_refl _) (neg_add ComplexVal.one u))
        apply eqv_trans (add_assoc ComplexVal.one _ _)
        apply eqv_trans (add_congr (eqv_refl ComplexVal.one) (eqv_symm (add_assoc _ (ComplexVal.neg ComplexVal.one) _)))
        apply eqv_trans (add_congr (eqv_refl ComplexVal.one)
          (add_congr (add_comm _ (ComplexVal.neg ComplexVal.one)) (eqv_refl _)))
        apply eqv_trans (add_congr (eqv_refl ComplexVal.one) (add_assoc (ComplexVal.neg ComplexVal.one) _ _))
        apply eqv_trans (eqv_symm (add_assoc ComplexVal.one (ComplexVal.neg ComplexVal.one) _))
        exact eqv_trans (add_congr (add_neg_eqv_zero ComplexVal.one) (eqv_refl _))
          (eqv_trans (zero_add _) (eqv_symm (sub_eqv_add_neg _ _)))
      exact realNonneg_of_eqv hEq h1
    let ru := ComplexVal.mul (ofGaussian ⟨r, 0⟩) u
    have hruNN : RealNonneg ru := realNonneg_mul (realNonneg_ofGaussian hrPos.le) huNN
    have hruGe : RealNonneg (ComplexVal.sub ru (ofGaussian ⟨r / ((n + 1 : Nat) : Rational), 0⟩)) := by
      have hEq : Eqv (ComplexVal.mul (ofGaussian ⟨r, 0⟩)
          (ComplexVal.sub u (ofGaussian ⟨1 / ((n + 1 : Nat) : Rational), 0⟩)))
          (ComplexVal.sub ru (ofGaussian ⟨r / ((n + 1 : Nat) : Rational), 0⟩)) := by
        apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        apply sub_congr (eqv_refl _)
        apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
        rw [real_mul_real]
        have hM : r * (1 / ((n + 1 : Nat) : Rational)) = r / ((n + 1 : Nat) : Rational) := by
          change r * (1 * _) = r * _; ring1
        rw [hM]; exact eqv_refl _
      exact realNonneg_of_eqv hEq (realNonneg_mul (realNonneg_ofGaussian hrPos.le) huGe)
    have hruLe : RealNonneg (ComplexVal.sub (ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩) ru) := by
      have hEq : Eqv (ComplexVal.mul (ofGaussian ⟨r, 0⟩)
          (ComplexVal.sub (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) u))
          (ComplexVal.sub (ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩) ru) := by
        apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        apply sub_congr _ (eqv_refl _)
        apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
        rw [real_mul_real]
        have hM : r * (1 / ((n : Nat) : Rational)) = r / ((n : Nat) : Rational) := by
          change r * (1 * _) = r * _; ring1
        rw [hM]; exact eqv_refl _
      exact realNonneg_of_eqv hEq (realNonneg_mul (realNonneg_ofGaussian hrPos.le) huLe)
    constructor
    · have hFac : Eqv
          (ComplexVal.mul (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩))
            (ComplexVal.add
              (ComplexVal.sub (expVal ru) (ComplexVal.add ComplexVal.one ru))
              (ComplexVal.sub ru (ofGaussian ⟨r / ((n + 1 : Nat) : Rational), 0⟩))))
          (ComplexVal.sub
            (ComplexVal.sub (natPow n hn (ofGaussian ⟨r, 0⟩)) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩)))
            (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨σ, 0⟩)))) := by
        have hInner : Eqv
            (ComplexVal.add
              (ComplexVal.sub (expVal ru) (ComplexVal.add ComplexVal.one ru))
              (ComplexVal.sub ru (ofGaussian ⟨r / ((n + 1 : Nat) : Rational), 0⟩)))
            (ComplexVal.sub (ComplexVal.sub (expVal ru) ComplexVal.one)
              (ofGaussian ⟨r / ((n + 1 : Nat) : Rational), 0⟩)) := by
          apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (sub_eqv_add_neg _ _))
          apply eqv_trans (add_congr (add_congr (eqv_refl _) (neg_add ComplexVal.one ru)) (eqv_refl _))
          apply eqv_trans (add_assoc (expVal ru) (ComplexVal.add (ComplexVal.neg ComplexVal.one) (ComplexVal.neg ru)) _)
          apply eqv_trans (add_congr (eqv_refl (expVal ru)) (by
            apply eqv_trans (add_assoc (ComplexVal.neg ComplexVal.one) (ComplexVal.neg ru) _)
            apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (add_assoc (ComplexVal.neg ru) ru _)))
            apply eqv_trans (add_congr (eqv_refl _)
              (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero ru)) (eqv_refl _)))
            exact add_congr (eqv_refl _) (zero_add _)))
          apply eqv_trans (eqv_symm (add_assoc (expVal ru) (ComplexVal.neg ComplexVal.one) _))
          exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg _ _)) (eqv_refl _)) (eqv_symm (sub_eqv_add_neg _ _))
        have hExpProd : Eqv (ComplexVal.mul (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩)) (expVal ru))
            (natPow n hn (ofGaussian ⟨r, 0⟩)) := by
          rw [natPow_eq_expVal, natPow_eq_expVal]
          dsimp only [ru, u]
          apply eqv_trans (eqv_symm (expVal_add _ _))
          apply expVal_congr
          apply eqv_trans (add_congr (neg_mul _ _) (ComplexVal.left_distrib_sub _ _ _))
          apply eqv_trans (add_congr (eqv_refl _) (sub_eqv_add_neg _ _))
          apply eqv_trans (eqv_symm (add_assoc _ _ _))
          apply eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero _)) (eqv_refl _))
          exact eqv_trans (zero_add _) (eqv_symm (neg_mul _ _))
        have hShiftPow : Eqv
            (ComplexVal.mul (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩))
              (ofGaussian ⟨r / ((n + 1 : Nat) : Rational), 0⟩))
            (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨σ, 0⟩))) := by
          have hDivSplit : (⟨r / ((n + 1 : Nat) : Rational), 0⟩ : Canonical) =
              ⟨r, 0⟩ * ⟨1 / ((n + 1 : Nat) : Rational), 0⟩ := by
            rw [real_mul_real]; apply ext
            · change r / ((n + 1 : Nat) : Rational) = r * (1 / ((n + 1 : Nat) : Rational))
              change r * _ = r * (1 * _); ring1
            · rfl
          have h1Pow : Eqv (ofGaussian ⟨1 / ((n + 1 : Nat) : Rational), 0⟩)
              (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨((1 : Nat) : Rational), 0⟩)) := by
            have h := natPow_ofNat (n + 1) (Nat.succ_pos n) 1
            rw [pow_one] at h; exact eqv_symm h
          rw [hDivSplit, hSigmaEq]
          apply eqv_trans (mul_congr (eqv_refl _) (ofGaussian_mul _ _))
          apply eqv_trans (eqv_symm (mul_assoc _ _ _))
          apply eqv_trans (mul_congr (mul_comm _ _) (eqv_refl _))
          apply eqv_trans (mul_assoc _ _ _)
          apply mul_congr (eqv_refl _)
          apply eqv_trans (mul_congr (eqv_refl _) h1Pow)
          apply eqv_trans (mul_comm _ _)
          apply eqv_trans (eqv_symm (natPow_add_exp (n + 1) (Nat.succ_pos n) _ _))
          exact natPow_congr _ _ (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [real_add_real]; exact eqv_refl _))
        apply eqv_trans (mul_congr (eqv_refl _) hInner)
        apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        exact sub_congr (eqv_trans (ComplexVal.left_distrib_sub _ _ _) (sub_congr hExpProd (mul_one _))) hShiftPow
      exact realNonneg_of_eqv hFac (realNonneg_mul (realNonneg_natPow_real (n + 1) (Nat.succ_pos n) r)
        (realNonneg_add (realNonneg_expVal_ge_one_add_val hruNN) hruGe))
    · have hFac : Eqv
          (ComplexVal.mul (natPow n hn (ofGaussian ⟨r, 0⟩))
            (ComplexVal.add
              (ComplexVal.sub (expVal (ComplexVal.neg ru)) (ComplexVal.sub ComplexVal.one ru))
              (ComplexVal.sub (ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩) ru)))
          (ComplexVal.sub
            (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow n hn (ofGaussian ⟨σ, 0⟩)))
            (ComplexVal.sub (natPow n hn (ofGaussian ⟨r, 0⟩))
              (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩)))) := by
        have hInner : Eqv
            (ComplexVal.add
              (ComplexVal.sub (expVal (ComplexVal.neg ru)) (ComplexVal.sub ComplexVal.one ru))
              (ComplexVal.sub (ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩) ru))
            (ComplexVal.sub (ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩)
              (ComplexVal.sub ComplexVal.one (expVal (ComplexVal.neg ru)))) := by
          set E := expVal (ComplexVal.neg ru)
          set C := ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩
          have hL : Eqv (ComplexVal.add (ComplexVal.sub E (ComplexVal.sub ComplexVal.one ru)) (ComplexVal.sub C ru))
              (ComplexVal.add C (ComplexVal.add (ComplexVal.neg ComplexVal.one) E)) := by
            apply eqv_trans (add_congr (eqv_trans (sub_eqv_add_neg _ _)
              (add_congr (eqv_refl E) (eqv_trans (neg_sub ComplexVal.one ru) (sub_eqv_add_neg ru ComplexVal.one))))
              (sub_eqv_add_neg C ru))
            apply eqv_trans (add_assoc E (ComplexVal.add ru (ComplexVal.neg ComplexVal.one))
              (ComplexVal.add C (ComplexVal.neg ru)))
            apply eqv_trans (add_congr (eqv_refl E) (by
              apply eqv_trans (add_assoc ru (ComplexVal.neg ComplexVal.one) (ComplexVal.add C (ComplexVal.neg ru)))
              apply eqv_trans (add_congr (eqv_refl ru)
                (add_comm (ComplexVal.neg ComplexVal.one) (ComplexVal.add C (ComplexVal.neg ru))))
              apply eqv_trans (add_congr (eqv_refl ru)
                (add_assoc C (ComplexVal.neg ru) (ComplexVal.neg ComplexVal.one)))
              apply eqv_trans (add_congr (eqv_refl ru)
                (add_comm C (ComplexVal.add (ComplexVal.neg ru) (ComplexVal.neg ComplexVal.one))))
              apply eqv_trans (eqv_symm (add_assoc ru
                (ComplexVal.add (ComplexVal.neg ru) (ComplexVal.neg ComplexVal.one)) C))
              apply eqv_trans (add_congr (eqv_trans (eqv_symm (add_assoc ru (ComplexVal.neg ru)
                (ComplexVal.neg ComplexVal.one)))
                (eqv_trans (add_congr (add_neg_eqv_zero ru) (eqv_refl _)) (zero_add _))) (eqv_refl C))
              exact add_comm (ComplexVal.neg ComplexVal.one) C))
            apply eqv_trans (add_comm E (ComplexVal.add C (ComplexVal.neg ComplexVal.one)))
            exact add_assoc C (ComplexVal.neg ComplexVal.one) E
          have hR : Eqv (ComplexVal.sub C (ComplexVal.sub ComplexVal.one E))
              (ComplexVal.add C (ComplexVal.add (ComplexVal.neg ComplexVal.one) E)) :=
            eqv_trans (sub_eqv_add_neg _ _)
              (add_congr (eqv_refl C) (eqv_trans (neg_sub ComplexVal.one E)
                (eqv_trans (sub_eqv_add_neg E ComplexVal.one) (add_comm E (ComplexVal.neg ComplexVal.one)))))
          exact eqv_trans hL (eqv_symm hR)
        have hExpNegProd : Eqv (ComplexVal.mul (natPow n hn (ofGaussian ⟨r, 0⟩)) (expVal (ComplexVal.neg ru)))
            (natPow (n + 1) (Nat.succ_pos n) (ofGaussian ⟨r, 0⟩)) := by
          rw [natPow_eq_expVal, natPow_eq_expVal]
          dsimp only [ru, u]
          apply eqv_trans (eqv_symm (expVal_add _ _))
          apply expVal_congr
          apply eqv_trans (add_congr (neg_mul _ _) (eqv_trans (neg_congr (ComplexVal.left_distrib_sub _ _ _))
            (eqv_trans (neg_sub _ _) (sub_eqv_add_neg _ _))))
          apply eqv_trans (eqv_symm (add_assoc _ _ _))
          apply eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero _)) (eqv_refl _))
          exact eqv_trans (zero_add _) (eqv_symm (neg_mul _ _))
        have hShiftPow : Eqv
            (ComplexVal.mul (natPow n hn (ofGaussian ⟨r, 0⟩)) (ofGaussian ⟨r / ((n : Nat) : Rational), 0⟩))
            (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow n hn (ofGaussian ⟨σ, 0⟩))) := by
          have hDivSplit : (⟨r / ((n : Nat) : Rational), 0⟩ : Canonical) =
              ⟨r, 0⟩ * ⟨1 / ((n : Nat) : Rational), 0⟩ := by
            rw [real_mul_real]; apply ext
            · change r / ((n : Nat) : Rational) = r * (1 / ((n : Nat) : Rational))
              change r * _ = r * (1 * _); ring1
            · rfl
          have h1Pow : Eqv (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩)
              (natPow n hn (ofGaussian ⟨((1 : Nat) : Rational), 0⟩)) := by
            have h := natPow_ofNat n hn 1
            rw [pow_one] at h; exact eqv_symm h
          rw [hDivSplit, hSigmaEq]
          apply eqv_trans (mul_congr (eqv_refl _) (ofGaussian_mul _ _))
          apply eqv_trans (eqv_symm (mul_assoc _ _ _))
          apply eqv_trans (mul_congr (mul_comm _ _) (eqv_refl _))
          apply eqv_trans (mul_assoc _ _ _)
          apply mul_congr (eqv_refl _)
          apply eqv_trans (mul_congr (eqv_refl _) h1Pow)
          apply eqv_trans (mul_comm _ _)
          apply eqv_trans (eqv_symm (natPow_add_exp n hn _ _))
          exact natPow_congr _ _ (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [real_add_real]; exact eqv_refl _))
        apply eqv_trans (mul_congr (eqv_refl _) hInner)
        apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        exact sub_congr hShiftPow
          (eqv_trans (ComplexVal.left_distrib_sub _ _ _) (sub_congr (mul_one _) hExpNegProd))
      exact realNonneg_of_eqv hFac (realNonneg_mul (realNonneg_natPow_real n hn r)
        (realNonneg_add (realNonneg_expVal_neg_ge_one_sub_val hruNN) hruLe))
  have hTele : ∀ N : Nat, Eqv
      (ComplexVal.prefixSum (fun j => ComplexVal.sub
        (natPow (j + 1) (Nat.succ_pos j) (ofGaussian ⟨r, 0⟩))
        (natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨r, 0⟩))) N)
      (ComplexVal.sub ComplexVal.one (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩))) := by
    intro N; induction N with
    | zero => exact eqv_symm (eqv_trans (sub_congr (eqv_refl _) (natPow_one _)) (sub_self_eqv_zero _))
    | succ k ih =>
        rw [ComplexVal.prefixSum_succ]
        apply eqv_trans (add_congr ih (eqv_refl _))
        set a := natPow (k + 1) (Nat.succ_pos k) (ofGaussian ⟨r, 0⟩)
        set b := natPow (k + 2) (Nat.succ_pos _) (ofGaussian ⟨r, 0⟩)
        apply eqv_trans (add_congr (sub_eqv_add_neg ComplexVal.one a) (sub_eqv_add_neg a b))
        apply eqv_trans (add_assoc ComplexVal.one (ComplexVal.neg a) (ComplexVal.add a (ComplexVal.neg b)))
        apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (add_assoc (ComplexVal.neg a) a (ComplexVal.neg b))))
        apply eqv_trans (add_congr (eqv_refl _)
          (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero a)) (eqv_refl _)))
        exact eqv_trans (add_congr (eqv_refl _) (zero_add _)) (eqv_symm (sub_eqv_add_neg _ _))
  have hLo : RealNonneg (ComplexVal.sub
      (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (riemannZeta ⟨σ, 0⟩ h1)) ComplexVal.one) := by
    apply realNonneg_of_approx
    intro eps hEps
    have hHalf : 0 < eps / 2 := half_pos hEps
    have hHalfR : 0 < (eps / 2) / r := Field.div_pos_direct hHalf hrPos
    let d := condExp (r + 1)
    let m1 := ratCeilNat (2 / eps)
    let K := ratCeilNat (2 * ((condBase σ : Nat) : Rational) / ((eps / 2) / r))
    let N := Nat.max (m1 ^ d) ((condBase σ) ^ K)
    have hm1Ge : 1 ≤ m1 := by unfold m1 ratCeilNat; exact Nat.succ_pos _
    have hDecay : NormLe (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)) (eps / 2) := by
      have hDec := natPow_re_pos_decay (s := ⟨r, 0⟩) hrPos hm1Ge (Nat.le_trans (Order.le_max_left _ _) (Nat.le_succ N))
      refine normLe_mono hDec ?_
      have hm1Pos : (0 : Rational) < ((m1 : Nat) : Rational) := natCast_rat_pos hm1Ge
      apply (Field.div_le_iff_pos hm1Pos).mpr
      have hCeil : 2 / eps ≤ ((m1 : Nat) : Rational) := le_ratCeilNat _
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hCeil hHalf.le
      have hL : eps / 2 * (2 / eps) = 1 := by
        apply mul_right_cancel_of_ne (by decide +kernel : (2 : Rational) ≠ 0)
        apply mul_right_cancel_of_ne hEps.ne'
        calc
          eps / 2 * (2 / eps) * 2 * eps = (eps / 2 * 2) * (2 / eps * eps) := by ring1
          _ = eps * 2 := by rw [div_mul_cancel_of_ne eps 2 (by decide +kernel), div_mul_cancel_of_ne 2 eps hEps.ne']
          _ = 1 * 2 * eps := by ring1
      rwa [hL] at hM
    have hZetaTail : NormLe (ComplexVal.sub (riemannZeta ⟨σ, 0⟩ h1) (zetaPartialVal N ⟨σ, 0⟩)) ((eps / 2) / r) :=
      normLe_mono (riemannZeta_tail_bound ⟨σ, 0⟩ h1 K N (Order.le_max_right _ _))
        (div_two_pow_le_eps hHalfR (Nat.le_refl K))
    have hPartNN : RealNonneg (ComplexVal.sub
        (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal N ⟨σ, 0⟩))
        (ComplexVal.sub ComplexVal.one (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)))) := by
      have hPS := realNonneg_prefixSum
        (fun j => ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian ⟨σ, 0⟩)))
          (ComplexVal.sub (natPow (j + 1) (Nat.succ_pos j) (ofGaussian ⟨r, 0⟩))
            (natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨r, 0⟩)))) N
        (fun j _ => (hStepBounds (j + 1) (Nat.succ_pos j)).2)
      rw [zetaPartialVal_eq]
      exact realNonneg_of_eqv (eqv_trans (prefixSum_sub _ _ N)
        (sub_congr (eqv_symm (prefixSum_mul_left (ofGaussian ⟨r, 0⟩) _ N)) (hTele N))) hPS
    refine ⟨_, hPartNN, ?_⟩
    have hEq : Eqv
        (ComplexVal.sub
          (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (riemannZeta ⟨σ, 0⟩ h1)) ComplexVal.one)
          (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal N ⟨σ, 0⟩))
            (ComplexVal.sub ComplexVal.one (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)))))
        (ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (ComplexVal.sub (riemannZeta ⟨σ, 0⟩ h1) (zetaPartialVal N ⟨σ, 0⟩)))
          (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩))) := by
      set A := ComplexVal.mul (ofGaussian ⟨r, 0⟩) (riemannZeta ⟨σ, 0⟩ h1)
      set B := ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal N ⟨σ, 0⟩)
      set P := natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)
      have h1' : Eqv (ComplexVal.sub (ComplexVal.sub A ComplexVal.one)
          (ComplexVal.sub B (ComplexVal.sub ComplexVal.one P)))
          (ComplexVal.sub (ComplexVal.sub A B) P) := by
        apply eqv_trans (sub_sub_sub_eqv A ComplexVal.one B (ComplexVal.sub ComplexVal.one P))
        apply sub_congr (eqv_refl _)
        apply eqv_trans (sub_eqv_add_neg _ _)
        apply eqv_trans (add_congr (eqv_refl _)
          (eqv_trans (neg_sub ComplexVal.one P) (sub_eqv_add_neg P ComplexVal.one)))
        apply eqv_trans (add_congr (eqv_refl _) (add_comm P (ComplexVal.neg ComplexVal.one)))
        apply eqv_trans (eqv_symm (add_assoc ComplexVal.one (ComplexVal.neg ComplexVal.one) P))
        exact eqv_trans (add_congr (add_neg_eqv_zero ComplexVal.one) (eqv_refl P)) (zero_add P)
      exact eqv_trans h1' (sub_congr (eqv_symm (ComplexVal.left_distrib_sub _ _ _)) (eqv_refl _))
    have hR : NormLe (ofGaussian ⟨r, 0⟩) r := (normLe_ofGaussian_iff _ hrPos.le).mpr (by rw [normSq_real])
    have hM := normLe_mul hR hZetaTail
    have hCancel : r * ((eps / 2) / r) = eps / 2 := by
      rw [_root_.mul_comm, div_mul_cancel_of_ne (eps / 2) r hrPos.ne']
    rw [hCancel] at hM
    have hSub := normLe_of_eqv (eqv_symm hEq) (normLe_sub hM hDecay)
    rwa [two_halves eps] at hSub
  have hHi : RealNonneg (ComplexVal.sub (ofGaussian ⟨1 + r, 0⟩)
      (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (riemannZeta ⟨σ, 0⟩ h1))) := by
    apply realNonneg_of_approx
    intro eps hEps
    have hEpsR : 0 < eps / r := Field.div_pos_direct hEps hrPos
    let K := ratCeilNat (2 * ((condBase σ : Nat) : Rational) / (eps / r))
    let N := (condBase σ) ^ K
    have hZetaTail : NormLe (ComplexVal.sub (riemannZeta ⟨σ, 0⟩ h1) (zetaPartialVal (N + 1) ⟨σ, 0⟩)) (eps / r) :=
      normLe_mono (riemannZeta_tail_bound ⟨σ, 0⟩ h1 K (N + 1) (Nat.le_succ N))
        (div_two_pow_le_eps hEpsR (Nat.le_refl K))
    have hPartNN : RealNonneg (ComplexVal.sub (ofGaussian ⟨1 + r, 0⟩)
        (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal (N + 1) ⟨σ, 0⟩))) := by
      have hPS := realNonneg_prefixSum
        (fun j => ComplexVal.sub
          (ComplexVal.sub (natPow (j + 1) (Nat.succ_pos j) (ofGaussian ⟨r, 0⟩))
            (natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨r, 0⟩)))
          (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨σ, 0⟩)))) N
        (fun j _ => (hStepBounds (j + 1) (Nat.succ_pos j)).1)
      have hZetaSplit : Eqv (zetaPartialVal (N + 1) ⟨σ, 0⟩)
          (ComplexVal.add ComplexVal.one
            (ComplexVal.prefixSum (fun j => natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨σ, 0⟩)) N)) := by
        rw [zetaPartialVal_eq]
        exact eqv_trans (prefixSum_succ_front _ N) (add_congr (natPow_one _) (eqv_refl _))
      have hPS2 : RealNonneg (ComplexVal.sub
          (ComplexVal.sub ComplexVal.one (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)))
          (ComplexVal.mul (ofGaussian ⟨r, 0⟩)
            (ComplexVal.prefixSum (fun j => natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨σ, 0⟩)) N))) :=
        realNonneg_of_eqv (eqv_trans (prefixSum_sub _ _ N)
          (sub_congr (hTele N) (eqv_symm (prefixSum_mul_left (ofGaussian ⟨r, 0⟩) _ N)))) hPS
      have hAddPow := realNonneg_add hPS2 (realNonneg_natPow_real (N + 1) (Nat.succ_pos N) r)
      have hEq : Eqv
          (ComplexVal.add
            (ComplexVal.sub
              (ComplexVal.sub ComplexVal.one (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)))
              (ComplexVal.mul (ofGaussian ⟨r, 0⟩)
                (ComplexVal.prefixSum (fun j => natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨σ, 0⟩)) N)))
            (natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)))
          (ComplexVal.sub (ofGaussian ⟨1 + r, 0⟩)
            (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal (N + 1) ⟨σ, 0⟩))) := by
        set P := natPow (N + 1) (Nat.succ_pos N) (ofGaussian ⟨r, 0⟩)
        set S := ComplexVal.mul (ofGaussian ⟨r, 0⟩)
          (ComplexVal.prefixSum (fun j => natPow (j + 2) (Nat.succ_pos _) (ofGaussian ⟨σ, 0⟩)) N)
        have hLHS : Eqv (ComplexVal.add (ComplexVal.sub (ComplexVal.sub ComplexVal.one P) S) P)
            (ComplexVal.sub ComplexVal.one S) := by
          apply eqv_trans (add_congr (sub_eqv_add_neg _ S) (eqv_refl P))
          apply eqv_trans (add_congr (add_congr (sub_eqv_add_neg ComplexVal.one P) (eqv_refl _)) (eqv_refl P))
          apply eqv_trans (add_assoc (ComplexVal.add ComplexVal.one (ComplexVal.neg P)) (ComplexVal.neg S) P)
          apply eqv_trans (add_assoc ComplexVal.one (ComplexVal.neg P) _)
          apply eqv_trans (add_congr (eqv_refl ComplexVal.one) (by
            apply eqv_trans (add_congr (eqv_refl _) (add_comm (ComplexVal.neg S) P))
            apply eqv_trans (eqv_symm (add_assoc (ComplexVal.neg P) P (ComplexVal.neg S)))
            exact eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero P)) (eqv_refl _)) (zero_add _)))
          exact eqv_symm (sub_eqv_add_neg ComplexVal.one S)
        have hRHS : Eqv (ComplexVal.sub (ofGaussian ⟨1 + r, 0⟩)
              (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal (N + 1) ⟨σ, 0⟩)))
            (ComplexVal.sub ComplexVal.one S) := by
          have hOneG : ofGaussian (⟨1, 0⟩ : Canonical) = ComplexVal.one := by
            have h1c : (⟨1, 0⟩ : Canonical) = 1 := by decide +kernel
            rw [h1c]; rfl
          rw [← real_add_real]
          apply eqv_trans (sub_congr (ofGaussian_add ⟨1, 0⟩ ⟨r, 0⟩)
            (eqv_trans (mul_congr (eqv_refl _) hZetaSplit)
              (eqv_trans (left_distrib _ _ _) (add_congr (mul_one _) (eqv_refl S)))))
          rw [hOneG]
          apply eqv_trans (sub_eqv_add_neg _ _)
          apply eqv_trans (add_congr (eqv_refl _) (neg_add (ofGaussian ⟨r, 0⟩) S))
          apply eqv_trans (add_assoc ComplexVal.one (ofGaussian ⟨r, 0⟩) _)
          apply eqv_trans (add_congr (eqv_refl ComplexVal.one)
            (eqv_trans (eqv_symm (add_assoc (ofGaussian ⟨r, 0⟩)
              (ComplexVal.neg (ofGaussian ⟨r, 0⟩)) (ComplexVal.neg S)))
              (eqv_trans (add_congr (add_neg_eqv_zero _) (eqv_refl _)) (zero_add _))))
          exact eqv_symm (sub_eqv_add_neg ComplexVal.one S)
        exact eqv_trans hLHS (eqv_symm hRHS)
      exact realNonneg_of_eqv hEq hAddPow
    refine ⟨_, hPartNN, ?_⟩
    have hEq : Eqv
        (ComplexVal.sub
          (ComplexVal.sub (ofGaussian ⟨1 + r, 0⟩) (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (riemannZeta ⟨σ, 0⟩ h1)))
          (ComplexVal.sub (ofGaussian ⟨1 + r, 0⟩) (ComplexVal.mul (ofGaussian ⟨r, 0⟩) (zetaPartialVal (N + 1) ⟨σ, 0⟩))))
        (ComplexVal.neg (ComplexVal.mul (ofGaussian ⟨r, 0⟩)
          (ComplexVal.sub (riemannZeta ⟨σ, 0⟩ h1) (zetaPartialVal (N + 1) ⟨σ, 0⟩)))) := by
      apply eqv_trans (sub_sub_sub_eqv _ _ _ _)
      apply eqv_trans (sub_congr (sub_self_eqv_zero _) (eqv_symm (ComplexVal.left_distrib_sub _ _ _)))
      exact eqv_trans (sub_eqv_add_neg ComplexVal.zero _) (zero_add _)
    have hR : NormLe (ofGaussian ⟨r, 0⟩) r := (normLe_ofGaussian_iff _ hrPos.le).mpr (by rw [normSq_real])
    have hM := normLe_mul hR hZetaTail
    have hCancel : r * (eps / r) = eps := by rw [_root_.mul_comm, div_mul_cancel_of_ne eps r hrPos.ne']
    rw [hCancel] at hM
    exact normLe_of_eqv (eqv_symm hEq) (normLe_neg hM)
  exact normLe_of_real_sandwich hrPos.le hLo hHi

end Purelib.NumberTheory.Dirichlet
