module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Calculus.Analytic.Identity
public import Purelib.Calculus.Analytic.RatMeromorphic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Calculus.Analytic.Recenter
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Certified meromorphic function elements

Represents a meromorphic function element on a punctured rational disk `0 < |z - c| < R` as
`(z - c)^{-poleOrder} * regular(z)` with `regular : AnalyticElement`. Provides exact Laurent
coefficients and residues, pole shifting/trimming, center translation, field and differential
closure (`add`, `neg`, `sub`, `scale`, `mul`, `deriv`, `inv`, `div`) including vanishing of the
residue of any derivative, analytic recentering away from the pole (`recenterAway`), and the
meromorphic identity theorem. All constructions are purely algebraic over `ℚ(i)` with zero axioms.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_neg normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle
  (normSq_add_le_sq normSq_inv_le_sq normSq_pow_le_sq normSq_sub_ge_sq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

private theorem ite_of_true {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hn => exact (hn h).elim

private theorem ite_of_false {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with
  | isTrue hp => exact (h hp).elim
  | isFalse _ => rfl

/-! ### Helper analytic element operations: power shifts, center translation, powers, `(z - c)^{-1}` -/

namespace AnalyticElement

/-- Multiply an `AnalyticElement` by `(z - E.center)^k`, shifting coefficients right by `k`
while preserving center and radius. -/
def mulPowShift (E : AnalyticElement) (k : Nat) : AnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant * E.radius ^ k
  majorant_nonneg := Arithmetic.mul_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le
  coeff n := if n < k then zero else E.coeff (n - k)
  coeff_bound n := by
    cases Nat.lt_or_ge n k with
    | inl h =>
      rw [ite_of_true h]
      exact normLe_mono normLe_zero (Field.div_nonneg_direct
        (Arithmetic.mul_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le)
        (Arithmetic.pow_pos_direct E.radius_pos n).le)
    | inr hGe =>
      have h : ¬ n < k := Nat.not_lt_of_ge hGe
      rw [ite_of_false h]
      have hB := E.coeff_bound (n - k)
      have hEq : E.majorant / E.radius ^ (n - k) = E.majorant * E.radius ^ k / E.radius ^ n := by
        have hAdd : (n - k) + k = n := Nat.sub_add_cancel (Nat.le_of_not_lt h)
        have hRnk : E.radius ^ (n - k) ≠ 0 := (Arithmetic.pow_pos_direct E.radius_pos (n - k)).ne'
        have hRn : E.radius ^ n ≠ 0 := (Arithmetic.pow_pos_direct E.radius_pos n).ne'
        have hPow : E.radius ^ n = E.radius ^ (n - k) * E.radius ^ k := by
          rw [← pow_add_rat, hAdd]
        apply mul_right_cancel_of_ne hRn
        rw [div_mul_cancel_of_ne _ _ hRn, hPow]
        generalize E.radius ^ (n - k) = rnk at hRnk ⊢
        generalize E.radius ^ k = rk
        calc E.majorant / rnk * (rnk * rk) = (E.majorant / rnk * rnk) * rk := by ring1
          _ = E.majorant * rk := by rw [div_mul_cancel_of_ne E.majorant rnk hRnk]
      rwa [hEq] at hB

/-- Center of `mulPowShift`. -/
@[simp] theorem mulPowShift_center (E : AnalyticElement) (k : Nat) :
    (mulPowShift E k).center = E.center := by rfl

/-- Radius of `mulPowShift`. -/
@[simp] theorem mulPowShift_radius (E : AnalyticElement) (k : Nat) :
    (mulPowShift E k).radius = E.radius := by rfl

/-- Coefficients of `mulPowShift`. -/
@[simp] theorem mulPowShift_coeff (E : AnalyticElement) (k n : Nat) :
    (mulPowShift E k).coeff n = if n < k then zero else E.coeff (n - k) := by rfl

/-- Evaluating `mulPowShift E k` multiplies `eval E` by `(z - E.center)^k`. -/
theorem eval_mulPowShift (E : AnalyticElement) (k : Nat) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ) :
    Eqv (AnalyticElement.eval (mulPowShift E k) z ρ hρ0
          (castLt hρLt (mulPowShift_radius E k).symm)
          (castCenter hb (mulPowShift_center E k).symm))
        (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k)
          (AnalyticElement.eval E z ρ hρ0 hρLt hb)) := by
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hHalfPos : 0 < eps / 2 := Field.div_pos_direct hEps h2Pos
  have hρk1Pos : 0 < ρ ^ k + 1 := by
    have h := Arithmetic.add_lt_add_left_direct (show (0 : Rational) < 1 by decide +kernel) (ρ ^ k)
    rw [_root_.add_zero] at h
    exact (Arithmetic.pow_nonneg_direct hρ0 k).trans_lt h
  have hTolPos : 0 < eps / (2 * (ρ ^ k + 1)) :=
    Field.div_pos_direct hEps (Arithmetic.mul_pos_direct h2Pos hρk1Pos)
  let N := (mulPowShift E k).evalCutoff ρ (eps / 2) + E.evalCutoff ρ (eps / (2 * (ρ ^ k + 1)))
  have h1 := eval_tail_le_eps (mulPowShift E k) z ρ hρ0
    (castLt hρLt (mulPowShift_radius E k).symm)
    (castCenter hb (mulPowShift_center E k).symm) (eps / 2) hHalfPos (k + N)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left N k))
  have h2raw := eval_tail_le_eps E z ρ hρ0 hρLt hb
    (eps / (2 * (ρ ^ k + 1))) hTolPos N (Nat.le_add_left _ _)
  have hPowNorm : NormLe (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k) (ρ ^ k) :=
    normLe_pow hb k
  have h2prod := normLe_mul hPowNorm (normLe_sub_symm h2raw)
  have h2eq : Eqv
      (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k)
        (ComplexVal.sub (partialSum E z N) (AnalyticElement.eval E z ρ hρ0 hρLt hb)))
      (ComplexVal.sub (partialSum (mulPowShift E k) z (k + N))
        (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k)
          (AnalyticElement.eval E z ρ hρ0 hρLt hb))) := by
    have hPart : Eqv (partialSum (mulPowShift E k) z (k + N))
        (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k)
          (partialSum E z N)) := by
      have hSplit := prefixSum_append
        (fun j => ComplexVal.mul ((mulPowShift E k).coeff j)
          (ComplexVal.pow (ComplexVal.sub z (ofGaussian (mulPowShift E k).center)) j)) k N
      have hHeadZero : Eqv (prefixSum (fun j => ComplexVal.mul ((mulPowShift E k).coeff j)
          (ComplexVal.pow (ComplexVal.sub z (ofGaussian (mulPowShift E k).center)) j)) k) zero := by
        apply prefixSum_eqv_zero
        intro j hj
        rw [mulPowShift_coeff, ite_of_true hj]
        exact zero_mul _
      have hTailEq : Eqv
          (prefixSum (fun i => ComplexVal.mul ((mulPowShift E k).coeff (k + i))
            (ComplexVal.pow (ComplexVal.sub z (ofGaussian (mulPowShift E k).center)) (k + i))) N)
          (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k)
            (partialSum E z N)) := by
        apply eqv_trans _ (eqv_symm (prefixSum_mul_left _ _ N))
        apply prefixSum_congr_lt
        intro i _
        rw [mulPowShift_coeff, mulPowShift_center, ite_of_false (Nat.not_lt_of_le (Nat.le_add_right k i)),
          Nat.add_sub_cancel_left]
        have hPowSplit := pow_add_eqv (ComplexVal.sub z (ofGaussian E.center)) k i
        exact eqv_trans (mul_congr (eqv_refl _) hPowSplit)
          (eqv_trans (eqv_symm (mul_assoc _ _ _))
            (eqv_trans (mul_congr (mul_comm _ _) (eqv_refl _)) (mul_assoc _ _ _)))
      exact eqv_trans hSplit (eqv_trans (add_congr hHeadZero hTailEq) (zero_add _))
    exact eqv_trans (ComplexVal.left_distrib_sub _ _ _) (sub_congr (eqv_symm hPart) (eqv_refl _))
  have h2le : ρ ^ k * (eps / (2 * (ρ ^ k + 1))) ≤ eps / 2 := by
    apply (Field.le_div_iff_pos h2Pos).mpr
    have hEq : ρ ^ k * (eps / (2 * (ρ ^ k + 1))) * 2 = eps * (ρ ^ k / (ρ ^ k + 1)) := by
      apply mul_right_cancel_of_ne hρk1Pos.ne'
      have h2rPos := Arithmetic.mul_pos_direct h2Pos hρk1Pos
      generalize ρ ^ k = rk at hρk1Pos h2rPos ⊢
      calc rk * (eps / (2 * (rk + 1))) * 2 * (rk + 1)
          = rk * (eps / (2 * (rk + 1)) * (2 * (rk + 1))) := by ring1
        _ = rk * eps := by rw [div_mul_cancel_of_ne eps _ h2rPos.ne']
        _ = eps * (rk / (rk + 1) * (rk + 1)) := by rw [div_mul_cancel_of_ne rk _ hρk1Pos.ne']; ring1
        _ = eps * (rk / (rk + 1)) * (rk + 1) := by ring1
    rw [hEq]
    have hFrac : ρ ^ k / (ρ ^ k + 1) ≤ 1 := by
      apply (Field.div_le_iff_pos hρk1Pos).mpr
      rw [_root_.one_mul]
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (ρ ^ k)) (by decide +kernel : (0 : Rational) ≤ 1)
      rwa [_root_.add_zero] at h
    have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hFrac hEps.le
    rwa [_root_.mul_one] at hM
  have h2 := normLe_of_eqv h2eq (normLe_mono h2prod h2le)
  have hTri := normLe_sub_trans h1 h2
  have hHalfEq : eps / 2 + eps / 2 = eps := by
    apply mul_right_cancel_of_ne h2Pos.ne'
    calc (eps / 2 + eps / 2) * 2 = 2 * (eps / 2 * 2) := by ring1
      _ = 2 * eps := by rw [div_mul_cancel_of_ne eps 2 h2Pos.ne']
      _ = eps * 2 := by ring1
  rwa [hHalfEq] at hTri

/-- Divide an `AnalyticElement` by `(z - E.center)^k`, shifting coefficients left by `k`
when the first `k` coefficients vanish. -/
def divPowShift (E : AnalyticElement) (k : Nat) : AnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant / E.radius ^ k
  majorant_nonneg := Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le
  coeff n := E.coeff (n + k)
  coeff_bound n := by
    have hB := E.coeff_bound (n + k)
    have hEq : E.majorant / E.radius ^ (n + k) = E.majorant / E.radius ^ k / E.radius ^ n := by
      have hRn : E.radius ^ n ≠ 0 := (Arithmetic.pow_pos_direct E.radius_pos n).ne'
      have hRk : E.radius ^ k ≠ 0 := (Arithmetic.pow_pos_direct E.radius_pos k).ne'
      have hRnk : E.radius ^ (n + k) ≠ 0 := (Arithmetic.pow_pos_direct E.radius_pos (n + k)).ne'
      apply mul_right_cancel_of_ne hRnk
      rw [div_mul_cancel_of_ne _ _ hRnk, pow_add_rat]
      generalize E.radius ^ n = rn at hRn ⊢
      generalize E.radius ^ k = rk at hRk ⊢
      calc E.majorant = E.majorant / rk * rk := (div_mul_cancel_of_ne E.majorant rk hRk).symm
        _ = (E.majorant / rk / rn * rn) * rk := by rw [div_mul_cancel_of_ne _ rn hRn]
        _ = E.majorant / rk / rn * (rn * rk) := by ring1
    rwa [hEq] at hB

/-- Center of `divPowShift`. -/
@[simp] theorem divPowShift_center (E : AnalyticElement) (k : Nat) :
    (divPowShift E k).center = E.center := by rfl

/-- Radius of `divPowShift`. -/
@[simp] theorem divPowShift_radius (E : AnalyticElement) (k : Nat) :
    (divPowShift E k).radius = E.radius := by rfl

/-- Majorant of `divPowShift`. -/
@[simp] theorem divPowShift_majorant (E : AnalyticElement) (k : Nat) :
    (divPowShift E k).majorant = E.majorant / E.radius ^ k := by rfl

/-- Coefficients of `divPowShift`. -/
@[simp] theorem divPowShift_coeff (E : AnalyticElement) (k n : Nat) :
    (divPowShift E k).coeff n = E.coeff (n + k) := by rfl

/-- When the first `k` coefficients of `E` vanish, `mulPowShift (divPowShift E k) k` is
coefficientwise equivalent to `E`. -/
theorem mulPowShift_divPowShift_coeffEqv (E : AnalyticElement) (k : Nat)
    (hZero : ∀ j : Nat, j < k → Eqv (E.coeff j) zero) :
    CoeffEqv (mulPowShift (divPowShift E k) k) E := by
  refine ⟨rfl, ?_⟩
  intro n
  rw [mulPowShift_coeff]
  cases Nat.lt_or_ge n k with
  | inl h => rw [ite_of_true h]; exact eqv_symm (hZero n h)
  | inr h => rw [ite_of_false (Nat.not_lt_of_ge h), divPowShift_coeff, Nat.sub_add_cancel h]; exact eqv_refl _

/-- Translate the center of an `AnalyticElement` by `-a`, producing `g(z) = E(z + a)` centered
at `E.center - a` with identical radius, majorant, and coefficients. -/
def translateCenter (E : AnalyticElement) (a : Canonical) : AnalyticElement where
  center := E.center - a
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff := E.coeff
  coeff_bound := E.coeff_bound

/-- Center of `translateCenter`. -/
@[simp] theorem translateCenter_center (E : AnalyticElement) (a : Canonical) :
    (translateCenter E a).center = E.center - a := by rfl

/-- Radius of `translateCenter`. -/
@[simp] theorem translateCenter_radius (E : AnalyticElement) (a : Canonical) :
    (translateCenter E a).radius = E.radius := by rfl

/-- Coefficients of `translateCenter`. -/
@[simp] theorem translateCenter_coeff (E : AnalyticElement) (a : Canonical) (n : Nat) :
    (translateCenter E a).coeff n = E.coeff n := by rfl

/-- Evaluating `translateCenter E a` at `z` equals evaluating `E` at `z + ofGaussian a`. -/
theorem eval_translateCenter (E : AnalyticElement) (a : Canonical) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian (E.center - a))) ρ)
    (hbAdd : NormLe (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian E.center)) ρ) :
    Eqv (AnalyticElement.eval (translateCenter E a) z ρ hρ0
          (castLt hρLt (translateCenter_radius E a).symm)
          (castCenter hb (translateCenter_center E a).symm))
        (AnalyticElement.eval E (ComplexVal.add z (ofGaussian a)) ρ hρ0 hρLt hbAdd) := by
  have hDiff : Eqv (ComplexVal.sub z (ofGaussian (E.center - a)))
      (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian E.center)) := by
    have hNegSub : Eqv (ComplexVal.neg (ofGaussian (E.center - a)))
        (ComplexVal.add (ofGaussian a) (ComplexVal.neg (ofGaussian E.center))) := by
      have hG : -(E.center - a) = a + (-E.center) := by ring1
      have hStep : Eqv (ofGaussian (-(E.center - a)))
          (ComplexVal.add (ofGaussian a) (ComplexVal.neg (ofGaussian E.center))) := by
        rw [hG]
        exact eqv_trans (ofGaussian_add a (-E.center)) (add_congr (eqv_refl _) (ofGaussian_neg E.center))
      exact eqv_trans (eqv_symm (ofGaussian_neg (E.center - a))) hStep
    exact eqv_trans (sub_eqv_add_neg z (ofGaussian (E.center - a)))
      (eqv_trans (add_congr (eqv_refl z) hNegSub)
        (eqv_trans (eqv_symm (add_assoc z (ofGaussian a) (ComplexVal.neg (ofGaussian E.center))))
          (eqv_symm (sub_eqv_add_neg (ComplexVal.add z (ofGaussian a)) (ofGaussian E.center)))))
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hHalfPos : 0 < eps / 2 := Field.div_pos_direct hEps h2Pos
  let N := (translateCenter E a).evalCutoff ρ (eps / 2) + E.evalCutoff ρ (eps / 2)
  have h1 := eval_tail_le_eps (translateCenter E a) z ρ hρ0
    (castLt hρLt (translateCenter_radius E a).symm)
    (castCenter hb (translateCenter_center E a).symm) (eps / 2) hHalfPos N (Nat.le_add_right _ _)
  have h2 := normLe_sub_symm (eval_tail_le_eps E (ComplexVal.add z (ofGaussian a)) ρ hρ0 hρLt hbAdd
    (eps / 2) hHalfPos N (Nat.le_add_left _ _))
  have hPartEq : Eqv (partialSum (translateCenter E a) z N) (partialSum E (ComplexVal.add z (ofGaussian a)) N) := by
    apply prefixSum_congr_lt
    intro k _
    rw [translateCenter_center, translateCenter_coeff]
    exact mul_congr (eqv_refl _) (pow_congr hDiff k)
  have h1' : NormLe (ComplexVal.sub
      (AnalyticElement.eval (translateCenter E a) z ρ hρ0
        (castLt hρLt (translateCenter_radius E a).symm)
        (castCenter hb (translateCenter_center E a).symm))
      (partialSum E (ComplexVal.add z (ofGaussian a)) N)) (eps / 2) :=
    normLe_of_eqv (sub_congr (eqv_refl _) hPartEq) h1
  have hTri := normLe_sub_trans h1' h2
  have hHalfEq : eps / 2 + eps / 2 = eps := by
    apply mul_right_cancel_of_ne h2Pos.ne'
    calc (eps / 2 + eps / 2) * 2 = 2 * (eps / 2 * 2) := by ring1
      _ = 2 * eps := by rw [div_mul_cancel_of_ne eps 2 h2Pos.ne']
      _ = eps * 2 := by ring1
  rwa [hHalfEq] at hTri

/-- Exact power-series expansion of `(z - c)^{-1}` around any point `c' ≠ c` with lower distance
bound `0 < d`, `d² ≤ normSq (c' - c)`, on the disk `D(c', d)` with majorant `1 / d`. -/
def invLinearAt (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) : AnalyticElement where
  center := c'
  radius := d
  radius_pos := hd
  majorant := 1 / d
  majorant_nonneg := Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) hd.le
  coeff k := ofGaussian (((-(1 : Canonical)) ^ k) * ((c' - c)⁻¹) ^ (k + 1))
  coeff_bound k := by
    have hInv := normSq_inv_le_sq hd hGe
    have hDInvNonneg : 0 ≤ 1 / d := Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) hd.le
    apply (normLe_ofGaussian_iff _ (Field.div_nonneg_direct hDInvNonneg (Arithmetic.pow_pos_direct hd k).le)).mpr
    have hSignSq : normSq ((-(1 : Canonical)) ^ k) = 1 := by
      induction k with
      | zero => rw [pow_zero]; exact Purelib.Data.Gaussian.Norm.Basic.normSq_one
      | succ k ih =>
          rw [pow_succ, normSq_mul, ih, normSq_neg, Purelib.Data.Gaussian.Norm.Basic.normSq_one]
          ring1
    rw [normSq_mul, hSignSq, _root_.one_mul]
    have hPow := normSq_pow_le_sq hInv.2 (k + 1)
    have hEq : (1 / d) ^ (k + 1) = (1 / d) / d ^ k := by
      rw [div_pow_rat 1 d hd.ne' (k + 1)]
      have hOne : (1 : Rational) ^ (k + 1) = 1 := by
        induction k + 1 with
        | zero => rfl
        | succ n ih => rw [pow_succ, ih]; ring1
      rw [hOne]
      have hDk : d ^ k ≠ 0 := (Arithmetic.pow_pos_direct hd k).ne'
      have hDk1 : d ^ (k + 1) ≠ 0 := (Arithmetic.pow_pos_direct hd (k + 1)).ne'
      apply mul_right_cancel_of_ne hDk1
      rw [div_mul_cancel_of_ne 1 _ hDk1, pow_succ]
      generalize d ^ k = dk at hDk ⊢
      calc 1 = 1 / d * d := (div_mul_cancel_of_ne 1 d hd.ne').symm
        _ = (1 / d / dk * dk) * d := by rw [div_mul_cancel_of_ne (1 / d) dk hDk]
        _ = 1 / d / dk * (dk * d) := by ring1
    rwa [hEq] at hPow

/-- Center of `invLinearAt`. -/
@[simp] theorem invLinearAt_center (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) : (invLinearAt c c' d hd hGe).center = c' := by rfl

/-- Radius of `invLinearAt`. -/
@[simp] theorem invLinearAt_radius (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) : (invLinearAt c c' d hd hGe).radius = d := by rfl

/-- Coefficients of `invLinearAt`. -/
@[simp] theorem invLinearAt_coeff (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) (k : Nat) :
    (invLinearAt c c' d hd hGe).coeff k = ofGaussian (((-(1 : Canonical)) ^ k) * ((c' - c)⁻¹) ^ (k + 1)) := by rfl

/-- Evaluating `invLinearAt c c' d` at `z` in `D(c', d)` satisfies `(z - c) * f(z) = 1`. -/
theorem eval_invLinearAt (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c))
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < d)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c')) ρ) :
    Eqv (ComplexVal.mul (ComplexVal.sub z (ofGaussian c))
          (AnalyticElement.eval (invLinearAt c c' d hd hGe) z ρ hρ0
            (castLt hρLt (invLinearAt_radius c c' d hd hGe).symm)
            (castCenter hb (invLinearAt_center c c' d hd hGe).symm)))
        one := by
  have haNe : c' - c ≠ 0 := (normSq_inv_le_sq hd hGe).1
  have haInv : (c' - c) * (c' - c)⁻¹ = 1 := by
    rw [_root_.mul_comm]; exact Canonical.inv_mul_cancel (c' - c) haNe
  let R' := (ρ + d) / 2
  have hρR' : ρ < R' := mid_gt_left hρLt
  have hR'0 : 0 < R' := hρ0.trans_lt hρR'
  have hR'd : R' < d := mid_lt_right hρLt
  -- Linear polynomial `(c' - c) + (z - c')`
  let L := ofPoly c' d hd [c' - c, 1]
  have hProdCoeff : CoeffEqv
      (AnalyticElement.mul L (invLinearAt c c' d hd hGe)
        ((ofPoly_center c' d hd _).trans (invLinearAt_center c c' d hd hGe).symm)
        R' hR'0 (castLt hR'd (ofPoly_radius c' d hd _).symm)
        (castLt hR'd (invLinearAt_radius c c' d hd hGe).symm))
      (const c' R' hR'0 one 1 normLe_one) := by
    refine ⟨(mul_center _ _ _ _ _ _ _).trans
      ((ofPoly_center c' d hd _).trans (const_center c' R' hR'0 one 1 normLe_one).symm), ?_⟩
    intro n
    rw [mul_coeff]
    cases n with
    | zero =>
        rw [const_coeff_zero]
        change Eqv (ComplexVal.add zero (ComplexVal.mul (L.coeff 0) ((invLinearAt c c' d hd hGe).coeff 0))) one
        rw [invLinearAt_coeff, pow_zero, pow_one, _root_.one_mul]
        have hL0 : L.coeff 0 = ofGaussian (c' - c) := by
          rw [ofPoly_coeff]; rfl
        rw [hL0]
        exact eqv_trans (zero_add _)
          (eqv_trans (eqv_symm (ofGaussian_mul (c' - c) (c' - c)⁻¹)) (by rw [haInv]; exact eqv_refl one))
    | succ m =>
        rw [const_coeff_succ]
        -- Only `j = 0` and `j = 1` are nonzero in `L`
        have hSplit := prefixSum_append
          (fun j => ComplexVal.mul (L.coeff j) ((invLinearAt c c' d hd hGe).coeff (m + 1 - j))) 2 m
        have hIdx : 2 + m = m + 1 + 1 := by omega0
        rw [hIdx] at hSplit
        have hTailZero : Eqv (prefixSum (fun i =>
            ComplexVal.mul (L.coeff (2 + i)) ((invLinearAt c c' d hd hGe).coeff (m + 1 - (2 + i)))) m) zero := by
          apply prefixSum_eqv_zero
          intro i _
          have hLZero : L.coeff (2 + i) = ofGaussian 0 := by
            rw [ofPoly_coeff]
            have h2i : 2 + i = i + 2 := by omega0
            rw [h2i]; rfl
          rw [hLZero]
          exact zero_mul _
        have hHead : Eqv (prefixSum (fun j =>
            ComplexVal.mul (L.coeff j) ((invLinearAt c c' d hd hGe).coeff (m + 1 - j))) 2) zero := by
          change Eqv (ComplexVal.add
            (ComplexVal.add zero (ComplexVal.mul (L.coeff 0) ((invLinearAt c c' d hd hGe).coeff (m + 1 - 0))))
            (ComplexVal.mul (L.coeff 1) ((invLinearAt c c' d hd hGe).coeff (m + 1 - 1)))) zero
          have hL0 : L.coeff 0 = ofGaussian (c' - c) := by rw [ofPoly_coeff]; rfl
          have hL1 : L.coeff 1 = ofGaussian 1 := by rw [ofPoly_coeff]; rfl
          rw [hL0, hL1, invLinearAt_coeff, invLinearAt_coeff, Nat.sub_zero, Nat.add_sub_cancel]
          have hG : (c' - c) * ((-(1 : Canonical)) ^ (m + 1) * ((c' - c)⁻¹) ^ (m + 2)) +
              1 * ((-(1 : Canonical)) ^ m * ((c' - c)⁻¹) ^ (m + 1)) = 0 := by
            rw [pow_succ (-(1 : Canonical)) m, pow_succ ((c' - c)⁻¹) (m + 1)]
            generalize (-(1 : Canonical)) ^ m = sm
            generalize ((c' - c)⁻¹) ^ (m + 1) = am
            calc (c' - c) * (sm * -(1 : Canonical) * (am * (c' - c)⁻¹)) + 1 * (sm * am)
                = -((c' - c) * (c' - c)⁻¹) * (sm * am) + sm * am := by ring1
              _ = -1 * (sm * am) + sm * am := by rw [haInv]
              _ = 0 := by ring1
          have hStep1 := add_congr
            (zero_add (ComplexVal.mul (ofGaussian (c' - c))
              (ofGaussian ((-(1 : Canonical)) ^ (m + 1) * (c' - c)⁻¹ ^ (m + 2)))))
            (eqv_refl (ComplexVal.mul (ofGaussian 1)
              (ofGaussian ((-(1 : Canonical)) ^ m * (c' - c)⁻¹ ^ (m + 1)))))
          have hStep2 := add_congr
            (eqv_symm (ofGaussian_mul (c' - c) ((-(1 : Canonical)) ^ (m + 1) * (c' - c)⁻¹ ^ (m + 2))))
            (eqv_symm (ofGaussian_mul 1 ((-(1 : Canonical)) ^ m * (c' - c)⁻¹ ^ (m + 1))))
          exact eqv_trans hStep1 (eqv_trans hStep2
            (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [hG]; exact eqv_refl zero)))
        exact eqv_trans hSplit (eqv_trans (add_congr hHead hTailZero) (add_zero zero))
  -- Evaluate `L` at `z`: `eval L z ≈ z - c`
  have hEvalL : Eqv (AnalyticElement.eval L z ρ hρ0
      (castLt hρLt (ofPoly_radius c' d hd _).symm)
      (castCenter hb (ofPoly_center c' d hd _).symm))
      (ComplexVal.sub z (ofGaussian c)) := by
    apply eqv_of_forall_normLe_sub
    intro eps hEps
    let N := L.evalCutoff ρ eps + 2
    have hTail := eval_tail_le_eps L z ρ hρ0 (castLt hρLt (ofPoly_radius c' d hd _).symm)
      (castCenter hb (ofPoly_center c' d hd _).symm) eps hEps N (Nat.le_add_right _ 2)
    have hPartEq : Eqv (partialSum L z N) (ComplexVal.sub z (ofGaussian c)) := by
      have hSplit := prefixSum_append
        (fun k => ComplexVal.mul (L.coeff k) (ComplexVal.pow (ComplexVal.sub z (ofGaussian L.center)) k))
        2 (L.evalCutoff ρ eps)
      have hN : 2 + L.evalCutoff ρ eps = N := by omega0
      rw [hN] at hSplit
      have hTZero : Eqv (prefixSum (fun i =>
          ComplexVal.mul (L.coeff (2 + i)) (ComplexVal.pow (ComplexVal.sub z (ofGaussian L.center)) (2 + i)))
          (L.evalCutoff ρ eps)) zero := by
        apply prefixSum_eqv_zero
        intro i _
        have hLZero : L.coeff (2 + i) = ofGaussian 0 := by
          rw [ofPoly_coeff]
          have h2i : 2 + i = i + 2 := by omega0
          rw [h2i]; rfl
        rw [hLZero]
        exact zero_mul _
      have hHead : Eqv (partialSum L z 2) (ComplexVal.sub z (ofGaussian c)) := by
        change Eqv (ComplexVal.add
          (ComplexVal.add zero (ComplexVal.mul (L.coeff 0) one))
          (ComplexVal.mul (L.coeff 1) (ComplexVal.mul one (ComplexVal.sub z (ofGaussian L.center))))) _
        rw [ofPoly_center]
        have hL0 : L.coeff 0 = ofGaussian (c' - c) := by rw [ofPoly_coeff]; rfl
        have hL1 : L.coeff 1 = one := by rw [ofPoly_coeff]; rfl
        rw [hL0, hL1]
        have h0 : Eqv (ComplexVal.add zero (ComplexVal.mul (ofGaussian (c' - c)) one)) (ofGaussian (c' - c)) :=
          eqv_trans (zero_add _) (mul_one _)
        have h1 : Eqv (ComplexVal.mul one (ComplexVal.mul one (ComplexVal.sub z (ofGaussian c'))))
            (ComplexVal.sub z (ofGaussian c')) :=
          eqv_trans (one_mul _) (one_mul _)
        have hAdd : Eqv (ComplexVal.add (ofGaussian (c' - c)) (ComplexVal.sub z (ofGaussian c')))
            (ComplexVal.sub z (ofGaussian c)) :=
          eqv_trans (add_comm _ _)
            (eqv_trans (add_congr (sub_eqv_add_neg z (ofGaussian c'))
                (eqv_trans (ofGaussian_sub c' c) (sub_eqv_add_neg (ofGaussian c') (ofGaussian c))))
              (eqv_trans (add_assoc z (ComplexVal.neg (ofGaussian c')) _)
                (eqv_trans (add_congr (eqv_refl z)
                  (eqv_trans (eqv_symm (add_assoc (ComplexVal.neg (ofGaussian c')) (ofGaussian c') _))
                    (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero (ofGaussian c'))) (eqv_refl _))
                      (zero_add _))))
                  (eqv_symm (sub_eqv_add_neg z (ofGaussian c))))))
        exact eqv_trans (add_congr h0 h1) hAdd
      exact eqv_trans hSplit (eqv_trans (add_congr hHead hTZero) (add_zero _))
    exact normLe_of_eqv (sub_congr (eqv_refl _) hPartEq) hTail
  have hMul := eval_mul L (invLinearAt c c' d hd hGe)
    ((ofPoly_center c' d hd _).trans (invLinearAt_center c c' d hd hGe).symm)
    R' hR'0 (castLt hR'd (ofPoly_radius c' d hd _).symm)
    (castLt hR'd (invLinearAt_radius c c' d hd hGe).symm)
    z ρ hρ0 hρR' (castCenter hb (ofPoly_center c' d hd _).symm)
  have hCoeff := eval_congr_coeff hProdCoeff z hρ0
    (castLt hρR' (mul_radius _ _ _ _ _ _ _).symm)
    (castCenter (castCenter hb (ofPoly_center c' d hd _).symm) (mul_center _ _ _ _ _ _ _).symm)
    hρ0 (castLt hρR' (const_radius c' R' hR'0 one 1 normLe_one).symm)
    (castCenter hb (const_center c' R' hR'0 one 1 normLe_one).symm)
  have hConst := eval_const c' R' hR'0 one 1 normLe_one z ρ hρ0 hρR' hb
  have hChain := eqv_trans (eqv_symm hMul) (eqv_trans hCoeff hConst)
  have hEv1 := eval_congr_point L
    hρ0 (castLt hρLt (ofPoly_radius c' d hd _).symm) (castCenter hb (ofPoly_center c' d hd _).symm)
    hρ0 (hρR'.trans (castLt hR'd (ofPoly_radius c' d hd _).symm)) (castCenter hb (ofPoly_center c' d hd _).symm)
    (eqv_refl z)
  have hEv2 := eval_congr_point (invLinearAt c c' d hd hGe)
    hρ0 (castLt hρLt (invLinearAt_radius c c' d hd hGe).symm)
    (castCenter hb (invLinearAt_center c c' d hd hGe).symm)
    hρ0 (hρR'.trans (castLt hR'd (invLinearAt_radius c c' d hd hGe).symm))
    (castCenter (castCenter hb (ofPoly_center c' d hd [c' - c, 1]).symm)
      ((ofPoly_center c' d hd [c' - c, 1]).trans (invLinearAt_center c c' d hd hGe).symm))
    (eqv_refl z)
  exact eqv_trans (mul_congr (eqv_symm hEvalL) (eqv_refl _))
    (eqv_trans (mul_congr hEv1 hEv2) hChain)

set_option genInjectivity false in
private structure PowElemPack (E : AnalyticElement) (R' : Rational) where
  elem : AnalyticElement
  hCenter : elem.center = E.center
  hRadius : elem.radius = R'

private def powElemPack (E : AnalyticElement) :
    (p : Nat) → (R' : Rational) → (0 < R') → (R' < E.radius) → PowElemPack E R'
  | 0, R', hR'0, _ =>
      ⟨const E.center R' hR'0 one 1 normLe_one,
        const_center E.center R' hR'0 one 1 normLe_one,
        const_radius E.center R' hR'0 one 1 normLe_one⟩
  | p + 1, R', hR'0, hR'Lt =>
      let Rm := (R' + E.radius) / 2
      have hR'Rm : R' < Rm := mid_gt_left hR'Lt
      have hRm0 : 0 < Rm := hR'0.trans hR'Rm
      have hRmE : Rm < E.radius := mid_lt_right hR'Lt
      let prev := powElemPack E p Rm hRm0 hRmE
      ⟨AnalyticElement.mul prev.elem E prev.hCenter R' hR'0 (castLt hR'Rm prev.hRadius.symm) hR'Lt,
        (mul_center prev.elem E prev.hCenter R' hR'0 _ hR'Lt).trans prev.hCenter,
        mul_radius prev.elem E prev.hCenter R' hR'0 _ hR'Lt⟩

/-- Raise an `AnalyticElement` to a natural power `p` on any strictly smaller radius `R' < E.radius`,
preserving the center and exact evaluation `eval (powElem E p R') z = (eval E z)^p`. -/
def powElem (E : AnalyticElement) (p : Nat) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    AnalyticElement :=
  (powElemPack E p R' hR'0 hR'Lt).elem

/-- Center of `powElem`. -/
@[simp] theorem powElem_center (E : AnalyticElement) (p : Nat) (R' : Rational)
    (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (powElem E p R' hR'0 hR'Lt).center = E.center :=
  (powElemPack E p R' hR'0 hR'Lt).hCenter

/-- Radius of `powElem`. -/
@[simp] theorem powElem_radius (E : AnalyticElement) (p : Nat) (R' : Rational)
    (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (powElem E p R' hR'0 hR'Lt).radius = R' :=
  (powElemPack E p R' hR'0 hR'Lt).hRadius

/-- Evaluating `powElem E p R'` at `z` equals `(eval E z)^p`. -/
theorem eval_powElem (E : AnalyticElement) :
    ∀ (p : Nat) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius)
      (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R')
      (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ),
      Eqv (AnalyticElement.eval (powElem E p R' hR'0 hR'Lt) z ρ hρ0
            (castLt hρLt (powElem_radius E p R' hR'0 hR'Lt).symm)
            (castCenter hb (powElem_center E p R' hR'0 hR'Lt).symm))
          (ComplexVal.pow (AnalyticElement.eval E z ρ hρ0 (hρLt.trans hR'Lt) hb) p)
  | 0, R', hR'0, _, z, ρ, hρ0, hρLt, hb => by
      have hConst := eval_const E.center R' hR'0 one 1 normLe_one z ρ hρ0 hρLt hb
      exact eqv_trans (eval_congr_point (const E.center R' hR'0 one 1 normLe_one)
        hρ0 _ _ hρ0 _ _ (eqv_refl z)) hConst
  | p + 1, R', hR'0, hR'Lt, z, ρ, hρ0, hρLt, hb => by
      let Rm := (R' + E.radius) / 2
      have hR'Rm : R' < Rm := mid_gt_left hR'Lt
      have hRm0 : 0 < Rm := hR'0.trans hR'Rm
      have hRmE : Rm < E.radius := mid_lt_right hR'Lt
      let prev := powElemPack E p Rm hRm0 hRmE
      have hMul := eval_mul prev.elem E prev.hCenter R' hR'0
        (castLt hR'Rm prev.hRadius.symm) hR'Lt z ρ hρ0 hρLt
        (castCenter hb prev.hCenter.symm)
      have ih := eval_powElem E p Rm hRm0 hRmE z ρ hρ0 (hρLt.trans hR'Rm) hb
      have hPrevEq := eval_congr_point prev.elem
        hρ0 ((hρLt.trans hR'Rm) |> fun h => castLt h prev.hRadius.symm)
        (castCenter hb prev.hCenter.symm)
        hρ0 (castLt (hρLt.trans hR'Rm) (powElem_radius E p Rm hRm0 hRmE).symm)
        (castCenter hb (powElem_center E p Rm hRm0 hRmE).symm) (eqv_refl z)
      have hEEq := eval_congr_point E
        hρ0 (hρLt.trans hR'Lt) (castCenter (castCenter hb prev.hCenter.symm) prev.hCenter)
        hρ0 (hρLt.trans hR'Lt) hb (eqv_refl z)
      have hEv0 := eval_congr_point (AnalyticElement.mul prev.elem E prev.hCenter R' hR'0
        (castLt hR'Rm prev.hRadius.symm) hR'Lt)
        hρ0 (castLt hρLt (powElem_radius E (p + 1) R' hR'0 hR'Lt).symm)
        (castCenter hb (powElem_center E (p + 1) R' hR'0 hR'Lt).symm)
        hρ0 (castLt hρLt (mul_radius prev.elem E prev.hCenter R' hR'0 (castLt hR'Rm prev.hRadius.symm) hR'Lt).symm)
        (castCenter (castCenter hb prev.hCenter.symm)
          (mul_center prev.elem E prev.hCenter R' hR'0 (castLt hR'Rm prev.hRadius.symm) hR'Lt).symm)
        (eqv_refl z)
      exact eqv_trans hEv0 (eqv_trans hMul (mul_congr (eqv_trans hPrevEq ih) hEEq))

end AnalyticElement

/-! ### Certified meromorphic elements -/

set_option genInjectivity false in
/-- A certified meromorphic function element on the punctured rational disk
`0 < |z - regular.center| < regular.radius`, representing `(z - c)^{-poleOrder} * regular(z)`. -/
structure MeromorphicElement where
  /-- Upper bound `p` on the pole order at `regular.center`. -/
  poleOrder : Nat
  /-- Underlying analytic element `g(z)` on `D(c, R)`. -/
  regular : AnalyticElement

namespace MeromorphicElement

/-- Center of a meromorphic element. -/
@[expose] def center (M : MeromorphicElement) : Canonical := M.regular.center

/-- Punctured-disk radius of a meromorphic element. -/
@[expose] def radius (M : MeromorphicElement) : Rational := M.regular.radius

/-- Positivity of `M.radius`. -/
theorem radius_pos (M : MeromorphicElement) : 0 < M.radius := M.regular.radius_pos

/-- Exact Laurent coefficient of `(z - c)^n` for any integer `n : Int`. -/
@[expose] def laurentCoeff (M : MeromorphicElement) : Int → ComplexVal
  | Int.ofNat k => M.regular.coeff (k + M.poleOrder)
  | Int.negSucc j => if j < M.poleOrder then M.regular.coeff (M.poleOrder - 1 - j) else zero

/-- Exact algebraic residue (coefficient of `(z - c)^{-1}`) of a meromorphic element. -/
@[expose] def residue (M : MeromorphicElement) : ComplexVal :=
  match M.poleOrder with
  | 0 => zero
  | p + 1 => M.regular.coeff p

/-- The residue equals the `(-1)`-st Laurent coefficient. -/
theorem residue_eq_laurentCoeff (M : MeromorphicElement) :
    M.residue = M.laurentCoeff (-1) := by
  unfold residue laurentCoeff
  change (match M.poleOrder with | 0 => zero | p + 1 => M.regular.coeff p) =
    if 0 < M.poleOrder then M.regular.coeff (M.poleOrder - 1 - 0) else zero
  cases M.poleOrder with
  | zero => rfl
  | succ p => rfl

/-- Equivalence of co-centered meromorphic elements: same center and equivalent Laurent
coefficients for every integer `n : Int`. -/
@[expose] def LaurentEqv (M1 M2 : MeromorphicElement) : Prop :=
  M1.center = M2.center ∧ ∀ n : Int, Eqv (M1.laurentCoeff n) (M2.laurentCoeff n)

/-- Reflexivity of `LaurentEqv`. -/
theorem laurentEqv_refl (M : MeromorphicElement) : LaurentEqv M M :=
  ⟨rfl, fun _ => eqv_refl _⟩

/-- Symmetry of `LaurentEqv`. -/
theorem laurentEqv_symm {M1 M2 : MeromorphicElement} (h : LaurentEqv M1 M2) : LaurentEqv M2 M1 :=
  ⟨h.1.symm, fun n => eqv_symm (h.2 n)⟩

/-- Transitivity of `LaurentEqv`. -/
theorem laurentEqv_trans {M1 M2 M3 : MeromorphicElement}
    (h12 : LaurentEqv M1 M2) (h23 : LaurentEqv M2 M3) : LaurentEqv M1 M3 :=
  ⟨h12.1.trans h23.1, fun n => eqv_trans (h12.2 n) (h23.2 n)⟩

/-- Laurent-equivalent meromorphic elements have equivalent residues. -/
theorem residue_congr {M1 M2 : MeromorphicElement} (h : LaurentEqv M1 M2) :
    Eqv M1.residue M2.residue := by
  rw [residue_eq_laurentCoeff, residue_eq_laurentCoeff]
  exact h.2 (-1)

/-! ### Punctured-disk evaluation -/

/-- Constructive evaluation of `M` at any point `z : ComplexVal` in the annulus
`0 < δ ≤ |z - c| ≤ ρ < R`. -/
def eval (M : MeromorphicElement) (z : ComplexVal)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (ComplexVal.sub z (ofGaussian M.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < M.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρ) : ComplexVal :=
  ComplexVal.mul
    (ComplexVal.inv (ComplexVal.pow (ComplexVal.sub z (ofGaussian M.center)) M.poleOrder)
      (δ ^ M.poleOrder) (Arithmetic.pow_pos_direct hδ M.poleOrder) (normGe_pow hGe M.poleOrder))
    (AnalyticElement.eval M.regular z ρ hρ0 hρLt hb)

/-- Convenience evaluation of `M` at an exact Gaussian rational point `z ∈ ℚ(i)` in the
punctured disk `0 < δ ≤ |z - c| ≤ ρ < R`. -/
def evalG (M : MeromorphicElement) (z : Canonical)
    (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (z - M.center))
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < M.radius)
    (hb : normSq (z - M.center) ≤ ρ ^ 2) : ComplexVal :=
  eval M (ofGaussian z) δ hδ
    (normGe_of_eqv (ofGaussian_sub z M.center) ((normGe_ofGaussian_iff (z - M.center) hδ.le).mpr hGe))
    ρ hρ0 hρLt
    (normLe_of_eqv (ofGaussian_sub z M.center) ((normLe_ofGaussian_iff (z - M.center) hρ0).mpr hb))

/-- `evalG` unfolds to `eval` at `ofGaussian z`. -/
theorem evalG_eq_eval (M : MeromorphicElement) (z : Canonical)
    (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (z - M.center))
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < M.radius)
    (hb : normSq (z - M.center) ≤ ρ ^ 2) :
    evalG M z δ hδ hGe ρ hρ0 hρLt hb =
      eval M (ofGaussian z) δ hδ
        (normGe_of_eqv (ofGaussian_sub z M.center) ((normGe_ofGaussian_iff (z - M.center) hδ.le).mpr hGe))
        ρ hρ0 hρLt
        (normLe_of_eqv (ofGaussian_sub z M.center) ((normLe_ofGaussian_iff (z - M.center) hρ0).mpr hb)) := by rfl

/-- Clearing the pole factor: `(z - c)^{poleOrder} * M.eval z ≈ M.regular.eval z`. -/
theorem mul_pow_eval (M : MeromorphicElement) (z : ComplexVal)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (ComplexVal.sub z (ofGaussian M.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < M.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρ) :
    Eqv (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian M.center)) M.poleOrder)
          (M.eval z δ hδ hGe ρ hρ0 hρLt hb))
        (AnalyticElement.eval M.regular z ρ hρ0 hρLt hb) := by
  unfold eval
  exact eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_congr
      (mul_inv_eqv_one (Arithmetic.pow_pos_direct hδ M.poleOrder) (normGe_pow hGe M.poleOrder))
      (eqv_refl _))
      (one_mul _))

/-- Evaluation respects point equivalence and is independent of the distance witnesses `δ, ρ`. -/
theorem eval_congr_point (M : MeromorphicElement) {z1 z2 : ComplexVal}
    {δ1 δ2 ρ1 ρ2 : Rational}
    (hδ1 : 0 < δ1) (hGe1 : NormGe (ComplexVal.sub z1 (ofGaussian M.center)) δ1)
    (hρ10 : 0 ≤ ρ1) (hρ1Lt : ρ1 < M.radius) (hb1 : NormLe (ComplexVal.sub z1 (ofGaussian M.center)) ρ1)
    (hδ2 : 0 < δ2) (hGe2 : NormGe (ComplexVal.sub z2 (ofGaussian M.center)) δ2)
    (hρ20 : 0 ≤ ρ2) (hρ2Lt : ρ2 < M.radius) (hb2 : NormLe (ComplexVal.sub z2 (ofGaussian M.center)) ρ2)
    (hz : Eqv z1 z2) :
    Eqv (M.eval z1 δ1 hδ1 hGe1 ρ1 hρ10 hρ1Lt hb1) (M.eval z2 δ2 hδ2 hGe2 ρ2 hρ20 hρ2Lt hb2) := by
  unfold eval
  exact mul_congr
    (inv_congr (Arithmetic.pow_pos_direct hδ1 M.poleOrder) (Arithmetic.pow_pos_direct hδ2 M.poleOrder)
      (normGe_pow hGe1 M.poleOrder) (normGe_pow hGe2 M.poleOrder)
      (pow_congr (sub_congr hz (eqv_refl _)) M.poleOrder))
    (AnalyticElement.eval_congr_point M.regular hρ10 hρ1Lt hb1 hρ20 hρ2Lt hb2 hz)

/-! ### Constructors, pole adjustment, and translation -/

/-- Embed an `AnalyticElement` as a meromorphic element with `poleOrder = 0`. -/
def ofAnalytic (E : AnalyticElement) : MeromorphicElement := ⟨0, E⟩

/-- Pole order of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_poleOrder (E : AnalyticElement) : (ofAnalytic E).poleOrder = 0 := by rfl

/-- Regular part of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_regular (E : AnalyticElement) : (ofAnalytic E).regular = E := by rfl

/-- Center of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_center (E : AnalyticElement) : (ofAnalytic E).center = E.center := by rfl

/-- Radius of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_radius (E : AnalyticElement) : (ofAnalytic E).radius = E.radius := by rfl

/-- The residue of an analytic element is `0`. -/
theorem residue_ofAnalytic (E : AnalyticElement) : Eqv (ofAnalytic E).residue zero :=
  eqv_refl zero

/-- Evaluating `ofAnalytic E` agrees with `AnalyticElement.eval E`. -/
theorem eval_ofAnalytic (E : AnalyticElement) (z : ComplexVal)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (ComplexVal.sub z (ofGaussian E.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ) :
    Eqv ((ofAnalytic E).eval z δ hδ (castCenterGe hGe (ofAnalytic_center E).symm)
          ρ hρ0 (castLt hρLt (ofAnalytic_radius E).symm) (castCenter hb (ofAnalytic_center E).symm))
        (AnalyticElement.eval E z ρ hρ0 hρLt hb) := by
  have h := mul_pow_eval (ofAnalytic E) z δ hδ (castCenterGe hGe (ofAnalytic_center E).symm)
    ρ hρ0 (castLt hρLt (ofAnalytic_radius E).symm) (castCenter hb (ofAnalytic_center E).symm)
  exact eqv_trans (eqv_symm (one_mul _)) h

/-- Simple pole element `res / (z - c)` on the punctured disk `0 < |z - c| < R`. -/
def simplePole (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) : MeromorphicElement :=
  ⟨1, const c R hR res B hB⟩

/-- Pole order of `simplePole`. -/
@[simp] theorem simplePole_poleOrder (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) :
    (simplePole c R hR res B hB).poleOrder = 1 := by rfl

/-- Regular part of `simplePole`. -/
@[simp] theorem simplePole_regular (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) :
    (simplePole c R hR res B hB).regular = const c R hR res B hB := by rfl

/-- Center of `simplePole`. -/
@[simp] theorem simplePole_center (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) :
    (simplePole c R hR res B hB).center = c :=
  const_center c R hR res B hB

/-- Radius of `simplePole`. -/
@[simp] theorem simplePole_radius (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) :
    (simplePole c R hR res B hB).radius = R :=
  const_radius c R hR res B hB

/-- The residue of `simplePole c R hR res B hB` equals `res`. -/
theorem residue_simplePole (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) :
    Eqv (simplePole c R hR res B hB).residue res := by
  show Eqv ((const c R hR res B hB).coeff 0) res
  rw [const_coeff_zero]
  exact eqv_refl res

/-- Evaluating `simplePole` satisfies `(z - c) * M.eval z ≈ res`. -/
theorem eval_simplePole (c : Canonical) (R : Rational) (hR : 0 < R)
    (res : ComplexVal) (B : Rational) (hB : NormLe res B) (z : ComplexVal)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (ComplexVal.sub z (ofGaussian c)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c)) ρ) :
    Eqv (ComplexVal.mul (ComplexVal.sub z (ofGaussian c))
          ((simplePole c R hR res B hB).eval z δ hδ
            (castCenterGe hGe (simplePole_center c R hR res B hB).symm)
            ρ hρ0 (castLt hρLt (simplePole_radius c R hR res B hB).symm)
            (castCenter hb (simplePole_center c R hR res B hB).symm)))
        res := by
  have h1 := mul_pow_eval (simplePole c R hR res B hB) z δ hδ
    (castCenterGe hGe (simplePole_center c R hR res B hB).symm)
    ρ hρ0 (castLt hρLt (simplePole_radius c R hR res B hB).symm)
    (castCenter hb (simplePole_center c R hR res B hB).symm)
  have hPow1 : Eqv (ComplexVal.pow (ComplexVal.sub z (ofGaussian (simplePole c R hR res B hB).center)) 1)
      (ComplexVal.sub z (ofGaussian c)) := by
    rw [simplePole_center]
    exact one_mul _
  have hConst := eval_const c R hR res B hB z ρ hρ0 hρLt hb
  exact eqv_trans (mul_congr (eqv_symm hPow1) (eqv_refl _)) (eqv_trans h1 hConst)

/-- Increase the formal pole order by `k` while multiplying `regular` by `(z - c)^k`. -/
def shiftPole (M : MeromorphicElement) (k : Nat) : MeromorphicElement :=
  ⟨M.poleOrder + k, mulPowShift M.regular k⟩

/-- Pole order of `shiftPole`. -/
@[simp] theorem shiftPole_poleOrder (M : MeromorphicElement) (k : Nat) :
    (M.shiftPole k).poleOrder = M.poleOrder + k := by rfl

/-- Regular part of `shiftPole`. -/
@[simp] theorem shiftPole_regular (M : MeromorphicElement) (k : Nat) :
    (M.shiftPole k).regular = mulPowShift M.regular k := by rfl

/-- `shiftPole` preserves all Laurent coefficients (`LaurentEqv`). -/
theorem laurentEqv_shiftPole (M : MeromorphicElement) (k : Nat) :
    LaurentEqv (M.shiftPole k) M := by
  refine ⟨mulPowShift_center M.regular k, ?_⟩
  intro n
  cases n with
  | ofNat m =>
      unfold laurentCoeff shiftPole
      dsimp only
      rw [mulPowShift_coeff, ite_of_false (by omega0),
        show m + (M.poleOrder + k) - k = m + M.poleOrder by omega0]
      exact eqv_refl _
  | negSucc j =>
      unfold laurentCoeff shiftPole
      dsimp only
      cases Nat.lt_or_ge j (M.poleOrder + k) with
      | inl h1 =>
          rw [ite_of_true h1, mulPowShift_coeff]
          cases Nat.lt_or_ge j M.poleOrder with
          | inl h2 =>
              rw [ite_of_false (by omega0), ite_of_true h2,
                show M.poleOrder + k - 1 - j - k = M.poleOrder - 1 - j by omega0]
              exact eqv_refl _
          | inr h2 =>
              rw [ite_of_true (by omega0), ite_of_false (Nat.not_lt_of_ge h2)]
              exact eqv_refl zero
      | inr h1 =>
          rw [ite_of_false (Nat.not_lt_of_ge h1), ite_of_false (by omega0)]
          exact eqv_refl zero

/-- Trim a removable leading zero from `regular` when `0 < M.poleOrder` and `M.regular.coeff 0 ≈ 0`. -/
def trimPole (M : MeromorphicElement) (_hPos : 0 < M.poleOrder)
    (_hZero : Eqv (M.regular.coeff 0) zero) : MeromorphicElement :=
  ⟨M.poleOrder - 1, divPowShift M.regular 1⟩

/-- `trimPole` preserves all Laurent coefficients (`LaurentEqv`). -/
theorem laurentEqv_trimPole (M : MeromorphicElement) (hPos : 0 < M.poleOrder)
    (hZero : Eqv (M.regular.coeff 0) zero) :
    LaurentEqv (M.trimPole hPos hZero) M := by
  refine ⟨divPowShift_center M.regular 1, ?_⟩
  intro n
  cases n with
  | ofNat m =>
      unfold laurentCoeff trimPole
      dsimp only
      rw [divPowShift_coeff, show m + (M.poleOrder - 1) + 1 = m + M.poleOrder by omega0]
      exact eqv_refl _
  | negSucc j =>
      unfold laurentCoeff trimPole
      dsimp only
      cases Nat.lt_or_ge j (M.poleOrder - 1) with
      | inl h1 =>
          rw [ite_of_true h1, ite_of_true (by omega0), divPowShift_coeff,
            show M.poleOrder - 1 - 1 - j + 1 = M.poleOrder - 1 - j by omega0]
          exact eqv_refl _
      | inr h1 =>
          rw [ite_of_false (Nat.not_lt_of_ge h1)]
          cases Nat.lt_or_ge j M.poleOrder with
          | inl h2 =>
              rw [ite_of_true h2, show M.poleOrder - 1 - j = 0 by omega0]
              exact eqv_symm hZero
          | inr h2 =>
              rw [ite_of_false (Nat.not_lt_of_ge h2)]
              exact eqv_refl zero

/-- Translate the center of a meromorphic element by `-a`, producing `M(z + a)` centered at
`M.center - a` with identical pole order, radius, Laurent coefficients, and residue. -/
def translateCenter (M : MeromorphicElement) (a : Canonical) : MeromorphicElement :=
  ⟨M.poleOrder, AnalyticElement.translateCenter M.regular a⟩

/-- Center of `translateCenter`. -/
@[simp] theorem translateCenter_center (M : MeromorphicElement) (a : Canonical) :
    (M.translateCenter a).center = M.center - a := by rfl

/-- Radius of `translateCenter`. -/
@[simp] theorem translateCenter_radius (M : MeromorphicElement) (a : Canonical) :
    (M.translateCenter a).radius = M.radius := by rfl

/-- Pole order of `translateCenter`. -/
@[simp] theorem translateCenter_poleOrder (M : MeromorphicElement) (a : Canonical) :
    (M.translateCenter a).poleOrder = M.poleOrder := by rfl

/-- Regular part of `translateCenter`. -/
@[simp] theorem translateCenter_regular (M : MeromorphicElement) (a : Canonical) :
    (M.translateCenter a).regular = AnalyticElement.translateCenter M.regular a := by rfl

/-- `translateCenter` preserves the exact residue. -/
theorem residue_translateCenter (M : MeromorphicElement) (a : Canonical) :
    Eqv (M.translateCenter a).residue M.residue := by
  unfold residue translateCenter
  cases M.poleOrder with
  | zero => exact eqv_refl zero
  | succ p => exact eqv_refl _

/-- Evaluating `M.translateCenter a` at `z` equals evaluating `M` at `z + ofGaussian a`. -/
theorem eval_translateCenter (M : MeromorphicElement) (a : Canonical) (z : ComplexVal)
    (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (ComplexVal.sub z (ofGaussian (M.center - a))) δ)
    (hGeAdd : NormGe (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian M.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < M.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian (M.center - a))) ρ)
    (hbAdd : NormLe (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian M.center)) ρ) :
    Eqv ((M.translateCenter a).eval z δ hδ (castCenterGe hGe (translateCenter_center M a).symm)
          ρ hρ0 (castLt hρLt (translateCenter_radius M a).symm)
          (castCenter hb (translateCenter_center M a).symm))
        (M.eval (ComplexVal.add z (ofGaussian a)) δ hδ hGeAdd ρ hρ0 hρLt hbAdd) := by
  have hDiff : Eqv (ComplexVal.sub z (ofGaussian (M.center - a)))
      (ComplexVal.sub (ComplexVal.add z (ofGaussian a)) (ofGaussian M.center)) := by
    have hNegSub : Eqv (ComplexVal.neg (ofGaussian (M.center - a)))
        (ComplexVal.add (ofGaussian a) (ComplexVal.neg (ofGaussian M.center))) := by
      have hG : -(M.center - a) = a + (-M.center) := by ring1
      have hStep : Eqv (ofGaussian (-(M.center - a)))
          (ComplexVal.add (ofGaussian a) (ComplexVal.neg (ofGaussian M.center))) := by
        rw [hG]
        exact eqv_trans (ofGaussian_add a (-M.center)) (add_congr (eqv_refl _) (ofGaussian_neg M.center))
      exact eqv_trans (eqv_symm (ofGaussian_neg (M.center - a))) hStep
    exact eqv_trans (sub_eqv_add_neg z (ofGaussian (M.center - a)))
      (eqv_trans (add_congr (eqv_refl z) hNegSub)
        (eqv_trans (eqv_symm (add_assoc z (ofGaussian a) (ComplexVal.neg (ofGaussian M.center))))
          (eqv_symm (sub_eqv_add_neg (ComplexVal.add z (ofGaussian a)) (ofGaussian M.center)))))
  unfold eval
  exact mul_congr
    (inv_congr (Arithmetic.pow_pos_direct hδ M.poleOrder) (Arithmetic.pow_pos_direct hδ M.poleOrder)
      (normGe_pow hGe M.poleOrder) (normGe_pow hGeAdd M.poleOrder)
      (pow_congr hDiff M.poleOrder))
    (AnalyticElement.eval_translateCenter M.regular a z ρ hρ0 hρLt hb hbAdd)

/-! ### Field and differential closure -/

/-- Negation of a meromorphic element. -/
def neg (M : MeromorphicElement) : MeromorphicElement :=
  ⟨M.poleOrder, AnalyticElement.neg M.regular⟩

/-- Center of `neg`. -/
@[simp] theorem neg_center (M : MeromorphicElement) : (neg M).center = M.center :=
  AnalyticElement.neg_center M.regular

/-- Radius of `neg`. -/
@[simp] theorem neg_radius (M : MeromorphicElement) : (neg M).radius = M.radius :=
  AnalyticElement.neg_radius M.regular

/-- Scalar multiplication of a meromorphic element by a Gaussian rational `q`. -/
def scale (q : Canonical) (M : MeromorphicElement) : MeromorphicElement :=
  ⟨M.poleOrder, AnalyticElement.scale q M.regular⟩

/-- Center of `scale`. -/
@[simp] theorem scale_center (q : Canonical) (M : MeromorphicElement) :
    (scale q M).center = M.center := AnalyticElement.scale_center q M.regular

/-- Radius of `scale`. -/
@[simp] theorem scale_radius (q : Canonical) (M : MeromorphicElement) :
    (scale q M).radius = M.radius := AnalyticElement.scale_radius q M.regular

/-- Addition of two co-centered meromorphic elements via common pole order `p1 + p2`. -/
def add (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) : MeromorphicElement :=
  ⟨M1.poleOrder + M2.poleOrder,
    AnalyticElement.add (mulPowShift M1.regular M2.poleOrder) (mulPowShift M2.regular M1.poleOrder)
      ((mulPowShift_center M1.regular M2.poleOrder).trans (hC.trans (mulPowShift_center M2.regular M1.poleOrder).symm))⟩

/-- Center of `add`. -/
@[simp] theorem add_center (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) :
    (add M1 M2 hC).center = M1.center := by
  dsimp only [add, center]
  exact (AnalyticElement.add_center _ _ _).trans (mulPowShift_center M1.regular M2.poleOrder)

/-- Radius of `add`. -/
@[simp] theorem add_radius (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) :
    (add M1 M2 hC).radius = min M1.radius M2.radius := by
  dsimp only [add, radius]
  exact (AnalyticElement.add_radius _ _ _).trans (by rw [mulPowShift_radius, mulPowShift_radius])

/-- Pole order of `add`. -/
@[simp] theorem add_poleOrder (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) :
    (add M1 M2 hC).poleOrder = M1.poleOrder + M2.poleOrder := by rfl

/-- Regular part of `add`. -/
@[simp] theorem add_regular (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) :
    (add M1 M2 hC).regular =
      AnalyticElement.add (mulPowShift M1.regular M2.poleOrder) (mulPowShift M2.regular M1.poleOrder)
        ((mulPowShift_center M1.regular M2.poleOrder).trans
          (hC.trans (mulPowShift_center M2.regular M1.poleOrder).symm)) := by rfl

/-- Evaluating `add M1 M2` equals adding `eval M1` and `eval M2`. -/
theorem eval_add (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) (z : ComplexVal)
    (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (ComplexVal.sub z (ofGaussian M1.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < min M1.radius M2.radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian M1.center)) ρ) :
    Eqv ((add M1 M2 hC).eval z δ hδ
          (castCenterGe hGe (add_center M1 M2 hC).symm)
          ρ hρ0 (castLt hρLt (add_radius M1 M2 hC).symm)
          (castCenter hb (add_center M1 M2 hC).symm))
        (ComplexVal.add
          (M1.eval z δ hδ hGe ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb)
          (M2.eval z δ hδ (castCenterGe hGe hC) ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _))
            (castCenter hb hC))) := by
  let w := ComplexVal.sub z (ofGaussian M1.center)
  have hPPos : 0 < δ ^ (M1.poleOrder + M2.poleOrder) := Arithmetic.pow_pos_direct hδ _
  have hPGe : NormGe (ComplexVal.pow w (M1.poleOrder + M2.poleOrder)) (δ ^ (M1.poleOrder + M2.poleOrder)) :=
    normGe_pow hGe _
  have hb2 : NormLe (ComplexVal.sub z (ofGaussian M2.regular.center)) ρ := castCenter hb hC
  have hGe2 : NormGe (ComplexVal.sub z (ofGaussian M2.center)) δ := castCenterGe hGe hC
  -- Multiply both sides by `w^{p1 + p2}` and cancel via `inv`
  have hMulEq : Eqv
      (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        ((add M1 M2 hC).eval z δ hδ (castCenterGe hGe (add_center M1 M2 hC).symm)
          ρ hρ0 (castLt hρLt (add_radius M1 M2 hC).symm)
          (castCenter hb (add_center M1 M2 hC).symm)))
      (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        (ComplexVal.add
          (M1.eval z δ hδ hGe ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb)
          (M2.eval z δ hδ hGe2 ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2))) := by
    have hL1 := mul_pow_eval (add M1 M2 hC) z δ hδ (castCenterGe hGe (add_center M1 M2 hC).symm)
      ρ hρ0 (castLt hρLt (add_radius M1 M2 hC).symm) (castCenter hb (add_center M1 M2 hC).symm)
    have hCShift : (mulPowShift M1.regular M2.poleOrder).center = (mulPowShift M2.regular M1.poleOrder).center :=
      (mulPowShift_center M1.regular M2.poleOrder).trans (hC.trans (mulPowShift_center M2.regular M1.poleOrder).symm)
    have hAddEv := AnalyticElement.eval_add (mulPowShift M1.regular M2.poleOrder)
      (mulPowShift M2.regular M1.poleOrder) hCShift z ρ hρ0
      (castLt hρLt (add_radius M1 M2 hC).symm) (castCenter hb (add_center M1 M2 hC).symm)
    have hS1 := eval_mulPowShift M1.regular M2.poleOrder z ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb
    have hS2 := eval_mulPowShift M2.regular M1.poleOrder z ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2
    have hLHS : Eqv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        ((add M1 M2 hC).eval z δ hδ (castCenterGe hGe (add_center M1 M2 hC).symm)
          ρ hρ0 (castLt hρLt (add_radius M1 M2 hC).symm) (castCenter hb (add_center M1 M2 hC).symm)))
      (ComplexVal.add
        (ComplexVal.mul (ComplexVal.pow w M2.poleOrder)
          (AnalyticElement.eval M1.regular z ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb))
        (ComplexVal.mul (ComplexVal.pow w M1.poleOrder)
          (AnalyticElement.eval M2.regular z ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2))) := by
      have hL1' : Eqv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
          ((add M1 M2 hC).eval z δ hδ (castCenterGe hGe (add_center M1 M2 hC).symm)
            ρ hρ0 (castLt hρLt (add_radius M1 M2 hC).symm) (castCenter hb (add_center M1 M2 hC).symm)))
          (AnalyticElement.eval (AnalyticElement.add (mulPowShift M1.regular M2.poleOrder)
            (mulPowShift M2.regular M1.poleOrder) hCShift) z ρ hρ0
            (castLt hρLt (add_radius M1 M2 hC).symm) (castCenter hb (add_center M1 M2 hC).symm)) := by
        simpa only [add_center, add_poleOrder, add_regular] using hL1
      have hEv1 := AnalyticElement.eval_congr_point (mulPowShift M1.regular M2.poleOrder)
        hρ0 ((castLt (castLt hρLt (add_radius M1 M2 hC).symm)
          (AnalyticElement.add_radius _ _ _)).trans_le (Basic.min_le_left _ _))
        (castCenter (castCenter hb (add_center M1 M2 hC).symm) (AnalyticElement.add_center _ _ _))
        hρ0 (castLt (hρLt.trans_le (Basic.min_le_left _ _)) (mulPowShift_radius M1.regular M2.poleOrder).symm)
        (castCenter hb (mulPowShift_center M1.regular M2.poleOrder).symm) (eqv_refl z)
      have hEv2 := AnalyticElement.eval_congr_point (mulPowShift M2.regular M1.poleOrder)
        hρ0 ((castLt (castLt hρLt (add_radius M1 M2 hC).symm)
          (AnalyticElement.add_radius _ _ _)).trans_le (Basic.min_le_right _ _))
        (castCenter (castCenter hb (add_center M1 M2 hC).symm) ((AnalyticElement.add_center _ _ _).trans hCShift))
        hρ0 (castLt (hρLt.trans_le (Basic.min_le_right _ _)) (mulPowShift_radius M2.regular M1.poleOrder).symm)
        (castCenter hb2 (mulPowShift_center M2.regular M1.poleOrder).symm) (eqv_refl z)
      have hW2 : Eqv (ComplexVal.pow (ComplexVal.sub z (ofGaussian M2.center)) M1.poleOrder)
          (ComplexVal.pow w M1.poleOrder) := by rw [← hC]; exact eqv_refl _
      exact eqv_trans hL1' (eqv_trans hAddEv
        (add_congr (eqv_trans hEv1 hS1) (eqv_trans hEv2 (eqv_trans hS2 (mul_congr hW2 (eqv_refl _))))))
    have hPowSplit := pow_add_eqv w M1.poleOrder M2.poleOrder
    have hR1 : Eqv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        (M1.eval z δ hδ hGe ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb))
      (ComplexVal.mul (ComplexVal.pow w M2.poleOrder)
        (AnalyticElement.eval M1.regular z ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb)) :=
      eqv_trans (mul_congr (eqv_trans hPowSplit (mul_comm _ _)) (eqv_refl _))
        (eqv_trans (mul_assoc _ _ _)
          (mul_congr (eqv_refl _) (mul_pow_eval M1 z δ hδ hGe ρ hρ0 (hρLt.trans_le (Basic.min_le_left _ _)) hb)))
    have hR2 : Eqv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        (M2.eval z δ hδ hGe2 ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2))
      (ComplexVal.mul (ComplexVal.pow w M1.poleOrder)
        (AnalyticElement.eval M2.regular z ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2)) := by
      have hM2 := mul_pow_eval M2 z δ hδ hGe2 ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2
      have hM2' : Eqv (ComplexVal.mul (ComplexVal.pow w M2.poleOrder)
          (M2.eval z δ hδ hGe2 ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2))
          (AnalyticElement.eval M2.regular z ρ hρ0 (hρLt.trans_le (Basic.min_le_right _ _)) hb2) := by
        simpa only [← hC] using hM2
      exact eqv_trans (mul_congr hPowSplit (eqv_refl _))
        (eqv_trans (mul_assoc _ _ _) (mul_congr (eqv_refl _) hM2'))
    exact eqv_trans hLHS (eqv_symm (eqv_trans (ComplexVal.left_distrib _ _ _) (add_congr hR1 hR2)))
  let wInv := ComplexVal.inv (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
    (δ ^ (M1.poleOrder + M2.poleOrder)) hPPos hPGe
  have hCancel : ∀ u : ComplexVal,
      Eqv (ComplexVal.mul wInv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder)) u)) u :=
    fun u => eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (inv_mul_eqv_one hPPos hPGe) (eqv_refl u)) (one_mul u))
  exact eqv_trans (eqv_symm (hCancel _))
    (eqv_trans (mul_congr (eqv_refl wInv) hMulEq) (hCancel _))

/-- Subtraction of two co-centered meromorphic elements. -/
def sub (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) : MeromorphicElement :=
  add M1 (neg M2) (hC.trans (neg_center M2).symm)

/-- Multiplication of two co-centered meromorphic elements on a smaller radius `R'`. -/
def mul (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    MeromorphicElement :=
  ⟨M1.poleOrder + M2.poleOrder, AnalyticElement.mul M1.regular M2.regular hC R' hR'0 h1 h2⟩

/-- Center of `mul`. -/
@[simp] theorem mul_center (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).center = M1.center :=
  AnalyticElement.mul_center M1.regular M2.regular hC R' hR'0 h1 h2

/-- Radius of `mul`. -/
@[simp] theorem mul_radius (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).radius = R' :=
  AnalyticElement.mul_radius M1.regular M2.regular hC R' hR'0 h1 h2

/-- Pole order of `mul`. -/
@[simp] theorem mul_poleOrder (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).poleOrder = M1.poleOrder + M2.poleOrder := by rfl

/-- Regular part of `mul`. -/
@[simp] theorem mul_regular (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).regular = AnalyticElement.mul M1.regular M2.regular hC R' hR'0 h1 h2 := by rfl

/-- Evaluating `mul M1 M2` equals multiplying `eval M1` and `eval M2`. -/
theorem eval_mul (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius)
    (z : ComplexVal) (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (ComplexVal.sub z (ofGaussian M1.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R')
    (hb : NormLe (ComplexVal.sub z (ofGaussian M1.center)) ρ) :
    Eqv ((mul M1 M2 hC R' hR'0 h1 h2).eval z δ hδ
          (castCenterGe hGe (mul_center M1 M2 hC R' hR'0 h1 h2).symm)
          ρ hρ0 (castLt hρLt (mul_radius M1 M2 hC R' hR'0 h1 h2).symm)
          (castCenter hb (mul_center M1 M2 hC R' hR'0 h1 h2).symm))
        (ComplexVal.mul
          (M1.eval z δ hδ hGe ρ hρ0 (hρLt.trans h1) hb)
          (M2.eval z δ hδ (castCenterGe hGe hC) ρ hρ0 (hρLt.trans h2) (castCenter hb hC))) := by
  let w := ComplexVal.sub z (ofGaussian M1.center)
  have hPPos : 0 < δ ^ (M1.poleOrder + M2.poleOrder) := Arithmetic.pow_pos_direct hδ _
  have hPGe : NormGe (ComplexVal.pow w (M1.poleOrder + M2.poleOrder)) (δ ^ (M1.poleOrder + M2.poleOrder)) :=
    normGe_pow hGe _
  have hb2 : NormLe (ComplexVal.sub z (ofGaussian M2.regular.center)) ρ := castCenter hb hC
  have hGe2 : NormGe (ComplexVal.sub z (ofGaussian M2.center)) δ := castCenterGe hGe hC
  have hMulEq : Eqv
      (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        ((mul M1 M2 hC R' hR'0 h1 h2).eval z δ hδ (castCenterGe hGe (mul_center M1 M2 hC R' hR'0 h1 h2).symm)
          ρ hρ0 (castLt hρLt (mul_radius M1 M2 hC R' hR'0 h1 h2).symm)
          (castCenter hb (mul_center M1 M2 hC R' hR'0 h1 h2).symm)))
      (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        (ComplexVal.mul
          (M1.eval z δ hδ hGe ρ hρ0 (hρLt.trans h1) hb)
          (M2.eval z δ hδ hGe2 ρ hρ0 (hρLt.trans h2) hb2))) := by
    have hL1 := mul_pow_eval (mul M1 M2 hC R' hR'0 h1 h2) z δ hδ
      (castCenterGe hGe (mul_center M1 M2 hC R' hR'0 h1 h2).symm)
      ρ hρ0 (castLt hρLt (mul_radius M1 M2 hC R' hR'0 h1 h2).symm)
      (castCenter hb (mul_center M1 M2 hC R' hR'0 h1 h2).symm)
    have hL1' : Eqv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
        ((mul M1 M2 hC R' hR'0 h1 h2).eval z δ hδ (castCenterGe hGe (mul_center M1 M2 hC R' hR'0 h1 h2).symm)
          ρ hρ0 (castLt hρLt (mul_radius M1 M2 hC R' hR'0 h1 h2).symm)
          (castCenter hb (mul_center M1 M2 hC R' hR'0 h1 h2).symm)))
        (AnalyticElement.eval (AnalyticElement.mul M1.regular M2.regular hC R' hR'0 h1 h2) z ρ hρ0
          (castLt hρLt (AnalyticElement.mul_radius M1.regular M2.regular hC R' hR'0 h1 h2).symm)
          (castCenter hb (AnalyticElement.mul_center M1.regular M2.regular hC R' hR'0 h1 h2).symm)) := by
      simpa only [mul_center, mul_poleOrder, mul_regular] using hL1
    have hEMul := AnalyticElement.eval_mul M1.regular M2.regular hC R' hR'0 h1 h2 z ρ hρ0 hρLt hb
    have hPowSplit := pow_add_eqv w M1.poleOrder M2.poleOrder
    have hR1 := mul_pow_eval M1 z δ hδ hGe ρ hρ0 (hρLt.trans h1) hb
    have hR2raw := mul_pow_eval M2 z δ hδ hGe2 ρ hρ0 (hρLt.trans h2) hb2
    have hR2 : Eqv (ComplexVal.mul (ComplexVal.pow w M2.poleOrder)
        (M2.eval z δ hδ hGe2 ρ hρ0 (hρLt.trans h2) hb2))
        (AnalyticElement.eval M2.regular z ρ hρ0 (hρLt.trans h2) hb2) := by
      simpa only [← hC] using hR2raw
    have hRearr : ∀ a b x y : ComplexVal,
        Eqv (ComplexVal.mul (ComplexVal.mul a b) (ComplexVal.mul x y))
          (ComplexVal.mul (ComplexVal.mul a x) (ComplexVal.mul b y)) := fun a b x y =>
      eqv_trans (mul_assoc a b (ComplexVal.mul x y))
        (eqv_trans (mul_congr (eqv_refl a)
          (eqv_trans (eqv_symm (mul_assoc b x y))
            (eqv_trans (mul_congr (mul_comm b x) (eqv_refl y)) (mul_assoc x b y))))
          (eqv_symm (mul_assoc a x (ComplexVal.mul b y))))
    have hRHS := eqv_trans (mul_congr hPowSplit (eqv_refl _))
      (eqv_trans (hRearr _ _ _ _) (mul_congr hR1 hR2))
    exact eqv_trans hL1' (eqv_trans hEMul (eqv_symm hRHS))
  let wInv := ComplexVal.inv (ComplexVal.pow w (M1.poleOrder + M2.poleOrder))
    (δ ^ (M1.poleOrder + M2.poleOrder)) hPPos hPGe
  have hCancel : ∀ u : ComplexVal,
      Eqv (ComplexVal.mul wInv (ComplexVal.mul (ComplexVal.pow w (M1.poleOrder + M2.poleOrder)) u)) u :=
    fun u => eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (inv_mul_eqv_one hPPos hPGe) (eqv_refl u)) (one_mul u))
  exact eqv_trans (eqv_symm (hCancel _))
    (eqv_trans (mul_congr (eqv_refl wInv) hMulEq) (hCancel _))

/-- Formal and analytic derivative of a meromorphic element on `R' < M.radius`:
`d/dz ((z - c)^{-p} g(z)) = (z - c)^{-(p + 1)} * ((z - c) g'(z) - p g(z))`. -/
def deriv (M : MeromorphicElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < M.radius) :
    MeromorphicElement :=
  ⟨M.poleOrder + 1,
    AnalyticElement.sub
      (mulPowShift (AnalyticElement.deriv M.regular R' hR'0 hR'Lt) 1)
      (AnalyticElement.scale ⟨(M.poleOrder : Rational), 0⟩
        (AnalyticElement.restrict M.regular R' hR'0 hR'Lt.le))
      ((mulPowShift_center _ 1).trans ((AnalyticElement.deriv_center _ _ _ _).trans
        ((AnalyticElement.scale_center _ _).trans (AnalyticElement.restrict_center _ _ _ _)).symm))⟩

/-- Every derivative of a meromorphic element has zero residue! -/
theorem residue_deriv_eqv_zero (M : MeromorphicElement) (R' : Rational)
    (hR'0 : 0 < R') (hR'Lt : R' < M.radius) :
    Eqv (M.deriv R' hR'0 hR'Lt).residue zero := by
  unfold residue deriv
  dsimp only
  rw [AnalyticElement.sub_coeff, mulPowShift_coeff, AnalyticElement.scale_coeff]
  have hRes : (AnalyticElement.restrict M.regular R' hR'0 hR'Lt.le).coeff M.poleOrder =
      M.regular.coeff M.poleOrder :=
    AnalyticElement.restrict_coeff M.regular R' hR'0 hR'Lt.le M.poleOrder
  rw [hRes]
  cases hP : M.poleOrder with
  | zero =>
      rw [ite_of_true (Nat.zero_lt_succ 0), Nat.cast_zero]
      have hZeroG : (⟨(0 : Rational), 0⟩ : Canonical) = 0 := rfl
      rw [hZeroG]
      have hScale0 : Eqv (ComplexVal.scale 0 (M.regular.coeff 0)) zero :=
        zero_mul (M.regular.coeff 0)
      exact eqv_trans (add_congr (eqv_refl zero) (eqv_trans (neg_congr hScale0)
        (eqv_symm (ofGaussian_neg 0)))) (add_zero zero)
  | succ k =>
      rw [ite_of_false (by omega0), Nat.add_sub_cancel]
      have hDC : (M.regular.deriv R' hR'0 hR'Lt).coeff k =
          ComplexVal.scale ⟨((k + 1 : Nat) : Rational), 0⟩ (M.regular.coeff (k + 1)) :=
        AnalyticElement.deriv_coeff M.regular R' hR'0 hR'Lt k
      rw [hDC]
      exact add_neg_eqv_zero _

/-- Multiplicative inverse of a meromorphic element given its vanishing order `v` in `regular`
(`∀ j < v, regular.coeff j ≈ 0`) and a certified positive lower bound `NormGe (regular.coeff v) δ`. -/
def inv (M : MeromorphicElement) (v : Nat)
    (_hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M.regular.coeff v) δ) :
    MeromorphicElement :=
  let h := divPowShift M.regular v
  have hGe0 : NormGe (h.coeff 0) δ := by
    rw [divPowShift_coeff, Nat.zero_add]; exact hGe
  ⟨v, mulPowShift (AnalyticElement.inv h δ hδ hGe0) M.poleOrder⟩

/-- Center of `inv`. -/
@[simp] theorem inv_center (M : MeromorphicElement) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M.regular.coeff v) δ) :
    (M.inv v hZero δ hδ hGe).center = M.center := by
  unfold inv center; rw [mulPowShift_center, AnalyticElement.inv_center, divPowShift_center]

/-- Pole order of `inv`. -/
@[simp] theorem inv_poleOrder (M : MeromorphicElement) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M.regular.coeff v) δ) :
    (M.inv v hZero δ hδ hGe).poleOrder = v := by rfl

/-- Regular part of `inv`. -/
@[simp] theorem inv_regular (M : MeromorphicElement) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M.regular.coeff v) δ) :
    (M.inv v hZero δ hδ hGe).regular =
      mulPowShift (AnalyticElement.inv (divPowShift M.regular v) δ hδ
        (by rw [divPowShift_coeff, Nat.zero_add]; exact hGe)) M.poleOrder := by rfl

/-- Radius of `inv`. -/
@[simp] theorem inv_radius (M : MeromorphicElement) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M.regular.coeff v) δ) :
    (M.inv v hZero δ hδ hGe).radius =
      M.radius * δ / (δ + M.regular.majorant / M.radius ^ v) := by
  unfold inv radius
  rw [mulPowShift_radius, AnalyticElement.inv_radius, divPowShift_radius, divPowShift_majorant]

/-- The convergence radius of `M.inv` never exceeds `M.radius`. -/
theorem inv_radius_le (M : MeromorphicElement) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M.regular.coeff v) δ) :
    (M.inv v hZero δ hδ hGe).radius ≤ M.radius := by
  have hEq : (M.inv v hZero δ hδ hGe).radius =
      (AnalyticElement.inv (divPowShift M.regular v) δ hδ
        (by rw [divPowShift_coeff, Nat.zero_add]; exact hGe)).radius := by
    unfold inv radius; rw [mulPowShift_radius]
  rw [hEq]
  exact (AnalyticElement.inv_radius_le _ δ hδ _).trans_eq (divPowShift_radius M.regular v)

/-- Evaluating `M * M.inv` yields `one` on the punctured disk `0 < |z - c| < (M.inv).radius`. -/
theorem eval_mul_inv (M : MeromorphicElement) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M.regular.coeff j) zero)
    (δc : Rational) (hδc : 0 < δc) (hGec : NormGe (M.regular.coeff v) δc)
    (z : ComplexVal) (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (ComplexVal.sub z (ofGaussian M.center)) δ)
    (ρ : Rational) (hρ0 : 0 ≤ ρ)
    (hρInv : ρ < (M.inv v hZero δc hδc hGec).radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρ) :
    Eqv (ComplexVal.mul
          (M.eval z δ hδ hGe ρ hρ0 (hρInv.trans_le (inv_radius_le M v hZero δc hδc hGec)) hb)
          ((M.inv v hZero δc hδc hGec).eval z δ hδ
            (castCenterGe hGe (inv_center M v hZero δc hδc hGec).symm)
            ρ hρ0 hρInv (castCenter hb (inv_center M v hZero δc hδc hGec).symm)))
        one := by
  have hρM : ρ < M.radius := hρInv.trans_le (inv_radius_le M v hZero δc hδc hGec)
  let h := divPowShift M.regular v
  have hGe0 : NormGe (h.coeff 0) δc := by rw [divPowShift_coeff, Nat.zero_add]; exact hGec
  let hInv := AnalyticElement.inv h δc hδc hGe0
  let w := ComplexVal.sub z (ofGaussian M.center)
  have hPPos : 0 < δ ^ (M.poleOrder + v) := Arithmetic.pow_pos_direct hδ _
  have hPGe : NormGe (ComplexVal.pow w (M.poleOrder + v)) (δ ^ (M.poleOrder + v)) := normGe_pow hGe _
  have hρHInv : ρ < hInv.radius := by
    have hEq : (M.inv v hZero δc hδc hGec).radius = hInv.radius := by
      unfold radius; rw [inv_regular, mulPowShift_radius]
    exact castLt hρInv hEq
  have hMulEq : Eqv
      (ComplexVal.mul (ComplexVal.pow w (M.poleOrder + v))
        (ComplexVal.mul (M.eval z δ hδ hGe ρ hρ0 hρM hb)
          ((M.inv v hZero δc hδc hGec).eval z δ hδ (castCenterGe hGe (inv_center M v hZero δc hδc hGec).symm)
            ρ hρ0 hρInv (castCenter hb (inv_center M v hZero δc hδc hGec).symm))))
      (ComplexVal.pow w (M.poleOrder + v)) := by
    have hPowSplit := pow_add_eqv w M.poleOrder v
    have hRearr : ∀ a b x y : ComplexVal,
        Eqv (ComplexVal.mul (ComplexVal.mul a b) (ComplexVal.mul x y))
          (ComplexVal.mul (ComplexVal.mul a x) (ComplexVal.mul b y)) := fun a b x y =>
      eqv_trans (mul_assoc a b (ComplexVal.mul x y))
        (eqv_trans (mul_congr (eqv_refl a)
          (eqv_trans (eqv_symm (mul_assoc b x y))
            (eqv_trans (mul_congr (mul_comm b x) (eqv_refl y)) (mul_assoc x b y))))
          (eqv_symm (mul_assoc a x (ComplexVal.mul b y))))
    have h1 := mul_pow_eval M z δ hδ hGe ρ hρ0 hρM hb
    have h2raw := mul_pow_eval (M.inv v hZero δc hδc hGec) z δ hδ
      (castCenterGe hGe (inv_center M v hZero δc hδc hGec).symm)
      ρ hρ0 hρInv (castCenter hb (inv_center M v hZero δc hδc hGec).symm)
    have h2 : Eqv (ComplexVal.mul (ComplexVal.pow w v)
        ((M.inv v hZero δc hδc hGec).eval z δ hδ (castCenterGe hGe (inv_center M v hZero δc hδc hGec).symm)
          ρ hρ0 hρInv (castCenter hb (inv_center M v hZero δc hδc hGec).symm)))
        (ComplexVal.mul (ComplexVal.pow w M.poleOrder)
          (AnalyticElement.eval hInv z ρ hρ0 hρHInv
            (castCenter hb ((AnalyticElement.inv_center h δc hδc hGe0).trans
              (divPowShift_center M.regular v)).symm))) := by
      have h2a : Eqv (ComplexVal.mul (ComplexVal.pow w v)
          ((M.inv v hZero δc hδc hGec).eval z δ hδ (castCenterGe hGe (inv_center M v hZero δc hδc hGec).symm)
            ρ hρ0 hρInv (castCenter hb (inv_center M v hZero δc hδc hGec).symm)))
          (AnalyticElement.eval (mulPowShift hInv M.poleOrder) z ρ hρ0
            (castLt hρHInv (mulPowShift_radius hInv M.poleOrder).symm)
            (castCenter (castCenter hb ((AnalyticElement.inv_center h δc hδc hGe0).trans
              (divPowShift_center M.regular v)).symm) (mulPowShift_center hInv M.poleOrder).symm)) := by
        simpa only [inv_center, inv_poleOrder, inv_regular] using h2raw
      have hShift := eval_mulPowShift hInv M.poleOrder z ρ hρ0 hρHInv
        (castCenter hb ((AnalyticElement.inv_center h δc hδc hGe0).trans (divPowShift_center M.regular v)).symm)
      have hWInv : Eqv (ComplexVal.pow (ComplexVal.sub z (ofGaussian hInv.center)) M.poleOrder)
          (ComplexVal.pow w M.poleOrder) := by
        rw [AnalyticElement.inv_center, divPowShift_center]; exact eqv_refl _
      exact eqv_trans h2a (eqv_trans hShift (mul_congr hWInv (eqv_refl _)))
    have hRegEq : Eqv (AnalyticElement.eval M.regular z ρ hρ0 hρM hb)
        (ComplexVal.mul (ComplexVal.pow w v) (AnalyticElement.eval h z ρ hρ0 hρM hb)) := by
      have hCoeff := mulPowShift_divPowShift_coeffEqv M.regular v hZero
      have hEvC := eqv_symm (eval_congr_coeff hCoeff z hρ0 hρM hb hρ0 hρM hb)
      have hShift := eval_mulPowShift h v z ρ hρ0 hρM hb
      exact eqv_trans hEvC hShift
    have hInvMul := AnalyticElement.eval_mul_inv h δc hδc hGe0 z ρ hρ0 hρHInv hb
    have hCombine : Eqv
        (ComplexVal.mul
          (ComplexVal.mul (ComplexVal.pow w v) (AnalyticElement.eval h z ρ hρ0 hρM hb))
          (ComplexVal.mul (ComplexVal.pow w M.poleOrder)
            (AnalyticElement.eval hInv z ρ hρ0 hρHInv
              (castCenter hb ((AnalyticElement.inv_center h δc hδc hGe0).trans
                (divPowShift_center M.regular v)).symm))))
        (ComplexVal.pow w (M.poleOrder + v)) := by
      have hEvInv := AnalyticElement.eval_congr_point hInv
        hρ0 hρHInv (castCenter hb ((AnalyticElement.inv_center h δc hδc hGe0).trans
          (divPowShift_center M.regular v)).symm)
        hρ0 hρHInv (castCenter hb (AnalyticElement.inv_center h δc hδc hGe0).symm) (eqv_refl z)
      exact eqv_trans (hRearr _ _ _ _)
        (eqv_trans (mul_congr (eqv_trans (mul_comm _ _) (eqv_symm hPowSplit))
            (eqv_trans (mul_congr (eqv_refl _) hEvInv) hInvMul))
          (mul_one _))
    exact eqv_trans (mul_congr hPowSplit (eqv_refl _))
      (eqv_trans (hRearr _ _ _ _)
        (eqv_trans (mul_congr (eqv_trans h1 hRegEq) h2) hCombine))
  let wInv := ComplexVal.inv (ComplexVal.pow w (M.poleOrder + v)) (δ ^ (M.poleOrder + v)) hPPos hPGe
  let prod := ComplexVal.mul (M.eval z δ hδ hGe ρ hρ0 hρM hb)
    ((M.inv v hZero δc hδc hGec).eval z δ hδ (castCenterGe hGe (inv_center M v hZero δc hδc hGec).symm)
      ρ hρ0 hρInv (castCenter hb (inv_center M v hZero δc hδc hGec).symm))
  have hL : Eqv (ComplexVal.mul wInv (ComplexVal.mul (ComplexVal.pow w (M.poleOrder + v)) prod)) prod :=
    eqv_trans (eqv_symm (mul_assoc wInv (ComplexVal.pow w (M.poleOrder + v)) prod))
      (eqv_trans (mul_congr (inv_mul_eqv_one hPPos hPGe) (eqv_refl prod)) (one_mul prod))
  exact eqv_trans (eqv_symm hL) (eqv_trans (mul_congr (eqv_refl wInv) hMulEq) (inv_mul_eqv_one hPPos hPGe))

/-- Division of two co-centered meromorphic elements. -/
def div (M1 M2 : MeromorphicElement) (hC : M1.center = M2.center) (v : Nat)
    (hZero : ∀ j : Nat, j < v → Eqv (M2.regular.coeff j) zero)
    (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (M2.regular.coeff v) δ)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius)
    (h2 : R' < (M2.inv v hZero δ hδ hGe).radius) : MeromorphicElement :=
  mul M1 (M2.inv v hZero δ hδ hGe) (hC.trans (inv_center M2 v hZero δ hδ hGe).symm) R' hR'0 h1 h2

/-! ### Analytic recentering away from the pole -/

/-- Recenter a meromorphic element `M` at any point `c' ≠ M.center` (`0 < d`, `d² ≤ normSq (c' - c) ≤ δ²`,
`δ < M.radius`) to produce an `AnalyticElement` on any disk `D(c', R')` with `0 < R' < d` and
`R' < M.radius - δ`. -/
def recenterAway (M : MeromorphicElement) (c' : Canonical) (d δ : Rational)
    (hd : 0 < d) (hGe : d ^ 2 ≤ normSq (c' - M.center))
    (hδ0 : 0 ≤ δ) (hδLt : δ < M.radius) (hDist : normSq (c' - M.center) ≤ δ ^ 2)
    (R' : Rational) (hR'0 : 0 < R') (hR'd : R' < d) (hR'Rem : R' < M.radius - δ) :
    AnalyticElement :=
  let Rm := (R' + d) / 2
  have hR'Rm : R' < Rm := mid_gt_left hR'd
  have hRm0 : 0 < Rm := hR'0.trans hR'Rm
  have hRmd : Rm < d := mid_lt_right hR'd
  let invPow := powElem (invLinearAt M.center c' d hd hGe) M.poleOrder Rm hRm0
    (castLt hRmd (invLinearAt_radius M.center c' d hd hGe).symm)
  let regRec := recenter M.regular c' δ hδ0 hδLt hDist
  AnalyticElement.mul invPow regRec
    ((powElem_center _ _ _ _ _).trans ((invLinearAt_center M.center c' d hd hGe).trans
      (recenter_center M.regular c' δ hδ0 hδLt hDist).symm))
    R' hR'0
    (castLt hR'Rm (powElem_radius _ _ _ _ _).symm)
    (castLt hR'Rem (recenter_radius M.regular c' δ hδ0 hδLt hDist).symm)

/-- Center of `recenterAway`. -/
@[simp] theorem recenterAway_center (M : MeromorphicElement) (c' : Canonical) (d δ : Rational)
    (hd : 0 < d) (hGe : d ^ 2 ≤ normSq (c' - M.center))
    (hδ0 : 0 ≤ δ) (hδLt : δ < M.radius) (hDist : normSq (c' - M.center) ≤ δ ^ 2)
    (R' : Rational) (hR'0 : 0 < R') (hR'd : R' < d) (hR'Rem : R' < M.radius - δ) :
    (M.recenterAway c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).center = c' := by
  unfold recenterAway
  rw [AnalyticElement.mul_center, powElem_center, invLinearAt_center]

/-- Radius of `recenterAway`. -/
@[simp] theorem recenterAway_radius (M : MeromorphicElement) (c' : Canonical) (d δ : Rational)
    (hd : 0 < d) (hGe : d ^ 2 ≤ normSq (c' - M.center))
    (hδ0 : 0 ≤ δ) (hδLt : δ < M.radius) (hDist : normSq (c' - M.center) ≤ δ ^ 2)
    (R' : Rational) (hR'0 : 0 < R') (hR'd : R' < d) (hR'Rem : R' < M.radius - δ) :
    (M.recenterAway c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).radius = R' := by
  unfold recenterAway
  rw [AnalyticElement.mul_radius]

/-- Evaluating `M.recenterAway c'` at any point `z` in `D(c', R')` agrees with `M.eval z`! -/
theorem eval_recenterAway (M : MeromorphicElement) (c' : Canonical) (d δ : Rational)
    (hd : 0 < d) (hGe : d ^ 2 ≤ normSq (c' - M.center))
    (hδ0 : 0 ≤ δ) (hδLt : δ < M.radius) (hDist : normSq (c' - M.center) ≤ δ ^ 2)
    (R' : Rational) (hR'0 : 0 < R') (hR'd : R' < d) (hR'Rem : R' < M.radius - δ)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R')
    (hb : NormLe (ComplexVal.sub z (ofGaussian c')) ρ)
    (dZ : Rational) (hdZ : 0 < dZ) (hGeZ : NormGe (ComplexVal.sub z (ofGaussian M.center)) dZ)
    (ρZ : Rational) (hρZ0 : 0 ≤ ρZ) (hρZLt : ρZ < M.radius)
    (hbZ : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρZ) :
    Eqv (AnalyticElement.eval (M.recenterAway c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem) z ρ hρ0
          (castLt hρLt (recenterAway_radius M c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).symm)
          (castCenter hb (recenterAway_center M c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).symm))
        (M.eval z dZ hdZ hGeZ ρZ hρZ0 hρZLt hbZ) := by
  let Rm := (R' + d) / 2
  have hR'Rm : R' < Rm := mid_gt_left hR'd
  have hRm0 : 0 < Rm := hR'0.trans hR'Rm
  have hRmd : Rm < d := mid_lt_right hR'd
  let invLin := invLinearAt M.center c' d hd hGe
  let invPow := powElem invLin M.poleOrder Rm hRm0 (castLt hRmd (invLinearAt_radius M.center c' d hd hGe).symm)
  let regRec := recenter M.regular c' δ hδ0 hδLt hDist
  let w := ComplexVal.sub z (ofGaussian M.center)
  have hPPos : 0 < dZ ^ M.poleOrder := Arithmetic.pow_pos_direct hdZ M.poleOrder
  have hPGe : NormGe (ComplexVal.pow w M.poleOrder) (dZ ^ M.poleOrder) := normGe_pow hGeZ M.poleOrder
  -- Multiply both sides by `w^p`
  have hEvMul := AnalyticElement.eval_mul invPow regRec
    ((powElem_center _ _ _ _ _).trans ((invLinearAt_center M.center c' d hd hGe).trans
      (recenter_center M.regular c' δ hδ0 hδLt hDist).symm))
    R' hR'0 (castLt hR'Rm (powElem_radius _ _ _ _ _).symm)
    (castLt hR'Rem (recenter_radius M.regular c' δ hδ0 hδLt hDist).symm)
    z ρ hρ0 hρLt (castCenter hb ((powElem_center _ _ _ _ _).trans (invLinearAt_center M.center c' d hd hGe)).symm)
  have hEvPow := eval_powElem invLin M.poleOrder Rm hRm0
    (castLt hRmd (invLinearAt_radius M.center c' d hd hGe).symm) z ρ hρ0 (hρLt.trans hR'Rm)
    (castCenter hb (invLinearAt_center M.center c' d hd hGe).symm)
  have hEvLin := eval_invLinearAt M.center c' d hd hGe z ρ hρ0 (hρLt.trans hR'd) hb
  have hEvRec := eval_recenter M.regular c' δ hδ0 hδLt hDist z ρ hρ0
    (castLt (hρLt.trans hR'Rem) (recenter_radius M.regular c' δ hδ0 hδLt hDist).symm)
    (castCenter hb (recenter_center M.regular c' δ hδ0 hδLt hDist).symm)
    ρZ hρZ0 hρZLt hbZ
  -- `(w^p) * (invLin(z)^p) ≈ (w * invLin(z))^p ≈ 1^p ≈ 1`
  have hPowOne : Eqv (ComplexVal.mul (ComplexVal.pow w M.poleOrder)
      (ComplexVal.pow (AnalyticElement.eval invLin z ρ hρ0
        (castLt (hρLt.trans hR'd) (invLinearAt_radius M.center c' d hd hGe).symm)
        (castCenter hb (invLinearAt_center M.center c' d hd hGe).symm)) M.poleOrder))
      one :=
    eqv_trans (eqv_symm (mul_pow_eqv w _ M.poleOrder))
      (eqv_trans (pow_congr hEvLin M.poleOrder) (pow_one_base M.poleOrder))
  have hLHS : Eqv (ComplexVal.mul (ComplexVal.pow w M.poleOrder)
      (AnalyticElement.eval (M.recenterAway c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem) z ρ hρ0
        (castLt hρLt (recenterAway_radius M c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).symm)
        (castCenter hb (recenterAway_center M c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).symm)))
      (AnalyticElement.eval M.regular z ρZ hρZ0 hρZLt hbZ) := by
    have h0 := AnalyticElement.eval_congr_point
      (M.recenterAway c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem)
      hρ0 (castLt hρLt (recenterAway_radius M c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).symm)
      (castCenter hb (recenterAway_center M c' d δ hd hGe hδ0 hδLt hDist R' hR'0 hR'd hR'Rem).symm)
      hρ0 (castLt hρLt (AnalyticElement.mul_radius invPow regRec _ R' hR'0 _ _).symm)
      (castCenter (castCenter hb ((powElem_center _ _ _ _ _).trans (invLinearAt_center M.center c' d hd hGe)).symm)
        (AnalyticElement.mul_center invPow regRec _ R' hR'0 _ _).symm) (eqv_refl z)
    have hEvPow' := AnalyticElement.eval_congr_point invPow
      hρ0 (hρLt.trans (castLt hR'Rm (powElem_radius _ _ _ _ _).symm))
      (castCenter hb ((powElem_center _ _ _ _ _).trans (invLinearAt_center M.center c' d hd hGe)).symm)
      hρ0 (castLt (hρLt.trans hR'Rm) (powElem_radius invLin M.poleOrder Rm hRm0 _).symm)
      (castCenter (castCenter hb (invLinearAt_center M.center c' d hd hGe).symm)
        (powElem_center invLin M.poleOrder Rm hRm0 _).symm) (eqv_refl z)
    have hEvLin' := AnalyticElement.eval_congr_point invLin
      hρ0 ((hρLt.trans hR'Rm).trans (castLt hRmd (invLinearAt_radius M.center c' d hd hGe).symm))
      (castCenter hb (invLinearAt_center M.center c' d hd hGe).symm)
      hρ0 (castLt (hρLt.trans hR'd) (invLinearAt_radius M.center c' d hd hGe).symm)
      (castCenter hb (invLinearAt_center M.center c' d hd hGe).symm) (eqv_refl z)
    have hRmdInv : Rm < invLin.radius := castLt hRmd (invLinearAt_radius M.center c' d hd hGe).symm
    have hEvRec' := AnalyticElement.eval_congr_point regRec
      hρ0 (hρLt.trans (castLt hR'Rem (recenter_radius M.regular c' δ hδ0 hδLt hDist).symm))
      (castCenter (castCenter hb ((powElem_center invLin M.poleOrder Rm hRm0 hRmdInv).trans
        (invLinearAt_center M.center c' d hd hGe)).symm)
        ((powElem_center invLin M.poleOrder Rm hRm0 hRmdInv).trans ((invLinearAt_center M.center c' d hd hGe).trans
          (recenter_center M.regular c' δ hδ0 hδLt hDist).symm)))
      hρ0 (castLt (hρLt.trans hR'Rem) (recenter_radius M.regular c' δ hδ0 hδLt hDist).symm)
      (castCenter hb (recenter_center M.regular c' δ hδ0 hδLt hDist).symm) (eqv_refl z)
    have hProd := eqv_trans h0 (eqv_trans hEvMul
      (mul_congr (eqv_trans hEvPow' (eqv_trans hEvPow (pow_congr hEvLin' M.poleOrder)))
        (eqv_trans hEvRec' hEvRec)))
    exact eqv_trans (mul_congr (eqv_refl _) hProd)
      (eqv_trans (eqv_symm (mul_assoc _ _ _))
        (eqv_trans (mul_congr hPowOne (eqv_refl _)) (one_mul _)))
  have hRHS := mul_pow_eval M z dZ hdZ hGeZ ρZ hρZ0 hρZLt hbZ
  have hMulEq := eqv_trans hLHS (eqv_symm hRHS)
  let wInv := ComplexVal.inv (ComplexVal.pow w M.poleOrder) (dZ ^ M.poleOrder) hPPos hPGe
  have hCancel : ∀ u : ComplexVal, Eqv (ComplexVal.mul wInv (ComplexVal.mul (ComplexVal.pow w M.poleOrder) u)) u :=
    fun u => eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (inv_mul_eqv_one hPPos hPGe) (eqv_refl u)) (one_mul u))
  exact eqv_trans (eqv_symm (hCancel _))
    (eqv_trans (mul_congr (eqv_refl wInv) hMulEq) (hCancel _))

/-! ### Meromorphic identity theorem -/

/-- **Meromorphic Identity Theorem**: if two co-centered meromorphic elements `M1, M2` agree at
every Gaussian rational `z` in a sub-disk `D(w, r)` avoiding the center (`r < d`,
`d² ≤ normSq (w - c)`) contained in both disks, then `LaurentEqv M1 M2` (and hence equal residues). -/
theorem laurentEqv_of_agreeOnSubdisk {M1 M2 : MeromorphicElement} (hC : M1.center = M2.center)
    (w : Canonical) (d δ1 δ2 r : Rational)
    (hrd : r < d) (hDistGe : d ^ 2 ≤ normSq (w - M1.center))
    (hSub1 : SubdiskIn M1.regular w δ1 r) (hSub2 : SubdiskIn M2.regular w δ2 r)
    (hAgree : ∀ (z : Canonical), normSq (z - w) ≤ r ^ 2 →
      ∀ (dZ : Rational) (hdZ : 0 < dZ) (hGe1 : dZ ^ 2 ≤ normSq (z - M1.center))
        (ρ1 : Rational) (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < M1.radius) (hb1 : normSq (z - M1.center) ≤ ρ1 ^ 2)
        (ρ2 : Rational) (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < M2.radius) (hb2 : normSq (z - M2.center) ≤ ρ2 ^ 2),
        Eqv (M1.evalG z dZ hdZ hGe1 ρ1 h10 h1Lt hb1)
            (M2.evalG z dZ hdZ (hC ▸ hGe1) ρ2 h20 h2Lt hb2)) :
    LaurentEqv M1 M2 := by
  let A1 := mulPowShift M1.regular M2.poleOrder
  let A2 := mulPowShift M2.regular M1.poleOrder
  have hSubA1 : SubdiskIn A1 w δ1 r := by
    unfold SubdiskIn
    rw [mulPowShift_center, mulPowShift_radius]
    exact hSub1
  have hSubA2 : SubdiskIn A2 w δ2 r := by
    unfold SubdiskIn
    rw [mulPowShift_center, mulPowShift_radius]
    exact hSub2
  have hAgreeA : AgreeOnSubdisk A1 A2 w r := by
    intro z hz ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
    have hdZPos : 0 < d - r := Arithmetic.sub_pos_direct hrd
    have hGeZ : (d - r) ^ 2 ≤ normSq (z - M1.center) := by
      have hEq : z - M1.center = (w - M1.center) - (w - z) := by ring1
      have hNegZ : normSq (w - z) ≤ r ^ 2 := by
        have hN : w - z = -(z - w) := by ring1
        rw [hN, normSq_neg]; exact hz
      rw [hEq]
      exact normSq_sub_ge_sq hSub1.2.1.le hrd.le hDistGe hNegZ
    have h1LtM : ρ1 < M1.radius := castLt h1Lt (mulPowShift_radius M1.regular M2.poleOrder)
    have h2LtM : ρ2 < M2.radius := castLt h2Lt (mulPowShift_radius M2.regular M1.poleOrder)
    have hb1M : normSq (z - M1.center) ≤ ρ1 ^ 2 := by rwa [mulPowShift_center] at hb1
    have hb2M : normSq (z - M2.center) ≤ ρ2 ^ 2 := by rwa [mulPowShift_center] at hb2
    have hAg := hAgree z hz (d - r) hdZPos hGeZ ρ1 h10 h1LtM hb1M ρ2 h20 h2LtM hb2M
    rw [evalG_eq_eval, evalG_eq_eval] at hAg
    rw [AnalyticElement.evalG_eq_eval, AnalyticElement.evalG_eq_eval]
    have hb1C : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian M1.center)) ρ1 :=
      normLe_of_eqv (ofGaussian_sub z M1.center) ((normLe_ofGaussian_iff _ h10).mpr hb1M)
    have hb2C : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian M2.center)) ρ2 :=
      normLe_of_eqv (ofGaussian_sub z M2.center) ((normLe_ofGaussian_iff _ h20).mpr hb2M)
    have hGe1C : NormGe (ComplexVal.sub (ofGaussian z) (ofGaussian M1.center)) (d - r) :=
      normGe_of_eqv (ofGaussian_sub z M1.center) ((normGe_ofGaussian_iff _ hdZPos.le).mpr hGeZ)
    have hGe2C : NormGe (ComplexVal.sub (ofGaussian z) (ofGaussian M2.center)) (d - r) :=
      normGe_of_eqv (ofGaussian_sub z M2.center) ((normGe_ofGaussian_iff _ hdZPos.le).mpr (hC ▸ hGeZ))
    have hS1 := eval_mulPowShift M1.regular M2.poleOrder (ofGaussian z) ρ1 h10 h1LtM hb1C
    have hS2 := eval_mulPowShift M2.regular M1.poleOrder (ofGaussian z) ρ2 h20 h2LtM hb2C
    let wz := ComplexVal.sub (ofGaussian z) (ofGaussian M1.center)
    have hM1 := mul_pow_eval M1 (ofGaussian z) (d - r) hdZPos hGe1C ρ1 h10 h1LtM hb1C
    have hM2raw := mul_pow_eval M2 (ofGaussian z) (d - r) hdZPos hGe2C ρ2 h20 h2LtM hb2C
    have hM2 : Eqv (ComplexVal.mul (ComplexVal.pow wz M2.poleOrder)
        (M2.eval (ofGaussian z) (d - r) hdZPos hGe2C ρ2 h20 h2LtM hb2C))
        (AnalyticElement.eval M2.regular (ofGaussian z) ρ2 h20 h2LtM hb2C) := by
      simpa only [← hC] using hM2raw
    have hA1Ev := eqv_trans (AnalyticElement.eval_congr_point A1 h10 h1Lt
        (normLe_of_eqv (ofGaussian_sub z A1.center) ((normLe_ofGaussian_iff _ h10).mpr hb1))
        h10 (castLt h1LtM (mulPowShift_radius M1.regular M2.poleOrder).symm)
        (castCenter hb1C (mulPowShift_center M1.regular M2.poleOrder).symm) (eqv_refl _))
      (eqv_trans hS1 (eqv_trans (mul_congr (eqv_refl _) (eqv_symm hM1))
        (eqv_trans (eqv_symm (mul_assoc _ _ _))
          (mul_congr (eqv_trans (mul_comm _ _) (eqv_symm (pow_add_eqv wz M1.poleOrder M2.poleOrder)))
            (eqv_refl _)))))
    have hW2 : Eqv (ComplexVal.pow (ComplexVal.sub (ofGaussian z) (ofGaussian M2.center)) M1.poleOrder)
        (ComplexVal.pow wz M1.poleOrder) := by rw [← hC]; exact eqv_refl _
    have hA2Ev := eqv_trans (AnalyticElement.eval_congr_point A2 h20 h2Lt
        (normLe_of_eqv (ofGaussian_sub z A2.center) ((normLe_ofGaussian_iff _ h20).mpr hb2))
        h20 (castLt h2LtM (mulPowShift_radius M2.regular M1.poleOrder).symm)
        (castCenter hb2C (mulPowShift_center M2.regular M1.poleOrder).symm) (eqv_refl _))
      (eqv_trans hS2 (eqv_trans (mul_congr hW2 (eqv_symm hM2))
        (eqv_trans (eqv_symm (mul_assoc _ _ _))
          (mul_congr (eqv_symm (pow_add_eqv wz M1.poleOrder M2.poleOrder)) (eqv_refl _)))))
    exact eqv_trans hA1Ev (eqv_trans (mul_congr (eqv_refl _) hAg) (eqv_symm hA2Ev))
  have hCoeff := coeffEqv_of_agreeOnSubdisk
    ((mulPowShift_center M1.regular M2.poleOrder).trans (hC.trans (mulPowShift_center M2.regular M1.poleOrder).symm))
    w δ1 δ2 r hSubA1 hSubA2 hAgreeA
  refine ⟨hC, ?_⟩
  intro n
  cases n with
  | ofNat k =>
      unfold laurentCoeff; dsimp only
      have hk := hCoeff.2 (k + M1.poleOrder + M2.poleOrder)
      rw [mulPowShift_coeff, mulPowShift_coeff, ite_of_false (by omega0), ite_of_false (by omega0),
        show k + M1.poleOrder + M2.poleOrder - M2.poleOrder = k + M1.poleOrder by omega0,
        show k + M1.poleOrder + M2.poleOrder - M1.poleOrder = k + M2.poleOrder by omega0] at hk
      exact hk
  | negSucc j =>
      unfold laurentCoeff; dsimp only
      cases Nat.lt_or_ge j M1.poleOrder with
      | inl h1 =>
          rw [ite_of_true h1]
          cases Nat.lt_or_ge j M2.poleOrder with
          | inl h2 =>
              rw [ite_of_true h2]
              have hk := hCoeff.2 (M1.poleOrder + M2.poleOrder - 1 - j)
              rw [mulPowShift_coeff, mulPowShift_coeff, ite_of_false (by omega0), ite_of_false (by omega0),
                show M1.poleOrder + M2.poleOrder - 1 - j - M2.poleOrder = M1.poleOrder - 1 - j by omega0,
                show M1.poleOrder + M2.poleOrder - 1 - j - M1.poleOrder = M2.poleOrder - 1 - j by omega0] at hk
              exact hk
          | inr h2 =>
              rw [ite_of_false (Nat.not_lt_of_ge h2)]
              have hk := hCoeff.2 (M1.poleOrder + M2.poleOrder - 1 - j)
              rw [mulPowShift_coeff, mulPowShift_coeff, ite_of_false (by omega0), ite_of_true (by omega0),
                show M1.poleOrder + M2.poleOrder - 1 - j - M2.poleOrder = M1.poleOrder - 1 - j by omega0] at hk
              exact hk
      | inr h1 =>
          rw [ite_of_false (Nat.not_lt_of_ge h1)]
          cases Nat.lt_or_ge j M2.poleOrder with
          | inl h2 =>
              rw [ite_of_true h2]
              have hk := hCoeff.2 (M1.poleOrder + M2.poleOrder - 1 - j)
              rw [mulPowShift_coeff, mulPowShift_coeff, ite_of_true (by omega0), ite_of_false (by omega0),
                show M1.poleOrder + M2.poleOrder - 1 - j - M1.poleOrder = M2.poleOrder - 1 - j by omega0] at hk
              exact hk
          | inr h2 =>
              rw [ite_of_false (Nat.not_lt_of_ge h2)]
              exact eqv_refl zero

end MeromorphicElement

-- ============================================================================
-- Tier 1b → Tier 2 canonical lift (`RatMeromorphicElement.toMeromorphic`)
-- ============================================================================

namespace RatMeromorphicElement

/-- Canonical lift of a purely Gaussian-rational `RatMeromorphicElement` to a `MeromorphicElement`. -/
def toMeromorphic (M : RatMeromorphicElement) : MeromorphicElement :=
  ⟨M.poleOrder, M.regular.toAnalytic⟩

/-- Center of `toMeromorphic`. -/
@[simp] theorem toMeromorphic_center (M : RatMeromorphicElement) :
    M.toMeromorphic.center = M.center :=
  RatAnalyticElement.toAnalytic_center M.regular

/-- Radius of `toMeromorphic`. -/
@[simp] theorem toMeromorphic_radius (M : RatMeromorphicElement) :
    M.toMeromorphic.radius = M.radius :=
  RatAnalyticElement.toAnalytic_radius M.regular

/-- Pole order of `toMeromorphic`. -/
@[simp] theorem toMeromorphic_poleOrder (M : RatMeromorphicElement) :
    M.toMeromorphic.poleOrder = M.poleOrder := by rfl

/-- Regular part of `toMeromorphic`. -/
@[simp] theorem toMeromorphic_regular (M : RatMeromorphicElement) :
    M.toMeromorphic.regular = M.regular.toAnalytic := by rfl

/-- Lifting maps exact `ℚ(i)` Laurent coefficients directly via `ofGaussian`. -/
theorem toMeromorphic_laurentCoeff (M : RatMeromorphicElement) (n : Int) :
    M.toMeromorphic.laurentCoeff n = ofGaussian (M.laurentCoeff n) := by
  cases n with
  | ofNat m =>
      unfold MeromorphicElement.laurentCoeff laurentCoeff toMeromorphic
      dsimp only
      exact RatAnalyticElement.toAnalytic_coeff M.regular (m + M.poleOrder)
  | negSucc j =>
      unfold MeromorphicElement.laurentCoeff laurentCoeff toMeromorphic
      dsimp only
      cases Nat.lt_or_ge j M.poleOrder with
      | inl hlt => rw [ite_of_true hlt, ite_of_true hlt, RatAnalyticElement.toAnalytic_coeff]
      | inr hge => rw [ite_of_false (Nat.not_lt_of_ge hge), ite_of_false (Nat.not_lt_of_ge hge)]; rfl

/-- Lifting maps the exact `ℚ(i)` residue directly via `ofGaussian`. -/
theorem toMeromorphic_residue (M : RatMeromorphicElement) :
    M.toMeromorphic.residue = ofGaussian M.residue := by
  unfold MeromorphicElement.residue residue toMeromorphic
  dsimp only
  cases hp : M.poleOrder with
  | zero =>
      rw [ite_of_true rfl]
      rfl
  | succ p =>
      rw [ite_of_false (Nat.succ_ne_zero p), Nat.add_sub_cancel]
      exact RatAnalyticElement.toAnalytic_coeff M.regular p

/-- Exact Laurent equality on `RatMeromorphicElement` is equivalent to `LaurentEqv` after lifting. -/
theorem toMeromorphic_laurentEq_iff {M1 M2 : RatMeromorphicElement} :
    M1.LaurentEq M2 ↔ MeromorphicElement.LaurentEqv M1.toMeromorphic M2.toMeromorphic := by
  constructor
  · intro h
    refine ⟨(toMeromorphic_center M1).trans (h.1.trans (toMeromorphic_center M2).symm), ?_⟩
    intro n
    rw [toMeromorphic_laurentCoeff, toMeromorphic_laurentCoeff, h.2 n]
    exact eqv_refl _
  · intro h
    refine ⟨(toMeromorphic_center M1).symm.trans (h.1.trans (toMeromorphic_center M2)), ?_⟩
    intro n
    have hn := h.2 n
    rw [toMeromorphic_laurentCoeff, toMeromorphic_laurentCoeff] at hn
    exact (eqv_ofGaussian_iff _ _).mp hn

/-- `toAnalytic` commutes with `invLinearAt`. -/
theorem toAnalytic_invLinearAt_coeffEqv (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) :
    AnalyticElement.CoeffEqv (RatAnalyticElement.invLinearAt c c' d hd hGe).toAnalytic
      (AnalyticElement.invLinearAt c c' d hd hGe) := by
  refine ⟨by rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.invLinearAt_center,
    AnalyticElement.invLinearAt_center], ?_⟩
  intro k
  rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.invLinearAt_coeff,
    AnalyticElement.invLinearAt_coeff]
  exact eqv_refl _

end RatMeromorphicElement

end

end Purelib.Calculus.Analytic

