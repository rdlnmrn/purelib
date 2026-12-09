module

public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Calculus.Analytic.Majorant
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Nat.Choose
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact Gaussian-rational convergent power series (`RatAnalyticElement`)

Tier 1 of the constructive analytic-continuation stack: certified Weierstrass power series
with exact `ℚ(i)` coefficients (`coeff : Nat → Canonical`) and sharp squared-norm Cauchy
majorants `normSq (coeff k) ≤ (majorant / radius ^ k) ^ 2`.

Provides exact `ℚ(i)` finite partial sums (`partialSumG`) and rational tail bounds (`tailBound`),
purely rational zero-free and branch-separation certificates, a purely rational local Identity
Theorem at the center (`allZero_of_vanishesOnRealSegment_at_center`), exact constructors
(`const`, `ofPoly`, `geometric`, `sqrtOnePlus`, `sqrtAt`, `invLinearAt`), exact algebraic,
differential, power, shift, and reciprocal closure (`neg`, `scale`, `add`, `sub`, `mul`,
`powElem`, `deriv`, `antideriv`, `inv`, `mulPowShift`, `divPowShift`, `translateCenter`),
exact finite binomial recentering of polynomials (`recenterPoly`), and literal `=` formal
identities—with zero `ComplexVal` or ε-approximation imports.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_one normSq_neg normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle
  (rat_le_sq_of_forall_add_pos normSq_add_le_sq normSq_sub_le_sq normSq_sub_ge_sq
   normSq_mul_le_sq normSq_pow_le_sq normSq_prefixSum_le_sq normSq_inv_le_sq)
open Purelib.Data.Nat.Choose.Pascal
  (choose choose_zero_right choose_self choose_succ_succ)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne zero_div_direct div_eq_mul_inv_direct)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

set_option genInjectivity false in
/-- A certified Weierstrass analytic function element with exact Gaussian-rational coefficients
`coeff k : Canonical` on the rational disk `D(center, radius)`, satisfying the sharp
squared-norm Cauchy majorant `normSq (coeff k) ≤ (majorant / radius ^ k) ^ 2`. -/
structure RatAnalyticElement where
  /-- Rational Gaussian center `c ∈ ℚ(i)`. -/
  center : Canonical
  /-- Positive rational radius of convergence `R > 0`. -/
  radius : Rational
  /-- Proof that `radius > 0`. -/
  radius_pos : 0 < radius
  /-- Nonnegative rational Cauchy majorant `M ≥ 0`. -/
  majorant : Rational
  /-- Proof that `majorant ≥ 0`. -/
  majorant_nonneg : 0 ≤ majorant
  /-- Exact Gaussian-rational power-series coefficient sequence `a_k ∈ ℚ(i)`. -/
  coeff : Nat → Canonical
  /-- Sharp squared-norm Cauchy majorant `normSq (a_k) ≤ (M / R^k)²` for every `k : Nat`. -/
  coeff_bound : ∀ k : Nat, normSq (coeff k) ≤ (majorant / radius ^ k) ^ 2

namespace RatAnalyticElement

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem div_one_eq (a : Rational) : a / 1 = a := by
  have h := div_mul_cancel_of_ne a 1 (by decide +kernel)
  rwa [_root_.mul_one] at h

private theorem one_pow_rat : ∀ k : Nat, (1 : Rational) ^ k = 1
  | 0 => by rw [pow_zero]
  | k + 1 => by rw [pow_succ, one_pow_rat k]; ring1

private theorem normSq_real_rat (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 := by
  rw [normSq_eq_canonical]
  change q * q + 0 * 0 = q ^ 2
  ring1

private theorem normSq_le_one_add_normSq_sq (u : Canonical) :
    normSq u ≤ (1 + normSq u) ^ 2 := by
  have hDiff : (1 + normSq u) ^ 2 - normSq u = 1 + normSq u + normSq u * normSq u := by ring1
  exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
    rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg u))
      (Arithmetic.mul_nonneg_direct (normSq_nonneg u) (normSq_nonneg u)))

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

-- ============================================================================
-- Exact equality, finite partial sums, tail bounds, and rational certificates
-- ============================================================================

/-- Exact coefficientwise equality of two `RatAnalyticElement`s with the same center. -/
@[expose] def CoeffEq (E1 E2 : RatAnalyticElement) : Prop :=
  E1.center = E2.center ∧ ∀ k : Nat, E1.coeff k = E2.coeff k

/-- Reflexivity of `CoeffEq`. -/
theorem coeffEq_refl (E : RatAnalyticElement) : CoeffEq E E :=
  ⟨rfl, fun _ => rfl⟩

/-- Symmetry of `CoeffEq`. -/
theorem coeffEq_symm {E1 E2 : RatAnalyticElement} (h : CoeffEq E1 E2) : CoeffEq E2 E1 :=
  ⟨h.1.symm, fun k => (h.2 k).symm⟩

/-- Transitivity of `CoeffEq`. -/
theorem coeffEq_trans {E1 E2 E3 : RatAnalyticElement} (h12 : CoeffEq E1 E2) (h23 : CoeffEq E2 E3) :
    CoeffEq E1 E3 :=
  ⟨h12.1.trans h23.1, fun k => (h12.2 k).trans (h23.2 k)⟩

/-- All coefficients of a `RatAnalyticElement` are literally `0 ∈ ℚ(i)`. -/
@[expose] def AllZero (E : RatAnalyticElement) : Prop :=
  ∀ k : Nat, E.coeff k = 0

/-- Exact `n`-term Gaussian-rational partial sum `∑_{k < n} a_k (z - c)^k ∈ ℚ(i)`. -/
@[expose] def partialSumG (E : RatAnalyticElement) (z : Canonical) (n : Nat) : Canonical :=
  Prefix.sum (fun k => E.coeff k * (z - E.center) ^ k) n

/-- Exact rational geometric tail radius `M * (ρ / R)^N / (1 - ρ / R)` after `N` terms. -/
@[expose] def tailBound (E : RatAnalyticElement) (ρ : Rational) (N : Nat) : Rational :=
  E.majorant * (ρ / E.radius) ^ N / (1 - ρ / E.radius)

/-- Explicit rational cutoff degree for approximating `E` on `D(c, ρ)` to tolerance `eps`. -/
def evalCutoff (E : RatAnalyticElement) (ρ eps : Rational) : Nat :=
  geomCutoff (ρ / E.radius) (E.majorant / (1 - ρ / E.radius)) eps

/-- `tailBound E ρ N` is nonnegative whenever `0 ≤ ρ < E.radius`. -/
theorem tailBound_nonneg (E : RatAnalyticElement) {ρ : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (N : Nat) :
    0 ≤ E.tailBound ρ N := by
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := (Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul])
  exact Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct E.majorant_nonneg (Arithmetic.pow_nonneg_direct hq0 N))
    (Arithmetic.sub_pos_direct hq1).le

/-- For any `N ≥ E.evalCutoff ρ eps`, the exact rational tail radius satisfies `tailBound E ρ N ≤ eps`. -/
theorem tailBound_le_eps (E : RatAnalyticElement) {ρ eps : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hEps : 0 < eps)
    {N : Nat} (hN : E.evalCutoff ρ eps ≤ N) :
    E.tailBound ρ N ≤ eps := by
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := (Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul])
  have h1q : 0 < 1 - ρ / E.radius := Arithmetic.sub_pos_direct hq1
  unfold tailBound
  rw [mul_div_assoc_rat E.majorant ((ρ / E.radius) ^ N) (1 - ρ / E.radius) h1q.ne']
  have hC : 0 ≤ E.majorant / (1 - ρ / E.radius) := Field.div_nonneg_direct E.majorant_nonneg h1q.le
  exact Basic.le_trans _ _ _
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (pow_antitone_of_le_one hq0 hq1.le hN) hC)
    (geomCutoff_spec hq0 hq1 hEps)

private theorem term_normSq (E : RatAnalyticElement) (z : Canonical) {ρ : Rational}
    (hBound : normSq (z - E.center) ≤ ρ ^ 2) (k : Nat) :
    normSq (E.coeff k * (z - E.center) ^ k) ≤ (E.majorant * (ρ / E.radius) ^ k) ^ 2 := by
  have h := normSq_mul_le_sq (E.coeff_bound k) (normSq_pow_le_sq hBound k)
  have hEq : E.majorant / E.radius ^ k * ρ ^ k = E.majorant * (ρ / E.radius) ^ k := by
    have hRkPos : 0 < E.radius ^ k := Arithmetic.pow_pos_direct E.radius_pos k
    rw [div_pow_rat ρ E.radius E.radius_pos.ne' k]
    apply mul_right_cancel_of_ne hRkPos.ne'
    calc E.majorant / E.radius ^ k * ρ ^ k * E.radius ^ k
        = (E.majorant / E.radius ^ k * E.radius ^ k) * ρ ^ k := by ring1
      _ = E.majorant * ρ ^ k := by rw [div_mul_cancel_of_ne E.majorant (E.radius ^ k) hRkPos.ne']
      _ = E.majorant * (ρ ^ k / E.radius ^ k * E.radius ^ k) := by
          rw [div_mul_cancel_of_ne (ρ ^ k) (E.radius ^ k) hRkPos.ne']
      _ = E.majorant * (ρ ^ k / E.radius ^ k) * E.radius ^ k := by ring1
  rwa [hEq] at h

/-- Exact sharp squared-norm difference bound between finite partial sums `m ≤ n`:
`normSq (partialSumG E z n - partialSumG E z m) ≤ (tailBound E ρ m) ^ 2`. -/
theorem partialSumG_sub_normSq (E : RatAnalyticElement) (z : Canonical) {ρ : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hBound : normSq (z - E.center) ≤ ρ ^ 2)
    {m n : Nat} (hmn : m ≤ n) :
    normSq (E.partialSumG z n - E.partialSumG z m) ≤ (E.tailBound ρ m) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  set f := fun j => E.coeff j * (z - E.center) ^ j
  have hDiff : E.partialSumG z (m + k) - E.partialSumG z m = Prefix.sum (fun i => f (m + i)) k := by
    change Prefix.sum f (m + k) - Prefix.sum f m = Prefix.sum (fun i => f (m + i)) k
    rw [Prefix.sum_append f m k]
    ring1
  rw [hDiff]
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := (Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul])
  have hSum := normSq_prefixSum_le_sq (fun i => f (m + i))
    (fun i => E.majorant * (ρ / E.radius) ^ (m + i)) k
    (fun i _ => ⟨Arithmetic.mul_nonneg_direct E.majorant_nonneg (Arithmetic.pow_nonneg_direct hq0 (m + i)),
      term_normSq E z hBound (m + i)⟩)
  have hScale : Prefix.coordinateSum (fun i => E.majorant * (ρ / E.radius) ^ (m + i)) k =
      E.majorant * Prefix.coordinateSum (fun i => (ρ / E.radius) ^ (m + i)) k :=
    (Prefix.coordinateSum_scale_left E.majorant (fun i => (ρ / E.radius) ^ (m + i)) k).symm
  have hGeo := geom_tail_sum_le hq0 hq1 m k
  have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hGeo E.majorant_nonneg
  have h1q : 0 < 1 - ρ / E.radius := Arithmetic.sub_pos_direct hq1
  have hEq : E.majorant * ((ρ / E.radius) ^ m / (1 - ρ / E.radius)) = E.tailBound ρ m := by
    unfold tailBound
    apply mul_right_cancel_of_ne h1q.ne'
    rw [div_mul_cancel_of_ne _ _ h1q.ne']
    generalize (ρ / E.radius) ^ m = qm
    calc E.majorant * (qm / (1 - ρ / E.radius)) * (1 - ρ / E.radius)
        = E.majorant * (qm / (1 - ρ / E.radius) * (1 - ρ / E.radius)) := by ring1
      _ = E.majorant * qm := by rw [div_mul_cancel_of_ne qm (1 - ρ / E.radius) h1q.ne']
  rw [hEq] at hMul
  have hLe : Prefix.coordinateSum (fun i => E.majorant * (ρ / E.radius) ^ (m + i)) k ≤ E.tailBound ρ m := by
    rwa [hScale]
  exact Basic.le_trans _ _ _ hSum.2 (Arithmetic.pow_le_pow_direct hSum.1 hLe 2)

/-- Purely rational Cauchy bound for `partialSumG`: any two indices `m, n ≥ evalCutoff E ρ eps`
satisfy `normSq (partialSumG E z m - partialSumG E z n) ≤ eps ^ 2`. -/
theorem partialSumG_cauchy (E : RatAnalyticElement) (z : Canonical) {ρ eps : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hBound : normSq (z - E.center) ≤ ρ ^ 2)
    (hEps : 0 < eps) {m n : Nat}
    (hm : E.evalCutoff ρ eps ≤ m) (hn : E.evalCutoff ρ eps ≤ n) :
    normSq (E.partialSumG z m - E.partialSumG z n) ≤ eps ^ 2 := by
  rcases Nat.le_total n m with hnm | hmn
  · exact Basic.le_trans _ _ _ (partialSumG_sub_normSq E z hρ0 hρLt hBound hnm)
      (Arithmetic.pow_le_pow_direct (tailBound_nonneg E hρ0 hρLt n) (tailBound_le_eps E hρ0 hρLt hEps hn) 2)
  · have hNeg : E.partialSumG z m - E.partialSumG z n = -(E.partialSumG z n - E.partialSumG z m) := by ring1
    rw [hNeg, normSq_neg]
    exact Basic.le_trans _ _ _ (partialSumG_sub_normSq E z hρ0 hρLt hBound hmn)
      (Arithmetic.pow_le_pow_direct (tailBound_nonneg E hρ0 hρLt m) (tailBound_le_eps E hρ0 hρLt hEps hm) 2)

/-- Uniform squared-norm bound on all partial sums:
`normSq (partialSumG E z n) ≤ (M / (1 - ρ / R)) ^ 2`. -/
theorem partialSumG_normSq (E : RatAnalyticElement) (z : Canonical) {ρ : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hBound : normSq (z - E.center) ≤ ρ ^ 2) (n : Nat) :
    normSq (E.partialSumG z n) ≤ (E.majorant / (1 - ρ / E.radius)) ^ 2 := by
  have h0 := partialSumG_sub_normSq E z hρ0 hρLt hBound (Nat.zero_le n)
  have hSub0 : E.partialSumG z n - E.partialSumG z 0 = E.partialSumG z n := by
    change E.partialSumG z n - 0 = E.partialSumG z n; ring1
  have hT0 : E.tailBound ρ 0 = E.majorant / (1 - ρ / E.radius) := by
    unfold tailBound; rw [pow_zero, _root_.mul_one]
  rwa [hSub0, hT0] at h0

/-- Exact value of `partialSumG` at the center `E.center` for every `n ≥ 1`. -/
theorem partialSumG_center (E : RatAnalyticElement) :
    ∀ n : Nat, E.partialSumG E.center (n + 1) = E.coeff 0
  | 0 => by
      change 0 + E.coeff 0 * (E.center - E.center) ^ 0 = E.coeff 0
      rw [pow_zero]; ring1
  | n + 1 => by
      change E.partialSumG E.center (n + 1) + E.coeff (n + 1) * (E.center - E.center) ^ (n + 1) = E.coeff 0
      rw [partialSumG_center E n, show E.center - E.center = 0 by ring1, pow_succ]
      generalize (0 : Canonical) ^ n = p
      ring1

/-- `partialSumG` respects exact coefficientwise equality `CoeffEq`. -/
theorem partialSumG_congr_coeff {E1 E2 : RatAnalyticElement} (hEq : CoeffEq E1 E2)
    (z : Canonical) (n : Nat) :
    E1.partialSumG z n = E2.partialSumG z n := by
  unfold partialSumG
  apply Prefix.sum_congr
  intro k
  rw [hEq.1, hEq.2 k]

/-- **Purely rational zero-free / lower-bound certificate**: if the `N`-th exact Gaussian-rational
partial sum satisfies `s² ≤ normSq (partialSumG E z N)` with `tailBound E ρ N + δ ≤ s` (`0 ≤ δ`),
then EVERY subsequent partial sum `n ≥ N` satisfies `δ² ≤ normSq (partialSumG E z n)`. -/
theorem partialSumG_lowerBound_of_tail (E : RatAnalyticElement) (z : Canonical) {ρ δ s : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hBound : normSq (z - E.center) ≤ ρ ^ 2)
    (hδ : 0 ≤ δ) (N : Nat)
    (hMargin : E.tailBound ρ N + δ ≤ s)
    (hLower : s ^ 2 ≤ normSq (E.partialSumG z N)) :
    ∀ n : Nat, N ≤ n → δ ^ 2 ≤ normSq (E.partialSumG z n) := by
  intro n hn
  have hTailN : 0 ≤ E.tailBound ρ N := tailBound_nonneg E hρ0 hρLt N
  have hDiff : normSq (E.partialSumG z N - E.partialSumG z n) ≤ (E.tailBound ρ N) ^ 2 := by
    have hNeg : E.partialSumG z N - E.partialSumG z n = -(E.partialSumG z n - E.partialSumG z N) := by ring1
    rw [hNeg, normSq_neg]
    exact partialSumG_sub_normSq E z hρ0 hρLt hBound hn
  have hSplit : E.partialSumG z n = E.partialSumG z N - (E.partialSumG z N - E.partialSumG z n) := by ring1
  have hTailLeS : E.tailBound ρ N ≤ s :=
    Basic.le_trans _ _ _ (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (E.tailBound ρ N)) hδ
      rwa [_root_.add_zero] at h) hMargin
  have hRev := normSq_sub_ge_sq hTailN hTailLeS hLower hDiff
  rw [← hSplit] at hRev
  have hδLe : δ ≤ s - E.tailBound ρ N := by
    have h := Arithmetic.sub_nonneg_direct hMargin
    have hEq : s - (E.tailBound ρ N + δ) = (s - E.tailBound ρ N) - δ := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hEq ▸ h)
  exact Basic.le_trans _ _ _ (Arithmetic.pow_le_pow_direct hδ hδLe 2) hRev

/-- **Purely rational branch-separation certificate**: if two exact elements `E1`, `E2` at
`z ∈ ℚ(i)` have `N1`-th and `N2`-th partial sums separated by `s ≥ tail1 + tail2 + δ`, then
every pair of later partial sums (`n1 ≥ N1`, `n2 ≥ N2`) remains separated by at least `δ`. -/
theorem partialSumG_sep_of_tail (E1 E2 : RatAnalyticElement) (z : Canonical)
    {ρ1 ρ2 δ s : Rational}
    (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < E1.radius) (hb1 : normSq (z - E1.center) ≤ ρ1 ^ 2)
    (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < E2.radius) (hb2 : normSq (z - E2.center) ≤ ρ2 ^ 2)
    (hδ : 0 ≤ δ) (N1 N2 : Nat)
    (hMargin : E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2 + δ ≤ s)
    (hSep : s ^ 2 ≤ normSq (E1.partialSumG z N1 - E2.partialSumG z N2)) :
    ∀ n1 n2 : Nat, N1 ≤ n1 → N2 ≤ n2 →
      δ ^ 2 ≤ normSq (E1.partialSumG z n1 - E2.partialSumG z n2) := by
  intro n1 n2 hn1 hn2
  have hT1 := tailBound_nonneg E1 h10 h1Lt N1
  have hT2 := tailBound_nonneg E2 h20 h2Lt N2
  have hD1 := partialSumG_sub_normSq E1 z h10 h1Lt hb1 hn1
  have hD2 := partialSumG_sub_normSq E2 z h20 h2Lt hb2 hn2
  have hErr : normSq ((E1.partialSumG z N1 - E2.partialSumG z N2) -
        (E1.partialSumG z n1 - E2.partialSumG z n2)) ≤
      (E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2) ^ 2 := by
    have hRe : (E1.partialSumG z N1 - E2.partialSumG z N2) -
        (E1.partialSumG z n1 - E2.partialSumG z n2) =
        -(E1.partialSumG z n1 - E1.partialSumG z N1) + (E2.partialSumG z n2 - E2.partialSumG z N2) := by ring1
    rw [hRe]
    exact normSq_add_le_sq hT1 hT2 (by rw [normSq_neg]; exact hD1) hD2
  have hT12 : 0 ≤ E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2 := rat_add_nonneg hT1 hT2
  have hTLeS : E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2 ≤ s :=
    Basic.le_trans _ _ _ (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2)) hδ
      rwa [_root_.add_zero] at h) hMargin
  have hRev := normSq_sub_ge_sq hT12 hTLeS hSep hErr
  have hRe2 : (E1.partialSumG z N1 - E2.partialSumG z N2) -
      ((E1.partialSumG z N1 - E2.partialSumG z N2) - (E1.partialSumG z n1 - E2.partialSumG z n2)) =
      E1.partialSumG z n1 - E2.partialSumG z n2 := by ring1
  rw [hRe2] at hRev
  have hδLe : δ ≤ s - (E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2) := by
    have h := Arithmetic.sub_nonneg_direct hMargin
    have hEq : s - (E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2 + δ) =
        (s - (E1.tailBound ρ1 N1 + E2.tailBound ρ2 N2)) - δ := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hEq ▸ h)
  exact Basic.le_trans _ _ _ (Arithmetic.pow_le_pow_direct hδ hδLe 2) hRev

-- ============================================================================
-- Purely rational vanishing and Local Identity Theorem at the center
-- ============================================================================

/-- Purely rational vanishing of `E` at `z ∈ ℚ(i)`: the exact Gaussian-rational partial sums
`partialSumG E z n` become arbitrarily small in squared norm. -/
@[expose] def VanishesAt (E : RatAnalyticElement) (z : Canonical) : Prop :=
  ∀ eps : Rational, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → normSq (E.partialSumG z n) ≤ eps ^ 2

/-- **Purely Rational Local Identity Theorem (1D Real Segment at Center)**:
if `E` vanishes (`VanishesAt`) on the 1D positive real segment `(E.center, E.center + r]`
(`0 < r < E.radius`), then every Taylor coefficient of `E` is literally `0 ∈ ℚ(i)`. -/
theorem allZero_of_vanishesOnRealSegment_at_center (E : RatAnalyticElement)
    (r : Rational) (hr0 : 0 < r) (hrLt : r < E.radius)
    (hVan : ∀ t : Rational, 0 < t → t ≤ r → E.VanishesAt (E.center + (⟨t, 0⟩ : Canonical))) :
    E.AllZero := by
  have hStrong : ∀ m : Nat, (∀ k : Nat, k < m → E.coeff k = 0) → E.coeff m = 0 := by
    intro m hPrev
    have hSq0 : normSq (E.coeff m) ≤ (0 : Rational) ^ 2 := by
      apply rat_le_sq_of_forall_add_pos (Basic.le_refl 0)
      intro eps hEps
      rw [_root_.zero_add]
      have h1r : 0 < 1 - r / E.radius :=
        Arithmetic.sub_pos_direct ((Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul]))
      set C := E.majorant / E.radius ^ (m + 1) / (1 - r / E.radius)
      have hC0 : 0 ≤ C := Field.div_nonneg_direct
        (Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos (m + 1)).le) h1r.le
      have hC1 : 0 < C + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct hC0 (by decide +kernel)
      set t := min r (eps / (2 * (C + 1)))
      have ht0 : 0 < t := Basic.lt_min hr0
        (Field.div_pos_direct hEps (Arithmetic.mul_pos_direct (by decide +kernel) hC1))
      have htr : t ≤ r := Basic.min_le_left _ _
      have htLt : t < E.radius := htr.trans_lt hrLt
      have hBoundZ : normSq ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ≤ t ^ 2 := by
        have hSub : (E.center + (⟨t, 0⟩ : Canonical)) - E.center = (⟨t, 0⟩ : Canonical) := by ring1
        rw [hSub, normSq_real_rat]
      have hTmPos : 0 < t ^ m := Arithmetic.pow_pos_direct ht0 m
      have hDeltaPos : 0 < (eps / 2) * t ^ m :=
        Arithmetic.mul_pos_direct (Field.div_pos_direct hEps (by decide +kernel)) hTmPos
      rcases hVan t ht0 htr ((eps / 2) * t ^ m) hDeltaPos with ⟨N0, hN0⟩
      set N := N0 + (m + 1)
      have hPS : normSq (E.partialSumG (E.center + (⟨t, 0⟩ : Canonical)) N) ≤ ((eps / 2) * t ^ m) ^ 2 :=
        hN0 N (Nat.le_add_right N0 _)
      have hTail := partialSumG_sub_normSq E (E.center + (⟨t, 0⟩ : Canonical)) ht0.le htLt hBoundZ
        (Nat.le_add_left (m + 1) N0)
      have hPref : E.partialSumG (E.center + (⟨t, 0⟩ : Canonical)) (m + 1) =
          E.coeff m * ((⟨t, 0⟩ : Canonical)) ^ m := by
        unfold partialSumG
        rw [Prefix.sum_succ]
        have hZeroPrev :
            Prefix.sum (fun k => E.coeff k * ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ^ k) m = 0 := by
          have hZ : ∀ k : Nat, k < m →
              E.coeff k * ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ^ k = 0 := fun k hk => by
            rw [hPrev k hk]; generalize ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ^ k = p; ring1
          have hGen : ∀ l : Nat, (∀ k : Nat, k < l →
              E.coeff k * ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ^ k = 0) →
              Prefix.sum (fun k => E.coeff k * ((E.center + (⟨t, 0⟩ : Canonical)) - E.center) ^ k) l = 0 := by
            intro l; induction l with
            | zero => intro _; rfl
            | succ j ihj =>
                intro hz
                rw [Prefix.sum_succ, ihj (fun k hk => hz k (Nat.lt_succ_of_lt hk)), hz j (Nat.lt_succ_self j)]
                ring1
          exact hGen m hZ
        rw [hZeroPrev, show (E.center + (⟨t, 0⟩ : Canonical)) - E.center = (⟨t, 0⟩ : Canonical) by ring1]
        ring1
      have hTermBound : normSq (E.coeff m * ((⟨t, 0⟩ : Canonical)) ^ m) ≤
          ((eps / 2) * t ^ m + E.tailBound t (m + 1)) ^ 2 := by
        rw [← hPref]
        have hRe : E.partialSumG (E.center + (⟨t, 0⟩ : Canonical)) (m + 1) =
            E.partialSumG (E.center + (⟨t, 0⟩ : Canonical)) N -
              (E.partialSumG (E.center + (⟨t, 0⟩ : Canonical)) N -
                E.partialSumG (E.center + (⟨t, 0⟩ : Canonical)) (m + 1)) := by ring1
        rw [hRe]
        exact normSq_sub_le_sq hDeltaPos.le (tailBound_nonneg E ht0.le htLt (m + 1)) hPS hTail
      have hTailLe : E.tailBound t (m + 1) ≤ (eps / 2) * t ^ m := by
        unfold tailBound
        have h1t : 0 < 1 - t / E.radius :=
          Arithmetic.sub_pos_direct ((Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul]))
        have h1rLe1t : 1 - r / E.radius ≤ 1 - t / E.radius := by
          have hDivLe : t / E.radius ≤ r / E.radius := Field.divide_mono htr E.radius_pos
          have hDiff : (1 - t / E.radius) - (1 - r / E.radius) = r / E.radius - t / E.radius := by ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸ Arithmetic.sub_nonneg_direct hDivLe)
        have hTm1 : E.majorant * (t / E.radius) ^ (m + 1) / (1 - t / E.radius) =
            (E.majorant / E.radius ^ (m + 1) / (1 - t / E.radius)) * t ^ (m + 1) := by
          rw [div_pow_rat t E.radius E.radius_pos.ne' (m + 1)]
          have hRm1 := Arithmetic.pow_pos_direct E.radius_pos (m + 1)
          rw [mul_div_assoc_rat E.majorant (t ^ (m + 1) / E.radius ^ (m + 1)) (1 - t / E.radius) h1t.ne']
          apply mul_right_cancel_of_ne h1t.ne'
          apply mul_right_cancel_of_ne hRm1.ne'
          generalize t ^ (m + 1) = tm1
          generalize E.radius ^ (m + 1) = rm1 at hRm1 ⊢
          calc E.majorant / (1 - t / E.radius) * (tm1 / rm1) * (1 - t / E.radius) * rm1
              = (E.majorant / (1 - t / E.radius) * (1 - t / E.radius)) * (tm1 / rm1 * rm1) := by ring1
            _ = E.majorant * tm1 := by
                rw [div_mul_cancel_of_ne E.majorant _ h1t.ne', div_mul_cancel_of_ne tm1 rm1 hRm1.ne']
            _ = (E.majorant / rm1 / (1 - t / E.radius) * (1 - t / E.radius) * rm1) * tm1 := by
                rw [div_mul_cancel_of_ne (E.majorant / rm1) _ h1t.ne',
                    div_mul_cancel_of_ne E.majorant rm1 hRm1.ne']
            _ = E.majorant / rm1 / (1 - t / E.radius) * tm1 * (1 - t / E.radius) * rm1 := by ring1
        rw [hTm1, pow_succ]
        have hCLe : E.majorant / E.radius ^ (m + 1) / (1 - t / E.radius) ≤ C :=
          Field.div_le_div_of_nonneg_left_direct
            (Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos (m + 1)).le)
            h1r h1rLe1t
        have hCt : C * t ≤ eps / 2 := by
          have htLe : t ≤ eps / (2 * (C + 1)) := Basic.min_le_right _ _
          have hCLe1 : C ≤ C + 1 := by
            have h := Arithmetic.add_le_add_direct (Basic.le_refl C) (by decide +kernel : (0 : Rational) ≤ 1)
            rwa [_root_.add_zero] at h
          have h1 : C * t ≤ (C + 1) * (eps / (2 * (C + 1))) :=
            Arithmetic.mul_le_mul_direct hCLe1 htLe ht0.le hC1.le
          have h2 : (C + 1) * (eps / (2 * (C + 1))) = eps / 2 := by
            have h2C1 : (0 : Rational) < 2 * (C + 1) := Arithmetic.mul_pos_direct (by decide +kernel) hC1
            apply mul_right_cancel_of_ne (by decide +kernel : (2 : Rational) ≠ 0)
            rw [div_mul_cancel_of_ne eps 2 (by decide +kernel)]
            calc (C + 1) * (eps / (2 * (C + 1))) * 2
                = eps / (2 * (C + 1)) * (2 * (C + 1)) := by ring1
              _ = eps := div_mul_cancel_of_ne eps (2 * (C + 1)) h2C1.ne'
          rwa [h2] at h1
        have hStep1 : E.majorant / E.radius ^ (m + 1) / (1 - t / E.radius) * (t ^ m * t) ≤ (C * t) * t ^ m := by
          have hRe : E.majorant / E.radius ^ (m + 1) / (1 - t / E.radius) * (t ^ m * t) =
              (E.majorant / E.radius ^ (m + 1) / (1 - t / E.radius) * t) * t ^ m := by
            generalize t ^ m = tm; ring1
          rw [hRe]
          exact Arithmetic.mul_le_mul_of_nonneg_right_direct
            (Arithmetic.mul_le_mul_of_nonneg_right_direct hCLe ht0.le) hTmPos.le
        exact Basic.le_trans _ _ _ hStep1 (Arithmetic.mul_le_mul_of_nonneg_right_direct hCt hTmPos.le)
      have hSumLe : (eps / 2) * t ^ m + E.tailBound t (m + 1) ≤ eps * t ^ m := by
        have h1 := Arithmetic.add_le_add_direct (Basic.le_refl ((eps / 2) * t ^ m)) hTailLe
        have hEq : (eps / 2) * t ^ m + (eps / 2) * t ^ m = eps * t ^ m := by
          generalize t ^ m = tm
          calc eps / 2 * tm + eps / 2 * tm = (eps / 2 + eps / 2) * tm := by ring1
            _ = eps * tm := by rw [Purelib.Data.Rat.Fraction.Field.two_halves eps]
        rwa [hEq] at h1
      have hProdSq : normSq (E.coeff m) * (t ^ m) ^ 2 ≤ eps ^ 2 * (t ^ m) ^ 2 := by
        have hLeft : normSq (E.coeff m * ((⟨t, 0⟩ : Canonical)) ^ m) = normSq (E.coeff m) * (t ^ m) ^ 2 := by
          rw [normSq_mul, Purelib.Data.Gaussian.Norm.Power.normSq_pow, normSq_real_rat]
          have hPow : ∀ k : Nat, (t ^ 2) ^ k = (t ^ k) ^ 2 := fun k => by
            induction k with
            | zero => rw [pow_zero, pow_zero]; ring1
            | succ j ih => rw [pow_succ (t ^ 2) j, pow_succ t j, ih]; ring1
          rw [hPow m]
        have hB := Basic.le_trans _ _ _ hTermBound
          (Arithmetic.pow_le_pow_direct
            (rat_add_nonneg hDeltaPos.le (tailBound_nonneg E ht0.le htLt (m + 1))) hSumLe 2)
        rw [hLeft] at hB
        have hR : (eps * t ^ m) ^ 2 = eps ^ 2 * (t ^ m) ^ 2 := by generalize t ^ m = tm; ring1
        rwa [hR] at hB
      have hTm2Pos : 0 < (t ^ m) ^ 2 := Arithmetic.pow_pos_direct hTmPos 2
      have hDiv := Field.divide_mono hProdSq hTm2Pos
      have hL : normSq (E.coeff m) * (t ^ m) ^ 2 / (t ^ m) ^ 2 = normSq (E.coeff m) := by
        apply mul_right_cancel_of_ne hTm2Pos.ne'
        rw [div_mul_cancel_of_ne _ _ hTm2Pos.ne']
      have hR : eps ^ 2 * (t ^ m) ^ 2 / (t ^ m) ^ 2 = eps ^ 2 := by
        apply mul_right_cancel_of_ne hTm2Pos.ne'
        rw [div_mul_cancel_of_ne _ _ hTm2Pos.ne']
      rwa [hL, hR] at hDiv
    have hZ0 : (0 : Rational) ^ 2 = 0 := by ring1
    rw [hZ0] at hSq0
    exact Purelib.Data.Gaussian.Norm.Basic.normSq_eq_zero.mp
      (Basic.le_antisymm _ _ hSq0 (normSq_nonneg (E.coeff m)))
  have hUp : ∀ N : Nat, ∀ k : Nat, k < N → E.coeff k = 0 := by
    intro N; induction N with
    | zero => intro k hk; exact (Nat.not_lt_zero k hk).elim
    | succ N ih =>
        intro k hk
        cases Nat.lt_or_ge k N with
        | inl hlt => exact ih k hlt
        | inr hge =>
            have hEq : k = N := by omega0
            subst hEq
            exact hStrong k ih
  intro k
  exact hUp (k + 1) k (Nat.lt_succ_self k)

-- ============================================================================
-- Exact Gaussian-rational constructors
-- ============================================================================

/-- Restrict a `RatAnalyticElement` to a smaller positive radius `R' ≤ R`. -/
def restrict (E : RatAnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Le : R' ≤ E.radius) :
    RatAnalyticElement where
  center := E.center
  radius := R'
  radius_pos := hR'0
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff := E.coeff
  coeff_bound k := by
    have hDivLe : E.majorant / E.radius ^ k ≤ E.majorant / R' ^ k :=
      Field.div_le_div_of_nonneg_left_direct E.majorant_nonneg (Arithmetic.pow_pos_direct hR'0 k)
        (Arithmetic.pow_le_pow_direct hR'0.le hR'Le k)
    exact Basic.le_trans _ _ _ (E.coeff_bound k)
      (Arithmetic.pow_le_pow_direct
        (Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le) hDivLe 2)

/-- Constant exact element `val` on `D(c, R)` with certified bound `normSq val ≤ B ^ 2` (`0 ≤ B`). -/
def const (c : Canonical) (R : Rational) (hR : 0 < R) (val : Canonical) (B : Rational)
    (hB0 : 0 ≤ B) (hB : normSq val ≤ B ^ 2) : RatAnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := B
  majorant_nonneg := hB0
  coeff
    | 0 => val
    | _ + 1 => 0
  coeff_bound
    | 0 => by rw [pow_zero, div_one_eq]; exact hB
    | k + 1 => by
        rw [normSq_zero]
        exact Arithmetic.sq_nonneg_direct _

/-- Center of `const`. -/
@[simp] theorem const_center (c : Canonical) (R : Rational) (hR : 0 < R) (val : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq val ≤ B ^ 2) :
    (const c R hR val B hB0 hB).center = c := by rfl

/-- Radius of `const`. -/
@[simp] theorem const_radius (c : Canonical) (R : Rational) (hR : 0 < R) (val : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq val ≤ B ^ 2) :
    (const c R hR val B hB0 hB).radius = R := by rfl

/-- Constant term of `const`. -/
@[simp] theorem const_coeff_zero (c : Canonical) (R : Rational) (hR : 0 < R) (val : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq val ≤ B ^ 2) :
    (const c R hR val B hB0 hB).coeff 0 = val := by rfl

/-- Higher coefficients of `const` are `0`. -/
@[simp] theorem const_coeff_succ (c : Canonical) (R : Rational) (hR : 0 < R) (val : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq val ≤ B ^ 2) (k : Nat) :
    (const c R hR val B hB0 hB).coeff (k + 1) = 0 := by rfl

/-- Zero exact element on `D(c, R)`. -/
def zeroElem (c : Canonical) (R : Rational) (hR : 0 < R) : RatAnalyticElement :=
  const c R hR 0 0 (Basic.le_refl 0) (by rw [normSq_zero]; decide +kernel)

/-- Coordinate function `z = c + (z - c)` as an exact element on `D(c, R)`. -/
def coordElem (c : Canonical) (R : Rational) (hR : 0 < R) : RatAnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := (1 + normSq c) + R
  majorant_nonneg := rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg c)) hR.le
  coeff
    | 0 => c
    | 1 => 1
    | _ + 2 => 0
  coeff_bound
    | 0 => by
        rw [pow_zero, div_one_eq]
        have h1 : 1 + normSq c ≤ (1 + normSq c) + R := by
          have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 + normSq c)) hR.le
          rwa [_root_.add_zero] at h
        exact Basic.le_trans _ _ _ (normSq_le_one_add_normSq_sq c)
          (Arithmetic.pow_le_pow_direct (rat_add_nonneg (by decide +kernel) (normSq_nonneg c)) h1 2)
    | 1 => by
        rw [pow_one, normSq_one]
        have h1 : (1 : Rational) ≤ ((1 + normSq c) + R) / R := by
          apply (Field.le_div_iff_pos hR).mpr
          rw [_root_.one_mul]
          have h := Arithmetic.add_le_add_direct
            (rat_add_nonneg (by decide +kernel : (0 : Rational) ≤ 1) (normSq_nonneg c)) (Basic.le_refl R)
          rwa [_root_.zero_add] at h
        have hSq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) h1 2
        have h12 : (1 : Rational) ^ 2 = 1 := by ring1
        rwa [h12] at hSq
    | k + 2 => by
        rw [normSq_zero]
        exact Arithmetic.sq_nonneg_direct _

/-- Center of `coordElem`. -/
@[simp] theorem coordElem_center (c : Canonical) (R : Rational) (hR : 0 < R) :
    (coordElem c R hR).center = c := by rfl

/-- Radius of `coordElem`. -/
@[simp] theorem coordElem_radius (c : Canonical) (R : Rational) (hR : 0 < R) :
    (coordElem c R hR).radius = R := by rfl

/-- `k`-th coefficient of a finite coefficient list, padded with `0`. -/
@[expose] def listCoeff : List Canonical → Nat → Canonical
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => listCoeff as k

/-- Exact polynomial element `∑ a_k (z - c)^k` from a finite list of Gaussian-rational coefficients. -/
def ofPoly (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    RatAnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := Prefix.coordinateSum (fun k => (1 + normSq (listCoeff coeffs k)) * R ^ k) coeffs.length
  majorant_nonneg := Prefix.coordinateSum_nonnegative _ (fun k =>
    Arithmetic.mul_nonneg_direct (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))
      (Arithmetic.pow_nonneg_direct hR.le k)) _
  coeff k := listCoeff coeffs k
  coeff_bound k := by
    cases Nat.lt_or_ge k coeffs.length with
    | inl hk =>
        have hTermLe : (1 + normSq (listCoeff coeffs k)) * R ^ k ≤
            Prefix.coordinateSum (fun j => (1 + normSq (listCoeff coeffs j)) * R ^ j) coeffs.length := by
          rw [Prefix.coordinateSum_eq_prefixSum]
          exact Prefix.term_le_prefixSum coeffs.length _ (fun j =>
            Arithmetic.mul_nonneg_direct (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))
              (Arithmetic.pow_nonneg_direct hR.le j)) k hk
        have hLe : 1 + normSq (listCoeff coeffs k) ≤
            Prefix.coordinateSum (fun j => (1 + normSq (listCoeff coeffs j)) * R ^ j) coeffs.length / R ^ k :=
          (Field.le_div_iff_pos (Arithmetic.pow_pos_direct hR k)).mpr hTermLe
        exact Basic.le_trans _ _ _ (normSq_le_one_add_normSq_sq (listCoeff coeffs k))
          (Arithmetic.pow_le_pow_direct
            (rat_add_nonneg (by decide +kernel) (normSq_nonneg _)) hLe 2)
    | inr hge =>
        have hZero : ∀ (l : List Canonical) (i : Nat), l.length ≤ i → listCoeff l i = 0 := by
          intro l; induction l with
          | nil => intro i _; rfl
          | cons a as ih =>
              intro i hi
              cases i with
              | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.succ_pos _) hi)).elim
              | succ j => exact ih j (Nat.le_of_succ_le_succ hi)
        rw [hZero coeffs k hge, normSq_zero]
        exact Arithmetic.sq_nonneg_direct _

/-- Center of `ofPoly`. -/
@[simp] theorem ofPoly_center (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    (ofPoly c R hR coeffs).center = c := by rfl

/-- Radius of `ofPoly`. -/
@[simp] theorem ofPoly_radius (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    (ofPoly c R hR coeffs).radius = R := by rfl

/-- Coefficients of `ofPoly`. -/
@[simp] theorem ofPoly_coeff (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) (k : Nat) :
    (ofPoly c R hR coeffs).coeff k = listCoeff coeffs k := by rfl

/-- Exact geometric series `1 / (1 - (z - c) / R) = ∑ (z - c)^k / R^k` on `D(c, R)`. -/
def geometric (c : Canonical) (R : Rational) (hR : 0 < R) : RatAnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := 1
  majorant_nonneg := by decide +kernel
  coeff k := ⟨1 / R ^ k, 0⟩
  coeff_bound k := by
    rw [normSq_real_rat]

/-- Center of `geometric`. -/
@[simp] theorem geometric_center (c : Canonical) (R : Rational) (hR : 0 < R) :
    (geometric c R hR).center = c := by rfl

/-- Radius of `geometric`. -/
@[simp] theorem geometric_radius (c : Canonical) (R : Rational) (hR : 0 < R) :
    (geometric c R hR).radius = R := by rfl

/-- Majorant of `geometric`. -/
@[simp] theorem geometric_majorant (c : Canonical) (R : Rational) (hR : 0 < R) :
    (geometric c R hR).majorant = 1 := by rfl

/-- Coefficients of `geometric`. -/
@[simp] theorem geometric_coeff (c : Canonical) (R : Rational) (hR : 0 < R) (k : Nat) :
    (geometric c R hR).coeff k = ⟨1 / R ^ k, 0⟩ := by rfl

/-- Exact rational binomial series for `(1 + z)^{1/2}` on `D(0, 1)`. -/
def sqrtOnePlus : RatAnalyticElement where
  center := 0
  radius := 1
  radius_pos := by decide +kernel
  majorant := 1
  majorant_nonneg := by decide +kernel
  coeff k := ⟨sqrtBinomCoeff k, 0⟩
  coeff_bound k := by
    rw [one_pow_rat k, div_one_eq, normSq_real_rat]
    have h1 : (1 : Rational) ^ 2 = 1 := by ring1
    rw [h1]; exact sqrtBinomCoeff_sq_le_one k

/-- Exact Gaussian-rational square-root branch `root * (1 + (z - c) / c)^{1/2}` centered at
`c ∈ ℚ(i) \ {0}` with radius `R` satisfying `R² ≤ normSq c`. -/
def sqrtAt (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    RatAnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := 1 + normSq root
  majorant_nonneg := rat_add_nonneg (by decide +kernel) (normSq_nonneg root)
  coeff k := root * ⟨sqrtBinomCoeff k, 0⟩ * (c⁻¹) ^ k
  coeff_bound k := by
    have hRoot : normSq root ≤ (1 + normSq root) ^ 2 := normSq_le_one_add_normSq_sq root
    have hCoeff : normSq (⟨sqrtBinomCoeff k, 0⟩ : Canonical) ≤ 1 ^ 2 := by
      rw [normSq_real_rat, show (1 : Rational) ^ 2 = 1 by ring1]
      exact sqrtBinomCoeff_sq_le_one k
    have hCInv : normSq (c⁻¹) ≤ (1 / R) ^ 2 := (normSq_inv_le_sq hR hRc).2
    have hProd := normSq_mul_le_sq (normSq_mul_le_sq hRoot hCoeff) (normSq_pow_le_sq hCInv k)
    have hEq : (1 + normSq root) * 1 * (1 / R) ^ k = (1 + normSq root) / R ^ k := by
      rw [div_pow_rat 1 R hR.ne' k, one_pow_rat k]
      have hRk := Arithmetic.pow_pos_direct hR k
      apply mul_right_cancel_of_ne hRk.ne'
      rw [div_mul_cancel_of_ne _ _ hRk.ne']
      calc (1 + normSq root) * 1 * (1 / R ^ k) * R ^ k
          = (1 + normSq root) * (1 / R ^ k * R ^ k) := by ring1
        _ = (1 + normSq root) * 1 := by rw [div_mul_cancel_of_ne 1 (R ^ k) hRk.ne']
        _ = 1 + normSq root := by ring1
    rwa [hEq] at hProd

/-- Center of `sqrtAt`. -/
@[simp] theorem sqrtAt_center (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    (sqrtAt c root R hR hRc).center = c := by rfl

/-- Radius of `sqrtAt`. -/
@[simp] theorem sqrtAt_radius (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    (sqrtAt c root R hR hRc).radius = R := by rfl

/-- Majorant of `sqrtAt`. -/
@[simp] theorem sqrtAt_majorant (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    (sqrtAt c root R hR hRc).majorant = 1 + normSq root := by rfl

/-- Coefficients of `sqrtAt`. -/
@[simp] theorem sqrtAt_coeff (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (k : Nat) :
    (sqrtAt c root R hR hRc).coeff k = root * ⟨sqrtBinomCoeff k, 0⟩ * (c⁻¹) ^ k := by rfl

/-- Exact Taylor expansion of `(z - c)^{-1}` around `c'` on `D(c', d)` when `0 < d` and
`d² ≤ normSq (c' - c)`: `a_k = (-1)^k * ((c' - c)^{-1})^{k + 1}`. -/
def invLinearAt (c c' : Canonical) (d : Rational) (hd : 0 < d) (hGe : d ^ 2 ≤ normSq (c' - c)) :
    RatAnalyticElement where
  center := c'
  radius := d
  radius_pos := hd
  majorant := 1 / d
  majorant_nonneg := (Field.div_pos_direct (by decide +kernel) hd).le
  coeff k := ((-1 : Canonical) ^ k) * ((c' - c)⁻¹) ^ (k + 1)
  coeff_bound k := by
    have hInv := (normSq_inv_le_sq hd hGe).2
    have hNeg1 : normSq ((-1 : Canonical) ^ k) ≤ 1 ^ 2 := by
      have hM : normSq (-1 : Canonical) ≤ 1 ^ 2 := by rw [normSq_neg, normSq_one]; decide +kernel
      have hP := normSq_pow_le_sq hM k
      rwa [one_pow_rat k] at hP
    have hProd := normSq_mul_le_sq hNeg1 (normSq_pow_le_sq hInv (k + 1))
    have hEq : 1 * (1 / d) ^ (k + 1) = (1 / d) / d ^ k := by
      rw [_root_.one_mul, div_pow_rat 1 d hd.ne' (k + 1), one_pow_rat (k + 1), pow_succ,
        div_div_eq 1 d (d ^ k) hd.ne' (Arithmetic.pow_pos_direct hd k).ne', _root_.mul_comm]
    rwa [hEq] at hProd

/-- Center of `invLinearAt`. -/
@[simp] theorem invLinearAt_center (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) : (invLinearAt c c' d hd hGe).center = c' := by rfl

/-- Radius of `invLinearAt`. -/
@[simp] theorem invLinearAt_radius (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) : (invLinearAt c c' d hd hGe).radius = d := by rfl

/-- Coefficients of `invLinearAt`. -/
@[simp] theorem invLinearAt_coeff (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c)) (k : Nat) :
    (invLinearAt c c' d hd hGe).coeff k = ((-1 : Canonical) ^ k) * ((c' - c)⁻¹) ^ (k + 1) := by rfl

-- ============================================================================
-- Exact algebraic, shift, differential, power, and inverse closure in ℚ(i)
-- ============================================================================

/-- Exact negation `-E`. -/
def neg (E : RatAnalyticElement) : RatAnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff k := -(E.coeff k)
  coeff_bound k := by rw [normSq_neg]; exact E.coeff_bound k

/-- Center of `neg`. -/
@[simp] theorem neg_center (E : RatAnalyticElement) : (neg E).center = E.center := by rfl

/-- Radius of `neg`. -/
@[simp] theorem neg_radius (E : RatAnalyticElement) : (neg E).radius = E.radius := by rfl

/-- Coefficients of `neg`. -/
@[simp] theorem neg_coeff (E : RatAnalyticElement) (k : Nat) : (neg E).coeff k = -(E.coeff k) := by rfl

/-- Exact scaling `q * E` by a Gaussian rational `q ∈ ℚ(i)`. -/
def scale (q : Canonical) (E : RatAnalyticElement) : RatAnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := (1 + normSq q) * E.majorant
  majorant_nonneg := Arithmetic.mul_nonneg_direct
    (rat_add_nonneg (by decide +kernel) (normSq_nonneg q)) E.majorant_nonneg
  coeff k := q * E.coeff k
  coeff_bound k := by
    have hProd := normSq_mul_le_sq (normSq_le_one_add_normSq_sq q) (E.coeff_bound k)
    have hEq : (1 + normSq q) * (E.majorant / E.radius ^ k) =
        (1 + normSq q) * E.majorant / E.radius ^ k := by
      have hRk := Arithmetic.pow_pos_direct E.radius_pos k
      apply mul_right_cancel_of_ne hRk.ne'
      rw [div_mul_cancel_of_ne _ _ hRk.ne']
      calc (1 + normSq q) * (E.majorant / E.radius ^ k) * E.radius ^ k
          = (1 + normSq q) * (E.majorant / E.radius ^ k * E.radius ^ k) := by ring1
        _ = (1 + normSq q) * E.majorant := by rw [div_mul_cancel_of_ne E.majorant _ hRk.ne']
    rwa [hEq] at hProd

/-- Center of `scale`. -/
@[simp] theorem scale_center (q : Canonical) (E : RatAnalyticElement) : (scale q E).center = E.center := by rfl

/-- Radius of `scale`. -/
@[simp] theorem scale_radius (q : Canonical) (E : RatAnalyticElement) : (scale q E).radius = E.radius := by rfl

/-- Coefficients of `scale`. -/
@[simp] theorem scale_coeff (q : Canonical) (E : RatAnalyticElement) (k : Nat) :
    (scale q E).coeff k = q * E.coeff k := by rfl

/-- Exact addition `E1 + E2` of two co-centered `RatAnalyticElement`s on `min R1 R2`. -/
def add (E1 E2 : RatAnalyticElement) (_hC : E1.center = E2.center) : RatAnalyticElement where
  center := E1.center
  radius := min E1.radius E2.radius
  radius_pos := Basic.lt_min E1.radius_pos E2.radius_pos
  majorant := E1.majorant + E2.majorant
  majorant_nonneg := rat_add_nonneg E1.majorant_nonneg E2.majorant_nonneg
  coeff k := E1.coeff k + E2.coeff k
  coeff_bound k := by
    set R := min E1.radius E2.radius
    have hRPos : 0 < R := Basic.lt_min E1.radius_pos E2.radius_pos
    have hRkPos : 0 < R ^ k := Arithmetic.pow_pos_direct hRPos k
    have h1 := Basic.le_trans _ _ _ (E1.coeff_bound k)
      (Arithmetic.pow_le_pow_direct
        (Field.div_nonneg_direct E1.majorant_nonneg (Arithmetic.pow_pos_direct E1.radius_pos k).le)
        (Field.div_le_div_of_nonneg_left_direct E1.majorant_nonneg hRkPos
          (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_left _ _) k)) 2)
    have h2 := Basic.le_trans _ _ _ (E2.coeff_bound k)
      (Arithmetic.pow_le_pow_direct
        (Field.div_nonneg_direct E2.majorant_nonneg (Arithmetic.pow_pos_direct E2.radius_pos k).le)
        (Field.div_le_div_of_nonneg_left_direct E2.majorant_nonneg hRkPos
          (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_right _ _) k)) 2)
    have hSum := normSq_add_le_sq
      (Field.div_nonneg_direct E1.majorant_nonneg hRkPos.le)
      (Field.div_nonneg_direct E2.majorant_nonneg hRkPos.le) h1 h2
    have hEq : E1.majorant / R ^ k + E2.majorant / R ^ k = (E1.majorant + E2.majorant) / R ^ k := by
      apply mul_right_cancel_of_ne hRkPos.ne'
      rw [div_mul_cancel_of_ne _ _ hRkPos.ne']
      calc (E1.majorant / R ^ k + E2.majorant / R ^ k) * R ^ k
          = E1.majorant / R ^ k * R ^ k + E2.majorant / R ^ k * R ^ k := by ring1
        _ = E1.majorant + E2.majorant := by
            rw [div_mul_cancel_of_ne E1.majorant _ hRkPos.ne', div_mul_cancel_of_ne E2.majorant _ hRkPos.ne']
    rwa [hEq] at hSum

/-- Center of `add`. -/
@[simp] theorem add_center (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) :
    (add E1 E2 hC).center = E1.center := by rfl

/-- Radius of `add`. -/
@[simp] theorem add_radius (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) :
    (add E1 E2 hC).radius = min E1.radius E2.radius := by rfl

/-- Coefficients of `add`. -/
@[simp] theorem add_coeff (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) (k : Nat) :
    (add E1 E2 hC).coeff k = E1.coeff k + E2.coeff k := by rfl

/-- Exact subtraction `E1 - E2` of two co-centered `RatAnalyticElement`s. -/
def sub (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) : RatAnalyticElement :=
  add E1 (neg E2) hC

/-- Center of `sub`. -/
@[simp] theorem sub_center (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) :
    (sub E1 E2 hC).center = E1.center := by rfl

/-- Radius of `sub`. -/
@[simp] theorem sub_radius (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) :
    (sub E1 E2 hC).radius = min E1.radius E2.radius := by rfl

/-- Coefficients of `sub`. -/
@[simp] theorem sub_coeff (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) (k : Nat) :
    (sub E1 E2 hC).coeff k = E1.coeff k + -(E2.coeff k) := by rfl

/-- Exact Cauchy product `E1 * E2` on any strictly shrunk radius `0 < R' < min R1 R2`. -/
def mul (E1 E2 : RatAnalyticElement) (_hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < E1.radius) (h2 : R' < E2.radius) :
    RatAnalyticElement where
  center := E1.center
  radius := R'
  radius_pos := hR'0
  majorant := E1.majorant * E2.majorant / (1 - R' / min E1.radius E2.radius)
  majorant_nonneg := by
    set R := min E1.radius E2.radius
    have hRPos : 0 < R := Basic.lt_min E1.radius_pos E2.radius_pos
    have hR'Lt : R' < R := Basic.lt_min h1 h2
    have hq1 : R' / R < 1 := (Field.div_lt_iff_pos hRPos).mpr (by rwa [_root_.one_mul])
    exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct E1.majorant_nonneg E2.majorant_nonneg)
      (Arithmetic.sub_pos_direct hq1).le
  coeff n := Prefix.sum (fun j => E1.coeff j * E2.coeff (n - j)) (n + 1)
  coeff_bound n := by
    set R := min E1.radius E2.radius
    have hRPos : 0 < R := Basic.lt_min E1.radius_pos E2.radius_pos
    have hR'Lt : R' < R := Basic.lt_min h1 h2
    have hq0 : 0 ≤ R' / R := Field.div_nonneg_direct hR'0.le hRPos.le
    have hq1 : R' / R < 1 := (Field.div_lt_iff_pos hRPos).mpr (by rwa [_root_.one_mul])
    have h1q : 0 < 1 - R' / R := Arithmetic.sub_pos_direct hq1
    have hRnPos : 0 < R ^ n := Arithmetic.pow_pos_direct hRPos n
    have hR'nPos : 0 < R' ^ n := Arithmetic.pow_pos_direct hR'0 n
    have hTerm : ∀ j : Nat, j < n + 1 →
        0 ≤ E1.majorant * E2.majorant / R ^ n ∧
          normSq (E1.coeff j * E2.coeff (n - j)) ≤ (E1.majorant * E2.majorant / R ^ n) ^ 2 := by
      intro j hj
      refine ⟨Field.div_nonneg_direct
        (Arithmetic.mul_nonneg_direct E1.majorant_nonneg E2.majorant_nonneg) hRnPos.le, ?_⟩
      have hjPos := Arithmetic.pow_pos_direct hRPos j
      have hnjPos := Arithmetic.pow_pos_direct hRPos (n - j)
      have hb1 := Basic.le_trans _ _ _ (E1.coeff_bound j)
        (Arithmetic.pow_le_pow_direct
          (Field.div_nonneg_direct E1.majorant_nonneg (Arithmetic.pow_pos_direct E1.radius_pos j).le)
          (Field.div_le_div_of_nonneg_left_direct E1.majorant_nonneg hjPos
            (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_left _ _) j)) 2)
      have hb2 := Basic.le_trans _ _ _ (E2.coeff_bound (n - j))
        (Arithmetic.pow_le_pow_direct
          (Field.div_nonneg_direct E2.majorant_nonneg (Arithmetic.pow_pos_direct E2.radius_pos (n - j)).le)
          (Field.div_le_div_of_nonneg_left_direct E2.majorant_nonneg hnjPos
            (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_right _ _) (n - j))) 2)
      have hP := normSq_mul_le_sq hb1 hb2
      have hEq : E1.majorant / R ^ j * (E2.majorant / R ^ (n - j)) = E1.majorant * E2.majorant / R ^ n := by
        have hSplit : R ^ n = R ^ j * R ^ (n - j) := by
          rw [← pow_add_rat, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
        rw [hSplit]
        have hProdNe := (Arithmetic.mul_pos_direct hjPos hnjPos).ne'
        apply mul_right_cancel_of_ne hProdNe
        rw [div_mul_cancel_of_ne _ _ hProdNe]
        calc E1.majorant / R ^ j * (E2.majorant / R ^ (n - j)) * (R ^ j * R ^ (n - j))
            = (E1.majorant / R ^ j * R ^ j) * (E2.majorant / R ^ (n - j) * R ^ (n - j)) := by ring1
          _ = E1.majorant * E2.majorant := by
              rw [div_mul_cancel_of_ne E1.majorant _ hjPos.ne',
                  div_mul_cancel_of_ne E2.majorant _ hnjPos.ne']
      rwa [hEq] at hP
    have hSum := normSq_prefixSum_le_sq (fun j => E1.coeff j * E2.coeff (n - j))
      (fun _ => E1.majorant * E2.majorant / R ^ n) (n + 1) hTerm
    have hConstSum : ∀ (c : Rational) (m : Nat),
        Prefix.coordinateSum (fun _ => c) m = (m : Rational) * c := fun c m => by
      induction m with
      | zero => rw [Prefix.coordinateSum_zero, Nat.cast_zero]; ring1
      | succ m ih => rw [Prefix.coordinateSum_succ, ih, NatCast.add, Nat.cast_one]; ring1
    have hKey := succ_mul_pow_le hq0 hq1 n
    have hFinal : ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n) ≤
        (E1.majorant * E2.majorant / (1 - R' / R)) / R' ^ n := by
      have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hKey
        (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct E1.majorant_nonneg E2.majorant_nonneg) hR'nPos.le)
      have hL : (E1.majorant * E2.majorant / R' ^ n) * (((n + 1 : Nat) : Rational) * (R' / R) ^ n) =
          ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n) := by
        rw [div_pow_rat R' R hRPos.ne' n]
        apply mul_right_cancel_of_ne hRnPos.ne'
        generalize R ^ n = rn at hRnPos ⊢
        generalize R' ^ n = r'n at hR'nPos ⊢
        calc E1.majorant * E2.majorant / r'n * (((n + 1 : Nat) : Rational) * (r'n / rn)) * rn
            = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / r'n * (r'n / rn * rn)) := by ring1
          _ = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / r'n * r'n) := by
                rw [div_mul_cancel_of_ne r'n rn hRnPos.ne']
          _ = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant) := by
                rw [div_mul_cancel_of_ne (E1.majorant * E2.majorant) r'n hR'nPos.ne']
          _ = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / rn * rn) := by
                rw [div_mul_cancel_of_ne (E1.majorant * E2.majorant) rn hRnPos.ne']
          _ = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / rn) * rn := by ring1
      have hR : (E1.majorant * E2.majorant / R' ^ n) * (1 / (1 - R' / R)) =
          (E1.majorant * E2.majorant / (1 - R' / R)) / R' ^ n := by
        apply mul_right_cancel_of_ne hR'nPos.ne'
        apply mul_right_cancel_of_ne h1q.ne'
        rw [div_mul_cancel_of_ne (E1.majorant * E2.majorant / (1 - R' / R)) (R' ^ n) hR'nPos.ne',
            div_mul_cancel_of_ne (E1.majorant * E2.majorant) (1 - R' / R) h1q.ne']
        calc E1.majorant * E2.majorant / R' ^ n * (1 / (1 - R' / R)) * R' ^ n * (1 - R' / R)
            = (E1.majorant * E2.majorant / R' ^ n * R' ^ n) * (1 / (1 - R' / R) * (1 - R' / R)) := by ring1
          _ = E1.majorant * E2.majorant * 1 := by
                rw [div_mul_cancel_of_ne _ _ hR'nPos.ne', div_mul_cancel_of_ne 1 (1 - R' / R) h1q.ne']
          _ = E1.majorant * E2.majorant := by ring1
      rwa [hL, hR] at hMul
    rw [hConstSum _ (n + 1)] at hSum
    exact Basic.le_trans _ _ _ hSum.2 (Arithmetic.pow_le_pow_direct hSum.1 hFinal 2)

/-- Center of `mul`. -/
@[simp] theorem mul_center (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < E1.radius) (h2 : R' < E2.radius) :
    (mul E1 E2 hC R' hR'0 h1 h2).center = E1.center := by rfl

/-- Radius of `mul`. -/
@[simp] theorem mul_radius (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < E1.radius) (h2 : R' < E2.radius) :
    (mul E1 E2 hC R' hR'0 h1 h2).radius = R' := by rfl

/-- Coefficients of `mul`. -/
@[simp] theorem mul_coeff (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < E1.radius) (h2 : R' < E2.radius) (n : Nat) :
    (mul E1 E2 hC R' hR'0 h1 h2).coeff n =
      Prefix.sum (fun j => E1.coeff j * E2.coeff (n - j)) (n + 1) := by rfl

/-- Multiply a `RatAnalyticElement` by `(z - E.center)^k` (exact coefficient shift). -/
def mulPowShift (E : RatAnalyticElement) (k : Nat) : RatAnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant * E.radius ^ k
  majorant_nonneg := Arithmetic.mul_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le
  coeff n := if n < k then 0 else E.coeff (n - k)
  coeff_bound n := by
    cases Nat.lt_or_ge n k with
    | inl hlt =>
        rw [ite_eq_left hlt, normSq_zero]
        exact Arithmetic.sq_nonneg_direct _
    | inr hge =>
        have hNot : ¬ (n < k) := by omega0
        rw [ite_eq_right hNot]
        have hEq : E.majorant / E.radius ^ (n - k) = (E.majorant * E.radius ^ k) / E.radius ^ n := by
          have hSplit : E.radius ^ n = E.radius ^ (n - k) * E.radius ^ k := by
            rw [← pow_add_rat, Nat.sub_add_cancel hge]
          rw [hSplit]
          have h1 := Arithmetic.pow_pos_direct E.radius_pos (n - k)
          have h2 := Arithmetic.pow_pos_direct E.radius_pos k
          have h12 := Arithmetic.mul_pos_direct h1 h2
          apply mul_right_cancel_of_ne h12.ne'
          rw [div_mul_cancel_of_ne _ _ h12.ne']
          calc E.majorant / E.radius ^ (n - k) * (E.radius ^ (n - k) * E.radius ^ k)
              = (E.majorant / E.radius ^ (n - k) * E.radius ^ (n - k)) * E.radius ^ k := by ring1
            _ = E.majorant * E.radius ^ k := by rw [div_mul_cancel_of_ne E.majorant _ h1.ne']
        rw [← hEq]
        exact E.coeff_bound (n - k)

/-- Center of `mulPowShift`. -/
@[simp] theorem mulPowShift_center (E : RatAnalyticElement) (k : Nat) :
    (mulPowShift E k).center = E.center := by rfl

/-- Radius of `mulPowShift`. -/
@[simp] theorem mulPowShift_radius (E : RatAnalyticElement) (k : Nat) :
    (mulPowShift E k).radius = E.radius := by rfl

/-- Coefficients of `mulPowShift`. -/
@[simp] theorem mulPowShift_coeff (E : RatAnalyticElement) (k n : Nat) :
    (mulPowShift E k).coeff n = if n < k then 0 else E.coeff (n - k) := by rfl

/-- Divide a `RatAnalyticElement` by `(z - E.center)^k` (dropping its first `k` coefficients). -/
def divPowShift (E : RatAnalyticElement) (k : Nat) : RatAnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant / E.radius ^ k
  majorant_nonneg := Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le
  coeff n := E.coeff (n + k)
  coeff_bound n := by
    have hEq : E.majorant / E.radius ^ (n + k) = (E.majorant / E.radius ^ k) / E.radius ^ n := by
      rw [pow_add_rat]
      have h1 := Arithmetic.pow_pos_direct E.radius_pos n
      have h2 := Arithmetic.pow_pos_direct E.radius_pos k
      rw [div_div_eq E.majorant (E.radius ^ k) (E.radius ^ n) h2.ne' h1.ne', _root_.mul_comm]
    rw [← hEq]
    exact E.coeff_bound (n + k)

/-- Center of `divPowShift`. -/
@[simp] theorem divPowShift_center (E : RatAnalyticElement) (k : Nat) :
    (divPowShift E k).center = E.center := by rfl

/-- Radius of `divPowShift`. -/
@[simp] theorem divPowShift_radius (E : RatAnalyticElement) (k : Nat) :
    (divPowShift E k).radius = E.radius := by rfl

/-- Coefficients of `divPowShift`. -/
@[simp] theorem divPowShift_coeff (E : RatAnalyticElement) (k n : Nat) :
    (divPowShift E k).coeff n = E.coeff (n + k) := by rfl

/-- Exact coefficientwise cancellation: if the first `k` coefficients of `E` vanish, then
`mulPowShift (divPowShift E k) k` equals `E` coefficientwise. -/
theorem mulPowShift_divPowShift_coeffEq (E : RatAnalyticElement) (k : Nat)
    (hZero : ∀ j : Nat, j < k → E.coeff j = 0) :
    CoeffEq (mulPowShift (divPowShift E k) k) E := by
  refine ⟨rfl, ?_⟩
  intro n
  rw [mulPowShift_coeff]
  cases Nat.lt_or_ge n k with
  | inl hlt =>
      rw [ite_eq_left hlt]
      exact (hZero n hlt).symm
  | inr hge =>
      have hNot : ¬ (n < k) := by omega0
      rw [ite_eq_right hNot, divPowShift_coeff, Nat.sub_add_cancel hge]

/-- Translate the center of `E` from `c` to `c - a`, representing `z ↦ E(z + a)` with identical
coefficients and radius. -/
def translateCenter (E : RatAnalyticElement) (a : Canonical) : RatAnalyticElement where
  center := E.center - a
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff := E.coeff
  coeff_bound := E.coeff_bound

/-- Center of `translateCenter`. -/
@[simp] theorem translateCenter_center (E : RatAnalyticElement) (a : Canonical) :
    (translateCenter E a).center = E.center - a := by rfl

/-- Radius of `translateCenter`. -/
@[simp] theorem translateCenter_radius (E : RatAnalyticElement) (a : Canonical) :
    (translateCenter E a).radius = E.radius := by rfl

/-- Coefficients of `translateCenter`. -/
@[simp] theorem translateCenter_coeff (E : RatAnalyticElement) (a : Canonical) (k : Nat) :
    (translateCenter E a).coeff k = E.coeff k := by rfl

/-- Exact termwise derivative `E'(z) = ∑ (k + 1) a_{k + 1} (z - c)^k` on any shrunk radius
`0 < R' < E.radius`. -/
def deriv (E : RatAnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    RatAnalyticElement where
  center := E.center
  radius := R'
  radius_pos := hR'0
  majorant := E.majorant / E.radius / (1 - R' / E.radius)
  majorant_nonneg := by
    have hq1 : R' / E.radius < 1 := (Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul])
    exact Field.div_nonneg_direct (Field.div_nonneg_direct E.majorant_nonneg E.radius_pos.le)
      (Arithmetic.sub_pos_direct hq1).le
  coeff k := ⟨((k + 1 : Nat) : Rational), 0⟩ * E.coeff (k + 1)
  coeff_bound k := by
    have hq0 : 0 ≤ R' / E.radius := Field.div_nonneg_direct hR'0.le E.radius_pos.le
    have hq1 : R' / E.radius < 1 := (Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul])
    have h1q : 0 < 1 - R' / E.radius := Arithmetic.sub_pos_direct hq1
    have hR'kPos := Arithmetic.pow_pos_direct hR'0 k
    have hRkPos := Arithmetic.pow_pos_direct E.radius_pos k
    have hRk1Pos := Arithmetic.pow_pos_direct E.radius_pos (k + 1)
    have hProd := normSq_mul_le_sq
      (by rw [normSq_real_rat] : normSq (⟨((k + 1 : Nat) : Rational), 0⟩ : Canonical) ≤
        ((k + 1 : Nat) : Rational) ^ 2)
      (E.coeff_bound (k + 1))
    have hKey := succ_mul_pow_le hq0 hq1 k
    have hLe : ((k + 1 : Nat) : Rational) * (E.majorant / E.radius ^ (k + 1)) ≤
        (E.majorant / E.radius / (1 - R' / E.radius)) / R' ^ k := by
      have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hKey
        (Field.div_nonneg_direct (Field.div_nonneg_direct E.majorant_nonneg E.radius_pos.le) hR'kPos.le)
      have hL : (E.majorant / E.radius / R' ^ k) * (((k + 1 : Nat) : Rational) * (R' / E.radius) ^ k) =
          ((k + 1 : Nat) : Rational) * (E.majorant / E.radius ^ (k + 1)) := by
        rw [div_pow_rat R' E.radius E.radius_pos.ne' k, pow_succ]
        apply mul_right_cancel_of_ne (Arithmetic.mul_pos_direct hRkPos E.radius_pos).ne'
        have hCancel : ((k + 1 : Nat) : Rational) * (E.majorant / (E.radius ^ k * E.radius)) *
              (E.radius ^ k * E.radius) = ((k + 1 : Nat) : Rational) * E.majorant := by
          calc ((k + 1 : Nat) : Rational) * (E.majorant / (E.radius ^ k * E.radius)) *
                  (E.radius ^ k * E.radius)
              = ((k + 1 : Nat) : Rational) *
                  (E.majorant / (E.radius ^ k * E.radius) * (E.radius ^ k * E.radius)) := by ring1
            _ = ((k + 1 : Nat) : Rational) * E.majorant := by
                  rw [div_mul_cancel_of_ne E.majorant _
                    (Arithmetic.mul_pos_direct hRkPos E.radius_pos).ne']
        rw [hCancel]
        generalize E.radius ^ k = rk at hRkPos ⊢
        generalize R' ^ k = r'k at hR'kPos ⊢
        calc E.majorant / E.radius / r'k * (((k + 1 : Nat) : Rational) * (r'k / rk)) * (rk * E.radius)
            = ((k + 1 : Nat) : Rational) *
                ((E.majorant / E.radius * E.radius) * (1 / r'k * (r'k / rk * rk))) := by
                  have hInv : E.majorant / E.radius / r'k = (E.majorant / E.radius) * (1 / r'k) := by
                    apply mul_right_cancel_of_ne hR'kPos.ne'
                    rw [div_mul_cancel_of_ne _ _ hR'kPos.ne']
                    symm
                    calc E.majorant / E.radius * (1 / r'k) * r'k
                        = E.majorant / E.radius * (1 / r'k * r'k) := by ring1
                      _ = E.majorant / E.radius * 1 := by rw [div_mul_cancel_of_ne 1 r'k hR'kPos.ne']
                      _ = E.majorant / E.radius := by ring1
                  rw [hInv]; ring1
          _ = ((k + 1 : Nat) : Rational) * (E.majorant * (1 / r'k * r'k)) := by
                  rw [div_mul_cancel_of_ne E.majorant E.radius E.radius_pos.ne',
                      div_mul_cancel_of_ne r'k rk hRkPos.ne']
          _ = ((k + 1 : Nat) : Rational) * E.majorant := by
                  rw [div_mul_cancel_of_ne 1 r'k hR'kPos.ne']; ring1
      have hR : (E.majorant / E.radius / R' ^ k) * (1 / (1 - R' / E.radius)) =
          (E.majorant / E.radius / (1 - R' / E.radius)) / R' ^ k := by
        apply mul_right_cancel_of_ne hR'kPos.ne'
        apply mul_right_cancel_of_ne h1q.ne'
        rw [div_mul_cancel_of_ne _ _ hR'kPos.ne', div_mul_cancel_of_ne _ _ h1q.ne']
        calc E.majorant / E.radius / R' ^ k * (1 / (1 - R' / E.radius)) * R' ^ k * (1 - R' / E.radius)
            = (E.majorant / E.radius / R' ^ k * R' ^ k) * (1 / (1 - R' / E.radius) * (1 - R' / E.radius)) := by ring1
          _ = E.majorant / E.radius * 1 := by
                rw [div_mul_cancel_of_ne _ _ hR'kPos.ne', div_mul_cancel_of_ne 1 _ h1q.ne']
          _ = E.majorant / E.radius := by ring1
      rwa [hL, hR] at hMul
    exact Basic.le_trans _ _ _ hProd
      (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (natCast_pos_direct (Nat.succ_pos k)).le
          (Field.div_nonneg_direct E.majorant_nonneg hRk1Pos.le)) hLe 2)

/-- Center of `deriv`. -/
@[simp] theorem deriv_center (E : RatAnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (deriv E R' hR'0 hR'Lt).center = E.center := by rfl

/-- Radius of `deriv`. -/
@[simp] theorem deriv_radius (E : RatAnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (deriv E R' hR'0 hR'Lt).radius = R' := by rfl

/-- Coefficients of `deriv`. -/
@[simp] theorem deriv_coeff (E : RatAnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius)
    (k : Nat) :
    (deriv E R' hR'0 hR'Lt).coeff k = ⟨((k + 1 : Nat) : Rational), 0⟩ * E.coeff (k + 1) := by rfl

/-- Exact termwise antiderivative `c0 + ∑ a_k / (k + 1) * (z - c)^{k + 1}` preserving `E.radius`. -/
def antideriv (E : RatAnalyticElement) (c0 : Canonical) (B0 : Rational) (hB00 : 0 ≤ B0)
    (hB0 : normSq c0 ≤ B0 ^ 2) : RatAnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := B0 + E.majorant * E.radius
  majorant_nonneg := rat_add_nonneg hB00 (Arithmetic.mul_nonneg_direct E.majorant_nonneg E.radius_pos.le)
  coeff
    | 0 => c0
    | k + 1 => ⟨1 / ((k + 1 : Nat) : Rational), 0⟩ * E.coeff k
  coeff_bound
    | 0 => by
        rw [pow_zero, div_one_eq]
        have hLe : B0 ≤ B0 + E.majorant * E.radius := by
          have h := Arithmetic.add_le_add_direct (Basic.le_refl B0)
            (Arithmetic.mul_nonneg_direct E.majorant_nonneg E.radius_pos.le)
          rwa [_root_.add_zero] at h
        exact Basic.le_trans _ _ _ hB0 (Arithmetic.pow_le_pow_direct hB00 hLe 2)
    | k + 1 => by
        have hKPos : (0 : Rational) < ((k + 1 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos k)
        have hInvLe1 : 1 / ((k + 1 : Nat) : Rational) ≤ 1 := by
          apply (Field.div_le_iff_pos hKPos).mpr
          rw [_root_.one_mul]
          have h1 : (1 : Nat) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          have hC := natCast_le_direct h1
          rwa [Nat.cast_one] at hC
        have hProd := normSq_mul_le_sq
          (by
            rw [normSq_real_rat]
            exact Arithmetic.pow_le_pow_direct (Field.div_pos_direct (by decide +kernel) hKPos).le hInvLe1 2 :
            normSq (⟨1 / ((k + 1 : Nat) : Rational), 0⟩ : Canonical) ≤ 1 ^ 2)
          (E.coeff_bound k)
        rw [_root_.one_mul] at hProd
        have hRkPos := Arithmetic.pow_pos_direct E.radius_pos k
        have hRk1Pos := Arithmetic.pow_pos_direct E.radius_pos (k + 1)
        have hLe : E.majorant / E.radius ^ k ≤ (B0 + E.majorant * E.radius) / E.radius ^ (k + 1) := by
          have hEq : E.majorant / E.radius ^ k = (E.majorant * E.radius) / E.radius ^ (k + 1) := by
            rw [pow_succ]
            apply mul_right_cancel_of_ne (Arithmetic.mul_pos_direct hRkPos E.radius_pos).ne'
            rw [div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct hRkPos E.radius_pos).ne']
            calc E.majorant / E.radius ^ k * (E.radius ^ k * E.radius)
                = (E.majorant / E.radius ^ k * E.radius ^ k) * E.radius := by ring1
              _ = E.majorant * E.radius := by rw [div_mul_cancel_of_ne E.majorant _ hRkPos.ne']
          rw [hEq]
          exact Field.divide_mono (by
            have h := Arithmetic.add_le_add_direct hB00 (Basic.le_refl (E.majorant * E.radius))
            rwa [_root_.zero_add] at h) hRk1Pos
        exact Basic.le_trans _ _ _ hProd
          (Arithmetic.pow_le_pow_direct (Field.div_nonneg_direct E.majorant_nonneg hRkPos.le) hLe 2)

/-- Center of `antideriv`. -/
@[simp] theorem antideriv_center (E : RatAnalyticElement) (c0 : Canonical) (B0 : Rational)
    (hB00 : 0 ≤ B0) (hB0 : normSq c0 ≤ B0 ^ 2) :
    (antideriv E c0 B0 hB00 hB0).center = E.center := by rfl

/-- Radius of `antideriv`. -/
@[simp] theorem antideriv_radius (E : RatAnalyticElement) (c0 : Canonical) (B0 : Rational)
    (hB00 : 0 ≤ B0) (hB0 : normSq c0 ≤ B0 ^ 2) :
    (antideriv E c0 B0 hB00 hB0).radius = E.radius := by rfl

/-- Exact fundamental theorem of formal calculus: `deriv (antideriv E c0) = E` coefficientwise. -/
theorem deriv_antideriv_coeffEq (E : RatAnalyticElement) (c0 : Canonical) (B0 : Rational)
    (hB00 : 0 ≤ B0) (hB0 : normSq c0 ≤ B0 ^ 2)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    CoeffEq (deriv (antideriv E c0 B0 hB00 hB0) R' hR'0
      ((antideriv_radius E c0 B0 hB00 hB0).symm ▸ hR'Lt)) E := by
  refine ⟨by rw [deriv_center, antideriv_center], ?_⟩
  intro k
  change (⟨((k + 1 : Nat) : Rational), 0⟩ : Canonical) *
    (⟨1 / ((k + 1 : Nat) : Rational), 0⟩ * E.coeff k) = E.coeff k
  have hKPos : (0 : Rational) < ((k + 1 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos k)
  have hProd : (⟨((k + 1 : Nat) : Rational), 0⟩ : Canonical) * ⟨1 / ((k + 1 : Nat) : Rational), 0⟩ = 1 := by
    apply ext
    · change ((k + 1 : Nat) : Rational) * (1 / ((k + 1 : Nat) : Rational)) - 0 * 0 = 1
      calc ((k + 1 : Nat) : Rational) * (1 / ((k + 1 : Nat) : Rational)) - 0 * 0
          = 1 / ((k + 1 : Nat) : Rational) * ((k + 1 : Nat) : Rational) := by ring1
        _ = 1 := div_mul_cancel_of_ne 1 ((k + 1 : Nat) : Rational) hKPos.ne'
    · change ((k + 1 : Nat) : Rational) * 0 + 0 * (1 / ((k + 1 : Nat) : Rational)) = 0; ring1
  calc (⟨((k + 1 : Nat) : Rational), 0⟩ : Canonical) *
        (⟨1 / ((k + 1 : Nat) : Rational), 0⟩ * E.coeff k)
      = ((⟨((k + 1 : Nat) : Rational), 0⟩ : Canonical) * ⟨1 / ((k + 1 : Nat) : Rational), 0⟩) * E.coeff k := by ring1
    _ = 1 * E.coeff k := by rw [hProd]
    _ = E.coeff k := by ring1

-- ============================================================================
-- Exact natural powers `powElem` and exact reciprocal `inv` in ℚ(i)
-- ============================================================================

set_option genInjectivity false in
private structure RatPowPack (E : RatAnalyticElement) (R' : Rational) where
  elem : RatAnalyticElement
  hCenter : elem.center = E.center
  hRadius : elem.radius = R'

private def ratPowPack (E : RatAnalyticElement) :
    (p : Nat) → (R' : Rational) → (0 < R') → (R' < E.radius) → RatPowPack E R'
  | 0, R', hR'0, _ =>
      ⟨const E.center R' hR'0 1 1 (by decide +kernel) (by rw [normSq_one]; decide +kernel), rfl, rfl⟩
  | p + 1, R', hR'0, hR'Lt =>
      let Rm := (R' + E.radius) / 2
      have hR'Rm : R' < Rm := mid_gt_left hR'Lt
      have hRm0 : 0 < Rm := hR'0.trans hR'Rm
      have hRmE : Rm < E.radius := mid_lt_right hR'Lt
      let prev := ratPowPack E p Rm hRm0 hRmE
      ⟨mul prev.elem E prev.hCenter R' hR'0 (prev.hRadius.symm ▸ hR'Rm) hR'Lt,
        prev.hCenter, rfl⟩

/-- Exact natural power `E^p` on any strictly smaller radius `R' < E.radius`. -/
def powElem (E : RatAnalyticElement) (p : Nat) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    RatAnalyticElement :=
  (ratPowPack E p R' hR'0 hR'Lt).elem

/-- Center of `powElem`. -/
@[simp] theorem powElem_center (E : RatAnalyticElement) (p : Nat) (R' : Rational)
    (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (powElem E p R' hR'0 hR'Lt).center = E.center :=
  (ratPowPack E p R' hR'0 hR'Lt).hCenter

/-- Radius of `powElem`. -/
@[simp] theorem powElem_radius (E : RatAnalyticElement) (p : Nat) (R' : Rational)
    (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (powElem E p R' hR'0 hR'Lt).radius = R' :=
  (ratPowPack E p R' hR'0 hR'Lt).hRadius

private def ratInvCoeffFn (a : Nat → Canonical) (a0Inv : Canonical) : Nat → (Nat → Canonical)
  | 0 => fun _ => a0Inv
  | n + 1 =>
      let prev := ratInvCoeffFn a a0Inv n
      let next := -(a0Inv * Prefix.sum (fun j => a (j + 1) * prev (n - j)) (n + 1))
      fun k => if k ≤ n then prev k else next

/-- `n`-th exact Gaussian-rational reciprocal coefficient `b_n ∈ ℚ(i)` for `1 / ∑ a_k z^k`. -/
def ratInvCoeff (a : Nat → Canonical) (a0Inv : Canonical) (n : Nat) : Canonical :=
  ratInvCoeffFn a a0Inv n n

private theorem ratInvCoeffFn_stable (a : Nat → Canonical) (a0Inv : Canonical) :
    ∀ n k : Nat, k ≤ n → ratInvCoeffFn a a0Inv n k = ratInvCoeff a a0Inv k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega0
      subst hk0; rfl
  | n + 1, k, hk => by
      cases Nat.lt_or_ge n k with
      | inl hlt =>
          have hEq : k = n + 1 := by omega0
          subst hEq; rfl
      | inr hle =>
          change (if k ≤ n then ratInvCoeffFn a a0Inv n k else _) = ratInvCoeff a a0Inv k
          rw [ite_eq_left hle]
          exact ratInvCoeffFn_stable a a0Inv n k hle

/-- Recurrence equation for `ratInvCoeff` at `n + 1`. -/
theorem ratInvCoeff_succ (a : Nat → Canonical) (a0Inv : Canonical) (n : Nat) :
    ratInvCoeff a a0Inv (n + 1) =
      -(a0Inv * Prefix.sum (fun j => a (j + 1) * ratInvCoeff a a0Inv (n - j)) (n + 1)) := by
  change (if n + 1 ≤ n then _ else _) = _
  have hNot : ¬ (n + 1 ≤ n) := by omega0
  rw [ite_eq_right hNot]
  apply congrArg (fun s => -(a0Inv * s))
  apply Prefix.sum_congr_lt
  intro j hj
  rw [ratInvCoeffFn_stable a a0Inv n (n - j) (by omega0)]

/-- Exact multiplicative inverse `1 / E` in `ℚ(i)[[z - c]]`, certified on `D(c, R * δ / (δ + M))`
with majorant `1 / δ` whenever `0 < δ` and `δ² ≤ normSq (E.coeff 0)`. -/
def inv (E : RatAnalyticElement) (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (E.coeff 0)) :
    RatAnalyticElement where
  center := E.center
  radius := E.radius * δ / (δ + E.majorant)
  radius_pos := Field.div_pos_direct (Arithmetic.mul_pos_direct E.radius_pos hδ)
    (Arithmetic.add_pos_of_pos_of_nonneg_direct hδ E.majorant_nonneg)
  majorant := 1 / δ
  majorant_nonneg := (Field.div_pos_direct (by decide +kernel) hδ).le
  coeff n := ratInvCoeff E.coeff (E.coeff 0)⁻¹ n
  coeff_bound := by
    set a0Inv := (E.coeff 0)⁻¹
    set R' := E.radius * δ / (δ + E.majorant)
    have hδM : 0 < δ + E.majorant := Arithmetic.add_pos_of_pos_of_nonneg_direct hδ E.majorant_nonneg
    have hR'Pos : 0 < R' := Field.div_pos_direct (Arithmetic.mul_pos_direct E.radius_pos hδ) hδM
    set u := 1 / E.radius
    set v := 1 / R'
    have huPos : 0 < u := Field.div_pos_direct (by decide +kernel) E.radius_pos
    have hvPos : 0 < v := Field.div_pos_direct (by decide +kernel) hR'Pos
    have hA0InvSq : normSq a0Inv ≤ (1 / δ) ^ 2 := (normSq_inv_le_sq hδ hGe).2
    have hVu : v - u = E.majorant / δ * u := by
      have hDenPos := Arithmetic.mul_pos_direct E.radius_pos hδ
      have hvEq : v = (δ + E.majorant) / (E.radius * δ) := by
        apply mul_right_cancel_of_ne hR'Pos.ne'
        rw [div_mul_cancel_of_ne 1 R' hR'Pos.ne']
        symm
        calc (δ + E.majorant) / (E.radius * δ) * (E.radius * δ / (δ + E.majorant))
            = ((δ + E.majorant) / (E.radius * δ) * (E.radius * δ)) / (δ + E.majorant) := by
                simp only [div_eq_mul_inv_direct]; ring1
          _ = (δ + E.majorant) / (δ + E.majorant) := by
                rw [div_mul_cancel_of_ne (δ + E.majorant) _ hDenPos.ne']
          _ = 1 := by
                apply mul_right_cancel_of_ne hδM.ne'
                rw [div_mul_cancel_of_ne (δ + E.majorant) (δ + E.majorant) hδM.ne', _root_.one_mul]
      rw [hvEq]
      apply mul_right_cancel_of_ne hDenPos.ne'
      calc ((δ + E.majorant) / (E.radius * δ) - 1 / E.radius) * (E.radius * δ)
          = (δ + E.majorant) / (E.radius * δ) * (E.radius * δ) - (1 / E.radius * E.radius) * δ := by ring1
        _ = (δ + E.majorant) - 1 * δ := by
            rw [div_mul_cancel_of_ne _ _ hDenPos.ne', div_mul_cancel_of_ne 1 E.radius E.radius_pos.ne']
        _ = E.majorant := by ring1
        _ = (E.majorant / δ * δ) * (1 / E.radius * E.radius) := by
            rw [div_mul_cancel_of_ne E.majorant δ hδ.ne', div_mul_cancel_of_ne 1 E.radius E.radius_pos.ne']
            ring1
        _ = E.majorant / δ * (1 / E.radius) * (E.radius * δ) := by ring1
    have hStrong : ∀ N : Nat, ∀ m : Nat, m ≤ N →
        normSq (ratInvCoeff E.coeff a0Inv m) ≤ ((1 / δ) * v ^ m) ^ 2 := by
      intro N
      induction N with
      | zero =>
          intro m hm
          have hm0 : m = 0 := by omega0
          subst hm0
          rw [pow_zero, _root_.mul_one]
          exact hA0InvSq
      | succ N ih =>
          intro m hm
          cases Nat.lt_or_ge N m with
          | inr hle => exact ih m hle
          | inl hlt =>
              have hmEq : m = N + 1 := by omega0
              subst hmEq
              rw [ratInvCoeff_succ, normSq_neg]
              have hTerm : ∀ j : Nat, j < N + 1 →
                  0 ≤ E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j)) ∧
                    normSq (E.coeff (j + 1) * ratInvCoeff E.coeff a0Inv (N - j)) ≤
                      (E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j))) ^ 2 := by
                intro j hj
                refine ⟨Arithmetic.mul_nonneg_direct
                  (Arithmetic.mul_nonneg_direct E.majorant_nonneg (Field.div_pos_direct (by decide +kernel) hδ).le)
                  (Arithmetic.mul_nonneg_direct (Arithmetic.pow_pos_direct huPos (j + 1)).le
                    (Arithmetic.pow_pos_direct hvPos (N - j)).le), ?_⟩
                have hP := normSq_mul_le_sq (E.coeff_bound (j + 1)) (ih (N - j) (by omega0))
                have hEq : E.majorant / E.radius ^ (j + 1) * ((1 / δ) * v ^ (N - j)) =
                    E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j)) := by
                  have hRkPos := Arithmetic.pow_pos_direct E.radius_pos (j + 1)
                  have huPow : u ^ (j + 1) = 1 / E.radius ^ (j + 1) := by
                    rw [div_pow_rat 1 E.radius E.radius_pos.ne' (j + 1), one_pow_rat (j + 1)]
                  rw [huPow]
                  apply mul_right_cancel_of_ne hRkPos.ne'
                  generalize E.radius ^ (j + 1) = rk at hRkPos ⊢
                  generalize v ^ (N - j) = vj
                  calc E.majorant / rk * (1 / δ * vj) * rk
                      = (E.majorant / rk * rk) * (1 / δ * vj) := by ring1
                    _ = E.majorant * (1 / δ * vj) := by rw [div_mul_cancel_of_ne E.majorant rk hRkPos.ne']
                    _ = E.majorant * (1 / δ) * ((1 / rk * rk) * vj) := by
                          rw [div_mul_cancel_of_ne 1 rk hRkPos.ne']; ring1
                    _ = E.majorant * (1 / δ) * (1 / rk * vj) * rk := by ring1
                rwa [hEq] at hP
              have hSum := normSq_prefixSum_le_sq
                (fun j => E.coeff (j + 1) * ratInvCoeff E.coeff a0Inv (N - j))
                (fun j => E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j))) (N + 1) hTerm
              have hAll := normSq_mul_le_sq hA0InvSq hSum.2
              have hScale : Prefix.coordinateSum
                    (fun j => E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j))) (N + 1) =
                  (E.majorant * (1 / δ) * u) *
                    Prefix.coordinateSum (fun j => u ^ j * v ^ (N - j)) (N + 1) := by
                rw [Prefix.coordinateSum_scale_left]
                apply Prefix.coordinateSum_congr_lt
                intro j _
                rw [pow_succ u j]; ring1
              have hCoeffEq : (1 / δ) * (E.majorant * (1 / δ) * u) = (1 / δ) * (v - u) := by
                rw [hVu]
                have hM : E.majorant * (1 / δ) = E.majorant / δ := by
                  apply mul_right_cancel_of_ne hδ.ne'
                  rw [div_mul_cancel_of_ne E.majorant δ hδ.ne']
                  calc E.majorant * (1 / δ) * δ = E.majorant * (1 / δ * δ) := by ring1
                    _ = E.majorant * 1 := by rw [div_mul_cancel_of_ne 1 δ hδ.ne']
                    _ = E.majorant := by ring1
                rw [hM]
              have hFinal : (1 / δ) * Prefix.coordinateSum
                    (fun j => E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j))) (N + 1) ≤
                  (1 / δ) * v ^ (N + 1) := by
                rw [hScale, ← _root_.mul_assoc, hCoeffEq, _root_.mul_assoc, telescoping_pow_sum u v N]
                apply Arithmetic.mul_le_mul_of_nonneg_left_direct _
                  (Field.div_pos_direct (by decide +kernel) hδ).le
                have hLe := Arithmetic.add_le_add_direct
                  (Basic.le_refl (v ^ (N + 1) - u ^ (N + 1))) (Arithmetic.pow_nonneg_direct huPos.le (N + 1))
                rw [_root_.add_zero] at hLe
                have hR : v ^ (N + 1) - u ^ (N + 1) + u ^ (N + 1) = v ^ (N + 1) := by ring1
                rwa [hR] at hLe
              exact Basic.le_trans _ _ _ hAll
                (Arithmetic.pow_le_pow_direct
                  (Arithmetic.mul_nonneg_direct (Field.div_pos_direct (by decide +kernel) hδ).le hSum.1) hFinal 2)
    intro n
    have hBound := hStrong n n (Nat.le_refl n)
    have hEq : (1 / δ) * v ^ n = (1 / δ) / R' ^ n := by
      have hR'nPos := Arithmetic.pow_pos_direct hR'Pos n
      have hvPow : v ^ n = 1 / R' ^ n := by
        rw [div_pow_rat 1 R' hR'Pos.ne' n, one_pow_rat n]
      rw [hvPow]
      apply mul_right_cancel_of_ne hR'nPos.ne'
      rw [div_mul_cancel_of_ne (1 / δ) (R' ^ n) hR'nPos.ne']
      calc 1 / δ * (1 / R' ^ n) * R' ^ n = 1 / δ * (1 / R' ^ n * R' ^ n) := by ring1
        _ = 1 / δ * 1 := by rw [div_mul_cancel_of_ne 1 (R' ^ n) hR'nPos.ne']
        _ = 1 / δ := by ring1
    rwa [hEq] at hBound

/-- Center of `inv`. -/
@[simp] theorem inv_center (E : RatAnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : δ ^ 2 ≤ normSq (E.coeff 0)) : (inv E δ hδ hGe).center = E.center := by rfl

/-- Radius of `inv`. -/
@[simp] theorem inv_radius (E : RatAnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : δ ^ 2 ≤ normSq (E.coeff 0)) :
    (inv E δ hδ hGe).radius = E.radius * δ / (δ + E.majorant) := by rfl

/-- Coefficients of `inv`. -/
@[simp] theorem inv_coeff (E : RatAnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : δ ^ 2 ≤ normSq (E.coeff 0)) (n : Nat) :
    (inv E δ hδ hGe).coeff n = ratInvCoeff E.coeff (E.coeff 0)⁻¹ n := by rfl

/-- The radius of `inv E δ` is always at most `E.radius`. -/
theorem inv_radius_le (E : RatAnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : δ ^ 2 ≤ normSq (E.coeff 0)) :
    (inv E δ hδ hGe).radius ≤ E.radius := by
  rw [inv_radius]
  have hδM : 0 < δ + E.majorant := Arithmetic.add_pos_of_pos_of_nonneg_direct hδ E.majorant_nonneg
  apply (Field.div_le_iff_pos hδM).mpr
  have hLe : δ ≤ δ + E.majorant := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl δ) E.majorant_nonneg
    rwa [_root_.add_zero] at h
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct hLe E.radius_pos.le

-- ============================================================================
-- Exact literal `=` formal identities in ℚ(i)[[z - c]]
-- ============================================================================

/-- Exact literal `=` reciprocal identity: `E * inv E = 1` coefficientwise in `ℚ(i)`. -/
theorem mul_inv_coeffEq (E : RatAnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : δ ^ 2 ≤ normSq (E.coeff 0))
    (R' : Rational) (hR'0 : 0 < R') (hR'Inv : R' < (inv E δ hδ hGe).radius) :
    CoeffEq
      (mul E (inv E δ hδ hGe) (inv_center E δ hδ hGe).symm R' hR'0
        (hR'Inv.trans_le (inv_radius_le E δ hδ hGe)) hR'Inv)
      (const E.center R' hR'0 1 1 (by decide +kernel) (by rw [normSq_one]; decide +kernel)) := by
  have hNe : E.coeff 0 ≠ 0 := (normSq_inv_le_sq hδ hGe).1
  have hInvMul : (E.coeff 0)⁻¹ * E.coeff 0 = 1 := Canonical.inv_mul_cancel (E.coeff 0) hNe
  refine ⟨by rw [mul_center, const_center], ?_⟩
  intro n
  cases n with
  | zero =>
      change 0 + E.coeff 0 * (E.coeff 0)⁻¹ = 1
      calc (0 : Canonical) + E.coeff 0 * (E.coeff 0)⁻¹ = (E.coeff 0)⁻¹ * E.coeff 0 := by ring1
        _ = 1 := hInvMul
  | succ m =>
      change Prefix.sum (fun j => E.coeff j * ratInvCoeff E.coeff (E.coeff 0)⁻¹ (m + 1 - j)) (m + 2) = 0
      rw [Prefix.sum_succ_front, Nat.sub_zero, ratInvCoeff_succ]
      have hShift :
          Prefix.sum (fun i => E.coeff (i + 1) * ratInvCoeff E.coeff (E.coeff 0)⁻¹ (m + 1 - (i + 1))) (m + 1) =
          Prefix.sum (fun j => E.coeff (j + 1) * ratInvCoeff E.coeff (E.coeff 0)⁻¹ (m - j)) (m + 1) := by
        apply Prefix.sum_congr_lt
        intro i _
        rw [Nat.succ_sub_succ_eq_sub]
      rw [hShift]
      set S := Prefix.sum (fun j => E.coeff (j + 1) * ratInvCoeff E.coeff (E.coeff 0)⁻¹ (m - j)) (m + 1)
      calc E.coeff 0 * -((E.coeff 0)⁻¹ * S) + S
          = -(((E.coeff 0)⁻¹ * E.coeff 0) * S) + S := by ring1
        _ = -(1 * S) + S := by rw [hInvMul]
        _ = 0 := by ring1

/-- Exact literal `=` square identity for `sqrtAt`:
`sqrtAt c root R * sqrtAt c root R = coordElem c R'` coefficientwise in `ℚ(i)`. -/
theorem sqrtAt_sq_coeffEq (c root : Canonical) (hRoot : root * root = c)
    (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < R) :
    CoeffEq
      (mul (sqrtAt c root R hR hRc) (sqrtAt c root R hR hRc) rfl R' hR'0
        ((sqrtAt_radius c root R hR hRc).symm ▸ hR'Lt)
        ((sqrtAt_radius c root R hR hRc).symm ▸ hR'Lt))
      (coordElem c R' hR'0) := by
  have hCNe : c ≠ 0 := (normSq_inv_le_sq hR hRc).1
  have hCInvMul : c⁻¹ * c = 1 := Canonical.inv_mul_cancel c hCNe
  refine ⟨by rw [mul_center, sqrtAt_center, coordElem_center], ?_⟩
  intro n
  have hConvRat := sqrtBinomCoeff_conv n
  rw [← Prefix.coordinateSum_eq_prefixSum] at hConvRat
  have hTerm : ∀ j : Nat, j < n + 1 →
      (sqrtAt c root R hR hRc).coeff j * (sqrtAt c root R hR hRc).coeff (n - j) =
        c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩ := by
    intro j hj
    have hPow : (c⁻¹) ^ j * (c⁻¹) ^ (n - j) = (c⁻¹) ^ n := by
      have hAdd : ∀ a b : Nat, (c⁻¹) ^ (a + b) = (c⁻¹) ^ a * (c⁻¹) ^ b := fun a b => by
        induction b with
        | zero => rw [Nat.add_zero, pow_zero, _root_.mul_one]
        | succ m ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ih]; ring1
      rw [← hAdd j (n - j), Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
    have hRatMul : (⟨sqrtBinomCoeff j, 0⟩ : Canonical) * ⟨sqrtBinomCoeff (n - j), 0⟩ =
        ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩ := by
      apply ext
      · change sqrtBinomCoeff j * sqrtBinomCoeff (n - j) - 0 * 0 = _; ring1
      · change sqrtBinomCoeff j * 0 + 0 * sqrtBinomCoeff (n - j) = 0; ring1
    show (root * ⟨sqrtBinomCoeff j, 0⟩ * (c⁻¹) ^ j) *
        (root * ⟨sqrtBinomCoeff (n - j), 0⟩ * (c⁻¹) ^ (n - j)) = _
    calc (root * ⟨sqrtBinomCoeff j, 0⟩ * (c⁻¹) ^ j) *
          (root * ⟨sqrtBinomCoeff (n - j), 0⟩ * (c⁻¹) ^ (n - j))
        = (root * root) * ((c⁻¹) ^ j * (c⁻¹) ^ (n - j)) *
            ((⟨sqrtBinomCoeff j, 0⟩ : Canonical) * ⟨sqrtBinomCoeff (n - j), 0⟩) := by ring1
      _ = c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩ := by
            rw [hRoot, hPow, hRatMul]
  have hEmbed : ∀ (f : Nat → Rational) (m : Nat),
      Prefix.sum (fun j => (⟨f j, 0⟩ : Canonical)) m = ⟨Prefix.coordinateSum f m, 0⟩ := by
    intro f m; induction m with
    | zero => rfl
    | succ m ih =>
        rw [Prefix.sum_succ, Prefix.coordinateSum_succ, ih]
        apply ext
        · rfl
        · change (0 : Rational) + 0 = 0; ring1
  have hSum : (mul (sqrtAt c root R hR hRc) (sqrtAt c root R hR hRc) rfl R' hR'0
        ((sqrtAt_radius c root R hR hRc).symm ▸ hR'Lt)
        ((sqrtAt_radius c root R hR hRc).symm ▸ hR'Lt)).coeff n =
      c * (c⁻¹) ^ n *
        ⟨Prefix.coordinateSum (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (n - j)) (n + 1), 0⟩ := by
    rw [mul_coeff, Prefix.sum_congr_lt (n + 1) hTerm, ← Prefix.mul_sum_left, hEmbed]
  rw [hSum, hConvRat]
  cases n with
  | zero =>
      have hIf0 : (if (0 : Nat) = 0 then (1 : Rational) else if (0 : Nat) = 1 then 1 else 0) = 1 := by rfl
      rw [hIf0, pow_zero]
      change c * 1 * 1 = c; ring1
  | succ m =>
      cases m with
      | zero =>
          have hIf1 : (if (1 : Nat) = 0 then (1 : Rational) else if (1 : Nat) = 1 then 1 else 0) = 1 := by rfl
          rw [hIf1, pow_one]
          change c * c⁻¹ * 1 = 1
          calc c * c⁻¹ * 1 = c⁻¹ * c := by ring1
            _ = 1 := hCInvMul
      | succ k =>
          have hIf : (if k + 2 = 0 then (1 : Rational) else if k + 2 = 1 then 1 else 0) = 0 := by rfl
          rw [hIf]
          set p := (c⁻¹) ^ (k + 2)
          change c * p * 0 = 0; ring1

/-- Exact literal `=` inverse-linear identity:
`(z - c) * invLinearAt c c' d = 1` coefficientwise in `ℚ(i)`. -/
theorem invLinearAt_mul_linear_coeffEq (c c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - c))
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < d) :
    CoeffEq
      (mul (ofPoly c' d hd [c' - c, 1]) (invLinearAt c c' d hd hGe)
        ((ofPoly_center c' d hd [c' - c, 1]).trans (invLinearAt_center c c' d hd hGe).symm)
        R' hR'0 ((ofPoly_radius c' d hd [c' - c, 1]).symm ▸ hR'Lt)
        ((invLinearAt_radius c c' d hd hGe).symm ▸ hR'Lt))
      (const c' R' hR'0 1 1 (by decide +kernel) (by rw [normSq_one]; decide +kernel)) := by
  have hNe : c' - c ≠ 0 := (normSq_inv_le_sq hd hGe).1
  have hInvMul : (c' - c)⁻¹ * (c' - c) = 1 := Canonical.inv_mul_cancel (c' - c) hNe
  refine ⟨by rw [mul_center, ofPoly_center, const_center], ?_⟩
  intro n
  cases n with
  | zero =>
      change 0 + (c' - c) * ((-1 : Canonical) ^ 0 * ((c' - c)⁻¹) ^ 1) = 1
      rw [pow_zero, pow_one]
      calc (0 : Canonical) + (c' - c) * (1 * (c' - c)⁻¹) = (c' - c)⁻¹ * (c' - c) := by ring1
        _ = 1 := hInvMul
  | succ m =>
      rw [mul_coeff, Prefix.sum_succ_front, Prefix.sum_succ_front]
      have hTailZero : Prefix.sum (fun i =>
            (ofPoly c' d hd [c' - c, 1]).coeff (i + 2) *
              (invLinearAt c c' d hd hGe).coeff (m + 1 - (i + 2))) m = 0 := by
        induction m with
        | zero => rfl
        | succ k ihk =>
            rw [Prefix.sum_succ]
            have hZ : ∀ j : Nat, j < k + 1 →
                (ofPoly c' d hd [c' - c, 1]).coeff (j + 2) *
                  (invLinearAt c c' d hd hGe).coeff (k + 2 - (j + 2)) = 0 := fun j _ => by
              change (0 : Canonical) * _ = 0; ring1
            have hAll : ∀ l : Nat, (∀ j : Nat, j < l →
                (ofPoly c' d hd [c' - c, 1]).coeff (j + 2) *
                  (invLinearAt c c' d hd hGe).coeff (k + 2 - (j + 2)) = 0) →
                Prefix.sum (fun i => (ofPoly c' d hd [c' - c, 1]).coeff (i + 2) *
                  (invLinearAt c c' d hd hGe).coeff (k + 2 - (i + 2))) l = 0 := by
              intro l; induction l with
              | zero => intro _; rfl
              | succ l ihl =>
                  intro h; rw [Prefix.sum_succ, ihl (fun j hj => h j (Nat.lt_succ_of_lt hj)),
                    h l (Nat.lt_succ_self l)]; ring1
            rw [hAll k (fun j hj => hZ j (Nat.lt_succ_of_lt hj)), hZ k (Nat.lt_succ_self k)]; ring1
      rw [hTailZero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      change (c' - c) * ((-1 : Canonical) ^ (m + 1) * ((c' - c)⁻¹) ^ (m + 2)) +
        (1 * ((-1 : Canonical) ^ m * ((c' - c)⁻¹) ^ (m + 1)) + 0) = 0
      rw [pow_succ (-1 : Canonical) m, pow_succ ((c' - c)⁻¹) (m + 1)]
      generalize (-1 : Canonical) ^ m = s
      generalize ((c' - c)⁻¹) ^ (m + 1) = p
      calc (c' - c) * (s * -1 * (p * (c' - c)⁻¹)) + (1 * (s * p) + 0)
          = -(((c' - c)⁻¹ * (c' - c)) * (s * p)) + s * p := by ring1
        _ = -(1 * (s * p)) + s * p := by rw [hInvMul]
        _ = 0 := by ring1

-- ============================================================================
-- Exact finite binomial recentering of polynomials in ℚ(i) (zero limits!)
-- ============================================================================

private theorem binom_expand_canonical (a b : Canonical) :
    ∀ k : Nat, (a + b) ^ k =
      Prefix.sum (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ m * b ^ (k - m)) (k + 1) := by
  intro k
  induction k with
  | zero =>
      rw [pow_zero, Prefix.sum_succ, Prefix.sum_zero, Nat.sub_zero, choose_zero_right,
        Nat.cast_one, pow_zero, pow_zero]
      change 1 = (0 : Canonical) + 1 * 1 * 1; ring1
  | succ k ih =>
      rw [pow_succ, ih]
      have hDist :
          Prefix.sum (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ m * b ^ (k - m)) (k + 1) * (a + b) =
          Prefix.sum (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ (m + 1) * b ^ (k - m)) (k + 1) +
            Prefix.sum (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ m * b ^ (k - m + 1)) (k + 1) := by
        rw [_root_.mul_add, Prefix.sum_mul_right, Prefix.sum_mul_right]
        apply congrArg₂ (· + ·)
        · apply Prefix.sum_congr_lt; intro m _
          rw [pow_succ a m]; generalize a ^ m = am; generalize b ^ (k - m) = bkm; ring1
        · apply Prefix.sum_congr_lt; intro m _
          rw [pow_succ b (k - m)]; generalize a ^ m = am; generalize b ^ (k - m) = bkm; ring1
      rw [hDist, Prefix.sum_succ_front
        (fun m => (⟨(choose (k + 1) m : Rational), 0⟩ : Canonical) * a ^ m * b ^ (k + 1 - m)) (k + 1),
        Prefix.sum_succ
          (fun i => (⟨(choose (k + 1) (i + 1) : Rational), 0⟩ : Canonical) * a ^ (i + 1) * b ^ (k + 1 - (i + 1))) k,
        Prefix.sum_succ_front
          (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ m * b ^ (k - m + 1)) k,
        Prefix.sum_succ
          (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ (m + 1) * b ^ (k - m)) k]
      have h0 : (⟨(choose (k + 1) 0 : Rational), 0⟩ : Canonical) * a ^ 0 * b ^ (k + 1 - 0) =
          (⟨(choose k 0 : Rational), 0⟩ : Canonical) * a ^ 0 * b ^ (k - 0 + 1) := by
        rw [choose_zero_right, choose_zero_right, Nat.sub_zero, Nat.sub_zero]
      have hLast : (⟨(choose (k + 1) (k + 1) : Rational), 0⟩ : Canonical) * a ^ (k + 1) * b ^ (k + 1 - (k + 1)) =
          (⟨(choose k k : Rational), 0⟩ : Canonical) * a ^ (k + 1) * b ^ (k - k) := by
        rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self]
      have hMid : Prefix.sum
            (fun i => (⟨(choose (k + 1) (i + 1) : Rational), 0⟩ : Canonical) * a ^ (i + 1) * b ^ (k + 1 - (i + 1))) k =
          Prefix.sum (fun m => (⟨(choose k m : Rational), 0⟩ : Canonical) * a ^ (m + 1) * b ^ (k - m)) k +
            Prefix.sum
              (fun i => (⟨(choose k (i + 1) : Rational), 0⟩ : Canonical) * a ^ (i + 1) * b ^ (k - (i + 1) + 1)) k := by
        rw [← Prefix.sum_add]
        apply Prefix.sum_congr_lt
        intro i hi
        have hCast : (⟨(choose (k + 1) (i + 1) : Rational), 0⟩ : Canonical) =
            ⟨(choose k i : Rational), 0⟩ + ⟨(choose k (i + 1) : Rational), 0⟩ := by
          rw [choose_succ_succ, NatCast.add]
          apply ext
          · rfl
          · change (0 : Rational) = 0 + 0; ring1
        rw [hCast, show k + 1 - (i + 1) = k - i by omega0, show k - (i + 1) + 1 = k - i by omega0]
        generalize a ^ (i + 1) = ai
        generalize b ^ (k - i) = bki
        ring1
      rw [h0, hLast, hMid]; ring1

private theorem triangle_swap_canonical (f : Nat → Nat → Canonical) :
    ∀ L : Nat,
      Prefix.sum (fun k => Prefix.sum (fun m => f m (k - m)) (k + 1)) L =
        Prefix.sum (fun m => Prefix.sum (fun j => f m j) (L - m)) L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [Prefix.sum_succ, ih]
      have hRhs : Prefix.sum (fun m => Prefix.sum (fun j => f m j) (L + 1 - m)) (L + 1) =
          Prefix.sum (fun m => Prefix.sum (fun j => f m j) (L - m)) L +
            Prefix.sum (fun m => f m (L - m)) (L + 1) := by
        rw [Prefix.sum_succ, show L + 1 - L = 1 by omega0, Prefix.sum_succ, Prefix.sum_zero]
        have hPeel : Prefix.sum (fun m => Prefix.sum (fun j => f m j) (L + 1 - m)) L =
            Prefix.sum (fun m => Prefix.sum (fun j => f m j) (L - m) + f m (L - m)) L := by
          apply Prefix.sum_congr_lt
          intro m hm
          rw [show L + 1 - m = (L - m) + 1 by omega0, Prefix.sum_succ]
        rw [hPeel, Prefix.sum_add, Prefix.sum_succ, show L - L = 0 by omega0]
        ring1
      exact hRhs.symm

private def buildCoeffList (f : Nat → Canonical) : Nat → Nat → List Canonical
  | 0, _ => []
  | n + 1, start => f start :: buildCoeffList f n (start + 1)

private theorem listCoeff_buildCoeffList (f : Nat → Canonical) :
    ∀ (n start k : Nat), k < n → listCoeff (buildCoeffList f n start) k = f (start + k)
  | 0, _, k, hk => (Nat.not_lt_zero k hk).elim
  | n + 1, start, 0, _ => by rw [Nat.add_zero]; rfl
  | n + 1, start, k + 1, hk => by
      change listCoeff (buildCoeffList f n (start + 1)) k = f (start + (k + 1))
      rw [listCoeff_buildCoeffList f n (start + 1) k (Nat.lt_of_succ_lt_succ hk)]
      exact congrArg f (by omega0)

/-- Exact finite Taylor recentering of a polynomial `coeffs` from `c` to any new center `c' ∈ ℚ(i)`,
computed purely in `ℚ(i)` with zero infinite sums or `ComplexVal`. -/
def recenterPolyCoeffs (c c' : Canonical) (coeffs : List Canonical) : List Canonical :=
  buildCoeffList (fun m =>
    Prefix.sum (fun j =>
      listCoeff coeffs (m + j) * ⟨(choose (m + j) m : Rational), 0⟩ * (c' - c) ^ j)
      (coeffs.length - m)) coeffs.length 0

/-- Exact recentered polynomial element `ofPoly c' R hR (recenterPolyCoeffs c c' coeffs)`. -/
def recenterPoly (c c' : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    RatAnalyticElement :=
  ofPoly c' R hR (recenterPolyCoeffs c c' coeffs)

/-- Exact literal `=` recentering identity for polynomials: evaluating `recenterPoly c c' R hR coeffs`
at ANY `z ∈ ℚ(i)` agrees literally with `ofPoly c R hR coeffs` at `z`. -/
theorem partialSumG_recenterPoly (c c' : Canonical) (R : Rational) (hR : 0 < R)
    (coeffs : List Canonical) (z : Canonical) :
    (recenterPoly c c' R hR coeffs).partialSumG z coeffs.length =
      (ofPoly c R hR coeffs).partialSumG z coeffs.length := by
  unfold recenterPoly partialSumG
  rw [ofPoly_center, ofPoly_center]
  have hLHS : Prefix.sum (fun m => (ofPoly c' R hR (recenterPolyCoeffs c c' coeffs)).coeff m * (z - c') ^ m)
        coeffs.length =
      Prefix.sum (fun m => Prefix.sum (fun j =>
        listCoeff coeffs (m + j) * ⟨(choose (m + j) m : Rational), 0⟩ * (c' - c) ^ j * (z - c') ^ m)
        (coeffs.length - m)) coeffs.length := by
    apply Prefix.sum_congr_lt
    intro m hm
    rw [ofPoly_coeff, recenterPolyCoeffs, listCoeff_buildCoeffList _ coeffs.length 0 m hm,
      Nat.zero_add, Prefix.sum_mul_right]
  rw [hLHS, ← triangle_swap_canonical]
  apply Prefix.sum_congr_lt
  intro k hk
  rw [ofPoly_coeff]
  have hSplit : z - c = (z - c') + (c' - c) := by ring1
  rw [hSplit, binom_expand_canonical (z - c') (c' - c) k, Prefix.mul_sum_left]
  apply Prefix.sum_congr_lt
  intro m hm
  have hAdd : m + (k - m) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ hm)
  rw [hAdd]
  generalize (z - c') ^ m = zm
  generalize (c' - c) ^ (k - m) = dkm
  ring1

end RatAnalyticElement

end

end Purelib.Calculus.Analytic

