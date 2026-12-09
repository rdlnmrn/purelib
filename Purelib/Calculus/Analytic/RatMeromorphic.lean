module

public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Calculus.Analytic.Majorant
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact Gaussian-rational meromorphic function elements (`RatMeromorphicElement`)

Tier 1b of the constructive analytic-continuation stack: certified meromorphic elements
`(z - c)^{-poleOrder} * regular(z)` with exact `ℚ(i)` Laurent coefficients and residues
(`laurentCoeff : Int → Canonical`, `residue : Canonical`).

Provides exact literal `=` Laurent and residue algebra (`ofAnalytic`, `simplePole`,
`shiftPole`, `trimPole`, `translateCenter`, `neg`, `scale`, `add`, `sub`, `mul`, `deriv`,
`inv`, `div`, `shiftByFunctionalEq`), including literal `=` proofs that the residue of any
derivative is `0` (`residue_deriv_eq_zero`) and the exact arbitrary-order functional-equation
residue formula (`residue_shiftByFunctionalEq`)—with zero `ComplexVal` or ε-approximation imports.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.RatAnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

set_option genInjectivity false in
/-- An exact Gaussian-rational meromorphic element on the punctured disk
`0 < |z - regular.center| < regular.radius`, representing `(z - c)^{-poleOrder} * regular(z)`. -/
structure RatMeromorphicElement where
  /-- Upper bound `p` on the pole order at `regular.center`. -/
  poleOrder : Nat
  /-- Underlying exact `ℚ(i)` analytic element `g(z)` on `D(c, R)`. -/
  regular : RatAnalyticElement

namespace RatMeromorphicElement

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

/-- Center of a `RatMeromorphicElement`. -/
@[expose] def center (M : RatMeromorphicElement) : Canonical := M.regular.center

/-- Convergence radius of the regular part of `M`. -/
@[expose] def radius (M : RatMeromorphicElement) : Rational := M.regular.radius

/-- Positivity of `M.radius`. -/
theorem radius_pos (M : RatMeromorphicElement) : 0 < M.radius := M.regular.radius_pos

/-- Exact `n`-th Laurent coefficient `c_n ∈ ℚ(i)` (`n : Int`) in `∑ c_n (z - c)^n`. -/
@[expose] def laurentCoeff (M : RatMeromorphicElement) : Int → Canonical
  | Int.ofNat m => M.regular.coeff (m + M.poleOrder)
  | Int.negSucc j => if j < M.poleOrder then M.regular.coeff (M.poleOrder - 1 - j) else 0

/-- Exact Gaussian-rational residue `Res_{z = c} M(z) = c_{-1} ∈ ℚ(i)`. -/
@[expose] def residue (M : RatMeromorphicElement) : Canonical :=
  if M.poleOrder = 0 then 0 else M.regular.coeff (M.poleOrder - 1)

/-- `M.residue` equals `M.laurentCoeff (-1)` literally in `ℚ(i)`. -/
theorem residue_eq_laurentCoeff (M : RatMeromorphicElement) :
    M.residue = M.laurentCoeff (-1) := by
  unfold residue laurentCoeff
  cases hp : M.poleOrder with
  | zero =>
      rw [ite_eq_left rfl]
      change (0 : Canonical) = if 0 < 0 then M.regular.coeff (0 - 1 - 0) else 0
      rw [ite_eq_right (Nat.not_lt_zero 0)]
  | succ p =>
      rw [ite_eq_right (Nat.succ_ne_zero p)]
      change M.regular.coeff (p + 1 - 1) = if 0 < p + 1 then M.regular.coeff (p + 1 - 1 - 0) else 0
      rw [ite_eq_left (Nat.zero_lt_succ p), Nat.sub_zero]

/-- Exact Laurent equivalence: same center and literally equal `ℚ(i)` Laurent coefficients
for every `n : Int`. -/
@[expose] def LaurentEq (M1 M2 : RatMeromorphicElement) : Prop :=
  M1.center = M2.center ∧ ∀ n : Int, M1.laurentCoeff n = M2.laurentCoeff n

/-- Reflexivity of `LaurentEq`. -/
theorem laurentEq_refl (M : RatMeromorphicElement) : LaurentEq M M :=
  ⟨rfl, fun _ => rfl⟩

/-- Symmetry of `LaurentEq`. -/
theorem laurentEq_symm {M1 M2 : RatMeromorphicElement} (h : LaurentEq M1 M2) : LaurentEq M2 M1 :=
  ⟨h.1.symm, fun n => (h.2 n).symm⟩

/-- Transitivity of `LaurentEq`. -/
theorem laurentEq_trans {M1 M2 M3 : RatMeromorphicElement}
    (h12 : LaurentEq M1 M2) (h23 : LaurentEq M2 M3) : LaurentEq M1 M3 :=
  ⟨h12.1.trans h23.1, fun n => (h12.2 n).trans (h23.2 n)⟩

/-- `LaurentEq` implies literal equality of residues in `ℚ(i)`. -/
theorem residue_congr {M1 M2 : RatMeromorphicElement} (h : LaurentEq M1 M2) :
    M1.residue = M2.residue := by
  rw [residue_eq_laurentCoeff, residue_eq_laurentCoeff]
  exact h.2 (-1)

/-- Exact `n`-term Gaussian-rational partial evaluation `(z - c)^{-p} * partialSumG regular z n`
on the punctured disk `z ≠ M.center`. -/
@[expose] def evalPartialG (M : RatMeromorphicElement) (z : Canonical) (n : Nat) : Canonical :=
  ((z - M.center)⁻¹) ^ M.poleOrder * M.regular.partialSumG z n

-- ============================================================================
-- Exact constructors and pole normalization
-- ============================================================================

/-- Embed any `RatAnalyticElement` as a pole-free `RatMeromorphicElement` (`poleOrder = 0`). -/
def ofAnalytic (E : RatAnalyticElement) : RatMeromorphicElement := ⟨0, E⟩

/-- Center of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_center (E : RatAnalyticElement) : (ofAnalytic E).center = E.center := by rfl

/-- Radius of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_radius (E : RatAnalyticElement) : (ofAnalytic E).radius = E.radius := by rfl

/-- Pole order of `ofAnalytic` is `0`. -/
@[simp] theorem ofAnalytic_poleOrder (E : RatAnalyticElement) : (ofAnalytic E).poleOrder = 0 := by rfl

/-- Regular part of `ofAnalytic`. -/
@[simp] theorem ofAnalytic_regular (E : RatAnalyticElement) : (ofAnalytic E).regular = E := by rfl

/-- Every analytic element has exact residue `0`. -/
theorem residue_ofAnalytic (E : RatAnalyticElement) : (ofAnalytic E).residue = 0 := by
  unfold residue ofAnalytic
  exact ite_eq_left rfl

/-- Simple pole `res / (z - c)` on `0 < |z - c| < R` with exact `ℚ(i)` residue `res`. -/
def simplePole (c : Canonical) (R : Rational) (hR : 0 < R) (res : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq res ≤ B ^ 2) : RatMeromorphicElement :=
  ⟨1, RatAnalyticElement.const c R hR res B hB0 hB⟩

/-- Center of `simplePole`. -/
@[simp] theorem simplePole_center (c : Canonical) (R : Rational) (hR : 0 < R) (res : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq res ≤ B ^ 2) :
    (simplePole c R hR res B hB0 hB).center = c :=
  const_center c R hR res B hB0 hB

/-- Radius of `simplePole`. -/
@[simp] theorem simplePole_radius (c : Canonical) (R : Rational) (hR : 0 < R) (res : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq res ≤ B ^ 2) :
    (simplePole c R hR res B hB0 hB).radius = R :=
  const_radius c R hR res B hB0 hB

/-- Pole order of `simplePole` is `1`. -/
@[simp] theorem simplePole_poleOrder (c : Canonical) (R : Rational) (hR : 0 < R) (res : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq res ≤ B ^ 2) :
    (simplePole c R hR res B hB0 hB).poleOrder = 1 := by rfl

/-- Regular part of `simplePole`. -/
@[simp] theorem simplePole_regular (c : Canonical) (R : Rational) (hR : 0 < R) (res : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq res ≤ B ^ 2) :
    (simplePole c R hR res B hB0 hB).regular = RatAnalyticElement.const c R hR res B hB0 hB := by rfl

/-- Exact residue of `simplePole c R hR res` is literally `res`. -/
theorem residue_simplePole (c : Canonical) (R : Rational) (hR : 0 < R) (res : Canonical)
    (B : Rational) (hB0 : 0 ≤ B) (hB : normSq res ≤ B ^ 2) :
    (simplePole c R hR res B hB0 hB).residue = res := by
  unfold residue simplePole
  rw [ite_eq_right (Nat.succ_ne_zero 0)]
  exact const_coeff_zero c R hR res B hB0 hB

/-- Raise the pole-order bound by `k` while multiplying the regular part by `(z - c)^k`. -/
def shiftPole (M : RatMeromorphicElement) (k : Nat) : RatMeromorphicElement :=
  ⟨M.poleOrder + k, mulPowShift M.regular k⟩

/-- Center of `shiftPole`. -/
@[simp] theorem shiftPole_center (M : RatMeromorphicElement) (k : Nat) :
    (shiftPole M k).center = M.center :=
  mulPowShift_center M.regular k

/-- Radius of `shiftPole`. -/
@[simp] theorem shiftPole_radius (M : RatMeromorphicElement) (k : Nat) :
    (shiftPole M k).radius = M.radius :=
  mulPowShift_radius M.regular k

/-- Pole order of `shiftPole`. -/
@[simp] theorem shiftPole_poleOrder (M : RatMeromorphicElement) (k : Nat) :
    (shiftPole M k).poleOrder = M.poleOrder + k := by rfl

/-- Regular part of `shiftPole`. -/
@[simp] theorem shiftPole_regular (M : RatMeromorphicElement) (k : Nat) :
    (shiftPole M k).regular = mulPowShift M.regular k := by rfl

/-- `shiftPole` preserves every Laurent coefficient literally in `ℚ(i)`. -/
theorem laurentEq_shiftPole (M : RatMeromorphicElement) (k : Nat) :
    LaurentEq (shiftPole M k) M := by
  refine ⟨shiftPole_center M k, ?_⟩
  intro n
  cases n with
  | ofNat m =>
      unfold laurentCoeff shiftPole
      dsimp only
      rw [mulPowShift_coeff, ite_eq_right (by omega0),
        show m + (M.poleOrder + k) - k = m + M.poleOrder by omega0]
  | negSucc j =>
      unfold laurentCoeff shiftPole
      dsimp only
      cases Nat.lt_or_ge j (M.poleOrder + k) with
      | inl h1 =>
          rw [ite_eq_left h1, mulPowShift_coeff]
          cases Nat.lt_or_ge j M.poleOrder with
          | inl h2 =>
              rw [ite_eq_right (by omega0), ite_eq_left h2,
                show M.poleOrder + k - 1 - j - k = M.poleOrder - 1 - j by omega0]
          | inr h2 =>
              rw [ite_eq_left (by omega0), ite_eq_right (Nat.not_lt_of_ge h2)]
      | inr h1 =>
          rw [ite_eq_right (Nat.not_lt_of_ge h1), ite_eq_right (by omega0)]

/-- Cancel a removable factor `(z - c)` when `M.poleOrder > 0` and `M.regular.coeff 0 = 0`. -/
def trimPole (M : RatMeromorphicElement) (_hPos : 0 < M.poleOrder)
    (_hZero : M.regular.coeff 0 = 0) : RatMeromorphicElement :=
  ⟨M.poleOrder - 1, divPowShift M.regular 1⟩

/-- `trimPole` preserves every Laurent coefficient literally in `ℚ(i)`. -/
theorem laurentEq_trimPole (M : RatMeromorphicElement) (hPos : 0 < M.poleOrder)
    (hZero : M.regular.coeff 0 = 0) :
    LaurentEq (trimPole M hPos hZero) M := by
  refine ⟨divPowShift_center M.regular 1, ?_⟩
  intro n
  cases n with
  | ofNat m =>
      unfold laurentCoeff trimPole
      dsimp only
      rw [divPowShift_coeff, show m + (M.poleOrder - 1) + 1 = m + M.poleOrder by omega0]
  | negSucc j =>
      unfold laurentCoeff trimPole
      dsimp only
      cases Nat.lt_or_ge j (M.poleOrder - 1) with
      | inl h1 =>
          rw [ite_eq_left h1, ite_eq_left (by omega0), divPowShift_coeff,
            show M.poleOrder - 1 - 1 - j + 1 = M.poleOrder - 1 - j by omega0]
      | inr h1 =>
          rw [ite_eq_right (Nat.not_lt_of_ge h1)]
          cases Nat.lt_or_ge j M.poleOrder with
          | inl h2 =>
              rw [ite_eq_left h2, show M.poleOrder - 1 - j = 0 by omega0]
              exact hZero.symm
          | inr h2 =>
              rw [ite_eq_right (Nat.not_lt_of_ge h2)]

/-- Translate the center of `M` from `c` to `c - a`, representing `z ↦ M(z + a)`. -/
def translateCenter (M : RatMeromorphicElement) (a : Canonical) : RatMeromorphicElement :=
  ⟨M.poleOrder, RatAnalyticElement.translateCenter M.regular a⟩

/-- Center of `translateCenter`. -/
@[simp] theorem translateCenter_center (M : RatMeromorphicElement) (a : Canonical) :
    (translateCenter M a).center = M.center - a :=
  RatAnalyticElement.translateCenter_center M.regular a

/-- Radius of `translateCenter`. -/
@[simp] theorem translateCenter_radius (M : RatMeromorphicElement) (a : Canonical) :
    (translateCenter M a).radius = M.radius :=
  RatAnalyticElement.translateCenter_radius M.regular a

/-- Pole order of `translateCenter`. -/
@[simp] theorem translateCenter_poleOrder (M : RatMeromorphicElement) (a : Canonical) :
    (translateCenter M a).poleOrder = M.poleOrder := by rfl

/-- Regular part of `translateCenter`. -/
@[simp] theorem translateCenter_regular (M : RatMeromorphicElement) (a : Canonical) :
    (translateCenter M a).regular = RatAnalyticElement.translateCenter M.regular a := by rfl

/-- Translation preserves the exact Gaussian-rational residue literally. -/
theorem residue_translateCenter (M : RatMeromorphicElement) (a : Canonical) :
    (translateCenter M a).residue = M.residue := by
  unfold residue translateCenter
  cases hp : M.poleOrder with
  | zero => rw [ite_eq_left rfl, ite_eq_left rfl]
  | succ p => rw [ite_eq_right (Nat.succ_ne_zero p), ite_eq_right (Nat.succ_ne_zero p), translateCenter_coeff]

-- ============================================================================
-- Exact field, differential, and functional-equation closure in ℚ(i)
-- ============================================================================

/-- Exact negation `-M`. -/
def neg (M : RatMeromorphicElement) : RatMeromorphicElement :=
  ⟨M.poleOrder, RatAnalyticElement.neg M.regular⟩

/-- Center of `neg`. -/
@[simp] theorem neg_center (M : RatMeromorphicElement) : (neg M).center = M.center :=
  RatAnalyticElement.neg_center M.regular

/-- Exact scaling `q * M` by `q ∈ ℚ(i)`. -/
def scale (q : Canonical) (M : RatMeromorphicElement) : RatMeromorphicElement :=
  ⟨M.poleOrder, RatAnalyticElement.scale q M.regular⟩

/-- Exact addition `M1 + M2` of two co-centered `RatMeromorphicElement`s. -/
def add (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center) : RatMeromorphicElement :=
  ⟨M1.poleOrder + M2.poleOrder,
    RatAnalyticElement.add (mulPowShift M1.regular M2.poleOrder)
      (mulPowShift M2.regular M1.poleOrder)
      ((mulPowShift_center _ _).trans (hC.trans (mulPowShift_center _ _).symm))⟩

/-- Exact subtraction `M1 - M2`. -/
def sub (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center) : RatMeromorphicElement :=
  add M1 (neg M2) (hC.trans (neg_center M2).symm)

/-- Exact product `M1 * M2` on any strictly shrunk radius `0 < R' < min R1 R2`. -/
def mul (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    RatMeromorphicElement :=
  ⟨M1.poleOrder + M2.poleOrder, RatAnalyticElement.mul M1.regular M2.regular hC R' hR'0 h1 h2⟩

/-- Center of `mul`. -/
@[simp] theorem mul_center (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).center = M1.center :=
  RatAnalyticElement.mul_center M1.regular M2.regular hC R' hR'0 h1 h2

/-- Radius of `mul`. -/
@[simp] theorem mul_radius (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).radius = R' :=
  RatAnalyticElement.mul_radius M1.regular M2.regular hC R' hR'0 h1 h2

/-- Pole order of `mul`. -/
@[simp] theorem mul_poleOrder (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).poleOrder = M1.poleOrder + M2.poleOrder := by rfl

/-- Regular part of `mul`. -/
@[simp] theorem mul_regular (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius) (h2 : R' < M2.radius) :
    (mul M1 M2 hC R' hR'0 h1 h2).regular = RatAnalyticElement.mul M1.regular M2.regular hC R' hR'0 h1 h2 := by rfl

/-- Exact derivative `M'(z) = (z - c)^{-(p + 1)} * ((z - c) g'(z) - p * g(z))` on any `0 < R' < M.radius`. -/
def deriv (M : RatMeromorphicElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < M.radius) :
    RatMeromorphicElement :=
  ⟨M.poleOrder + 1,
    RatAnalyticElement.sub
      (mulPowShift (RatAnalyticElement.deriv M.regular R' hR'0 hR'Lt) 1)
      (RatAnalyticElement.scale (⟨(M.poleOrder : Rational), 0⟩ : Canonical) M.regular)
      ((mulPowShift_center _ 1).trans ((deriv_center _ _ _ _).trans (scale_center _ _).symm))⟩

/-- **Exact Rational Residue of a Derivative**: the residue of `M.deriv` is literally `0 ∈ ℚ(i)`. -/
theorem residue_deriv_eq_zero (M : RatMeromorphicElement)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < M.radius) :
    (deriv M R' hR'0 hR'Lt).residue = 0 := by
  unfold residue deriv
  rw [ite_eq_right (Nat.succ_ne_zero M.poleOrder), Nat.add_sub_cancel, sub_coeff,
    mulPowShift_coeff, scale_coeff]
  cases hp : M.poleOrder with
  | zero =>
      rw [ite_eq_left (Nat.zero_lt_one), Nat.cast_zero]
      change (0 : Canonical) + -(0 * M.regular.coeff 0) = 0
      ring1
  | succ p =>
      have hNotLt : ¬ (p + 1 < 1) := by omega0
      rw [ite_eq_right hNotLt, Nat.add_sub_cancel]
      have hD := RatAnalyticElement.deriv_coeff M.regular R' hR'0 hR'Lt p
      rw [hD]; ring1

/-- Exact multiplicative inverse `1 / M` when `M.regular` vanishes to exact order `v` and
`δ² ≤ normSq (M.regular.coeff v)`. -/
def inv (M : RatMeromorphicElement) (v : Nat)
    (_hZero : ∀ k : Nat, k < v → M.regular.coeff k = 0)
    (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (M.regular.coeff v)) :
    RatMeromorphicElement :=
  let h := divPowShift M.regular v
  have hGe0 : δ ^ 2 ≤ normSq (h.coeff 0) := by
    rw [divPowShift_coeff, Nat.zero_add]; exact hGe
  ⟨v, mulPowShift (RatAnalyticElement.inv h δ hδ hGe0) M.poleOrder⟩

/-- Center of `inv`. -/
@[simp] theorem inv_center (M : RatMeromorphicElement) (v : Nat)
    (hZero : ∀ k : Nat, k < v → M.regular.coeff k = 0)
    (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (M.regular.coeff v)) :
    (inv M v hZero δ hδ hGe).center = M.center := by
  unfold center inv
  rw [mulPowShift_center, RatAnalyticElement.inv_center, divPowShift_center]

/-- Radius of `inv` is at most `M.radius`. -/
theorem inv_radius_le (M : RatMeromorphicElement) (v : Nat)
    (hZero : ∀ k : Nat, k < v → M.regular.coeff k = 0)
    (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (M.regular.coeff v)) :
    (inv M v hZero δ hδ hGe).radius ≤ M.radius := by
  unfold radius inv
  rw [mulPowShift_radius]
  exact (RatAnalyticElement.inv_radius_le (divPowShift M.regular v) δ hδ _).trans_eq
    (divPowShift_radius M.regular v)

/-- Exact quotient `M1 / M2`. -/
def div (M1 M2 : RatMeromorphicElement) (hC : M1.center = M2.center) (v : Nat)
    (hZero : ∀ k : Nat, k < v → M2.regular.coeff k = 0)
    (δ : Rational) (hδ : 0 < δ) (hGe : δ ^ 2 ≤ normSq (M2.regular.coeff v))
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < M1.radius)
    (h2 : R' < (M2.inv v hZero δ hδ hGe).radius) :
    RatMeromorphicElement :=
  mul M1 (M2.inv v hZero δ hδ hGe) (hC.trans (inv_center M2 v hZero δ hδ hGe).symm) R' hR'0 h1 h2

/-- **Exact Rational Functional-Equation Shift**: given `G` at `c` and `F` at `c + a`
(`G.center = F.center - a`), constructs the exact Gaussian-rational meromorphic element
`S(z) = G(z) * F(z + a)` centered at `c` with pole order `G.poleOrder + F.poleOrder`. -/
def shiftByFunctionalEq (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    RatMeromorphicElement :=
  mul G (F.translateCenter a) (hC.trans (translateCenter_center F a).symm) R' hR'0 hRG
    ((translateCenter_radius F a).symm ▸ hRF)

/-- Center of `shiftByFunctionalEq`. -/
@[simp] theorem shiftByFunctionalEq_center (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).center = G.center :=
  mul_center G (F.translateCenter a) (hC.trans (translateCenter_center F a).symm) R' hR'0 hRG _

/-- Radius of `shiftByFunctionalEq`. -/
@[simp] theorem shiftByFunctionalEq_radius (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).radius = R' :=
  mul_radius G (F.translateCenter a) (hC.trans (translateCenter_center F a).symm) R' hR'0 hRG _

/-- Pole order of `shiftByFunctionalEq`. -/
@[simp] theorem shiftByFunctionalEq_poleOrder (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).poleOrder = G.poleOrder + F.poleOrder := by rfl

/-- Regular Taylor coefficients of `shiftByFunctionalEq a G F`. -/
theorem shiftByFunctionalEq_regular_coeff (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius) (n : Nat) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).regular.coeff n =
      Prefix.sum (fun j => G.regular.coeff j * F.regular.coeff (n - j)) (n + 1) := by
  unfold shiftByFunctionalEq
  rw [mul_regular]
  have hM := RatAnalyticElement.mul_coeff G.regular (F.translateCenter a).regular
    (hC.trans (translateCenter_center F a).symm) R' hR'0 hRG
    ((RatAnalyticElement.translateCenter_radius F.regular a).symm ▸ hRF) n
  rw [hM, translateCenter_regular]
  apply Prefix.sum_congr_lt
  intro j _
  rw [RatAnalyticElement.translateCenter_coeff]

/-- **Exact Arbitrary-Order Functional-Equation Residue Formula** (literal `=` in `ℚ(i)`):
whenever `G.poleOrder + F.poleOrder = n + 1`, the residue of `shiftByFunctionalEq a G F`
is literally `∑_{j ≤ n} G.regular.coeff j * F.regular.coeff (n - j) ∈ ℚ(i)`. -/
theorem residue_shiftByFunctionalEq (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius)
    {n : Nat} (hP : G.poleOrder + F.poleOrder = n + 1) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).residue =
      Prefix.sum (fun j => G.regular.coeff j * F.regular.coeff (n - j)) (n + 1) := by
  unfold residue
  rw [shiftByFunctionalEq_poleOrder, hP, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  exact shiftByFunctionalEq_regular_coeff a G F hC R' hR'0 hRG hRF n

/-- **Exact Simple-Pole Functional-Equation Residue Corollary** (literal `=` in `ℚ(i)`):
when `G.poleOrder = 1` and `F.poleOrder = 0`, the residue of `G(z) * F(z + a)` is literally
`G.regular.coeff 0 * F.regular.coeff 0`. -/
theorem residue_shiftByFunctionalEq_simple (a : Canonical) (G F : RatMeromorphicElement)
    (hC : G.center = F.center - a)
    (R' : Rational) (hR'0 : 0 < R') (hRG : R' < G.radius) (hRF : R' < F.radius)
    (hGP : G.poleOrder = 1) (hFP : F.poleOrder = 0) :
    (shiftByFunctionalEq a G F hC R' hR'0 hRG hRF).residue =
      G.regular.coeff 0 * F.regular.coeff 0 := by
  rw [residue_shiftByFunctionalEq a G F hC R' hR'0 hRG hRF (n := 0) (by omega0),
    Prefix.sum_succ, Prefix.sum_zero, Nat.sub_zero]
  ring1

end RatMeromorphicElement

end

end Purelib.Calculus.Analytic
