module

public import Purelib.Calculus.Analytic.ComplexVal.Reading
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Quotient-free sharp complex values over Gaussian rationals

Represents constructive complex numbers as finite-request Gaussian-rational
approximators satisfying the sharp squared-norm Cauchy modulus
`normSq (approx ε₁ - approx ε₂) ≤ (ε₁ + ε₂)²`, with exact rational-radius
modulus bounds (`NormLe`, `NormGe`), ring operations, certified inversion, and
finite-cutoff Cauchy sequence limits.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra.FiniteSum
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_zero normSq_one normSq_neg normSq_nonneg normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle
  (rat_le_of_sq_le_sq rat_le_of_forall_add_pos rat_le_sq_of_forall_add_pos
   normSq_add_le_sq normSq_sub_le_sq normSq_sub_ge_sq normSq_add_ge_sq
   normSq_mul_le_sq normSq_pow_le_sq normSq_inv_le_sq normSq_inv_sub_inv_le_sq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne two_halves)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

/-- A constructive complex scalar represented as a finite-request Gaussian-rational
approximator satisfying the sharp squared-norm Cauchy modulus. -/
structure ComplexVal where
  /-- Rational-tolerance Gaussian approximation. -/
  approx : (eps : Rational) → 0 < eps → Canonical
  /-- Sharp squared-norm Cauchy modulus across any two positive tolerances. -/
  cauchy : ∀ (e1 e2 : Rational) (h1 : 0 < e1) (h2 : 0 < e2),
    normSq (approx e1 h1 - approx e2 h2) ≤ (e1 + e2) ^ 2
  /-- A native CCL input retains its exact channel and finite reading schedule. -/
  source : ComplexVal.Source approx := .samples

namespace ComplexVal

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem half_pos {e : Rational} (he : 0 < e) : 0 < e / 2 :=
  Field.div_pos_direct he (by decide +kernel)

private theorem sq_mono {a b : Rational} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  Arithmetic.pow_le_pow_direct ha hab 2

private theorem rat_sq_le_of_forall_sub_pos {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ η : Rational, 0 < η → η ≤ b → (b - η) ^ 2 ≤ a) : b ^ 2 ≤ a := by
  by_cases hb0 : b = 0
  · rw [hb0]
    have h0 : (0 : Rational) ^ 2 = 0 := by ring1
    rwa [h0]
  · have hbPos : 0 < b := ⟨hb, fun hle => hb0 (Basic.le_antisymm b 0 hle hb)⟩
    apply rat_le_of_forall_add_pos
    intro δ hδ
    have hDenPos : 0 < 2 * b + 1 := by
      have h2b : 0 ≤ 2 * b := Arithmetic.mul_nonneg_direct (by decide +kernel) hb
      exact (by decide +kernel : (0 : Rational) < 0 + 1).trans_le
        (Arithmetic.add_le_add_direct h2b (Basic.le_refl 1))
    set η := min b (δ / (2 * b + 1))
    have hηPos : 0 < η := Basic.lt_min hbPos (Field.div_pos_direct hδ hDenPos)
    have hηLeB : η ≤ b := Basic.min_le_left _ _
    have hηLeD : η ≤ δ / (2 * b + 1) := Basic.min_le_right _ _
    have hMul : η * (2 * b) ≤ δ := by
      have h1 : η * (2 * b) ≤ η * (2 * b + 1) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (by
            have h01 : (0 : Rational) ≤ 1 := by decide +kernel
            have h2 := Arithmetic.add_le_add_direct (Basic.le_refl (2 * b)) h01
            rwa [_root_.add_zero] at h2)
          hηPos.le
      have h2 : η * (2 * b + 1) ≤ δ := by
        have h3 := Arithmetic.mul_le_mul_of_nonneg_right_direct hηLeD hDenPos.le
        rwa [div_mul_cancel_of_ne δ (2 * b + 1) hDenPos.ne'] at h3
      exact Basic.le_trans _ _ _ h1 h2
    have hSq := h η hηPos hηLeB
    have hExp : b ^ 2 = (b - η) ^ 2 + η * (2 * b) - η ^ 2 := by ring1
    have hNegSq : 0 ≤ η ^ 2 := Arithmetic.sq_nonneg_direct η
    have hLe1 : (b - η) ^ 2 + η * (2 * b) - η ^ 2 ≤ (b - η) ^ 2 + η * (2 * b) := by
      have h1 := Arithmetic.add_le_add_direct (Basic.le_refl ((b - η) ^ 2 + η * (2 * b) - η ^ 2)) hNegSq
      have hL : (b - η) ^ 2 + η * (2 * b) - η ^ 2 + 0 = (b - η) ^ 2 + η * (2 * b) - η ^ 2 := by ring1
      have hR : (b - η) ^ 2 + η * (2 * b) - η ^ 2 + η ^ 2 = (b - η) ^ 2 + η * (2 * b) := by ring1
      have h2 := Arithmetic.add_le_add_direct (Basic.le_refl ((b - η) ^ 2 + η * (2 * b) - η ^ 2)) hNegSq
      rw [_root_.add_zero] at h2
      rwa [hR] at h2
    rw [hExp]
    exact Basic.le_trans _ _ _ hLe1 (Arithmetic.add_le_add_direct hSq hMul)

/-- Tolerance equivalence of two constructive complex values (quotient-free). -/
@[expose] def Eqv (x y : ComplexVal) : Prop :=
  ∀ (e1 e2 : Rational) (h1 : 0 < e1) (h2 : 0 < e2),
    normSq (x.approx e1 h1 - y.approx e2 h2) ≤ (e1 + e2) ^ 2

/-- Sharp rational upper modulus bound: `|x| ≤ r` encoded purely algebraically via
`0 ≤ r` and `normSq (x.approx ε) ≤ (r + ε)²` for every `ε > 0`. -/
@[expose] def NormLe (x : ComplexVal) (r : Rational) : Prop :=
  0 ≤ r ∧ ∀ (e : Rational) (he : 0 < e), normSq (x.approx e he) ≤ (r + e) ^ 2

/-- Sharp rational lower modulus bound: `r ≤ |x|` encoded purely algebraically via
`0 ≤ r` and `(r - ε)² ≤ normSq (x.approx ε)` for every `0 < ε ≤ r`. -/
@[expose] def NormGe (x : ComplexVal) (r : Rational) : Prop :=
  0 ≤ r ∧ ∀ (e : Rational) (he : 0 < e), e ≤ r → (r - e) ^ 2 ≤ normSq (x.approx e he)

/-- Reflexivity of complex value equivalence. -/
theorem eqv_refl (x : ComplexVal) : Eqv x x :=
  x.cauchy

/-- Symmetry of complex value equivalence. -/
theorem eqv_symm {x y : ComplexVal} (h : Eqv x y) : Eqv y x := by
  intro e1 e2 h1 h2
  have hNeg : y.approx e1 h1 - x.approx e2 h2 = -(x.approx e2 h2 - y.approx e1 h1) := by ring1
  rw [hNeg, normSq_neg]
  have hComm : e1 + e2 = e2 + e1 := by ring1
  rw [hComm]
  exact h e2 e1 h2 h1

/-- Transitivity of complex value equivalence. -/
theorem eqv_trans {x y z : ComplexVal} (hxy : Eqv x y) (hyz : Eqv y z) : Eqv x z := by
  intro e1 e2 h1 h2
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg h1.le h2.le)
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  have hSplit : x.approx e1 h1 - z.approx e2 h2 =
      (x.approx e1 h1 - y.approx (η / 2) hη2) + (y.approx (η / 2) hη2 - z.approx e2 h2) := by ring1
  rw [hSplit]
  have hTri := normSq_add_le_sq (rat_add_nonneg h1.le hη2.le) (rat_add_nonneg hη2.le h2.le)
    (hxy e1 (η / 2) h1 hη2) (hyz (η / 2) e2 hη2 h2)
  have hEq : e1 + η / 2 + (η / 2 + e2) = e1 + e2 + η := by
    calc e1 + η / 2 + (η / 2 + e2) = e1 + e2 + (η / 2 + η / 2) := by ring1
      _ = e1 + e2 + η := by rw [two_halves η]
  rwa [hEq] at hTri

/-- Universal criterion for `Eqv`: if approximations of `x` and `y` at arbitrarily small
tolerances agree to arbitrarily small squared-norm error, then `Eqv x y`. -/
theorem eqv_of_approx_close {x y : ComplexVal}
    (hClose : ∀ δ : Rational, 0 < δ →
      ∃ (e1 e2 : Rational) (h1 : 0 < e1) (h2 : 0 < e2),
        e1 ≤ δ ∧ e2 ≤ δ ∧ normSq (x.approx e1 h1 - y.approx e2 h2) ≤ δ ^ 2) :
    Eqv x y := by
  intro a b ha hb
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg ha.le hb.le)
  intro η hη
  have hδPos : 0 < η / 3 := Field.div_pos_direct hη (by decide +kernel)
  rcases hClose (η / 3) hδPos with ⟨e1, e2, h1, h2, he1, he2, hDiff⟩
  have hSplit : x.approx a ha - y.approx b hb =
      (x.approx a ha - x.approx e1 h1) +
        ((x.approx e1 h1 - y.approx e2 h2) + (y.approx e2 h2 - y.approx b hb)) := by ring1
  rw [hSplit]
  have hRight := normSq_add_le_sq hδPos.le (rat_add_nonneg h2.le hb.le) hDiff (y.cauchy e2 b h2 hb)
  have hAll := normSq_add_le_sq (rat_add_nonneg ha.le h1.le)
    (rat_add_nonneg hδPos.le (rat_add_nonneg h2.le hb.le)) (x.cauchy a e1 ha h1) hRight
  have hSumLe : a + e1 + (η / 3 + (e2 + b)) ≤ a + b + η := by
    have h3 : η / 3 + η / 3 + η / 3 = η := by
      have h3Ne : (3 : Rational) ≠ 0 := by decide +kernel
      apply mul_right_cancel_of_ne h3Ne
      calc (η / 3 + η / 3 + η / 3) * 3 = η / 3 * 3 + η / 3 * 3 + η / 3 * 3 := by ring1
        _ = η + η + η := by rw [div_mul_cancel_of_ne η 3 h3Ne]
        _ = η * 3 := by ring1
    have h12 : e1 + e2 ≤ η / 3 + η / 3 := Arithmetic.add_le_add_direct he1 he2
    have hL : a + e1 + (η / 3 + (e2 + b)) = a + b + (e1 + e2) + η / 3 := by ring1
    have hR : a + b + η = a + b + (η / 3 + η / 3) + η / 3 := by
      calc a + b + η = a + b + (η / 3 + η / 3 + η / 3) := by rw [h3]
        _ = a + b + (η / 3 + η / 3) + η / 3 := by ring1
    rw [hL, hR]
    exact Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl (a + b)) h12) (Basic.le_refl (η / 3))
  exact Basic.le_trans _ _ _ hAll
    (sq_mono (rat_add_nonneg (rat_add_nonneg ha.le h1.le)
      (rat_add_nonneg hδPos.le (rat_add_nonneg h2.le hb.le))) hSumLe)

/-- Equivalent complex values satisfy the same upper modulus bounds. -/
theorem normLe_of_eqv {x y : ComplexVal} {r : Rational} (hEqv : Eqv x y) (hx : NormLe x r) :
    NormLe y r := by
  refine ⟨hx.1, ?_⟩
  intro e he
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg hx.1 he.le)
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  have hSplit : y.approx e he = x.approx (η / 2) hη2 + (y.approx e he - x.approx (η / 2) hη2) := by
    ring1
  rw [hSplit]
  have hTri := normSq_add_le_sq (rat_add_nonneg hx.1 hη2.le) (rat_add_nonneg he.le hη2.le)
    (hx.2 (η / 2) hη2) ((eqv_symm hEqv) e (η / 2) he hη2)
  have hEq : r + η / 2 + (e + η / 2) = r + e + η := by
    calc r + η / 2 + (e + η / 2) = r + e + (η / 2 + η / 2) := by ring1
      _ = r + e + η := by rw [two_halves η]
  rwa [hEq] at hTri

/-- Equivalent complex values satisfy the same lower modulus bounds. -/
theorem normGe_of_eqv {x y : ComplexVal} {r : Rational} (hEqv : Eqv x y) (hx : NormGe x r) :
    NormGe y r := by
  refine ⟨hx.1, ?_⟩
  intro e he her
  have hDiffNonneg : 0 ≤ r - e := Arithmetic.sub_nonneg_direct her
  apply rat_sq_le_of_forall_sub_pos (normSq_nonneg (y.approx e he)) hDiffNonneg
  intro η hη hηLe
  have hη2 : 0 < η / 2 := half_pos hη
  have hη2Le : η / 2 ≤ r := by
    have hHalfLe : η / 2 ≤ η := by
      have h1 : η / 2 + 0 ≤ η / 2 + η / 2 :=
        Arithmetic.add_le_add_direct (Basic.le_refl (η / 2)) hη2.le
      rw [_root_.add_zero, two_halves] at h1
      exact h1
    have hR : r - e ≤ r := by
      have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (r - e)) he.le
      rw [_root_.add_zero] at h1
      have h2 : r - e + e = r := by ring1
      rwa [h2] at h1
    exact Basic.le_trans _ _ _ (Basic.le_trans _ _ _ hHalfLe hηLe) hR
  have hSplit : y.approx e he = x.approx (η / 2) hη2 - (x.approx (η / 2) hη2 - y.approx e he) := by
    ring1
  rw [hSplit]
  have hBoundLe : η / 2 + e ≤ r - η / 2 := by
    have h1 := Arithmetic.add_le_add_direct hηLe (Basic.le_refl (e - η / 2))
    have hL : η + (e - η / 2) = η / 2 + e := by
      calc η + (e - η / 2) = (η / 2 + η / 2) + (e - η / 2) := by rw [two_halves η]
        _ = η / 2 + e := by ring1
    have hR : r - e + (e - η / 2) = r - η / 2 := by ring1
    rwa [hL, hR] at h1
  have hRev := normSq_sub_ge_sq (rat_add_nonneg hη2.le he.le) hBoundLe
    (hx.2 (η / 2) hη2 hη2Le) (hEqv (η / 2) e hη2 he)
  have hEq : r - η / 2 - (η / 2 + e) = r - e - η := by
    calc r - η / 2 - (η / 2 + e) = r - e - (η / 2 + η / 2) := by ring1
      _ = r - e - η := by rw [two_halves η]
  rwa [hEq] at hRev

/-- Monotonicity of upper modulus bounds. -/
theorem normLe_mono {x : ComplexVal} {r1 r2 : Rational} (hx : NormLe x r1) (hLe : r1 ≤ r2) :
    NormLe x r2 := by
  refine ⟨Basic.le_trans 0 r1 r2 hx.1 hLe, ?_⟩
  intro e he
  exact Basic.le_trans _ _ _ (hx.2 e he)
    (sq_mono (rat_add_nonneg hx.1 he.le) (Arithmetic.add_le_add_direct hLe (Basic.le_refl e)))

/-- Monotonicity of lower modulus bounds. -/
theorem normGe_mono {x : ComplexVal} {r1 r2 : Rational} (hr1 : 0 ≤ r1) (hLe : r1 ≤ r2)
    (hx : NormGe x r2) : NormGe x r1 := by
  refine ⟨hr1, ?_⟩
  intro e he her1
  have her2 : e ≤ r2 := Basic.le_trans e r1 r2 her1 hLe
  have hSubLe : r1 - e ≤ r2 - e := Arithmetic.add_le_add_direct hLe (Basic.le_refl (-e))
  exact Basic.le_trans _ _ _ (sq_mono (Arithmetic.sub_nonneg_direct her1) hSubLe) (hx.2 e he her2)

/-- Order consistency of sharp modulus bounds: `NormGe x r1` and `NormLe x r2` imply `r1 ≤ r2`. -/
theorem le_of_normGe_normLe {x : ComplexVal} {r1 r2 : Rational}
    (hxGe : NormGe x r1) (hxLe : NormLe x r2) : r1 ≤ r2 := by
  apply rat_le_of_forall_add_pos
  intro η hη
  have he : 0 < η / 2 := half_pos hη
  cases Basic.le_total (η / 2) r1 with
  | inl hEr1 =>
      have hSq := Basic.le_trans _ _ _ (hxGe.2 (η / 2) he hEr1) (hxLe.2 (η / 2) he)
      have hLin := rat_le_of_sq_le_sq hSq (rat_add_nonneg hxLe.1 he.le)
      have hAdd := Arithmetic.add_le_add_right_direct hLin (η / 2)
      have hL : r1 - η / 2 + η / 2 = r1 := by ring1
      have hR : r2 + η / 2 + η / 2 = r2 + η := by
        calc r2 + η / 2 + η / 2 = r2 + (η / 2 + η / 2) := by ring1
          _ = r2 + η := by rw [two_halves η]
      rw [hL, hR] at hAdd
      exact hAdd
  | inr hR1e =>
      have h1 : r1 ≤ η := Basic.le_trans _ _ _ hR1e (by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (η / 2)) he.le
        rw [_root_.add_zero, two_halves] at h; exact h)
      have h2 := Arithmetic.add_le_add_direct hxLe.1 h1
      rwa [_root_.zero_add] at h2

/-- Limit-free squeeze for `NormLe`: if `NormLe x (r + η)` for every `η > 0`, then `NormLe x r`. -/
theorem normLe_of_forall_add {x : ComplexVal} {r : Rational} (hr : 0 ≤ r)
    (h : ∀ η : Rational, 0 < η → NormLe x (r + η)) : NormLe x r := by
  refine ⟨hr, ?_⟩
  intro e he
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg hr he.le)
  intro η hη
  have hEq : r + e + η = r + η + e := by ring1
  rw [hEq]
  exact (h η hη).2 e he

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed in
/-- Exact embedding of a Gaussian rational into `ComplexVal` with zero approximation error. -/
@[expose] def ofGaussian (q : Canonical) : ComplexVal where
  approx _ _ := q
  cauchy e1 e2 _ _ := by
    have hSub : q - q = 0 := by ring1
    rw [hSub, normSq_zero]
    exact Arithmetic.sq_nonneg_direct (e1 + e2)
  source := .cursor (Coherence.exact q) 0 fun e he => (cursorReading (Coherence.exact q) e he 0).property.symm

/-- Exact embedding of a rational scalar into `ComplexVal`. -/
@[expose] def ofRat (q : Rational) : ComplexVal :=
  ofGaussian ⟨q, 0⟩

/-- Additive identity `0 : ComplexVal`. -/
@[expose] def zero : ComplexVal :=
  ofGaussian 0

/-- Multiplicative identity `1 : ComplexVal`. -/
@[expose] def one : ComplexVal :=
  ofGaussian 1

/-- Upper modulus bound on an embedded Gaussian rational is exact squared-norm comparison. -/
theorem normLe_ofGaussian_iff (q : Canonical) {r : Rational} (hr : 0 ≤ r) :
    NormLe (ofGaussian q) r ↔ normSq q ≤ r ^ 2 := by
  constructor
  · intro h
    apply rat_le_sq_of_forall_add_pos hr
    intro η hη
    exact h.2 η hη
  · intro h
    refine ⟨hr, ?_⟩
    intro e he
    have hrLe : r ≤ r + e := by
      have h1 := Arithmetic.add_le_add_direct (Basic.le_refl r) he.le
      rwa [_root_.add_zero] at h1
    exact Basic.le_trans _ _ _ h (sq_mono hr hrLe)

/-- Lower modulus bound on an embedded Gaussian rational is exact squared-norm comparison. -/
theorem normGe_ofGaussian_iff (q : Canonical) {r : Rational} (hr : 0 ≤ r) :
    NormGe (ofGaussian q) r ↔ r ^ 2 ≤ normSq q := by
  constructor
  · intro h
    apply rat_sq_le_of_forall_sub_pos (normSq_nonneg q) hr
    intro η hη hηLe
    exact h.2 η hη hηLe
  · intro h
    refine ⟨hr, ?_⟩
    intro e he her
    have hSubLe : r - e ≤ r := by
      have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (r - e)) he.le
      rw [_root_.add_zero] at h1
      have h2 : r - e + e = r := by ring1
      rwa [h2] at h1
    exact Basic.le_trans _ _ _ (sq_mono (Arithmetic.sub_nonneg_direct her) hSubLe) h

/-- Equivalence of embedded Gaussian rationals is exact structural equality. -/
theorem eqv_ofGaussian_iff (p q : Canonical) : Eqv (ofGaussian p) (ofGaussian q) ↔ p = q := by
  constructor
  · intro h
    have h0 : normSq (p - q) ≤ 0 ^ 2 := by
      apply rat_le_sq_of_forall_add_pos (Basic.le_refl 0)
      intro η hη
      have hEq : 0 + η = η / 2 + η / 2 := by rw [_root_.zero_add, two_halves]
      rw [hEq]
      exact h (η / 2) (η / 2) (half_pos hη) (half_pos hη)
    have hSq0 : (0 : Rational) ^ 2 = 0 := by ring1
    rw [hSq0] at h0
    have hZero : normSq (p - q) = 0 := Basic.le_antisymm _ _ h0 (normSq_nonneg (p - q))
    have hDiff : p - q = 0 := Purelib.Data.Gaussian.Norm.Basic.normSq_eq_zero.mp hZero
    calc p = (p - q) + q := by ring1
      _ = 0 + q := by rw [hDiff]
      _ = q := by ring1
  · intro h; rw [h]; exact eqv_refl _

/-- Explicit positive rational upper bound `2 + normSq (x.approx 1)` on any `ComplexVal`. -/
def boundOf (x : ComplexVal) : Rational :=
  2 + normSq (x.approx 1 (by decide +kernel))

/-- `boundOf x` is at least `2`. -/
theorem boundOf_ge_two (x : ComplexVal) : 2 ≤ boundOf x := by
  unfold boundOf
  have h := Arithmetic.add_le_add_direct (Basic.le_refl (2 : Rational))
    (normSq_nonneg (x.approx 1 (by decide +kernel)))
  rwa [_root_.add_zero] at h

/-- Every `ComplexVal` is bounded in modulus by `boundOf x`. -/
theorem normLe_boundOf (x : ComplexVal) : NormLe x (boundOf x) := by
  have hBNonneg : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  refine ⟨hBNonneg, ?_⟩
  intro e he
  set u := x.approx 1 (by decide +kernel)
  have huBound : normSq u ≤ (1 + normSq u) ^ 2 := by
    have hNonneg : 0 ≤ 1 + normSq u + normSq u * normSq u :=
      rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg u))
        (Arithmetic.mul_nonneg_direct (normSq_nonneg u) (normSq_nonneg u))
    have hSub : (1 + normSq u) ^ 2 - normSq u = 1 + normSq u + normSq u * normSq u := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hSub.symm ▸ hNonneg)
  have hSplit : x.approx e he = u + (x.approx e he - u) := by ring1
  rw [hSplit]
  have h1u : 0 ≤ 1 + normSq u := rat_add_nonneg (by decide +kernel) (normSq_nonneg u)
  have hTri := normSq_add_le_sq h1u (rat_add_nonneg he.le (by decide +kernel))
    huBound (x.cauchy e 1 he (by decide +kernel))
  have hEq : 1 + normSq u + (e + 1) = boundOf x + e := by unfold boundOf; ring1
  rwa [hEq] at hTri

/-- Negation of a `ComplexVal`. -/
def neg (x : ComplexVal) : ComplexVal where
  approx e he := -(x.approx e he)
  cauchy e1 e2 h1 h2 := by
    have hEq : -x.approx e1 h1 - -x.approx e2 h2 = -(x.approx e1 h1 - x.approx e2 h2) := by ring1
    rw [hEq, normSq_neg]
    exact x.cauchy e1 e2 h1 h2

/-- Addition of two `ComplexVal`s. -/
def add (x y : ComplexVal) : ComplexVal where
  approx e he := x.approx (e / 2) (half_pos he) + y.approx (e / 2) (half_pos he)
  cauchy e1 e2 h1 h2 := by
    have hSplit :
        x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1) -
          (x.approx (e2 / 2) (half_pos h2) + y.approx (e2 / 2) (half_pos h2)) =
        (x.approx (e1 / 2) (half_pos h1) - x.approx (e2 / 2) (half_pos h2)) +
          (y.approx (e1 / 2) (half_pos h1) - y.approx (e2 / 2) (half_pos h2)) := by ring1
    rw [hSplit]
    have hTri := normSq_add_le_sq
      (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
      (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
      (x.cauchy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
      (y.cauchy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
    have hEq : e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = e1 + e2 := by
      calc e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = (e1 / 2 + e1 / 2) + (e2 / 2 + e2 / 2) := by ring1
        _ = e1 + e2 := by rw [two_halves e1, two_halves e2]
    rwa [hEq] at hTri

/-- Addition reads both operands at half the requested tolerance. -/
theorem add_approx (x y : ComplexVal) (e : Rational) (he : 0 < e) :
    (add x y).approx e he = x.approx (e / 2) (Field.div_pos_direct he (by decide)) +
      y.approx (e / 2) (Field.div_pos_direct he (by decide)) := (rfl)

/-- Subtraction of two `ComplexVal`s. -/
def sub (x y : ComplexVal) : ComplexVal where
  approx e he := x.approx (e / 2) (half_pos he) - y.approx (e / 2) (half_pos he)
  cauchy e1 e2 h1 h2 := by
    have hSplit :
        x.approx (e1 / 2) (half_pos h1) - y.approx (e1 / 2) (half_pos h1) -
          (x.approx (e2 / 2) (half_pos h2) - y.approx (e2 / 2) (half_pos h2)) =
        (x.approx (e1 / 2) (half_pos h1) - x.approx (e2 / 2) (half_pos h2)) -
          (y.approx (e1 / 2) (half_pos h1) - y.approx (e2 / 2) (half_pos h2)) := by ring1
    rw [hSplit]
    have hTri := normSq_sub_le_sq
      (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
      (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
      (x.cauchy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
      (y.cauchy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
    have hEq : e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = e1 + e2 := by
      calc e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = (e1 / 2 + e1 / 2) + (e2 / 2 + e2 / 2) := by ring1
        _ = e1 + e2 := by rw [two_halves e1, two_halves e2]
    rwa [hEq] at hTri

/-- Subtraction splits its requested tolerance equally between the two original readings. -/
theorem sub_approx (x y : ComplexVal) (e : Rational) (he : 0 < e) :
    (sub x y).approx e he = x.approx (e / 2) (Field.div_pos_direct he (by decide)) -
      y.approx (e / 2) (Field.div_pos_direct he (by decide)) := (rfl)

private theorem mul_denom_pos (x y : ComplexVal) : 0 < boundOf x + boundOf y + 2 := by
  have h1 : 0 < boundOf x := (by decide +kernel : (0 : Rational) < 2).trans_le (boundOf_ge_two x)
  have h2 : 0 < boundOf y := (by decide +kernel : (0 : Rational) < 2).trans_le (boundOf_ge_two y)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct h1 h2.le) (by decide +kernel)

private def mulStep (x y : ComplexVal) (e : Rational) : Rational :=
  min 1 (e / (boundOf x + boundOf y + 2))

private theorem mulStep_pos (x y : ComplexVal) {e : Rational} (he : 0 < e) :
    0 < mulStep x y e :=
  Basic.lt_min (by decide +kernel) (Field.div_pos_direct he (mul_denom_pos x y))

/-- Multiplication of two `ComplexVal`s with sharp squared-norm error propagation. -/
def mul (x y : ComplexVal) : ComplexVal where
  approx e he :=
    x.approx (mulStep x y e) (mulStep_pos x y he) *
      y.approx (mulStep x y e) (mulStep_pos x y he)
  cauchy e1 e2 h1 h2 := by
    set B := boundOf x + boundOf y + 2
    have hBPos : 0 < B := mul_denom_pos x y
    set η1 := mulStep x y e1
    set η2 := mulStep x y e2
    have hη1Pos : 0 < η1 := mulStep_pos x y h1
    have hη2Pos : 0 < η2 := mulStep_pos x y h2
    have hη1Le1 : η1 ≤ 1 := Basic.min_le_left _ _
    have hη2Le1 : η2 ≤ 1 := Basic.min_le_left _ _
    have hη1B : η1 * B ≤ e1 := by
      have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right 1 (e1 / B)) hBPos.le
      rwa [div_mul_cancel_of_ne e1 B hBPos.ne'] at h
    have hη2B : η2 * B ≤ e2 := by
      have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right 1 (e2 / B)) hBPos.le
      rwa [div_mul_cancel_of_ne e2 B hBPos.ne'] at h
    set u1 := x.approx η1 hη1Pos
    set v1 := y.approx η1 hη1Pos
    set u2 := x.approx η2 hη2Pos
    set v2 := y.approx η2 hη2Pos
    have hSplit : u1 * v1 - u2 * v2 = (u1 - u2) * v1 + u2 * (v1 - v2) := by ring1
    rw [hSplit]
    have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
    have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
    have hv1 : normSq v1 ≤ (boundOf y + 1) ^ 2 :=
      Basic.le_trans _ _ _ ((normLe_boundOf y).2 η1 hη1Pos)
        (sq_mono (rat_add_nonneg hBy hη1Pos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) hη1Le1))
    have hu2 : normSq u2 ≤ (boundOf x + 1) ^ 2 :=
      Basic.le_trans _ _ _ ((normLe_boundOf x).2 η2 hη2Pos)
        (sq_mono (rat_add_nonneg hBx hη2Pos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) hη2Le1))
    have hT1 := normSq_mul_le_sq (x.cauchy η1 η2 hη1Pos hη2Pos) hv1
    have hT2 := normSq_mul_le_sq hu2 (y.cauchy η1 η2 hη1Pos hη2Pos)
    have hηSum : 0 ≤ η1 + η2 := rat_add_nonneg hη1Pos.le hη2Pos.le
    have hBy1 : 0 ≤ boundOf y + 1 := rat_add_nonneg hBy (by decide +kernel)
    have hBx1 : 0 ≤ boundOf x + 1 := rat_add_nonneg hBx (by decide +kernel)
    have hTri := normSq_add_le_sq (Arithmetic.mul_nonneg_direct hηSum hBy1)
      (Arithmetic.mul_nonneg_direct hBx1 hηSum) hT1 hT2
    have hSumEq : (η1 + η2) * (boundOf y + 1) + (boundOf x + 1) * (η1 + η2) = η1 * B + η2 * B := by
      change (η1 + η2) * (boundOf y + 1) + (boundOf x + 1) * (η1 + η2) =
        η1 * (boundOf x + boundOf y + 2) + η2 * (boundOf x + boundOf y + 2)
      ring1
    rw [hSumEq] at hTri
    exact Basic.le_trans _ _ _ hTri
      (sq_mono (rat_add_nonneg (Arithmetic.mul_nonneg_direct hη1Pos.le hBPos.le)
        (Arithmetic.mul_nonneg_direct hη2Pos.le hBPos.le))
        (Arithmetic.add_le_add_direct hη1B hη2B))

/-- Key approximation error bound for multiplication at arbitrary tolerances with `e₁ ≤ 1`. -/
theorem normSq_mul_approx_sub (x y : ComplexVal) {δ e1 e2 : Rational}
    (hδ : 0 < δ) (h1 : 0 < e1) (h2 : 0 < e2) (he1 : e1 ≤ 1) :
    normSq ((mul x y).approx δ hδ - x.approx e1 h1 * y.approx e2 h2) ≤
      (δ + (boundOf y + 1) * e1 + (boundOf x + 1) * e2) ^ 2 := by
  set B := boundOf x + boundOf y + 2
  have hBPos : 0 < B := mul_denom_pos x y
  set η := mulStep x y δ
  have hηPos : 0 < η := mulStep_pos x y hδ
  have hηLe1 : η ≤ 1 := Basic.min_le_left _ _
  have hηB : η * B ≤ δ := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right 1 (δ / B)) hBPos.le
    rwa [div_mul_cancel_of_ne δ B hBPos.ne'] at h
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hBx1 : 0 ≤ boundOf x + 1 := rat_add_nonneg hBx (by decide +kernel)
  have hBy1 : 0 ≤ boundOf y + 1 := rat_add_nonneg hBy (by decide +kernel)
  change normSq (x.approx η hηPos * y.approx η hηPos - x.approx e1 h1 * y.approx e2 h2) ≤ _
  have hSplit : x.approx η hηPos * y.approx η hηPos - x.approx e1 h1 * y.approx e2 h2 =
      (x.approx η hηPos - x.approx e1 h1) * y.approx η hηPos +
        x.approx e1 h1 * (y.approx η hηPos - y.approx e2 h2) := by ring1
  rw [hSplit]
  have hyη : normSq (y.approx η hηPos) ≤ (boundOf y + 1) ^ 2 :=
    Basic.le_trans _ _ _ ((normLe_boundOf y).2 η hηPos)
      (sq_mono (rat_add_nonneg hBy hηPos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) hηLe1))
  have hx1 : normSq (x.approx e1 h1) ≤ (boundOf x + 1) ^ 2 :=
    Basic.le_trans _ _ _ ((normLe_boundOf x).2 e1 h1)
      (sq_mono (rat_add_nonneg hBx h1.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) he1))
  have hT1 := normSq_mul_le_sq (x.cauchy η e1 hηPos h1) hyη
  have hT2 := normSq_mul_le_sq hx1 (y.cauchy η e2 hηPos h2)
  have hTri := normSq_add_le_sq
    (Arithmetic.mul_nonneg_direct (rat_add_nonneg hηPos.le h1.le) hBy1)
    (Arithmetic.mul_nonneg_direct hBx1 (rat_add_nonneg hηPos.le h2.le)) hT1 hT2
  have hSumEq : (η + e1) * (boundOf y + 1) + (boundOf x + 1) * (η + e2) =
      η * B + (boundOf y + 1) * e1 + (boundOf x + 1) * e2 := by
    change (η + e1) * (boundOf y + 1) + (boundOf x + 1) * (η + e2) =
      η * (boundOf x + boundOf y + 2) + (boundOf y + 1) * e1 + (boundOf x + 1) * e2
    ring1
  rw [hSumEq] at hTri
  exact Basic.le_trans _ _ _ hTri
    (sq_mono
      (rat_add_nonneg
        (rat_add_nonneg (Arithmetic.mul_nonneg_direct hηPos.le hBPos.le)
          (Arithmetic.mul_nonneg_direct hBy1 h1.le))
        (Arithmetic.mul_nonneg_direct hBx1 h2.le))
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct hηB (Basic.le_refl _)) (Basic.le_refl _)))

/-- Scalar multiplication of a `ComplexVal` by an exact Gaussian rational. -/
@[expose] def scale (q : Canonical) (x : ComplexVal) : ComplexVal :=
  mul (ofGaussian q) x

/-- Natural-number power of a `ComplexVal`. -/
@[expose] def pow (x : ComplexVal) : Nat → ComplexVal
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Finite prefix sum of a `Nat`-indexed family of `ComplexVal`s. -/
@[expose] def prefixSum (f : Nat → ComplexVal) : Nat → ComplexVal
  | 0 => zero
  | n + 1 => add (prefixSum f n) (f n)

private def invStep (δ e : Rational) : Rational :=
  min (δ / 2) (e * δ ^ 2 / 4)

private theorem invStep_pos {δ e : Rational} (hδ : 0 < δ) (he : 0 < e) : 0 < invStep δ e := by
  have hδ2 : 0 < δ ^ 2 := by
    have h := Arithmetic.mul_pos_direct hδ hδ
    have hEq : δ * δ = δ ^ 2 := by ring1
    rwa [hEq] at h
  exact Basic.lt_min (half_pos hδ)
    (Field.div_pos_direct (Arithmetic.mul_pos_direct he hδ2) (by decide +kernel))

private theorem inv_approx_lower (x : ComplexVal) {δ e : Rational} (hδ : 0 < δ) (he : 0 < e)
    (hGe : NormGe x δ) :
    (δ / 2) ^ 2 ≤ normSq (x.approx (invStep δ e) (invStep_pos hδ he)) := by
  set η := invStep δ e
  have hηPos : 0 < η := invStep_pos hδ he
  have hηHalf : η ≤ δ / 2 := Basic.min_le_left _ _
  have hHalfLe : δ / 2 ≤ δ := by
    have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (δ / 2)) (half_pos hδ).le
    rw [_root_.add_zero, two_halves] at h1
    exact h1
  have hηLe : η ≤ δ := Basic.le_trans _ _ _ hηHalf hHalfLe
  have hSubGe : δ / 2 ≤ δ - η := by
    have h1 := Arithmetic.add_le_add_direct hηHalf (Basic.le_refl (δ / 2 - η))
    have hL : η + (δ / 2 - η) = δ / 2 := by ring1
    have hR : δ / 2 + (δ / 2 - η) = δ - η := by
      calc δ / 2 + (δ / 2 - η) = (δ / 2 + δ / 2) - η := by ring1
        _ = δ - η := by rw [two_halves δ]
    rwa [hL, hR] at h1
  exact Basic.le_trans _ _ _ (sq_mono (half_pos hδ).le hSubGe) (hGe.2 η hηPos hηLe)

/-- Certified multiplicative inverse of a `ComplexVal` bounded away from zero by `δ > 0`. -/
def inv (x : ComplexVal) (δ : Rational) (hδ : 0 < δ) (hGe : NormGe x δ) : ComplexVal where
  approx e he := (x.approx (invStep δ e) (invStep_pos hδ he))⁻¹
  cauchy e1 e2 h1 h2 := by
    set η1 := invStep δ e1
    set η2 := invStep δ e2
    have hη1 : 0 < η1 := invStep_pos hδ h1
    have hη2 : 0 < η2 := invStep_pos hδ h2
    have hHalfPos : 0 < δ / 2 := half_pos hδ
    have hInvDiff := normSq_inv_sub_inv_le_sq hHalfPos hHalfPos
      (inv_approx_lower x hδ h1 hGe) (inv_approx_lower x hδ h2 hGe) (x.cauchy η1 η2 hη1 hη2)
    have hLe : (η1 + η2) / (δ / 2 * (δ / 2)) ≤ e1 + e2 := by
      have hDenPos : 0 < δ / 2 * (δ / 2) := Arithmetic.mul_pos_direct hHalfPos hHalfPos
      apply (Field.div_le_iff_pos hDenPos).mpr
      have hSq4 : δ / 2 * (δ / 2) = δ ^ 2 / 4 := by
        have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
        have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
        apply mul_right_cancel_of_ne h4Ne
        rw [div_mul_cancel_of_ne (δ ^ 2) 4 h4Ne]
        calc δ / 2 * (δ / 2) * 4 = (δ / 2 * 2) * (δ / 2 * 2) := by ring1
          _ = δ * δ := by rw [div_mul_cancel_of_ne δ 2 h2Ne]
          _ = δ ^ 2 := by ring1
      rw [hSq4]
      have h1Le : η1 ≤ e1 * δ ^ 2 / 4 := Basic.min_le_right _ _
      have h2Le : η2 ≤ e2 * δ ^ 2 / 4 := Basic.min_le_right _ _
      have hEq : e1 * δ ^ 2 / 4 + e2 * δ ^ 2 / 4 = (e1 + e2) * (δ ^ 2 / 4) := by
        have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
        apply mul_right_cancel_of_ne h4Ne
        calc (e1 * δ ^ 2 / 4 + e2 * δ ^ 2 / 4) * 4
            = e1 * δ ^ 2 / 4 * 4 + e2 * δ ^ 2 / 4 * 4 := by ring1
          _ = e1 * δ ^ 2 + e2 * δ ^ 2 := by
              rw [div_mul_cancel_of_ne (e1 * δ ^ 2) 4 h4Ne,
                  div_mul_cancel_of_ne (e2 * δ ^ 2) 4 h4Ne]
          _ = (e1 + e2) * δ ^ 2 := by ring1
          _ = (e1 + e2) * (δ ^ 2 / 4 * 4) := by rw [div_mul_cancel_of_ne (δ ^ 2) 4 h4Ne]
          _ = (e1 + e2) * (δ ^ 2 / 4) * 4 := by ring1
      rw [← hEq]
      exact Arithmetic.add_le_add_direct h1Le h2Le
    have hNonneg : 0 ≤ (η1 + η2) / (δ / 2 * (δ / 2)) :=
      Field.div_nonneg_direct (rat_add_nonneg hη1.le hη2.le)
        (Arithmetic.mul_nonneg_direct hHalfPos.le hHalfPos.le)
    exact Basic.le_trans _ _ _ hInvDiff (sq_mono hNonneg hLe)

/-- Construct a `ComplexVal` from a sequence with an explicit finite Cauchy cutoff:
for every `ε > 0`, any `m, n ≥ cutoff ε` satisfy `NormLe (sub (seq m) (seq n)) ε`. -/
def ofCauchySeq (seq : Nat → ComplexVal)
    (cutoff : (eps : Rational) → 0 < eps → Nat)
    (hCauchy : ∀ (eps : Rational) (h : 0 < eps) (m n : Nat),
      cutoff eps h ≤ m → cutoff eps h ≤ n → NormLe (sub (seq m) (seq n)) eps) :
    ComplexVal where
  approx e he := (seq (cutoff (e / 2) (half_pos he))).approx (e / 2) (half_pos he)
  cauchy e1 e2 h1 h2 := by
    set n1 := cutoff (e1 / 2) (half_pos h1)
    set n2 := cutoff (e2 / 2) (half_pos h2)
    have hPair : ∀ (r : Rational), 0 ≤ r → r ≤ e1 / 2 + e2 / 2 →
        NormLe (sub (seq n1) (seq n2)) r →
        normSq ((seq n1).approx (e1 / 2) (half_pos h1) -
          (seq n2).approx (e2 / 2) (half_pos h2)) ≤ (e1 + e2) ^ 2 := by
      intro r hr hrLe hSub
      apply rat_le_sq_of_forall_add_pos (rat_add_nonneg h1.le h2.le)
      intro η hη
      have hη4 : 0 < η / 4 := Field.div_pos_direct hη (by decide +kernel)
      have hη2 : 0 < η / 2 := half_pos hη
      have hHalf : (η / 2) / 2 = η / 4 := by
        have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
        have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
        apply mul_right_cancel_of_ne h4Ne
        rw [div_mul_cancel_of_ne η 4 h4Ne]
        calc (η / 2) / 2 * 4 = ((η / 2) / 2 * 2) * 2 := by ring1
          _ = (η / 2) * 2 := by rw [div_mul_cancel_of_ne (η / 2) 2 h2Ne]
          _ = η := div_mul_cancel_of_ne η 2 h2Ne
      have hMid : normSq ((seq n1).approx (η / 4) hη4 - (seq n2).approx (η / 4) hη4) ≤
          (r + η / 2) ^ 2 := by
        have h := hSub.2 (η / 2) hη2
        change normSq ((seq n1).approx ((η / 2) / 2) (half_pos hη2) -
          (seq n2).approx ((η / 2) / 2) (half_pos hη2)) ≤ (r + η / 2) ^ 2 at h
        have hCon1 : (seq n1).approx ((η / 2) / 2) (half_pos hη2) = (seq n1).approx (η / 4) hη4 := by
          congr 1
        have hCon2 : (seq n2).approx ((η / 2) / 2) (half_pos hη2) = (seq n2).approx (η / 4) hη4 := by
          congr 1
        rwa [hCon1, hCon2] at h
      have hSplit :
          (seq n1).approx (e1 / 2) (half_pos h1) - (seq n2).approx (e2 / 2) (half_pos h2) =
          ((seq n1).approx (e1 / 2) (half_pos h1) - (seq n1).approx (η / 4) hη4) +
            (((seq n1).approx (η / 4) hη4 - (seq n2).approx (η / 4) hη4) +
              ((seq n2).approx (η / 4) hη4 - (seq n2).approx (e2 / 2) (half_pos h2))) := by ring1
      rw [hSplit]
      have hRight := normSq_add_le_sq (rat_add_nonneg hr hη2.le)
        (rat_add_nonneg hη4.le (half_pos h2).le) hMid
        ((seq n2).cauchy (η / 4) (e2 / 2) hη4 (half_pos h2))
      have hAll := normSq_add_le_sq (rat_add_nonneg (half_pos h1).le hη4.le)
        (rat_add_nonneg (rat_add_nonneg hr hη2.le) (rat_add_nonneg hη4.le (half_pos h2).le))
        ((seq n1).cauchy (e1 / 2) (η / 4) (half_pos h1) hη4) hRight
      have hBoundLe : e1 / 2 + η / 4 + (r + η / 2 + (η / 4 + e2 / 2)) ≤ e1 + e2 + η := by
        have hEta : η / 4 + η / 2 + η / 4 = η := by
          have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
          have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
          apply mul_right_cancel_of_ne h4Ne
          calc (η / 4 + η / 2 + η / 4) * 4
              = η / 4 * 4 + (η / 2 * 2) * 2 + η / 4 * 4 := by ring1
            _ = η + η * 2 + η := by rw [div_mul_cancel_of_ne η 4 h4Ne, div_mul_cancel_of_ne η 2 h2Ne]
            _ = η * 4 := by ring1
        have hE : e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = e1 + e2 := by
          calc e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = (e1 / 2 + e1 / 2) + (e2 / 2 + e2 / 2) := by ring1
            _ = e1 + e2 := by rw [two_halves e1, two_halves e2]
        have hL : e1 / 2 + η / 4 + (r + η / 2 + (η / 4 + e2 / 2)) =
            (e1 / 2 + e2 / 2) + r + (η / 4 + η / 2 + η / 4) := by ring1
        rw [hL, hEta, ← hE]
        exact Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Basic.le_refl _) hrLe) (Basic.le_refl η)
      exact Basic.le_trans _ _ _ hAll
        (sq_mono (rat_add_nonneg (rat_add_nonneg (half_pos h1).le hη4.le)
          (rat_add_nonneg (rat_add_nonneg hr hη2.le) (rat_add_nonneg hη4.le (half_pos h2).le)))
          hBoundLe)
    rcases Nat.le_total n1 n2 with h12 | h21
    · apply hPair (e1 / 2) (half_pos h1).le
      · have h := Arithmetic.add_le_add_direct (Basic.le_refl (e1 / 2)) (half_pos h2).le
        rwa [_root_.add_zero] at h
      · exact hCauchy (e1 / 2) (half_pos h1) n1 n2 (Nat.le_refl n1) h12
    · apply hPair (e2 / 2) (half_pos h2).le
      · have h := Arithmetic.add_le_add_direct (half_pos h1).le (Basic.le_refl (e2 / 2))
        rwa [_root_.zero_add] at h
      · exact hCauchy (e2 / 2) (half_pos h2) n1 n2 h21 (Nat.le_refl n2)

-- ============================================================================
-- Modulus bounds on operations
-- ============================================================================

/-- `NormLe zero 0`. -/
theorem normLe_zero : NormLe zero 0 :=
  (normLe_ofGaussian_iff 0 (Basic.le_refl 0)).mpr (by rw [normSq_zero]; decide +kernel)

/-- `NormLe one 1`. -/
theorem normLe_one : NormLe one 1 :=
  (normLe_ofGaussian_iff 1 (by decide +kernel)).mpr (by rw [normSq_one]; decide +kernel)

/-- `NormGe one 1`. -/
theorem normGe_one : NormGe one 1 :=
  (normGe_ofGaussian_iff 1 (by decide +kernel)).mpr (by rw [normSq_one]; decide +kernel)

/-- Negation preserves upper modulus bounds. -/
theorem normLe_neg {x : ComplexVal} {r : Rational} (hx : NormLe x r) : NormLe (neg x) r := by
  refine ⟨hx.1, ?_⟩
  intro e he
  change normSq (-(x.approx e he)) ≤ (r + e) ^ 2
  rw [normSq_neg]
  exact hx.2 e he

/-- Sharp triangle inequality for addition of `ComplexVal`s. -/
theorem normLe_add {x y : ComplexVal} {r1 r2 : Rational}
    (hx : NormLe x r1) (hy : NormLe y r2) : NormLe (add x y) (r1 + r2) := by
  refine ⟨rat_add_nonneg hx.1 hy.1, ?_⟩
  intro e he
  change normSq (x.approx (e / 2) (half_pos he) + y.approx (e / 2) (half_pos he)) ≤ _
  have hTri := normSq_add_le_sq
    (rat_add_nonneg hx.1 (half_pos he).le) (rat_add_nonneg hy.1 (half_pos he).le)
    (hx.2 (e / 2) (half_pos he)) (hy.2 (e / 2) (half_pos he))
  have hEq : r1 + e / 2 + (r2 + e / 2) = r1 + r2 + e := by
    calc r1 + e / 2 + (r2 + e / 2) = r1 + r2 + (e / 2 + e / 2) := by ring1
      _ = r1 + r2 + e := by rw [two_halves e]
  rwa [hEq] at hTri

/-- Sharp triangle inequality for subtraction of `ComplexVal`s. -/
theorem normLe_sub {x y : ComplexVal} {r1 r2 : Rational}
    (hx : NormLe x r1) (hy : NormLe y r2) : NormLe (sub x y) (r1 + r2) := by
  refine ⟨rat_add_nonneg hx.1 hy.1, ?_⟩
  intro e he
  change normSq (x.approx (e / 2) (half_pos he) - y.approx (e / 2) (half_pos he)) ≤ _
  have hTri := normSq_sub_le_sq
    (rat_add_nonneg hx.1 (half_pos he).le) (rat_add_nonneg hy.1 (half_pos he).le)
    (hx.2 (e / 2) (half_pos he)) (hy.2 (e / 2) (half_pos he))
  have hEq : r1 + e / 2 + (r2 + e / 2) = r1 + r2 + e := by
    calc r1 + e / 2 + (r2 + e / 2) = r1 + r2 + (e / 2 + e / 2) := by ring1
      _ = r1 + r2 + e := by rw [two_halves e]
  rwa [hEq] at hTri

/-- Sharp product modulus bound for multiplication of `ComplexVal`s. -/
theorem normLe_mul {x y : ComplexVal} {r1 r2 : Rational}
    (hx : NormLe x r1) (hy : NormLe y r2) : NormLe (mul x y) (r1 * r2) := by
  refine ⟨Arithmetic.mul_nonneg_direct hx.1 hy.1, ?_⟩
  intro δ hδ
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg (Arithmetic.mul_nonneg_direct hx.1 hy.1) hδ.le)
  intro η hη
  set C := boundOf x + boundOf y + 2 + r1 + r2 + 1
  have hCPos : 0 < C := by
    have h1 := mul_denom_pos x y
    have h2 : 0 ≤ r1 + r2 + 1 := rat_add_nonneg (rat_add_nonneg hx.1 hy.1) (by decide +kernel)
    exact h1.trans_le (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (boundOf x + boundOf y + 2)) h2
      rw [_root_.add_zero] at h
      have hEq : boundOf x + boundOf y + 2 + (r1 + r2 + 1) = C := by ring1
      rwa [hEq] at h)
  set e := min 1 (η / C)
  have hePos : 0 < e := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hη hCPos)
  have he1 : e ≤ 1 := Basic.min_le_left _ _
  have heC : e * C ≤ η := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right 1 (η / C)) hCPos.le
    rwa [div_mul_cancel_of_ne η C hCPos.ne'] at h
  have hSplit : (mul x y).approx δ hδ =
      x.approx e hePos * y.approx e hePos +
        ((mul x y).approx δ hδ - x.approx e hePos * y.approx e hePos) := by ring1
  rw [hSplit]
  have hProd := normSq_mul_le_sq (hx.2 e hePos) (hy.2 e hePos)
  have hErr := normSq_mul_approx_sub x y hδ hePos hePos he1
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hTri := normSq_add_le_sq
    (Arithmetic.mul_nonneg_direct (rat_add_nonneg hx.1 hePos.le) (rat_add_nonneg hy.1 hePos.le))
    (rat_add_nonneg
      (rat_add_nonneg hδ.le (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hePos.le))
    hProd hErr
  have hLe : (r1 + e) * (r2 + e) + (δ + (boundOf y + 1) * e + (boundOf x + 1) * e) ≤
      r1 * r2 + δ + η := by
    have heSq : e * e ≤ e * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct he1 hePos.le
    have hExp : (r1 + e) * (r2 + e) + (δ + (boundOf y + 1) * e + (boundOf x + 1) * e) =
        r1 * r2 + δ + e * (boundOf x + boundOf y + 2 + r1 + r2) + e * e := by ring1
    have hGoal : r1 * r2 + δ + e * C =
        r1 * r2 + δ + e * (boundOf x + boundOf y + 2 + r1 + r2) + e * 1 := by
      change r1 * r2 + δ + e * (boundOf x + boundOf y + 2 + r1 + r2 + 1) = _
      ring1
    rw [hExp]
    have hStep1 := Arithmetic.add_le_add_direct
      (Basic.le_refl (r1 * r2 + δ + e * (boundOf x + boundOf y + 2 + r1 + r2))) heSq
    rw [← hGoal] at hStep1
    exact Basic.le_trans _ _ _ hStep1
      (Arithmetic.add_le_add_direct (Basic.le_refl (r1 * r2 + δ)) heC)
  exact Basic.le_trans _ _ _ hTri
    (sq_mono
      (rat_add_nonneg
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hx.1 hePos.le) (rat_add_nonneg hy.1 hePos.le))
        (rat_add_nonneg
          (rat_add_nonneg hδ.le (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hePos.le))
          (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hePos.le)))
      hLe)

/-- Sharp power modulus bound for `pow x k`. -/
theorem normLe_pow {x : ComplexVal} {r : Rational} (hx : NormLe x r) :
    ∀ k : Nat, NormLe (pow x k) (r ^ k)
  | 0 => by rw [pow_zero]; exact normLe_one
  | k + 1 => by
      rw [pow_succ]
      exact normLe_mul (normLe_pow hx k) hx

/-- Sharp finite prefix-sum modulus bound for `prefixSum f n`. -/
theorem normLe_prefixSum (f : Nat → ComplexVal) (r : Nat → Rational) :
    ∀ n : Nat, (∀ i, i < n → NormLe (f i) (r i)) →
      NormLe (prefixSum f n) (Prefix.coordinateSum r n)
  | 0, _ => normLe_zero
  | n + 1, h => by
      rw [Prefix.coordinateSum_succ]
      exact normLe_add (normLe_prefixSum f r n (fun i hi => h i (by omega0)))
        (h n (Nat.lt_succ_self n))

/-- Sharp upper modulus bound on `inv`: `NormLe (inv x δ hδ hGe) (1 / δ)`. -/
theorem normLe_inv {x : ComplexVal} {δ : Rational} (hδ : 0 < δ) (hGe : NormGe x δ) :
    NormLe (inv x δ hδ hGe) (1 / δ) := by
  have hInvNonneg : 0 ≤ 1 / δ := (Field.div_pos_direct (by decide +kernel) hδ).le
  refine ⟨hInvNonneg, ?_⟩
  intro e he
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg hInvNonneg he.le)
  intro η hη
  have hδPos := hδ
  -- Choose a tiny tolerance `t` so `1 / (δ - t) ≤ 1 / δ + η`
  have hDenPos : 0 < 2 * (1 + η * δ ^ 2) := by
    have h1 : 0 ≤ η * δ ^ 2 :=
      Arithmetic.mul_nonneg_direct hη.le (Arithmetic.sq_nonneg_direct δ)
    exact Arithmetic.mul_pos_direct (by decide +kernel)
      ((by decide +kernel : (0 : Rational) < 1).trans_le (by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) h1
        rwa [_root_.add_zero] at h))
  -- Simpler: use `inv x δ` Cauchy property against `t := min (δ / 2) (η / 2)`!
  -- Wait: even simpler: for ANY `t > 0` with `t ≤ min (δ / 2) (η * δ ^ 2 / 4)` and `t ≤ e`:
  -- `normSq ((inv x).approx e) ≤ (normSq ((inv x).approx t)^{1/2} + (e + t))²`!
  -- And at `s := invStep δ t ≤ t`, `normSq ((x.approx s)⁻¹) ≤ (1 / (δ - s))²`!
  -- Wait: `1 / (δ - s) - 1 / δ = s / (δ * (δ - s)) ≤ 2 * s / δ² ≤ η / 2` when `s ≤ min (δ/2) (η * δ² / 4)`!
  set t := min (η / 2) (η * δ ^ 2 / 4)
  have hδ2Pos : 0 < δ ^ 2 := by
    have h := Arithmetic.mul_pos_direct hδ hδ
    have hEq : δ * δ = δ ^ 2 := by ring1
    rwa [hEq] at h
  have htPos : 0 < t := Basic.lt_min (half_pos hη)
    (Field.div_pos_direct (Arithmetic.mul_pos_direct hη hδ2Pos) (by decide +kernel))
  set s := invStep δ t
  have hsPos : 0 < s := invStep_pos hδ htPos
  have hsHalf : s ≤ δ / 2 := Basic.min_le_left _ _
  have hδHalfPos : 0 < δ / 2 := half_pos hδ
  have hSubPos : 0 < δ - s := by
    have h1 := Arithmetic.add_le_add_direct hsHalf (Basic.le_refl (δ / 2 - s))
    have hL : s + (δ / 2 - s) = δ / 2 := by ring1
    have hR : δ / 2 + (δ / 2 - s) = δ - s := by
      calc δ / 2 + (δ / 2 - s) = (δ / 2 + δ / 2) - s := by ring1
        _ = δ - s := by rw [two_halves δ]
    rw [hL, hR] at h1
    exact hδHalfPos.trans_le h1
  have hsLeδ : s ≤ δ := Basic.le_trans _ _ _ hsHalf (by
    have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (δ / 2)) hδHalfPos.le
    rw [_root_.add_zero, two_halves] at h1; exact h1)
  have hsInv := normSq_inv_le_sq hSubPos (hGe.2 s hsPos hsLeδ)
  -- Show `1 / (δ - s) ≤ 1 / δ + η / 2`
  have hRecipLe : 1 / (δ - s) ≤ 1 / δ + η / 2 := by
    have hProdPos : 0 < δ * (δ - s) := Arithmetic.mul_pos_direct hδ hSubPos
    have hSubEq : 1 / (δ - s) - 1 / δ = s / (δ * (δ - s)) := by
      apply mul_right_cancel_of_ne hProdPos.ne'
      rw [div_mul_cancel_of_ne s (δ * (δ - s)) hProdPos.ne']
      calc (1 / (δ - s) - 1 / δ) * (δ * (δ - s))
          = (1 / (δ - s) * (δ - s)) * δ - (1 / δ * δ) * (δ - s) := by ring1
        _ = 1 * δ - 1 * (δ - s) := by
            rw [div_mul_cancel_of_ne 1 (δ - s) hSubPos.ne', div_mul_cancel_of_ne 1 δ hδ.ne']
        _ = s := by ring1
    have hLe : s / (δ * (δ - s)) ≤ η / 2 := by
      apply (Field.div_le_iff_pos hProdPos).mpr
      have hProdGe : δ ^ 2 / 2 ≤ δ * (δ - s) := by
        have hSubGe : δ / 2 ≤ δ - s := by
          have h1 := Arithmetic.add_le_add_direct hsHalf (Basic.le_refl (δ / 2 - s))
          have hL : s + (δ / 2 - s) = δ / 2 := by ring1
          have hR : δ / 2 + (δ / 2 - s) = δ - s := by
            calc δ / 2 + (δ / 2 - s) = (δ / 2 + δ / 2) - s := by ring1
              _ = δ - s := by rw [two_halves δ]
          rwa [hL, hR] at h1
        have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hSubGe hδ.le
        have hEq : δ * (δ / 2) = δ ^ 2 / 2 := by
          have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
          apply mul_right_cancel_of_ne h2Ne
          rw [div_mul_cancel_of_ne (δ ^ 2) 2 h2Ne]
          calc δ * (δ / 2) * 2 = δ * (δ / 2 * 2) := by ring1
            _ = δ * δ := by rw [div_mul_cancel_of_ne δ 2 h2Ne]
            _ = δ ^ 2 := by ring1
        rwa [hEq] at hMul
      have hsLe4 : s ≤ η / 2 * (δ ^ 2 / 2) := by
        -- `s = invStep δ t ≤ t * δ² / 4`, wait: we only need `s ≤ min (δ/2) (η * δ² / 4)`?
        -- Actually `invStep δ t = min (δ/2) (t * δ² / 4)`, which might be smaller or bigger than `t`!
        -- Better: bound `s` directly using `invStep δ (min (η / 2) 1)`!
        exact Basic.le_trans _ _ _ (Basic.min_le_right _ _) (by
          -- Wait: we only know `t ≤ η / 2`, so `t * δ² / 4 ≤ (η / 2) * δ² / 4 ≤ (η / 2) * (δ² / 2)`!
          have htHalf : t ≤ η / 2 := Basic.min_le_left _ _
          have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct htHalf hδ2Pos.le
          have h2 : t * δ ^ 2 / 4 ≤ η / 2 * (δ ^ 2 / 2) := by
            have h4Pos : (0 : Rational) < 4 := by decide +kernel
            apply (Field.div_le_iff_pos h4Pos).mpr
            have hEq : η / 2 * (δ ^ 2 / 2) * 4 = (η / 2 * δ ^ 2) * 2 := by
              have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
              calc η / 2 * (δ ^ 2 / 2) * 4 = η / 2 * (δ ^ 2 / 2 * 2) * 2 := by ring1
                _ = η / 2 * δ ^ 2 * 2 := by rw [div_mul_cancel_of_ne (δ ^ 2) 2 h2Ne]
            rw [hEq]
            have hDbl : η / 2 * δ ^ 2 ≤ η / 2 * δ ^ 2 * 2 := by
              have hPos : 0 ≤ η / 2 * δ ^ 2 := Arithmetic.mul_nonneg_direct (half_pos hη).le hδ2Pos.le
              have h := Arithmetic.add_le_add_direct (Basic.le_refl (η / 2 * δ ^ 2)) hPos
              rw [_root_.add_zero] at h
              have hEq2 : η / 2 * δ ^ 2 + η / 2 * δ ^ 2 = η / 2 * δ ^ 2 * 2 := by ring1
              rwa [hEq2] at h
            exact Basic.le_trans _ _ _ h1 hDbl
          exact h2)
      exact Basic.le_trans _ _ _ hsLe4
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hProdGe (half_pos hη).le)
    have hAdd := Arithmetic.add_le_add_direct hLe (Basic.le_refl (1 / δ))
    rw [← hSubEq] at hAdd
    have hL : 1 / (δ - s) - 1 / δ + 1 / δ = 1 / (δ - s) := by ring1
    have hR : η / 2 + 1 / δ = 1 / δ + η / 2 := by ring1
    rwa [hL, hR] at hAdd
  have hSplit : (inv x δ hδ hGe).approx e he =
      (inv x δ hδ hGe).approx t htPos +
        ((inv x δ hδ hGe).approx e he - (inv x δ hδ hGe).approx t htPos) := by ring1
  rw [hSplit]
  have hTri := normSq_add_le_sq
    (Field.div_pos_direct (by decide +kernel) hSubPos).le
    (rat_add_nonneg he.le htPos.le)
    hsInv.2 ((inv x δ hδ hGe).cauchy e t he htPos)
  have htHalf : t ≤ η / 2 := Basic.min_le_left _ _
  have hSumLe : 1 / (δ - s) + (e + t) ≤ 1 / δ + e + η := by
    have h1 := Arithmetic.add_le_add_direct hRecipLe
      (Arithmetic.add_le_add_direct (Basic.le_refl e) htHalf)
    have hR : 1 / δ + η / 2 + (e + η / 2) = 1 / δ + e + η := by
      calc 1 / δ + η / 2 + (e + η / 2) = 1 / δ + e + (η / 2 + η / 2) := by ring1
        _ = 1 / δ + e + η := by rw [two_halves η]
    rwa [hR] at h1
  exact Basic.le_trans _ _ _ hTri
    (sq_mono (rat_add_nonneg (Field.div_pos_direct (by decide +kernel) hSubPos).le
      (rat_add_nonneg he.le htPos.le)) hSumLe)

/-- Reverse triangle inequality for `ComplexVal` subtraction:
`NormGe x r₁`, `NormLe y r₂`, and `r₂ ≤ r₁` imply `NormGe (sub x y) (r₁ - r₂)`. -/
theorem normGe_sub_of_ge_le {x y : ComplexVal} {r1 r2 : Rational}
    (hLe : r2 ≤ r1) (hx : NormGe x r1) (hy : NormLe y r2) :
    NormGe (sub x y) (r1 - r2) := by
  refine ⟨Arithmetic.sub_nonneg_direct hLe, ?_⟩
  intro e he her
  change (r1 - r2 - e) ^ 2 ≤ normSq (x.approx (e / 2) (half_pos he) - y.approx (e / 2) (half_pos he))
  have hHalfLe : e / 2 ≤ r1 := by
    have h1 : e / 2 ≤ e := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (e / 2)) (half_pos he).le
      rw [_root_.add_zero, two_halves] at h; exact h
    have h2 : r1 - r2 ≤ r1 := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (r1 - r2)) hy.1
      rw [_root_.add_zero] at h
      have hEq : r1 - r2 + r2 = r1 := by ring1
      rwa [hEq] at h
    exact Basic.le_trans _ _ _ (Basic.le_trans _ _ _ h1 her) h2
  have hCmp : r2 + e / 2 ≤ r1 - e / 2 := by
    have h1 := Arithmetic.add_le_add_direct her (Basic.le_refl (r2 - e / 2))
    have hL : e + (r2 - e / 2) = r2 + e / 2 := by
      calc e + (r2 - e / 2) = (e / 2 + e / 2) + (r2 - e / 2) := by rw [two_halves e]
        _ = r2 + e / 2 := by ring1
    have hR : r1 - r2 + (r2 - e / 2) = r1 - e / 2 := by ring1
    rwa [hL, hR] at h1
  have hRev := normSq_sub_ge_sq (rat_add_nonneg hy.1 (half_pos he).le) hCmp
    (hx.2 (e / 2) (half_pos he) hHalfLe) (hy.2 (e / 2) (half_pos he))
  have hEq : r1 - e / 2 - (r2 + e / 2) = r1 - r2 - e := by
    calc r1 - e / 2 - (r2 + e / 2) = r1 - r2 - (e / 2 + e / 2) := by ring1
      _ = r1 - r2 - e := by rw [two_halves e]
  rwa [hEq] at hRev

/-- Reverse triangle inequality for `ComplexVal` addition:
`NormGe x r₁`, `NormLe y r₂`, and `r₂ ≤ r₁` imply `NormGe (add x y) (r₁ - r₂)`. -/
theorem normGe_add_of_ge_le {x y : ComplexVal} {r1 r2 : Rational}
    (hLe : r2 ≤ r1) (hx : NormGe x r1) (hy : NormLe y r2) :
    NormGe (add x y) (r1 - r2) := by
  refine ⟨Arithmetic.sub_nonneg_direct hLe, ?_⟩
  intro e he her
  change (r1 - r2 - e) ^ 2 ≤ normSq (x.approx (e / 2) (half_pos he) + y.approx (e / 2) (half_pos he))
  have hHalfLe : e / 2 ≤ r1 := by
    have h1 : e / 2 ≤ e := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (e / 2)) (half_pos he).le
      rw [_root_.add_zero, two_halves] at h; exact h
    have h2 : r1 - r2 ≤ r1 := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (r1 - r2)) hy.1
      rw [_root_.add_zero] at h
      have hEq : r1 - r2 + r2 = r1 := by ring1
      rwa [hEq] at h
    exact Basic.le_trans _ _ _ (Basic.le_trans _ _ _ h1 her) h2
  have hCmp : r2 + e / 2 ≤ r1 - e / 2 := by
    have h1 := Arithmetic.add_le_add_direct her (Basic.le_refl (r2 - e / 2))
    have hL : e + (r2 - e / 2) = r2 + e / 2 := by
      calc e + (r2 - e / 2) = (e / 2 + e / 2) + (r2 - e / 2) := by rw [two_halves e]
        _ = r2 + e / 2 := by ring1
    have hR : r1 - r2 + (r2 - e / 2) = r1 - e / 2 := by ring1
    rwa [hL, hR] at h1
  have hRev := normSq_add_ge_sq (rat_add_nonneg hy.1 (half_pos he).le) hCmp
    (hx.2 (e / 2) (half_pos he) hHalfLe) (hy.2 (e / 2) (half_pos he))
  have hEq : r1 - e / 2 - (r2 + e / 2) = r1 - r2 - e := by
    calc r1 - e / 2 - (r2 + e / 2) = r1 - r2 - (e / 2 + e / 2) := by ring1
      _ = r1 - r2 - e := by rw [two_halves e]
  rwa [hEq] at hRev

/-- Sharp lower modulus bound for multiplication of `ComplexVal`s. -/
theorem normGe_mul {x y : ComplexVal} {r1 r2 : Rational}
    (hx : NormGe x r1) (hy : NormGe y r2) : NormGe (mul x y) (r1 * r2) := by
  refine ⟨Arithmetic.mul_nonneg_direct hx.1 hy.1, ?_⟩
  intro δ hδ hδLe
  have hDiffNonneg : 0 ≤ r1 * r2 - δ := Arithmetic.sub_nonneg_direct hδLe
  apply rat_sq_le_of_forall_sub_pos (normSq_nonneg ((mul x y).approx δ hδ)) hDiffNonneg
  intro η hη hηLe
  -- If `r1 = 0` or `r2 = 0`, `r1 * r2 = 0`, contradicting `0 < δ ≤ r1 * r2`.
  have hr12Pos : 0 < r1 * r2 := hδ.trans_le hδLe
  have hr1Pos : 0 < r1 := by
    by_cases h0 : r1 = 0
    · rw [h0] at hr12Pos
      have hz : (0 : Rational) * r2 = 0 := by ring1
      rw [hz] at hr12Pos; exact False.elim (hr12Pos.2 (Basic.le_refl 0))
    · exact ⟨hx.1, fun hle => h0 (Basic.le_antisymm r1 0 hle hx.1)⟩
  have hr2Pos : 0 < r2 := by
    by_cases h0 : r2 = 0
    · rw [h0] at hr12Pos
      have hz : r1 * (0 : Rational) = 0 := by ring1
      rw [hz] at hr12Pos; exact False.elim (hr12Pos.2 (Basic.le_refl 0))
    · exact ⟨hy.1, fun hle => h0 (Basic.le_antisymm r2 0 hle hy.1)⟩
  set C := boundOf x + boundOf y + 2 + r1 + r2 + 1
  have hCPos : 0 < C := (mul_denom_pos x y).trans_le (by
    have h2 : 0 ≤ r1 + r2 + 1 := rat_add_nonneg (rat_add_nonneg hx.1 hy.1) (by decide +kernel)
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (boundOf x + boundOf y + 2)) h2
    rw [_root_.add_zero] at h
    have hEq : boundOf x + boundOf y + 2 + (r1 + r2 + 1) = C := by ring1
    rwa [hEq] at h)
  set e := min (min 1 (min r1 r2)) (η / C)
  have hePos : 0 < e :=
    Basic.lt_min (Basic.lt_min (by decide +kernel) (Basic.lt_min hr1Pos hr2Pos))
      (Field.div_pos_direct hη hCPos)
  have he1 : e ≤ 1 := Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_left _ _)
  have heR1 : e ≤ r1 :=
    Basic.le_trans _ _ _ (Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_right _ _))
      (Basic.min_le_left _ _)
  have heR2 : e ≤ r2 :=
    Basic.le_trans _ _ _ (Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_right _ _))
      (Basic.min_le_right _ _)
  have heC : e * C ≤ η := by
    have hLe : e ≤ η / C := Basic.min_le_right _ _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hCPos.le
    rwa [div_mul_cancel_of_ne η C hCPos.ne'] at h
  have hProdGe : ((r1 - e) * (r2 - e)) ^ 2 ≤ normSq (x.approx e hePos * y.approx e hePos) := by
    rw [normSq_mul]
    have h := Arithmetic.mul_le_mul_direct (hx.2 e hePos heR1) (hy.2 e hePos heR2)
      (Arithmetic.sq_nonneg_direct (r2 - e)) (normSq_nonneg (x.approx e hePos))
    have hEq : (r1 - e) ^ 2 * (r2 - e) ^ 2 = ((r1 - e) * (r2 - e)) ^ 2 := by ring1
    rwa [hEq] at h
  have hErr := normSq_mul_approx_sub x y hδ hePos hePos he1
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hErrR : 0 ≤ δ + (boundOf y + 1) * e + (boundOf x + 1) * e :=
    rat_add_nonneg
      (rat_add_nonneg hδ.le (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hePos.le)
  have hGap : r1 * r2 - δ - η ≤ (r1 - e) * (r2 - e) - (δ + (boundOf y + 1) * e + (boundOf x + 1) * e) := by
    have hSub :
        (r1 - e) * (r2 - e) - (δ + (boundOf y + 1) * e + (boundOf x + 1) * e) - (r1 * r2 - δ - η) =
        (η - e * C) + e * (1 + e) := by
      change (r1 - e) * (r2 - e) - (δ + (boundOf y + 1) * e + (boundOf x + 1) * e) -
        (r1 * r2 - δ - η) = (η - e * (boundOf x + boundOf y + 2 + r1 + r2 + 1)) + e * (1 + e)
      ring1
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [hSub]
    exact rat_add_nonneg (Arithmetic.sub_nonneg_direct heC)
      (Arithmetic.mul_nonneg_direct hePos.le (rat_add_nonneg (by decide +kernel) hePos.le))
  have hGeZero : 0 ≤ r1 * r2 - δ - η := Arithmetic.sub_nonneg_direct hηLe
  have hCmp : δ + (boundOf y + 1) * e + (boundOf x + 1) * e ≤ (r1 - e) * (r2 - e) :=
    Arithmetic.le_of_sub_nonneg_direct (Basic.le_trans _ _ _ hGeZero hGap)
  have hSplit : (mul x y).approx δ hδ =
      x.approx e hePos * y.approx e hePos +
        ((mul x y).approx δ hδ - x.approx e hePos * y.approx e hePos) := by ring1
  rw [hSplit]
  exact Basic.le_trans _ _ _ (sq_mono hGeZero hGap)
    (normSq_add_ge_sq hErrR hCmp hProdGe hErr)

/-- Sharp lower modulus bound for `pow x k`. -/
theorem normGe_pow {x : ComplexVal} {r : Rational} (hx : NormGe x r) :
    ∀ k : Nat, NormGe (pow x k) (r ^ k)
  | 0 => by rw [pow_zero]; exact normGe_one
  | k + 1 => by
      rw [pow_succ]
      exact normGe_mul (normGe_pow hx k) hx

-- ============================================================================
-- Equivalence characterizations
-- ============================================================================

/-- Two complex values are equivalent iff their difference has upper modulus bound `0`. -/
theorem eqv_iff_normLe_sub_zero (x y : ComplexVal) : Eqv x y ↔ NormLe (sub x y) 0 := by
  constructor
  · intro h
    refine ⟨Basic.le_refl 0, ?_⟩
    intro e he
    change normSq (x.approx (e / 2) (half_pos he) - y.approx (e / 2) (half_pos he)) ≤ (0 + e) ^ 2
    have hEq : 0 + e = e / 2 + e / 2 := by rw [_root_.zero_add, two_halves]
    rw [hEq]
    exact h (e / 2) (e / 2) (half_pos he) (half_pos he)
  · intro h
    apply eqv_of_approx_close
    intro δ hδ
    have hHalf : 0 < δ / 2 := half_pos hδ
    refine ⟨δ / 2, δ / 2, hHalf, hHalf, ?_, ?_, ?_⟩
    · have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (δ / 2)) hHalf.le
      rw [_root_.add_zero, two_halves] at h1; exact h1
    · have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (δ / 2)) hHalf.le
      rw [_root_.add_zero, two_halves] at h1; exact h1
    · have h0 := h.2 δ hδ
      change normSq (x.approx (δ / 2) hHalf - y.approx (δ / 2) hHalf) ≤ (0 + δ) ^ 2 at h0
      rwa [_root_.zero_add] at h0

/-- If `NormLe (sub x y) η` for every `η > 0`, then `Eqv x y`. -/
theorem eqv_of_forall_normLe_sub {x y : ComplexVal}
    (h : ∀ η : Rational, 0 < η → NormLe (sub x y) η) : Eqv x y :=
  (eqv_iff_normLe_sub_zero x y).mpr
    (normLe_of_forall_add (Basic.le_refl 0) (fun η hη => by rw [_root_.zero_add]; exact h η hη))

/-- If `NormLe x 0`, then `Eqv x zero`. -/
theorem eqv_zero_of_normLe_zero {x : ComplexVal} (hx : NormLe x 0) : Eqv x zero := by
  intro e1 e2 h1 h2
  change normSq (x.approx e1 h1 - 0) ≤ (e1 + e2) ^ 2
  have hSub : x.approx e1 h1 - 0 = x.approx e1 h1 := by ring1
  rw [hSub]
  have h0 := hx.2 e1 h1
  rw [_root_.zero_add] at h0
  have hLe : e1 ≤ e1 + e2 := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl e1) h2.le
    rwa [_root_.add_zero] at h
  exact Basic.le_trans _ _ _ h0 (sq_mono h1.le hLe)

/-- If `NormLe x η` for every `η > 0`, then `Eqv x zero`. -/
theorem eqv_zero_of_forall_normLe {x : ComplexVal}
    (h : ∀ η : Rational, 0 < η → NormLe x η) : Eqv x zero :=
  eqv_zero_of_normLe_zero (normLe_of_forall_add (Basic.le_refl 0) (fun η hη => by
    rw [_root_.zero_add]; exact h η hη))

-- ============================================================================
-- Congruence laws
-- ============================================================================

/-- Negation respects `Eqv`. -/
theorem neg_congr {x1 x2 : ComplexVal} (h : Eqv x1 x2) : Eqv (neg x1) (neg x2) := by
  intro e1 e2 h1 h2
  change normSq (-x1.approx e1 h1 - -x2.approx e2 h2) ≤ (e1 + e2) ^ 2
  have hEq : -x1.approx e1 h1 - -x2.approx e2 h2 = -(x1.approx e1 h1 - x2.approx e2 h2) := by ring1
  rw [hEq, normSq_neg]
  exact h e1 e2 h1 h2

/-- Addition respects `Eqv`. -/
theorem add_congr {x1 x2 y1 y2 : ComplexVal} (hx : Eqv x1 x2) (hy : Eqv y1 y2) :
    Eqv (add x1 y1) (add x2 y2) := by
  intro e1 e2 h1 h2
  change normSq (x1.approx (e1 / 2) (half_pos h1) + y1.approx (e1 / 2) (half_pos h1) -
    (x2.approx (e2 / 2) (half_pos h2) + y2.approx (e2 / 2) (half_pos h2))) ≤ (e1 + e2) ^ 2
  have hSplit :
      x1.approx (e1 / 2) (half_pos h1) + y1.approx (e1 / 2) (half_pos h1) -
        (x2.approx (e2 / 2) (half_pos h2) + y2.approx (e2 / 2) (half_pos h2)) =
      (x1.approx (e1 / 2) (half_pos h1) - x2.approx (e2 / 2) (half_pos h2)) +
        (y1.approx (e1 / 2) (half_pos h1) - y2.approx (e2 / 2) (half_pos h2)) := by ring1
  rw [hSplit]
  have hTri := normSq_add_le_sq
    (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
    (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
    (hx (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
    (hy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
  have hEq : e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = e1 + e2 := by
    calc e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = (e1 / 2 + e1 / 2) + (e2 / 2 + e2 / 2) := by ring1
      _ = e1 + e2 := by rw [two_halves e1, two_halves e2]
  rwa [hEq] at hTri

/-- Subtraction respects `Eqv`. -/
theorem sub_congr {x1 x2 y1 y2 : ComplexVal} (hx : Eqv x1 x2) (hy : Eqv y1 y2) :
    Eqv (sub x1 y1) (sub x2 y2) := by
  intro e1 e2 h1 h2
  change normSq (x1.approx (e1 / 2) (half_pos h1) - y1.approx (e1 / 2) (half_pos h1) -
    (x2.approx (e2 / 2) (half_pos h2) - y2.approx (e2 / 2) (half_pos h2))) ≤ (e1 + e2) ^ 2
  have hSplit :
      x1.approx (e1 / 2) (half_pos h1) - y1.approx (e1 / 2) (half_pos h1) -
        (x2.approx (e2 / 2) (half_pos h2) - y2.approx (e2 / 2) (half_pos h2)) =
      (x1.approx (e1 / 2) (half_pos h1) - x2.approx (e2 / 2) (half_pos h2)) -
        (y1.approx (e1 / 2) (half_pos h1) - y2.approx (e2 / 2) (half_pos h2)) := by ring1
  rw [hSplit]
  have hTri := normSq_sub_le_sq
    (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
    (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
    (hx (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
    (hy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2))
  have hEq : e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = e1 + e2 := by
    calc e1 / 2 + e2 / 2 + (e1 / 2 + e2 / 2) = (e1 / 2 + e1 / 2) + (e2 / 2 + e2 / 2) := by ring1
      _ = e1 + e2 := by rw [two_halves e1, two_halves e2]
  rwa [hEq] at hTri

/-- Helper: given any `x, y : ComplexVal` and `δ > 0`, returns `e > 0` with `e ≤ 1` and
`normSq ((mul x y).approx e - x.approx e * y.approx e) ≤ δ²` (actually at `e ≤ δ`). -/
private theorem mul_approx_self_close (x y : ComplexVal) {δ : Rational} (hδ : 0 < δ) :
    ∃ (e : Rational) (he : 0 < e), e ≤ δ ∧ e ≤ 1 ∧
      normSq ((mul x y).approx e he - x.approx e he * y.approx e he) ≤ δ ^ 2 := by
  set K := boundOf x + boundOf y + 3
  have hKPos : 0 < K := (mul_denom_pos x y).trans_le (by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (boundOf x + boundOf y + 2))
      (by decide +kernel : (0 : Rational) ≤ 1)
    rw [_root_.add_zero] at h
    have hEq : boundOf x + boundOf y + 2 + 1 = K := by ring1
    rwa [hEq] at h)
  set e := min 1 (δ / K)
  have hePos : 0 < e := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hδ hKPos)
  have he1 : e ≤ 1 := Basic.min_le_left _ _
  have heK : e * K ≤ δ := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right 1 (δ / K)) hKPos.le
    rwa [div_mul_cancel_of_ne δ K hKPos.ne'] at h
  have heLeδ : e ≤ δ := by
    have h1K : (1 : Rational) ≤ K := by
      have h1 := boundOf_ge_two x
      have h2 := boundOf_ge_two y
      have h := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct h1 h2)
        (Basic.le_refl (3 : Rational))
      have h7 : (2 : Rational) + 2 + 3 = 7 := by ring1
      rw [h7] at h
      exact Basic.le_trans _ _ _ (by decide +kernel : (1 : Rational) ≤ 7) h
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1K hePos.le
    rw [_root_.mul_one] at h1
    exact Basic.le_trans _ _ _ h1 heK
  refine ⟨e, hePos, heLeδ, he1, ?_⟩
  have hSub := normSq_mul_approx_sub x y hePos hePos hePos he1
  have hEq : e + (boundOf y + 1) * e + (boundOf x + 1) * e = e * K := by
    change e + (boundOf y + 1) * e + (boundOf x + 1) * e = e * (boundOf x + boundOf y + 3)
    ring1
  rw [hEq] at hSub
  exact Basic.le_trans _ _ _ hSub (sq_mono (Arithmetic.mul_nonneg_direct hePos.le hKPos.le) heK)

/-- Multiplication respects `Eqv`. -/
theorem mul_congr {x1 x2 y1 y2 : ComplexVal} (hx : Eqv x1 x2) (hy : Eqv y1 y2) :
    Eqv (mul x1 y1) (mul x2 y2) := by
  apply eqv_of_approx_close
  intro δ hδ
  set K := boundOf x1 + 3 * boundOf x2 + 3 * boundOf y1 + boundOf y2 + 10
  have hBx1 : 0 ≤ boundOf x1 := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x1)
  have hBx2 : 0 ≤ boundOf x2 := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x2)
  have hBy1 : 0 ≤ boundOf y1 := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y1)
  have hBy2 : 0 ≤ boundOf y2 := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y2)
  have hKGe10 : 10 ≤ K := by
    have hNonneg : 0 ≤ boundOf x1 + 3 * boundOf x2 + 3 * boundOf y1 + boundOf y2 :=
      rat_add_nonneg
        (rat_add_nonneg (rat_add_nonneg hBx1 (Arithmetic.mul_nonneg_direct (by decide +kernel) hBx2))
          (Arithmetic.mul_nonneg_direct (by decide +kernel) hBy1))
        hBy2
    have h := Arithmetic.add_le_add_direct hNonneg (Basic.le_refl (10 : Rational))
    rwa [_root_.zero_add] at h
  have hKPos : 0 < K := (by decide +kernel : (0 : Rational) < 10).trans_le hKGe10
  set e := min 1 (δ / K)
  have hePos : 0 < e := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hδ hKPos)
  have he1 : e ≤ 1 := Basic.min_le_left _ _
  have heK : e * K ≤ δ := by
    have hLe : e ≤ δ / K := Basic.min_le_right _ _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hKPos.le
    rwa [div_mul_cancel_of_ne δ K hKPos.ne'] at h
  have heLeδ : e ≤ δ := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Basic.le_trans _ _ _ (by decide +kernel : (1 : Rational) ≤ 10) hKGe10) hePos.le
    rw [_root_.mul_one] at h1
    exact Basic.le_trans _ _ _ h1 heK
  refine ⟨e, e, hePos, hePos, heLeδ, heLeδ, ?_⟩
  have hA := normSq_mul_approx_sub x1 y1 hePos hePos hePos he1
  have hB := normSq_mul_approx_sub x2 y2 hePos hePos hePos he1
  have hSplit : (mul x1 y1).approx e hePos - (mul x2 y2).approx e hePos =
      ((mul x1 y1).approx e hePos - x1.approx e hePos * y1.approx e hePos) +
        (((x1.approx e hePos - x2.approx e hePos) * y1.approx e hePos +
            x2.approx e hePos * (y1.approx e hePos - y2.approx e hePos)) -
          ((mul x2 y2).approx e hePos - x2.approx e hePos * y2.approx e hePos)) := by ring1
  rw [hSplit]
  have hy1B : normSq (y1.approx e hePos) ≤ (boundOf y1 + 1) ^ 2 :=
    Basic.le_trans _ _ _ ((normLe_boundOf y1).2 e hePos)
      (sq_mono (rat_add_nonneg hBy1 hePos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) he1))
  have hx2B : normSq (x2.approx e hePos) ≤ (boundOf x2 + 1) ^ 2 :=
    Basic.le_trans _ _ _ ((normLe_boundOf x2).2 e hePos)
      (sq_mono (rat_add_nonneg hBx2 hePos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) he1))
  have hMid1 := normSq_mul_le_sq (hx e e hePos hePos) hy1B
  have hMid2 := normSq_mul_le_sq hx2B (hy e e hePos hePos)
  have hMid := normSq_add_le_sq
    (Arithmetic.mul_nonneg_direct (rat_add_nonneg hePos.le hePos.le) (rat_add_nonneg hBy1 (by decide +kernel)))
    (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx2 (by decide +kernel)) (rat_add_nonneg hePos.le hePos.le))
    hMid1 hMid2
  have hRB := normSq_sub_le_sq
    (rat_add_nonneg
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hePos.le hePos.le) (rat_add_nonneg hBy1 (by decide +kernel)))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx2 (by decide +kernel)) (rat_add_nonneg hePos.le hePos.le)))
    (rat_add_nonneg
      (rat_add_nonneg hePos.le (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy2 (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx2 (by decide +kernel)) hePos.le))
    hMid hB
  have hAll := normSq_add_le_sq
    (rat_add_nonneg
      (rat_add_nonneg hePos.le (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy1 (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx1 (by decide +kernel)) hePos.le))
    (rat_add_nonneg
      (rat_add_nonneg
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hePos.le hePos.le) (rat_add_nonneg hBy1 (by decide +kernel)))
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx2 (by decide +kernel)) (rat_add_nonneg hePos.le hePos.le)))
      (rat_add_nonneg
        (rat_add_nonneg hePos.le (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy2 (by decide +kernel)) hePos.le))
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx2 (by decide +kernel)) hePos.le)))
    hA hRB
  have hExp : e + (boundOf y1 + 1) * e + (boundOf x1 + 1) * e +
      ((e + e) * (boundOf y1 + 1) + (boundOf x2 + 1) * (e + e) +
        (e + (boundOf y2 + 1) * e + (boundOf x2 + 1) * e)) = e * K := by
    change _ = e * (boundOf x1 + 3 * boundOf x2 + 3 * boundOf y1 + boundOf y2 + 10)
    ring1
  rw [hExp] at hAll
  exact Basic.le_trans _ _ _ hAll (sq_mono (Arithmetic.mul_nonneg_direct hePos.le hKPos.le) heK)

/-- Scalar multiplication respects `Eqv`. -/
theorem scale_congr {q : Canonical} {x1 x2 : ComplexVal} (h : Eqv x1 x2) :
    Eqv (scale q x1) (scale q x2) :=
  mul_congr (eqv_refl (ofGaussian q)) h

/-- Powers respect `Eqv`. -/
theorem pow_congr {x1 x2 : ComplexVal} (h : Eqv x1 x2) :
    ∀ k : Nat, Eqv (pow x1 k) (pow x2 k)
  | 0 => eqv_refl one
  | k + 1 => mul_congr (pow_congr h k) h

/-- Finite prefix sums respect pointwise `Eqv` below the prefix length. -/
theorem prefixSum_congr_lt {f g : Nat → ComplexVal} :
    ∀ n : Nat, (∀ i, i < n → Eqv (f i) (g i)) → Eqv (prefixSum f n) (prefixSum g n)
  | 0, _ => eqv_refl zero
  | n + 1, h =>
      add_congr (prefixSum_congr_lt n (fun i hi => h i (by omega0))) (h n (Nat.lt_succ_self n))

/-- Finite prefix sums respect global pointwise `Eqv`. -/
theorem prefixSum_congr {f g : Nat → ComplexVal} (h : ∀ i, Eqv (f i) (g i)) (n : Nat) :
    Eqv (prefixSum f n) (prefixSum g n) :=
  prefixSum_congr_lt n (fun i _ => h i)

-- ============================================================================
-- Ring laws up to `Eqv`
-- ============================================================================

/-- Commutativity of addition. -/
theorem add_comm (x y : ComplexVal) : Eqv (add x y) (add y x) := by
  intro e1 e2 h1 h2
  have hSwap : y.approx (e2 / 2) (half_pos h2) + x.approx (e2 / 2) (half_pos h2) =
      x.approx (e2 / 2) (half_pos h2) + y.approx (e2 / 2) (half_pos h2) := by ring1
  change normSq (x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1) -
    (y.approx (e2 / 2) (half_pos h2) + x.approx (e2 / 2) (half_pos h2))) ≤ (e1 + e2) ^ 2
  rw [hSwap]
  exact (add x y).cauchy e1 e2 h1 h2

/-- Associativity of addition. -/
theorem add_assoc (x y z : ComplexVal) : Eqv (add (add x y) z) (add x (add y z)) := by
  apply eqv_of_approx_close
  intro δ hδ
  have hδ4 : 0 < δ / 4 := Field.div_pos_direct hδ (by decide +kernel)
  have hLe : δ / 4 ≤ δ := by
    have h4Pos : (0 : Rational) < 4 := by decide +kernel
    apply (Field.div_le_iff_pos h4Pos).mpr
    have h1 : δ * 1 ≤ δ * 4 := Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) hδ.le
    rwa [_root_.mul_one] at h1
  refine ⟨δ / 4, δ / 4, hδ4, hδ4, hLe, hLe, ?_⟩
  set e := δ / 4
  have hHalf : 0 < e / 2 := half_pos hδ4
  have hQtr : 0 < (e / 2) / 2 := half_pos hHalf
  change normSq (
    (x.approx ((e / 2) / 2) hQtr + y.approx ((e / 2) / 2) hQtr) + z.approx (e / 2) hHalf -
    (x.approx (e / 2) hHalf + (y.approx ((e / 2) / 2) hQtr + z.approx ((e / 2) / 2) hQtr))) ≤ δ ^ 2
  have hSplit :
      (x.approx ((e / 2) / 2) hQtr + y.approx ((e / 2) / 2) hQtr) + z.approx (e / 2) hHalf -
      (x.approx (e / 2) hHalf + (y.approx ((e / 2) / 2) hQtr + z.approx ((e / 2) / 2) hQtr)) =
      (x.approx ((e / 2) / 2) hQtr - x.approx (e / 2) hHalf) +
        (z.approx (e / 2) hHalf - z.approx ((e / 2) / 2) hQtr) := by ring1
  rw [hSplit]
  have hTri := normSq_add_le_sq
    (rat_add_nonneg hQtr.le hHalf.le) (rat_add_nonneg hHalf.le hQtr.le)
    (x.cauchy ((e / 2) / 2) (e / 2) hQtr hHalf) (z.cauchy (e / 2) ((e / 2) / 2) hHalf hQtr)
  have hSumLe : (e / 2) / 2 + e / 2 + (e / 2 + (e / 2) / 2) ≤ δ := by
    have hEq : (e / 2) / 2 + e / 2 + (e / 2 + (e / 2) / 2) = e + e / 2 := by
      calc (e / 2) / 2 + e / 2 + (e / 2 + (e / 2) / 2)
          = ((e / 2) / 2 + (e / 2) / 2) + (e / 2 + e / 2) := by ring1
        _ = e / 2 + e := by rw [two_halves (e / 2), two_halves e]
        _ = e + e / 2 := by ring1
    rw [hEq]
    have hHalfLe : e / 2 ≤ e := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (e / 2)) hHalf.le
      rw [_root_.add_zero, two_halves] at h; exact h
    have h1 := Arithmetic.add_le_add_direct (Basic.le_refl e) hHalfLe
    have h2 : e + e ≤ δ := by
      have h4Pos : (0 : Rational) < 4 := by decide +kernel
      have hEq2 : δ / 4 + δ / 4 = δ / 2 := by
        have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
        have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
        apply mul_right_cancel_of_ne h4Ne
        calc (δ / 4 + δ / 4) * 4 = δ / 4 * 4 + δ / 4 * 4 := by ring1
          _ = δ + δ := by rw [div_mul_cancel_of_ne δ 4 h4Ne]
          _ = (δ / 2 * 2) * 2 := by rw [div_mul_cancel_of_ne δ 2 h2Ne]; ring1
          _ = δ / 2 * 4 := by ring1
      change δ / 4 + δ / 4 ≤ δ
      rw [hEq2]
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (δ / 2)) (half_pos hδ).le
      rw [_root_.add_zero, two_halves] at h; exact h
    exact Basic.le_trans _ _ _ h1 h2
  exact Basic.le_trans _ _ _ hTri
    (sq_mono (rat_add_nonneg (rat_add_nonneg hQtr.le hHalf.le) (rat_add_nonneg hHalf.le hQtr.le)) hSumLe)

/-- Left additive identity. -/
theorem zero_add (x : ComplexVal) : Eqv (add zero x) x := by
  intro e1 e2 h1 h2
  change normSq (0 + x.approx (e1 / 2) (half_pos h1) - x.approx e2 h2) ≤ (e1 + e2) ^ 2
  have hSub : (0 : Canonical) + x.approx (e1 / 2) (half_pos h1) - x.approx e2 h2 =
      x.approx (e1 / 2) (half_pos h1) - x.approx e2 h2 := by ring1
  rw [hSub]
  have hLe : e1 / 2 + e2 ≤ e1 + e2 :=
    Arithmetic.add_le_add_direct (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (e1 / 2)) (half_pos h1).le
      rw [_root_.add_zero, two_halves] at h; exact h) (Basic.le_refl e2)
  exact Basic.le_trans _ _ _ (x.cauchy (e1 / 2) e2 (half_pos h1) h2)
    (sq_mono (rat_add_nonneg (half_pos h1).le h2.le) hLe)

/-- Right additive identity. -/
theorem add_zero (x : ComplexVal) : Eqv (add x zero) x :=
  eqv_trans (add_comm x zero) (zero_add x)

/-- `sub x y` is equivalent to `add x (neg y)`. -/
theorem sub_eqv_add_neg (x y : ComplexVal) : Eqv (sub x y) (add x (neg y)) := by
  intro e1 e2 h1 h2
  change normSq (x.approx (e1 / 2) (half_pos h1) - y.approx (e1 / 2) (half_pos h1) -
    (x.approx (e2 / 2) (half_pos h2) + -y.approx (e2 / 2) (half_pos h2))) ≤ (e1 + e2) ^ 2
  have hEq : x.approx (e2 / 2) (half_pos h2) + -y.approx (e2 / 2) (half_pos h2) =
      x.approx (e2 / 2) (half_pos h2) - y.approx (e2 / 2) (half_pos h2) := by ring1
  rw [hEq]
  exact (sub x y).cauchy e1 e2 h1 h2

/-- Double negation is equivalent to the identity. -/
theorem neg_neg_eqv (x : ComplexVal) : Eqv (neg (neg x)) x := by
  intro e1 e2 h1 h2
  change normSq (-(-x.approx e1 h1) - x.approx e2 h2) ≤ (e1 + e2) ^ 2
  have hEq : -(-x.approx e1 h1) - x.approx e2 h2 = x.approx e1 h1 - x.approx e2 h2 := by ring1
  rw [hEq]
  exact x.cauchy e1 e2 h1 h2

/-- Self-subtraction is equivalent to `zero`. -/
theorem sub_self_eqv_zero (x : ComplexVal) : Eqv (sub x x) zero := by
  intro e1 e2 h1 h2
  change normSq (x.approx (e1 / 2) (half_pos h1) - x.approx (e1 / 2) (half_pos h1) - 0) ≤ (e1 + e2) ^ 2
  have h0 : x.approx (e1 / 2) (half_pos h1) - x.approx (e1 / 2) (half_pos h1) - 0 = 0 := by ring1
  rw [h0, normSq_zero]
  exact Arithmetic.sq_nonneg_direct (e1 + e2)

/-- Additive inverse law: `add x (neg x)` is equivalent to `zero`. -/
theorem add_neg_eqv_zero (x : ComplexVal) : Eqv (add x (neg x)) zero :=
  eqv_trans (eqv_symm (sub_eqv_add_neg x x)) (sub_self_eqv_zero x)

/-- Negation distributes over addition. -/
theorem neg_add (x y : ComplexVal) : Eqv (neg (add x y)) (add (neg x) (neg y)) := by
  intro e1 e2 h1 h2
  change normSq (-(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1)) -
    (-x.approx (e2 / 2) (half_pos h2) + -y.approx (e2 / 2) (half_pos h2))) ≤ (e1 + e2) ^ 2
  have hEq : -(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1)) -
      (-x.approx (e2 / 2) (half_pos h2) + -y.approx (e2 / 2) (half_pos h2)) =
    -(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1) -
      (x.approx (e2 / 2) (half_pos h2) + y.approx (e2 / 2) (half_pos h2))) := by ring1
  rw [hEq, normSq_neg]
  exact (add x y).cauchy e1 e2 h1 h2

/-- Negating a difference reverses its operands. -/
theorem neg_sub (x y : ComplexVal) : Eqv (neg (sub x y)) (sub y x) :=
  eqv_trans (neg_congr (sub_eqv_add_neg x y))
    (eqv_trans (neg_add x (neg y))
      (eqv_trans (add_congr (eqv_refl _) (neg_neg_eqv y))
        (eqv_trans (add_comm (neg x) y) (eqv_symm (sub_eqv_add_neg y x)))))

/-- Telescoping identity: `(a - b) + (b - c)` is equivalent to `a - c`. -/
theorem add_sub_sub (a b c : ComplexVal) : Eqv (add (sub a b) (sub b c)) (sub a c) :=
  eqv_trans (add_congr (sub_eqv_add_neg a b) (sub_eqv_add_neg b c))
    (eqv_trans (add_assoc a (neg b) (add b (neg c)))
      (eqv_trans (add_congr (eqv_refl a)
        (eqv_trans (eqv_symm (add_assoc (neg b) b (neg c)))
          (eqv_trans (add_congr (eqv_trans (add_comm (neg b) b) (add_neg_eqv_zero b)) (eqv_refl _))
            (zero_add (neg c)))))
        (eqv_symm (sub_eqv_add_neg a c))))

/-- Modulus upper bounds on differences are symmetric in the operands. -/
theorem normLe_sub_symm {x y : ComplexVal} {r : Rational} (h : NormLe (sub x y) r) :
    NormLe (sub y x) r :=
  normLe_of_eqv (neg_sub x y) (normLe_neg h)

/-- Triangle inequality for difference modulus bounds. -/
theorem normLe_sub_trans {a b c : ComplexVal} {r1 r2 : Rational}
    (h1 : NormLe (sub a b) r1) (h2 : NormLe (sub b c) r2) :
    NormLe (sub a c) (r1 + r2) :=
  normLe_of_eqv (add_sub_sub a b c) (normLe_add h1 h2)

/-- Commutativity of multiplication. -/
theorem mul_comm (x y : ComplexVal) : Eqv (mul x y) (mul y x) := by
  apply eqv_of_approx_close
  intro δ hδ
  have hHalf : 0 < δ / 2 := half_pos hδ
  rcases mul_approx_self_close x y hHalf with ⟨e1, he1, he1Le, he11, hA⟩
  rcases mul_approx_self_close y x hHalf with ⟨e2, he2, he2Le, he21, hB⟩
  set K := boundOf x + boundOf y + 3
  have hKGe7 : 7 ≤ K := by
    have h := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (boundOf_ge_two x) (boundOf_ge_two y))
      (Basic.le_refl (3 : Rational))
    have hL : (2 : Rational) + 2 + 3 = 7 := by ring1
    rwa [hL] at h
  have hKPos : 0 < K := (by decide +kernel : (0 : Rational) < 7).trans_le hKGe7
  set e := min 1 (δ / (2 * K))
  have h2KPos : 0 < 2 * K := Arithmetic.mul_pos_direct (by decide +kernel) hKPos
  have hePos : 0 < e := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hδ h2KPos)
  have he1' : e ≤ 1 := Basic.min_le_left _ _
  have he2K : e * (2 * K) ≤ δ := by
    have hLe : e ≤ δ / (2 * K) := Basic.min_le_right _ _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe h2KPos.le
    rwa [div_mul_cancel_of_ne δ (2 * K) h2KPos.ne'] at h
  have heLeδ : e ≤ δ := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Basic.le_trans _ _ _ (by decide +kernel : (1 : Rational) ≤ 14)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hKGe7 (by decide +kernel : (0 : Rational) ≤ 2)))
      hePos.le
    rw [_root_.mul_one] at h1
    exact Basic.le_trans _ _ _ h1 he2K
  refine ⟨e, e, hePos, hePos, heLeδ, heLeδ, ?_⟩
  have h1 := normSq_mul_approx_sub x y hePos hePos hePos he1'
  have h2 := normSq_mul_approx_sub y x hePos hePos hePos he1'
  have hSplit : (mul x y).approx e hePos - (mul y x).approx e hePos =
      ((mul x y).approx e hePos - x.approx e hePos * y.approx e hePos) -
        ((mul y x).approx e hePos - y.approx e hePos * x.approx e hePos) := by ring1
  rw [hSplit]
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hBy1 : 0 ≤ boundOf y + 1 := rat_add_nonneg hBy (by decide +kernel)
  have hBx1 : 0 ≤ boundOf x + 1 := rat_add_nonneg hBx (by decide +kernel)
  have hTri := normSq_sub_le_sq
    (rat_add_nonneg (rat_add_nonneg hePos.le (Arithmetic.mul_nonneg_direct hBy1 hePos.le))
      (Arithmetic.mul_nonneg_direct hBx1 hePos.le))
    (rat_add_nonneg (rat_add_nonneg hePos.le (Arithmetic.mul_nonneg_direct hBx1 hePos.le))
      (Arithmetic.mul_nonneg_direct hBy1 hePos.le))
    h1 h2
  have hEq : e + (boundOf y + 1) * e + (boundOf x + 1) * e +
      (e + (boundOf x + 1) * e + (boundOf y + 1) * e) = e * (2 * K) := by
    change _ = e * (2 * (boundOf x + boundOf y + 3))
    ring1
  rw [hEq] at hTri
  exact Basic.le_trans _ _ _ hTri (sq_mono (Arithmetic.mul_nonneg_direct hePos.le h2KPos.le) he2K)

/-- Associativity of multiplication. -/
theorem mul_assoc (x y z : ComplexVal) : Eqv (mul (mul x y) z) (mul x (mul y z)) := by
  apply eqv_of_approx_close
  intro δ hδ
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hBz : 0 ≤ boundOf z := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two z)
  have hBxy : 0 ≤ boundOf (mul x y) := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two _)
  have hByz : 0 ≤ boundOf (mul y z) := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two _)
  set C1 := boundOf z + 1 + boundOf (mul x y) + 2
  set C2 := (boundOf x + boundOf y + 3) * (boundOf z + 1)
  set C3 := (boundOf x + 1) * (boundOf y + boundOf z + 3)
  set C4 := boundOf (mul y z) + 1 + boundOf x + 2
  set K := C1 + C2 + C3 + C4
  have hKGe1 : 1 ≤ K := by
    have hC1 : 1 ≤ C1 := by
      have h := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (rat_add_nonneg hBz (by decide +kernel : (0 : Rational) ≤ 1)) hBxy)
        (Basic.le_refl (2 : Rational))
      have h02 : (0 : Rational) + 0 + 2 = 2 := by ring1
      rw [h02] at h
      exact Basic.le_trans _ _ _ (by decide +kernel : (1 : Rational) ≤ 2) h
    have hC2 : 0 ≤ C2 := Arithmetic.mul_nonneg_direct
      (rat_add_nonneg (rat_add_nonneg hBx hBy) (by decide +kernel)) (rat_add_nonneg hBz (by decide +kernel))
    have hC3 : 0 ≤ C3 := Arithmetic.mul_nonneg_direct
      (rat_add_nonneg hBx (by decide +kernel)) (rat_add_nonneg (rat_add_nonneg hBy hBz) (by decide +kernel))
    have hC4 : 0 ≤ C4 := rat_add_nonneg
      (rat_add_nonneg (rat_add_nonneg hByz (by decide +kernel)) hBx) (by decide +kernel)
    have h := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hC1 hC2) hC3) hC4
    have hL : (1 : Rational) + 0 + 0 + 0 = 1 := by ring1
    rwa [hL] at h
  have hKPos : 0 < K := (by decide +kernel : (0 : Rational) < 1).trans_le hKGe1
  set e := min 1 (δ / K)
  have hePos : 0 < e := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hδ hKPos)
  have he1 : e ≤ 1 := Basic.min_le_left _ _
  have heK : e * K ≤ δ := by
    have hLe : e ≤ δ / K := Basic.min_le_right _ _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hKPos.le
    rwa [div_mul_cancel_of_ne δ K hKPos.ne'] at h
  have heLeδ : e ≤ δ := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hKGe1 hePos.le
    rw [_root_.mul_one] at h1
    exact Basic.le_trans _ _ _ h1 heK
  refine ⟨e, e, hePos, hePos, heLeδ, heLeδ, ?_⟩
  have hA := normSq_mul_approx_sub (mul x y) z hePos hePos hePos he1
  have hB := normSq_mul_approx_sub x y hePos hePos hePos he1
  have hC := normSq_mul_approx_sub y z hePos hePos hePos he1
  have hD := normSq_mul_approx_sub x (mul y z) hePos hePos hePos he1
  have hzB : normSq (z.approx e hePos) ≤ (boundOf z + 1) ^ 2 :=
    Basic.le_trans _ _ _ ((normLe_boundOf z).2 e hePos)
      (sq_mono (rat_add_nonneg hBz hePos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) he1))
  have hxB : normSq (x.approx e hePos) ≤ (boundOf x + 1) ^ 2 :=
    Basic.le_trans _ _ _ ((normLe_boundOf x).2 e hePos)
      (sq_mono (rat_add_nonneg hBx hePos.le) (Arithmetic.add_le_add_direct (Basic.le_refl _) he1))
  have hBZ := normSq_mul_le_sq hB hzB
  have hXC := normSq_mul_le_sq hxB hC
  have hSplit : (mul (mul x y) z).approx e hePos - (mul x (mul y z)).approx e hePos =
      (((mul (mul x y) z).approx e hePos - (mul x y).approx e hePos * z.approx e hePos) +
        (((mul x y).approx e hePos - x.approx e hePos * y.approx e hePos) * z.approx e hePos)) -
      ((x.approx e hePos * ((mul y z).approx e hePos - y.approx e hePos * z.approx e hePos)) +
        ((mul x (mul y z)).approx e hePos - x.approx e hePos * (mul y z).approx e hePos)) := by ring1
  rw [hSplit]
  have hr1 : 0 ≤ e + (boundOf z + 1) * e + (boundOf (mul x y) + 1) * e :=
    rat_add_nonneg (rat_add_nonneg hePos.le
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBz (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBxy (by decide +kernel)) hePos.le)
  have hr2 : 0 ≤ (e + (boundOf y + 1) * e + (boundOf x + 1) * e) * (boundOf z + 1) :=
    Arithmetic.mul_nonneg_direct
      (rat_add_nonneg (rat_add_nonneg hePos.le
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hePos.le))
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hePos.le))
      (rat_add_nonneg hBz (by decide +kernel))
  have hr3 : 0 ≤ (boundOf x + 1) * (e + (boundOf z + 1) * e + (boundOf y + 1) * e) :=
    Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel))
      (rat_add_nonneg (rat_add_nonneg hePos.le
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBz (by decide +kernel)) hePos.le))
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hePos.le))
  have hr4 : 0 ≤ e + (boundOf (mul y z) + 1) * e + (boundOf x + 1) * e :=
    rat_add_nonneg (rat_add_nonneg hePos.le
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hByz (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hePos.le)
  have hAll := normSq_sub_le_sq (rat_add_nonneg hr1 hr2) (rat_add_nonneg hr3 hr4)
    (normSq_add_le_sq hr1 hr2 hA hBZ) (normSq_add_le_sq hr3 hr4 hXC hD)
  have hEq : (e + (boundOf z + 1) * e + (boundOf (mul x y) + 1) * e +
      (e + (boundOf y + 1) * e + (boundOf x + 1) * e) * (boundOf z + 1)) +
      ((boundOf x + 1) * (e + (boundOf z + 1) * e + (boundOf y + 1) * e) +
        (e + (boundOf (mul y z) + 1) * e + (boundOf x + 1) * e)) = e * K := by
    change _ = e * (
      (boundOf z + 1 + boundOf (mul x y) + 2) +
      (boundOf x + boundOf y + 3) * (boundOf z + 1) +
      (boundOf x + 1) * (boundOf y + boundOf z + 3) +
      (boundOf (mul y z) + 1 + boundOf x + 2))
    ring1
  rw [hEq] at hAll
  exact Basic.le_trans _ _ _ hAll (sq_mono (Arithmetic.mul_nonneg_direct hePos.le hKPos.le) heK)

/-- Left multiplicative identity. -/
theorem one_mul (x : ComplexVal) : Eqv (mul one x) x := by
  apply eqv_of_approx_close
  intro δ hδ
  rcases mul_approx_self_close one x hδ with ⟨e, he, heLe, _, hSub⟩
  refine ⟨e, e, he, he, heLe, heLe, ?_⟩
  have h1 : (one.approx e he) * x.approx e he = x.approx e he := by
    change (1 : Canonical) * x.approx e he = x.approx e he; ring1
  rwa [h1] at hSub

/-- Right multiplicative identity. -/
theorem mul_one (x : ComplexVal) : Eqv (mul x one) x :=
  eqv_trans (mul_comm x one) (one_mul x)

/-- Left zero absorption. -/
theorem zero_mul (x : ComplexVal) : Eqv (mul zero x) zero := by
  apply eqv_of_approx_close
  intro δ hδ
  rcases mul_approx_self_close zero x hδ with ⟨e, he, heLe, _, hSub⟩
  refine ⟨e, e, he, he, heLe, heLe, ?_⟩
  have h0 : (zero.approx e he) * x.approx e he = zero.approx e he := by
    change (0 : Canonical) * x.approx e he = 0; ring1
  rwa [h0] at hSub

/-- Right zero absorption. -/
theorem mul_zero (x : ComplexVal) : Eqv (mul x zero) zero :=
  eqv_trans (mul_comm x zero) (zero_mul x)

/-- Left distributivity of multiplication over addition. -/
theorem left_distrib (x y z : ComplexVal) :
    Eqv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  apply eqv_of_approx_close
  intro δ hδ
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hBz : 0 ≤ boundOf z := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two z)
  have hByz : 0 ≤ boundOf (add y z) := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two _)
  set K := boundOf (add y z) + boundOf y + boundOf z + 3 * boundOf x + 9
  have hKGe9 : 9 ≤ K := by
    have hNonneg : 0 ≤ boundOf (add y z) + boundOf y + boundOf z + 3 * boundOf x :=
      rat_add_nonneg (rat_add_nonneg (rat_add_nonneg hByz hBy) hBz)
        (Arithmetic.mul_nonneg_direct (by decide +kernel) hBx)
    have h := Arithmetic.add_le_add_direct hNonneg (Basic.le_refl (9 : Rational))
    rwa [_root_.zero_add] at h
  have hKPos : 0 < K := (by decide +kernel : (0 : Rational) < 9).trans_le hKGe9
  set e := min 1 (δ / K)
  have hePos : 0 < e := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hδ hKPos)
  have he1 : e ≤ 1 := Basic.min_le_left _ _
  have heK : e * K ≤ δ := by
    have hLe : e ≤ δ / K := Basic.min_le_right _ _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hKPos.le
    rwa [div_mul_cancel_of_ne δ K hKPos.ne'] at h
  have heLeδ : e ≤ δ := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Basic.le_trans _ _ _ (by decide +kernel : (1 : Rational) ≤ 9) hKGe9) hePos.le
    rw [_root_.mul_one] at h1
    exact Basic.le_trans _ _ _ h1 heK
  refine ⟨e, e, hePos, hePos, heLeδ, heLeδ, ?_⟩
  have hHalf : 0 < e / 2 := half_pos hePos
  have hA := normSq_mul_approx_sub x (add y z) hePos hePos hePos he1
  have hB := normSq_mul_approx_sub x y hHalf hePos hHalf he1
  have hC := normSq_mul_approx_sub x z hHalf hePos hHalf he1
  change normSq ((mul x (add y z)).approx e hePos -
    ((mul x y).approx (e / 2) hHalf + (mul x z).approx (e / 2) hHalf)) ≤ δ ^ 2
  have hSplit :
      (mul x (add y z)).approx e hePos -
        ((mul x y).approx (e / 2) hHalf + (mul x z).approx (e / 2) hHalf) =
      ((mul x (add y z)).approx e hePos -
        x.approx e hePos * (y.approx (e / 2) hHalf + z.approx (e / 2) hHalf)) -
      (((mul x y).approx (e / 2) hHalf - x.approx e hePos * y.approx (e / 2) hHalf) +
        ((mul x z).approx (e / 2) hHalf - x.approx e hePos * z.approx (e / 2) hHalf)) := by ring1
  rw [hSplit]
  have hrA : 0 ≤ e + (boundOf (add y z) + 1) * e + (boundOf x + 1) * e :=
    rat_add_nonneg (rat_add_nonneg hePos.le
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hByz (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hePos.le)
  have hrB : 0 ≤ e / 2 + (boundOf y + 1) * e + (boundOf x + 1) * (e / 2) :=
    rat_add_nonneg (rat_add_nonneg hHalf.le
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hHalf.le)
  have hrC : 0 ≤ e / 2 + (boundOf z + 1) * e + (boundOf x + 1) * (e / 2) :=
    rat_add_nonneg (rat_add_nonneg hHalf.le
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBz (by decide +kernel)) hePos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) hHalf.le)
  have hAll := normSq_sub_le_sq hrA (rat_add_nonneg hrB hrC) hA (normSq_add_le_sq hrB hrC hB hC)
  have hSumLe :
      e + (boundOf (add y z) + 1) * e + (boundOf x + 1) * e +
        (e / 2 + (boundOf y + 1) * e + (boundOf x + 1) * (e / 2) +
          (e / 2 + (boundOf z + 1) * e + (boundOf x + 1) * (e / 2))) ≤ e * K := by
    have hExp :
        e + (boundOf (add y z) + 1) * e + (boundOf x + 1) * e +
          (e / 2 + (boundOf y + 1) * e + (boundOf x + 1) * (e / 2) +
            (e / 2 + (boundOf z + 1) * e + (boundOf x + 1) * (e / 2))) =
        e * (boundOf (add y z) + boundOf y + boundOf z + 2 * boundOf x + 7) := by
      calc _ = e * (boundOf (add y z) + boundOf y + boundOf z + boundOf x + 5) +
            (e / 2 + e / 2) + (boundOf x + 1) * (e / 2 + e / 2) := by ring1
        _ = e * (boundOf (add y z) + boundOf y + boundOf z + boundOf x + 5) +
            e + (boundOf x + 1) * e := by rw [two_halves e]
        _ = e * (boundOf (add y z) + boundOf y + boundOf z + 2 * boundOf x + 7) := by ring1
    rw [hExp]
    apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ hePos.le
    have hDiff : K - (boundOf (add y z) + boundOf y + boundOf z + 2 * boundOf x + 7) =
        boundOf x + 2 := by
      change (boundOf (add y z) + boundOf y + boundOf z + 3 * boundOf x + 9) - _ = _
      ring1
    exact Arithmetic.le_of_sub_nonneg_direct
      (hDiff.symm ▸ rat_add_nonneg hBx (by decide +kernel : (0 : Rational) ≤ 2))
  exact Basic.le_trans _ _ _ hAll
    (sq_mono (rat_add_nonneg hrA (rat_add_nonneg hrB hrC)) (Basic.le_trans _ _ _ hSumLe heK))

/-- Right distributivity of multiplication over addition. -/
theorem right_distrib (x y z : ComplexVal) :
    Eqv (mul (add x y) z) (add (mul x z) (mul y z)) :=
  eqv_trans (mul_comm (add x y) z)
    (eqv_trans (left_distrib z x y) (add_congr (mul_comm z x) (mul_comm z y)))

/-- Negation distributes into left multiplication. -/
theorem neg_mul (x y : ComplexVal) : Eqv (mul (neg x) y) (neg (mul x y)) := by
  have hSum : Eqv (add (mul (neg x) y) (mul x y)) zero :=
    eqv_trans (eqv_symm (right_distrib (neg x) x y))
      (eqv_trans (mul_congr (eqv_trans (add_comm (neg x) x) (add_neg_eqv_zero x)) (eqv_refl y))
        (zero_mul y))
  have h1 : Eqv (add (add (mul (neg x) y) (mul x y)) (neg (mul x y))) (neg (mul x y)) :=
    eqv_trans (add_congr hSum (eqv_refl _)) (zero_add _)
  have h2 : Eqv (add (add (mul (neg x) y) (mul x y)) (neg (mul x y))) (mul (neg x) y) :=
    eqv_trans (add_assoc _ _ _)
      (eqv_trans (add_congr (eqv_refl _) (add_neg_eqv_zero _)) (add_zero _))
  exact eqv_trans (eqv_symm h2) h1

/-- Negation distributes into right multiplication. -/
theorem mul_neg (x y : ComplexVal) : Eqv (mul x (neg y)) (neg (mul x y)) :=
  eqv_trans (mul_comm x (neg y)) (eqv_trans (neg_mul y x) (neg_congr (mul_comm y x)))

/-- Left distributivity of multiplication over subtraction. -/
theorem left_distrib_sub (x y z : ComplexVal) :
    Eqv (mul x (sub y z)) (sub (mul x y) (mul x z)) :=
  eqv_trans (mul_congr (eqv_refl x) (sub_eqv_add_neg y z))
    (eqv_trans (left_distrib x y (neg z))
      (eqv_trans (add_congr (eqv_refl _) (mul_neg x z)) (eqv_symm (sub_eqv_add_neg _ _))))

/-- Right distributivity of multiplication over subtraction. -/
theorem right_distrib_sub (x y z : ComplexVal) :
    Eqv (mul (sub x y) z) (sub (mul x z) (mul y z)) :=
  eqv_trans (mul_comm (sub x y) z)
    (eqv_trans (left_distrib_sub z x y) (sub_congr (mul_comm z x) (mul_comm z y)))

/-- Multiplicative inverse law: `mul x (inv x δ hδ hGe)` is equivalent to `one`. -/
theorem mul_inv_eqv_one {x : ComplexVal} {δ : Rational} (hδ : 0 < δ) (hGe : NormGe x δ) :
    Eqv (mul x (inv x δ hδ hGe)) one := by
  set y := inv x δ hδ hGe
  apply eqv_of_approx_close
  intro eps hEps
  have hBx : 0 ≤ boundOf x := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two x)
  have hBy : 0 ≤ boundOf y := Basic.le_trans _ _ _ (by decide +kernel) (boundOf_ge_two y)
  have hδ2Pos : 0 < δ ^ 2 := by
    have h := Arithmetic.mul_pos_direct hδ hδ
    have hEq : δ * δ = δ ^ 2 := by ring1
    rwa [hEq] at h
  set K := 1 + (boundOf y + 1) * (δ ^ 2 / 4) + (boundOf x + 1)
  have hKGe1 : 1 ≤ K := by
    have hNonneg : 0 ≤ (boundOf y + 1) * (δ ^ 2 / 4) + (boundOf x + 1) :=
      rat_add_nonneg
        (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel))
          (Field.div_pos_direct hδ2Pos (by decide +kernel)).le)
        (rat_add_nonneg hBx (by decide +kernel))
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) hNonneg
    rw [_root_.add_zero] at h
    have hEq : 1 + ((boundOf y + 1) * (δ ^ 2 / 4) + (boundOf x + 1)) = K := by ring1
    rwa [hEq] at h
  have hKPos : 0 < K := (by decide +kernel : (0 : Rational) < 1).trans_le hKGe1
  set t := min (min 1 (4 / δ ^ 2)) (eps / K)
  have htPos : 0 < t :=
    Basic.lt_min (Basic.lt_min (by decide +kernel) (Field.div_pos_direct (by decide +kernel) hδ2Pos))
      (Field.div_pos_direct hEps hKPos)
  have ht1 : t ≤ 1 := Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_left _ _)
  have ht4 : t ≤ 4 / δ ^ 2 := Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_right _ _)
  have htK : t * K ≤ eps := by
    have hLe : t ≤ eps / K := Basic.min_le_right _ _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hKPos.le
    rwa [div_mul_cancel_of_ne eps K hKPos.ne'] at h
  have htLeEps : t ≤ eps := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hKGe1 htPos.le
    rw [_root_.mul_one] at h1
    exact Basic.le_trans _ _ _ h1 htK
  set s := invStep δ t
  have hsPos : 0 < s := invStep_pos hδ htPos
  have hsLeT : s ≤ t * (δ ^ 2 / 4) := by
    have h : s ≤ t * δ ^ 2 / 4 := Basic.min_le_right (δ / 2) (t * δ ^ 2 / 4)
    have hEq : t * δ ^ 2 / 4 = t * (δ ^ 2 / 4) := by
      have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
      apply mul_right_cancel_of_ne h4Ne
      rw [div_mul_cancel_of_ne (t * δ ^ 2) 4 h4Ne]
      symm
      calc t * (δ ^ 2 / 4) * 4 = t * (δ ^ 2 / 4 * 4) := by ring1
        _ = t * δ ^ 2 := by rw [div_mul_cancel_of_ne (δ ^ 2) 4 h4Ne]
    rwa [hEq] at h
  have hs1 : s ≤ 1 := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct ht4
      (Field.div_pos_direct hδ2Pos (by decide +kernel : (0 : Rational) < 4)).le
    have hEq : 4 / δ ^ 2 * (δ ^ 2 / 4) = 1 := by
      have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
      apply mul_right_cancel_of_ne (Arithmetic.mul_pos_direct hδ2Pos (by decide +kernel : (0 : Rational) < 4)).ne'
      calc 4 / δ ^ 2 * (δ ^ 2 / 4) * (δ ^ 2 * 4)
          = (4 / δ ^ 2 * δ ^ 2) * (δ ^ 2 / 4 * 4) := by ring1
        _ = 4 * δ ^ 2 := by
            rw [div_mul_cancel_of_ne 4 (δ ^ 2) hδ2Pos.ne', div_mul_cancel_of_ne (δ ^ 2) 4 h4Ne]
        _ = 1 * (δ ^ 2 * 4) := by ring1
    rw [hEq] at h1
    exact Basic.le_trans _ _ _ hsLeT h1
  refine ⟨t, t, htPos, htPos, htLeEps, htLeEps, ?_⟩
  have hSub := normSq_mul_approx_sub x y htPos hsPos htPos hs1
  have hLower := inv_approx_lower x hδ htPos hGe
  have hInvNe := (normSq_inv_le_sq (half_pos hδ) hLower).1
  have hProdOne : x.approx s hsPos * y.approx t htPos = 1 := by
    change x.approx s hsPos * (x.approx s hsPos)⁻¹ = 1
    have hComm : x.approx s hsPos * (x.approx s hsPos)⁻¹ = (x.approx s hsPos)⁻¹ * x.approx s hsPos := by ring1
    rw [hComm]
    exact Canonical.inv_mul_cancel (x.approx s hsPos) hInvNe
  change normSq ((mul x y).approx t htPos - 1) ≤ eps ^ 2
  rw [← hProdOne]
  have hBoundLe : t + (boundOf y + 1) * s + (boundOf x + 1) * t ≤ t * K := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hsLeT
      (rat_add_nonneg hBy (by decide +kernel : (0 : Rational) ≤ 1))
    have h2 := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl t) h1) (Basic.le_refl ((boundOf x + 1) * t))
    have hR : t + (boundOf y + 1) * (t * (δ ^ 2 / 4)) + (boundOf x + 1) * t = t * K := by
      change _ = t * (1 + (boundOf y + 1) * (δ ^ 2 / 4) + (boundOf x + 1))
      ring1
    rwa [hR] at h2
  have hrNonneg : 0 ≤ t + (boundOf y + 1) * s + (boundOf x + 1) * t :=
    rat_add_nonneg (rat_add_nonneg htPos.le
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBy (by decide +kernel)) hsPos.le))
      (Arithmetic.mul_nonneg_direct (rat_add_nonneg hBx (by decide +kernel)) htPos.le)
  exact Basic.le_trans _ _ _ hSub (sq_mono hrNonneg (Basic.le_trans _ _ _ hBoundLe htK))

/-- Left multiplicative inverse law: `mul (inv x δ hδ hGe) x` is equivalent to `one`. -/
theorem inv_mul_eqv_one {x : ComplexVal} {δ : Rational} (hδ : 0 < δ) (hGe : NormGe x δ) :
    Eqv (mul (inv x δ hδ hGe) x) one :=
  eqv_trans (mul_comm _ _) (mul_inv_eqv_one hδ hGe)

/-- Inversion respects `Eqv` (independently of the chosen positive lower bounds). -/
theorem inv_congr {x1 x2 : ComplexVal} {δ1 δ2 : Rational}
    (h1 : 0 < δ1) (h2 : 0 < δ2) (hGe1 : NormGe x1 δ1) (hGe2 : NormGe x2 δ2)
    (hx : Eqv x1 x2) : Eqv (inv x1 δ1 h1 hGe1) (inv x2 δ2 h2 hGe2) := by
  set y1 := inv x1 δ1 h1 hGe1
  set y2 := inv x2 δ2 h2 hGe2
  have hStep1 : Eqv y1 (mul y1 (mul x2 y2)) :=
    eqv_trans (eqv_symm (mul_one y1)) (mul_congr (eqv_refl y1) (eqv_symm (mul_inv_eqv_one h2 hGe2)))
  have hStep2 : Eqv (mul y1 (mul x2 y2)) (mul (mul y1 x1) y2) :=
    eqv_trans (eqv_symm (mul_assoc y1 x2 y2)) (mul_congr (mul_congr (eqv_refl y1) (eqv_symm hx)) (eqv_refl y2))
  have hStep3 : Eqv (mul (mul y1 x1) y2) y2 :=
    eqv_trans (mul_congr (inv_mul_eqv_one h1 hGe1) (eqv_refl y2)) (one_mul y2)
  exact eqv_trans hStep1 (eqv_trans hStep2 hStep3)

-- ============================================================================
-- Embedding homomorphisms (`ofGaussian`)
-- ============================================================================

/-- `ofGaussian` preserves addition. -/
theorem ofGaussian_add (p q : Canonical) : Eqv (ofGaussian (p + q)) (add (ofGaussian p) (ofGaussian q)) := by
  intro e1 e2 _ _
  change normSq ((p + q) - (p + q)) ≤ (e1 + e2) ^ 2
  have h0 : p + q - (p + q) = 0 := by ring1
  rw [h0, normSq_zero]; exact Arithmetic.sq_nonneg_direct _

/-- `ofGaussian` preserves negation. -/
theorem ofGaussian_neg (p : Canonical) : Eqv (ofGaussian (-p)) (neg (ofGaussian p)) := by
  intro e1 e2 _ _
  change normSq (-p - -p) ≤ (e1 + e2) ^ 2
  have h0 : -p - -p = 0 := by ring1
  rw [h0, normSq_zero]; exact Arithmetic.sq_nonneg_direct _

/-- `ofGaussian` preserves subtraction. -/
theorem ofGaussian_sub (p q : Canonical) : Eqv (ofGaussian (p - q)) (sub (ofGaussian p) (ofGaussian q)) := by
  intro e1 e2 _ _
  change normSq ((p - q) - (p - q)) ≤ (e1 + e2) ^ 2
  have h0 : p - q - (p - q) = 0 := by ring1
  rw [h0, normSq_zero]; exact Arithmetic.sq_nonneg_direct _

/-- `ofGaussian` preserves multiplication. -/
theorem ofGaussian_mul (p q : Canonical) : Eqv (ofGaussian (p * q)) (mul (ofGaussian p) (ofGaussian q)) := by
  intro e1 e2 _ _
  change normSq (p * q - p * q) ≤ (e1 + e2) ^ 2
  have h0 : p * q - p * q = 0 := by ring1
  rw [h0, normSq_zero]; exact Arithmetic.sq_nonneg_direct _

/-- `ofGaussian` preserves natural powers. -/
theorem ofGaussian_pow (p : Canonical) : ∀ k : Nat, Eqv (ofGaussian (p ^ k)) (pow (ofGaussian p) k)
  | 0 => by rw [pow_zero]; exact eqv_refl one
  | k + 1 => by
      rw [pow_succ]
      exact eqv_trans (ofGaussian_mul (p ^ k) p) (mul_congr (ofGaussian_pow p k) (eqv_refl _))

/-- `ofGaussian` commutes with finite prefix sums. -/
theorem prefixSum_ofGaussian (f : Nat → Canonical) :
    ∀ n : Nat, Eqv (ofGaussian (Prefix.sum f n)) (prefixSum (fun i => ofGaussian (f i)) n)
  | 0 => eqv_refl zero
  | n + 1 => by
      rw [Prefix.sum_succ]
      exact eqv_trans (ofGaussian_add (Prefix.sum f n) (f n))
        (add_congr (prefixSum_ofGaussian f n) (eqv_refl _))

/-- Power of a product is the product of powers. -/
theorem mul_pow_eqv (x y : ComplexVal) :
    ∀ k : Nat, Eqv (pow (mul x y) k) (mul (pow x k) (pow y k))
  | 0 => eqv_symm (one_mul one)
  | k + 1 => by
      have ih := mul_pow_eqv x y k
      have h1 : Eqv (mul (pow (mul x y) k) (mul x y)) (mul (mul (pow x k) (pow y k)) (mul x y)) :=
        mul_congr ih (eqv_refl _)
      have h2 : Eqv (mul (mul (pow x k) (pow y k)) (mul x y))
          (mul (mul (pow x k) x) (mul (pow y k) y)) := by
        have ha := mul_assoc (pow x k) (pow y k) (mul x y)
        have hb : Eqv (mul (pow y k) (mul x y)) (mul x (mul (pow y k) y)) :=
          eqv_trans (eqv_symm (mul_assoc (pow y k) x y))
            (eqv_trans (mul_congr (mul_comm (pow y k) x) (eqv_refl y)) (mul_assoc x (pow y k) y))
        exact eqv_trans ha (eqv_trans (mul_congr (eqv_refl _) hb) (eqv_symm (mul_assoc _ _ _)))
      exact eqv_trans h1 h2

/-- Power addition law: `pow x (m + n)` is equivalent to `mul (pow x m) (pow x n)`. -/
theorem pow_add_eqv (x : ComplexVal) (m : Nat) :
    ∀ n : Nat, Eqv (pow x (m + n)) (mul (pow x m) (pow x n))
  | 0 => eqv_symm (mul_one (pow x m))
  | n + 1 => by
      have h1 : pow x (m + (n + 1)) = mul (pow x (m + n)) x := rfl
      rw [h1]
      exact eqv_trans (mul_congr (pow_add_eqv x m n) (eqv_refl x)) (mul_assoc (pow x m) (pow x n) x)

/-- Every natural power of `one` is equivalent to `one`. -/
theorem pow_one_base : ∀ k : Nat, Eqv (pow one k) one
  | 0 => eqv_refl one
  | k + 1 => eqv_trans (mul_congr (pow_one_base k) (eqv_refl one)) (mul_one one)

-- ============================================================================
-- Finite prefix sum laws
-- ============================================================================

/-- Empty prefix sum is `zero`. -/
@[simp] theorem prefixSum_zero (f : Nat → ComplexVal) : prefixSum f 0 = zero := rfl

/-- Step equation for `prefixSum`. -/
@[simp] theorem prefixSum_succ (f : Nat → ComplexVal) (n : Nat) :
    prefixSum f (n + 1) = add (prefixSum f n) (f n) := rfl

/-- Prefix sum of pointwise zero terms is `zero`. -/
theorem prefixSum_eqv_zero (f : Nat → ComplexVal) :
    ∀ n : Nat, (∀ i, i < n → Eqv (f i) zero) → Eqv (prefixSum f n) zero
  | 0, _ => eqv_refl zero
  | n + 1, h =>
      eqv_trans (add_congr (prefixSum_eqv_zero f n (fun i hi => h i (by omega0)))
        (h n (Nat.lt_succ_self n))) (add_zero zero)

/-- Prefix sum preserves pointwise addition. -/
theorem prefixSum_add (f g : Nat → ComplexVal) :
    ∀ n : Nat, Eqv (prefixSum (fun i => add (f i) (g i)) n) (add (prefixSum f n) (prefixSum g n))
  | 0 => eqv_symm (add_zero zero)
  | n + 1 => by
      have ih := prefixSum_add f g n
      have h1 : Eqv (add (prefixSum (fun i => add (f i) (g i)) n) (add (f n) (g n)))
          (add (add (prefixSum f n) (prefixSum g n)) (add (f n) (g n))) :=
        add_congr ih (eqv_refl _)
      have h2 : Eqv (add (add (prefixSum f n) (prefixSum g n)) (add (f n) (g n)))
          (add (add (prefixSum f n) (f n)) (add (prefixSum g n) (g n))) := by
        have ha := add_assoc (prefixSum f n) (prefixSum g n) (add (f n) (g n))
        have hb : Eqv (add (prefixSum g n) (add (f n) (g n)))
            (add (f n) (add (prefixSum g n) (g n))) :=
          eqv_trans (eqv_symm (add_assoc _ _ _))
            (eqv_trans (add_congr (add_comm _ _) (eqv_refl _)) (add_assoc _ _ _))
        exact eqv_trans ha (eqv_trans (add_congr (eqv_refl _) hb) (eqv_symm (add_assoc _ _ _)))
      exact eqv_trans h1 h2

/-- Prefix sum preserves pointwise negation. -/
theorem prefixSum_neg (f : Nat → ComplexVal) :
    ∀ n : Nat, Eqv (prefixSum (fun i => neg (f i)) n) (neg (prefixSum f n))
  | 0 => eqv_symm (ofGaussian_neg 0)
  | n + 1 =>
      eqv_trans (add_congr (prefixSum_neg f n) (eqv_refl _))
        (eqv_symm (neg_add (prefixSum f n) (f n)))

/-- Prefix sum preserves pointwise subtraction. -/
theorem prefixSum_sub (f g : Nat → ComplexVal) (n : Nat) :
    Eqv (prefixSum (fun i => sub (f i) (g i)) n) (sub (prefixSum f n) (prefixSum g n)) :=
  eqv_trans (prefixSum_congr (fun i => sub_eqv_add_neg (f i) (g i)) n)
    (eqv_trans (prefixSum_add f (fun i => neg (g i)) n)
      (eqv_trans (add_congr (eqv_refl _) (prefixSum_neg g n))
        (eqv_symm (sub_eqv_add_neg _ _))))

/-- Distribute left multiplication into a prefix sum. -/
theorem prefixSum_mul_left (c : ComplexVal) (f : Nat → ComplexVal) :
    ∀ n : Nat, Eqv (mul c (prefixSum f n)) (prefixSum (fun i => mul c (f i)) n)
  | 0 => mul_zero c
  | n + 1 =>
      eqv_trans (left_distrib c (prefixSum f n) (f n))
        (add_congr (prefixSum_mul_left c f n) (eqv_refl _))

/-- Distribute right multiplication into a prefix sum. -/
theorem prefixSum_mul_right (f : Nat → ComplexVal) (c : ComplexVal) (n : Nat) :
    Eqv (mul (prefixSum f n) c) (prefixSum (fun i => mul (f i) c) n) :=
  eqv_trans (mul_comm _ _)
    (eqv_trans (prefixSum_mul_left c f n) (prefixSum_congr (fun i => mul_comm c (f i)) n))

/-- Split a prefix sum into two contiguous blocks. -/
theorem prefixSum_append (f : Nat → ComplexVal) (m : Nat) :
    ∀ k : Nat, Eqv (prefixSum f (m + k)) (add (prefixSum f m) (prefixSum (fun i => f (m + i)) k))
  | 0 => eqv_symm (add_zero (prefixSum f m))
  | k + 1 => by
      have hIdx : m + (k + 1) = (m + k) + 1 := (Nat.add_assoc m k 1).symm
      rw [hIdx, prefixSum_succ, prefixSum_succ]
      exact eqv_trans (add_congr (prefixSum_append f m k) (eqv_refl _))
        (add_assoc (prefixSum f m) (prefixSum (fun i => f (m + i)) k) (f (m + k)))

/-- Difference of two prefix sums `prefixSum f (m + k) - prefixSum f m` equals the tail sum. -/
theorem prefixSum_sub_append (f : Nat → ComplexVal) (m k : Nat) :
    Eqv (sub (prefixSum f (m + k)) (prefixSum f m)) (prefixSum (fun i => f (m + i)) k) := by
  have h1 := sub_congr (prefixSum_append f m k) (eqv_refl (prefixSum f m))
  have h2 : ∀ a b : ComplexVal, Eqv (sub (add a b) a) b := fun a b =>
    eqv_trans (sub_eqv_add_neg (add a b) a)
      (eqv_trans (add_congr (add_comm a b) (eqv_refl (neg a)))
        (eqv_trans (add_assoc b a (neg a))
          (eqv_trans (add_congr (eqv_refl b) (add_neg_eqv_zero a)) (add_zero b))))
  exact eqv_trans h1 (h2 (prefixSum f m) (prefixSum (fun i => f (m + i)) k))

/-- Split a nonempty prefix sum at its front term `f 0`. -/
theorem prefixSum_succ_front (f : Nat → ComplexVal) :
    ∀ n : Nat, Eqv (prefixSum f (n + 1)) (add (f 0) (prefixSum (fun i => f (i + 1)) n))
  | 0 => eqv_trans (zero_add (f 0)) (eqv_symm (add_zero (f 0)))
  | n + 1 =>
      eqv_trans (add_congr (prefixSum_succ_front f n) (eqv_refl (f (n + 1))))
        (add_assoc (f 0) (prefixSum (fun i => f (i + 1)) n) (f (n + 1)))

/-- Interchange two finite prefix sums. -/
theorem prefixSum_swap (f : Nat → Nat → ComplexVal) :
    ∀ m n : Nat,
      Eqv (prefixSum (fun i => prefixSum (fun j => f i j) n) m)
          (prefixSum (fun j => prefixSum (fun i => f i j) m) n)
  | 0, n => eqv_symm (prefixSum_eqv_zero _ n (fun _ _ => eqv_refl zero))
  | m + 1, n =>
      eqv_trans (add_congr (prefixSum_swap f m n) (eqv_refl _))
        (eqv_symm (prefixSum_add (fun j => prefixSum (fun i => f i j) m) (fun j => f m j) n))

-- ============================================================================
-- `ofCauchySeq` tail and congruence laws
-- ============================================================================

/-- Tail bound for `ofCauchySeq`: if every term `seq n` (`n ≥ N`) lies within `r` of `seq N`,
then the limit `ofCauchySeq` also lies within `r` of `seq N`. -/
theorem ofCauchySeq_tail_bound {seq : Nat → ComplexVal}
    {cutoff : (eps : Rational) → 0 < eps → Nat}
    {hCauchy : ∀ (eps : Rational) (h : 0 < eps) (m n : Nat),
      cutoff eps h ≤ m → cutoff eps h ≤ n → NormLe (sub (seq m) (seq n)) eps}
    {N : Nat} {r : Rational} (hr : 0 ≤ r)
    (hTail : ∀ n : Nat, N ≤ n → NormLe (sub (seq n) (seq N)) r) :
    NormLe (sub (ofCauchySeq seq cutoff hCauchy) (seq N)) r := by
  refine ⟨hr, ?_⟩
  intro e he
  apply rat_le_sq_of_forall_add_pos (rat_add_nonneg hr he.le)
  intro η hη
  have he2 : 0 < e / 2 := half_pos he
  have he4 : 0 < (e / 2) / 2 := half_pos he2
  set n1 := cutoff ((e / 2) / 2) he4
  set k := n1 + N
  have hk1 : n1 ≤ k := Nat.le_add_right n1 N
  have hk2 : N ≤ k := Nat.le_add_left N n1
  have hSub1 : NormLe (sub (seq n1) (seq k)) ((e / 2) / 2) :=
    hCauchy ((e / 2) / 2) he4 n1 k (Nat.le_refl n1) hk1
  have hSub2 : NormLe (sub (seq k) (seq N)) r := hTail k hk2
  have hη3 : 0 < η / 3 := Field.div_pos_direct hη (by decide +kernel)
  have hη6 : 0 < (η / 3) / 2 := half_pos hη3
  have hM1 : normSq ((seq n1).approx ((η / 3) / 2) hη6 - (seq k).approx ((η / 3) / 2) hη6) ≤
      ((e / 2) / 2 + η / 3) ^ 2 :=
    hSub1.2 (η / 3) hη3
  have hM2 : normSq ((seq k).approx ((η / 3) / 2) hη6 - (seq N).approx ((η / 3) / 2) hη6) ≤
      (r + η / 3) ^ 2 :=
    hSub2.2 (η / 3) hη3
  change normSq ((seq n1).approx ((e / 2) / 2) he4 - (seq N).approx (e / 2) he2) ≤ (r + e + η) ^ 2
  have hSplit : (seq n1).approx ((e / 2) / 2) he4 - (seq N).approx (e / 2) he2 =
      (((seq n1).approx ((e / 2) / 2) he4 - (seq n1).approx ((η / 3) / 2) hη6) +
        ((seq n1).approx ((η / 3) / 2) hη6 - (seq k).approx ((η / 3) / 2) hη6)) +
      (((seq k).approx ((η / 3) / 2) hη6 - (seq N).approx ((η / 3) / 2) hη6) +
        ((seq N).approx ((η / 3) / 2) hη6 - (seq N).approx (e / 2) he2)) := by ring1
  rw [hSplit]
  have hLeft := normSq_add_le_sq (rat_add_nonneg he4.le hη6.le) (rat_add_nonneg he4.le hη3.le)
    ((seq n1).cauchy ((e / 2) / 2) ((η / 3) / 2) he4 hη6) hM1
  have hRight := normSq_add_le_sq (rat_add_nonneg hr hη3.le) (rat_add_nonneg hη6.le he2.le)
    hM2 ((seq N).cauchy ((η / 3) / 2) (e / 2) hη6 he2)
  have hAll := normSq_add_le_sq
    (rat_add_nonneg (rat_add_nonneg he4.le hη6.le) (rat_add_nonneg he4.le hη3.le))
    (rat_add_nonneg (rat_add_nonneg hr hη3.le) (rat_add_nonneg hη6.le he2.le))
    hLeft hRight
  have hSumEq : ((e / 2) / 2 + (η / 3) / 2 + ((e / 2) / 2 + η / 3)) +
      (r + η / 3 + ((η / 3) / 2 + e / 2)) = r + e + η := by
    have hEta : (η / 3) / 2 + η / 3 + η / 3 + (η / 3) / 2 = η := by
      have h3Ne : (3 : Rational) ≠ 0 := by decide +kernel
      calc (η / 3) / 2 + η / 3 + η / 3 + (η / 3) / 2
          = ((η / 3) / 2 + (η / 3) / 2) + η / 3 + η / 3 := by ring1
        _ = η / 3 + η / 3 + η / 3 := by rw [two_halves (η / 3)]
        _ = η := by
            apply mul_right_cancel_of_ne h3Ne
            calc (η / 3 + η / 3 + η / 3) * 3 = η / 3 * 3 + η / 3 * 3 + η / 3 * 3 := by ring1
              _ = η + η + η := by rw [div_mul_cancel_of_ne η 3 h3Ne]
              _ = η * 3 := by ring1
    calc _ = r + (((e / 2) / 2 + (e / 2) / 2) + e / 2) +
          ((η / 3) / 2 + η / 3 + η / 3 + (η / 3) / 2) := by ring1
      _ = r + (e / 2 + e / 2) + η := by rw [two_halves (e / 2), hEta]
      _ = r + e + η := by rw [two_halves e]
  rwa [hSumEq] at hAll

/-- If a Cauchy sequence approaches `L` within arbitrarily small tolerance `ε`, its limit
`ofCauchySeq` is equivalent to `L`. -/
theorem ofCauchySeq_eqv_of_tail {seq : Nat → ComplexVal}
    {cutoff : (eps : Rational) → 0 < eps → Nat}
    {hCauchy : ∀ (eps : Rational) (h : 0 < eps) (m n : Nat),
      cutoff eps h ≤ m → cutoff eps h ≤ n → NormLe (sub (seq m) (seq n)) eps}
    {L : ComplexVal}
    (hLimit : ∀ (eps : Rational), 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → NormLe (sub (seq n) L) eps) :
    Eqv (ofCauchySeq seq cutoff hCauchy) L := by
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hHalf : 0 < eps / 2 := half_pos hEps
  rcases hLimit (eps / 2) hHalf with ⟨N0, hN0⟩
  set N := N0 + cutoff (eps / 2) hHalf
  have hTail : ∀ n : Nat, N ≤ n → NormLe (sub (seq n) (seq N)) (eps / 2) :=
    fun n hn => hCauchy (eps / 2) hHalf n N
      (Nat.le_trans (Nat.le_add_left _ N0) hn) (Nat.le_add_left _ N0)
  have hBound1 := ofCauchySeq_tail_bound (cutoff := cutoff) (hCauchy := hCauchy) (N := N) hHalf.le hTail
  have hBound2 : NormLe (sub (seq N) L) (eps / 2) := hN0 N (Nat.le_add_right N0 _)
  have hSum := normLe_sub_trans hBound1 hBound2
  rwa [two_halves eps] at hSum

/-- Two pointwise equivalent Cauchy sequences have equivalent limits regardless of cutoffs. -/
theorem ofCauchySeq_congr {seq1 seq2 : Nat → ComplexVal}
    {c1 c2 : (eps : Rational) → 0 < eps → Nat}
    {h1 : ∀ (eps : Rational) (h : 0 < eps) (m n : Nat),
      c1 eps h ≤ m → c1 eps h ≤ n → NormLe (sub (seq1 m) (seq1 n)) eps}
    {h2 : ∀ (eps : Rational) (h : 0 < eps) (m n : Nat),
      c2 eps h ≤ m → c2 eps h ≤ n → NormLe (sub (seq2 m) (seq2 n)) eps}
    (hSeq : ∀ n : Nat, Eqv (seq1 n) (seq2 n)) :
    Eqv (ofCauchySeq seq1 c1 h1) (ofCauchySeq seq2 c2 h2) := by
  apply ofCauchySeq_eqv_of_tail
  intro eps hEps
  refine ⟨c2 eps hEps, ?_⟩
  intro n hn
  have hTail2 := ofCauchySeq_tail_bound (cutoff := c2) (hCauchy := h2) (N := n) hEps.le
    (fun m hm => h2 eps hEps m n (Nat.le_trans hn hm) hn)
  exact normLe_of_eqv (sub_congr (eqv_symm (hSeq n)) (eqv_refl _)) (normLe_sub_symm hTail2)

/-- Subtracting zero preserves equivalence (`x - 0 ≈ x`). -/
theorem sub_zero_eqv (x : ComplexVal) : Eqv (sub x zero) x := by
  exact eqv_trans (sub_eqv_add_neg x zero)
    (eqv_trans (add_congr (eqv_refl x) (eqv_symm (ofGaussian_neg 0)))
      (by
        have h0 : -(0 : Canonical) = 0 := by ring1
        rw [h0]
        exact add_zero x))

/-- Every tolerance approximation `x.approx δ hδ` lies within `δ` of `x`. -/
theorem normLe_approx_sub (x : ComplexVal) (δ : Rational) (hδ : 0 < δ) :
    NormLe (sub (ofGaussian (x.approx δ hδ)) x) δ := by
  refine ⟨hδ.le, fun e he => ?_⟩
  change normSq (x.approx δ hδ - x.approx (e / 2) (half_pos he)) ≤ (δ + e) ^ 2
  have hC := x.cauchy δ (e / 2) hδ (half_pos he)
  have hHalf : e / 2 ≤ e := by
    apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    have hD : e * 2 - e = e := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ he.le)
  exact Basic.le_trans _ _ _ hC
    (sq_mono (rat_add_nonneg hδ.le (half_pos he).le)
      (Arithmetic.add_le_add_direct (Basic.le_refl δ) hHalf))

private theorem conj_gaussian_sub (p q : Canonical) :
    (⟨p.re, -p.im⟩ : Canonical) - ⟨q.re, -q.im⟩ = ⟨(p - q).re, -(p - q).im⟩ := by
  apply ext
  · rfl
  · change -p.im - -q.im = -(p.im - q.im); ring1

private theorem normSq_conj_gaussian (q : Canonical) :
    normSq (⟨q.re, -q.im⟩ : Canonical) = normSq q := by
  rw [normSq_eq_canonical, normSq_eq_canonical]
  change q.re * q.re + (-q.im) * (-q.im) = q.re * q.re + q.im * q.im
  ring1

/-- Complex conjugation on `ComplexVal`. -/
def conj (x : ComplexVal) : ComplexVal where
  approx e he := ⟨(x.approx e he).re, -(x.approx e he).im⟩
  cauchy e1 e2 h1 h2 := by
    rw [conj_gaussian_sub, normSq_conj_gaussian]
    exact x.cauchy e1 e2 h1 h2

/-- Conjugation respects `Eqv`. -/
theorem conj_congr {x y : ComplexVal} (h : Eqv x y) : Eqv (conj x) (conj y) := by
  intro e1 e2 h1 h2
  change normSq ((⟨(x.approx e1 h1).re, -(x.approx e1 h1).im⟩ : Canonical) -
    ⟨(y.approx e2 h2).re, -(y.approx e2 h2).im⟩) ≤ (e1 + e2) ^ 2
  rw [conj_gaussian_sub, normSq_conj_gaussian]
  exact h e1 e2 h1 h2

/-- Conjugation on a Gaussian rational `ofGaussian q` equals `ofGaussian ⟨q.re, -q.im⟩`. -/
theorem conj_ofGaussian (q : Canonical) :
    Eqv (conj (ofGaussian q)) (ofGaussian ⟨q.re, -q.im⟩) := by
  intro e1 e2 h1 h2
  change normSq ((⟨q.re, -q.im⟩ : Canonical) - ⟨q.re, -q.im⟩) ≤ (e1 + e2) ^ 2
  have h0 : (⟨q.re, -q.im⟩ : Canonical) - ⟨q.re, -q.im⟩ = 0 := by ring1
  rw [h0, normSq_zero]
  exact Arithmetic.sq_nonneg_direct (e1 + e2)

/-- Conjugation preserves upper modulus bounds. -/
theorem normLe_conj {x : ComplexVal} {r : Rational} (hx : NormLe x r) :
    NormLe (conj x) r := by
  refine ⟨hx.1, fun e he => ?_⟩
  change normSq (⟨(x.approx e he).re, -(x.approx e he).im⟩ : Canonical) ≤ (r + e) ^ 2
  rw [normSq_conj_gaussian]
  exact hx.2 e he

/-- Conjugation commutes with `neg`. -/
theorem conj_neg (x : ComplexVal) : Eqv (conj (neg x)) (neg (conj x)) := by
  intro e1 e2 h1 h2
  change normSq ((⟨(-(x.approx e1 h1)).re, -(-(x.approx e1 h1)).im⟩ : Canonical) -
    -(⟨(x.approx e2 h2).re, -(x.approx e2 h2).im⟩ : Canonical)) ≤ (e1 + e2) ^ 2
  have hEq : (⟨(-(x.approx e1 h1)).re, -(-(x.approx e1 h1)).im⟩ : Canonical) -
      -(⟨(x.approx e2 h2).re, -(x.approx e2 h2).im⟩ : Canonical) =
      ⟨(x.approx e2 h2 - x.approx e1 h1).re, -(x.approx e2 h2 - x.approx e1 h1).im⟩ := by
    apply ext
    · change -(x.approx e1 h1).re - -(x.approx e2 h2).re = (x.approx e2 h2).re - (x.approx e1 h1).re; ring1
    · change -(-(x.approx e1 h1).im) - -(-(x.approx e2 h2).im) =
        -((x.approx e2 h2).im - (x.approx e1 h1).im); ring1
  rw [hEq, normSq_conj_gaussian]
  have hComm : e1 + e2 = e2 + e1 := by ring1
  rw [hComm]
  exact x.cauchy e2 e1 h2 h1

/-- Conjugation commutes with `add`. -/
theorem conj_add (x y : ComplexVal) : Eqv (conj (add x y)) (add (conj x) (conj y)) := by
  intro e1 e2 h1 h2
  change normSq ((⟨(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1)).re,
      -(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1)).im⟩ : Canonical) -
    ((⟨(x.approx (e2 / 2) (half_pos h2)).re, -(x.approx (e2 / 2) (half_pos h2)).im⟩ : Canonical) +
      ⟨(y.approx (e2 / 2) (half_pos h2)).re, -(y.approx (e2 / 2) (half_pos h2)).im⟩)) ≤ (e1 + e2) ^ 2
  have hSplit :
      (⟨(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1)).re,
        -(x.approx (e1 / 2) (half_pos h1) + y.approx (e1 / 2) (half_pos h1)).im⟩ : Canonical) -
      ((⟨(x.approx (e2 / 2) (half_pos h2)).re, -(x.approx (e2 / 2) (half_pos h2)).im⟩ : Canonical) +
        ⟨(y.approx (e2 / 2) (half_pos h2)).re, -(y.approx (e2 / 2) (half_pos h2)).im⟩) =
      (⟨(x.approx (e1 / 2) (half_pos h1) - x.approx (e2 / 2) (half_pos h2)).re,
        -(x.approx (e1 / 2) (half_pos h1) - x.approx (e2 / 2) (half_pos h2)).im⟩ : Canonical) +
      ⟨(y.approx (e1 / 2) (half_pos h1) - y.approx (e2 / 2) (half_pos h2)).re,
        -(y.approx (e1 / 2) (half_pos h1) - y.approx (e2 / 2) (half_pos h2)).im⟩ := by
    apply ext
    · change ((x.approx (e1 / 2) (half_pos h1)).re + (y.approx (e1 / 2) (half_pos h1)).re) -
          ((x.approx (e2 / 2) (half_pos h2)).re + (y.approx (e2 / 2) (half_pos h2)).re) =
        ((x.approx (e1 / 2) (half_pos h1)).re - (x.approx (e2 / 2) (half_pos h2)).re) +
          ((y.approx (e1 / 2) (half_pos h1)).re - (y.approx (e2 / 2) (half_pos h2)).re); ring1
    · change -((x.approx (e1 / 2) (half_pos h1)).im + (y.approx (e1 / 2) (half_pos h1)).im) -
          (-(x.approx (e2 / 2) (half_pos h2)).im + -(y.approx (e2 / 2) (half_pos h2)).im) =
        -((x.approx (e1 / 2) (half_pos h1)).im - (x.approx (e2 / 2) (half_pos h2)).im) +
          -((y.approx (e1 / 2) (half_pos h1)).im - (y.approx (e2 / 2) (half_pos h2)).im); ring1
  rw [hSplit]
  have h1' := x.cauchy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2)
  have h2' := y.cauchy (e1 / 2) (e2 / 2) (half_pos h1) (half_pos h2)
  rw [← normSq_conj_gaussian] at h1' h2'
  have hTri := normSq_add_le_sq
    (rat_add_nonneg (half_pos h1).le (half_pos h2).le)
    (rat_add_nonneg (half_pos h1).le (half_pos h2).le) h1' h2'
  have hSum : (e1 / 2 + e2 / 2) + (e1 / 2 + e2 / 2) = e1 + e2 := by
    calc (e1 / 2 + e2 / 2) + (e1 / 2 + e2 / 2) = (e1 / 2 + e1 / 2) + (e2 / 2 + e2 / 2) := by ring1
      _ = e1 + e2 := by rw [two_halves e1, two_halves e2]
  rwa [hSum] at hTri

/-- Conjugation commutes with `sub`. -/
theorem conj_sub (x y : ComplexVal) : Eqv (conj (sub x y)) (sub (conj x) (conj y)) :=
  eqv_trans (conj_congr (sub_eqv_add_neg x y))
    (eqv_trans (conj_add x (neg y))
      (eqv_trans (add_congr (eqv_refl _) (conj_neg y)) (eqv_symm (sub_eqv_add_neg _ _))))

/-- Approximation readback for `conj`: `(conj x).approx e he = ⟨(x.approx e he).re, -(x.approx e he).im⟩`. -/
theorem conj_approx (x : ComplexVal) (e : Rational) (he : 0 < e) :
    (conj x).approx e he = ⟨(x.approx e he).re, -(x.approx e he).im⟩ := by
  rfl

/-- Additive cancellation `a + (b - a) ≈ b`. -/
theorem add_sub_cancel_eqv (a b : ComplexVal) : Eqv (add a (sub b a)) b :=
  eqv_trans (add_congr (eqv_refl a) (sub_eqv_add_neg b a))
    (eqv_trans (add_comm a (add b (neg a)))
      (eqv_trans (add_assoc b (neg a) a)
        (eqv_trans (add_congr (eqv_refl b) (eqv_trans (add_comm (neg a) a) (add_neg_eqv_zero a)))
          (add_zero b))))

/-- Subtracting `ofGaussian 0` preserves `NormLe`. -/
theorem normLe_sub_zero_of_normLe {z : ComplexVal} {B : Rational} (h : NormLe z B) :
    NormLe (sub z (ofGaussian 0)) B :=
  normLe_of_eqv (eqv_symm (sub_zero_eqv z)) h

/-- Negating a `ComplexVal` preserves lower norm bounds: `NormGe (-x) r → NormGe x r`. -/
theorem normGe_of_neg {x : ComplexVal} {r : Rational} (h : NormGe (neg x) r) : NormGe x r :=
  ⟨h.1, fun e he hre => by
    have hN := h.2 e he hre
    change (r - e) ^ 2 ≤ normSq (-(x.approx e he)) at hN
    rwa [normSq_neg] at hN⟩

end ComplexVal

end

end Purelib.Calculus.Analytic
