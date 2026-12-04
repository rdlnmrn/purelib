module

public import Purelib.Polynomial.Laurent.Toeplitz
public import Purelib.Polynomial.Laurent.Crossing.HigherOrder
public import Purelib.Polynomial.Clearance.Circle
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Polynomial.Winding.Circle.Operations
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Progressively supplied Laurent symbols and certified perturbation stability

Accepts finite-support Laurent symbols whose Gaussian-rational coefficients are
supplied through shrinking rational-enclosure / CCL channels, derives sufficient
coefficient precision from whole-circle clearance, certifies identical actual
`Toeplitz.Comparison` index and independent winding across every compatible
reading, returns typed unresolved reasons for possible boundary zeros or
insufficient precision, and lifts `Laurent.Crossing.CrossingInventory` to
1-parameter progressive families.
-/

public section

namespace Purelib.Polynomial.Laurent.Progressive

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq_one normSq_zero)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Laurent.Basic (LaurentTerm LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Clearance.Circle (Certificate Margin)
open Purelib.Polynomial.Winding.Circle renaming raw → circleRaw
open Purelib.Polynomial.Winding.Circle (raw_shift)
open Purelib.Polynomial.Winding.Circle.Comparison (raw_eq_of_eval_eq raw_eq_of_close)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Laurent.Crossing (CrossingInventory IsolatedCrossingInventory
  EndpointLedger ClearSegment)

/-! ## Finite Cauchy–Schwarz inequality for Gaussian rationals -/

/-- Order monotonicity of finite sums over `Fin n` in `Rational`. -/
private theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Rational}
    (h : ∀ i, f i ≤ g i) : sumFin f ≤ sumFin g := by
  induction n with
  | zero =>
      change (0 : Rational) ≤ 0
      exact le_refl _
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ]
      exact add_le_add (h 0) (ih fun i => h i.succ)

/-- Sum of a constant rational `c` over `Fin n` equals `(n : Rational) * c`. -/
private theorem sumFin_const_rat (n : Nat) (c : Rational) :
    sumFin (fun _ : Fin n => c) = (n : Rational) * c := by
  induction n with
  | zero =>
      change (0 : Rational) = (0 : Rational) * c
      ring1
  | succ k ih =>
      rw [sumFin_succ, ih]
      change c + (k : Rational) * c = ((k : Rational) + 1) * c
      ring1

/-- Finite sum of nonnegative rationals is nonnegative. -/
private theorem sumFin_nonneg {n : Nat} {f : Fin n → Rational}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  have h0 : sumFin (fun _ : Fin n => (0 : Rational)) = 0 := sumFin_zero
  rw [← h0]
  exact sumFin_le_sumFin h

/-- Real part of a `sumFin` of Gaussian rationals is the `sumFin` of real parts. -/
private theorem sumFin_re {n : Nat} (f : Fin n → Canonical) :
    (sumFin f).re = sumFin (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ]
      change (f 0).re + (sumFin (fun i : Fin k => f i.succ)).re = _
      rw [ih]

/-- Imaginary part of a `sumFin` of Gaussian rationals is the `sumFin` of imaginary parts. -/
private theorem sumFin_im {n : Nat} (f : Fin n → Canonical) :
    (sumFin f).im = sumFin (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ]
      change (f 0).im + (sumFin (fun i : Fin k => f i.succ)).im = _
      rw [ih]

/-- Exact finite Cauchy–Schwarz inequality for Gaussian rationals:
`normSq (∑_{i < n} f i) ≤ n * ∑_{i < n} normSq (f i)`. -/
theorem normSq_sumFin_le {n : Nat} (f : Fin n → Canonical) :
    normSq (sumFin f) ≤ (n : Rational) * sumFin (fun i => normSq (f i)) := by
  induction n with
  | zero =>
      change normSq (0 : Canonical) ≤ (0 : Rational) * 0
      rw [Gaussian.Norm.Basic.normSq_zero, Rat.Fraction.Field.zero_mul_direct]
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ]
      let g : Fin k → Canonical := fun i => f i.succ
      let s : Canonical := sumFin g
      let x : Canonical := f 0
      have hIH : normSq s ≤ (k : Rational) * sumFin (fun i => normSq (g i)) := ih g
      have hCrossNonneg : 0 ≤ sumFin (fun i : Fin k => normSq (x - g i)) :=
        sumFin_nonneg fun i => Gaussian.Norm.Basic.normSq_nonneg _
      have hExpand : sumFin (fun i : Fin k => normSq (x - g i)) =
          (k : Rational) * normSq x - 2 * (s.re * x.re + s.im * x.im) +
            sumFin (fun i : Fin k => normSq (g i)) := by
        have hTerm : ∀ i : Fin k, normSq (x - g i) =
            (normSq x + normSq (g i)) - (2 * x.re * (g i).re + 2 * x.im * (g i).im) := by
          intro i
          simp only [normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
          ring1
        rw [sumFin_congr hTerm, sumFin_sub, sumFin_add, sumFin_add, sumFin_const_rat,
          sumFin_mul_left (2 * x.re) (fun i => (g i).re),
          sumFin_mul_left (2 * x.im) (fun i => (g i).im), ← sumFin_re g, ← sumFin_im g]
        change (k : Rational) * normSq x + sumFin (fun i : Fin k => normSq (g i)) -
            (2 * x.re * s.re + 2 * x.im * s.im) = _
        ring1
      have hDot : 2 * (s.re * x.re + s.im * x.im) ≤
          (k : Rational) * normSq x + sumFin (fun i : Fin k => normSq (g i)) := by
        rw [hExpand] at hCrossNonneg
        have hAdd := add_le_add_right_direct hCrossNonneg (2 * (s.re * x.re + s.im * x.im))
        calc
          2 * (s.re * x.re + s.im * x.im) = 0 + 2 * (s.re * x.re + s.im * x.im) := by ring1
          _ ≤ ((k : Rational) * normSq x - 2 * (s.re * x.re + s.im * x.im) +
                sumFin (fun i : Fin k => normSq (g i))) + 2 * (s.re * x.re + s.im * x.im) := hAdd
          _ = (k : Rational) * normSq x + sumFin (fun i : Fin k => normSq (g i)) := by ring1
      have hNormAdd : normSq (x + s) = normSq s + 2 * (s.re * x.re + s.im * x.im) + normSq x := by
        simp only [normSq, Gaussian.Basic.add_re, Gaussian.Basic.add_im]
        ring1
      have hStep : normSq s + 2 * (s.re * x.re + s.im * x.im) + normSq x ≤
          (k : Rational) * sumFin (fun i => normSq (g i)) +
            ((k : Rational) * normSq x + sumFin (fun i => normSq (g i))) + normSq x :=
        add_le_add_right_direct (add_le_add hIH hDot) (normSq x)
      calc
        normSq (x + s) = normSq s + 2 * (s.re * x.re + s.im * x.im) + normSq x := hNormAdd
        _ ≤ (k : Rational) * sumFin (fun i => normSq (g i)) +
              ((k : Rational) * normSq x + sumFin (fun i => normSq (g i))) + normSq x := hStep
        _ = ((k : Rational) + 1) * (normSq x + sumFin (fun i => normSq (g i))) := by ring1

/-! ## Progressive rational-enclosure channels -/

set_option genInjectivity false in
/-- A progressive rational-enclosure channel supplying Gaussian-rational observations
with explicit certified squared-radius error bounds at each precision stage `k : Nat`. -/
structure CoeffChannel where
  /-- Rational Gaussian observation at precision stage `k`. -/
  observe : Nat → Canonical
  /-- Certified squared-radius enclosure bound at precision stage `k`. -/
  radSq : Nat → Rational
  /-- Nonnegativity of every squared-radius bound. -/
  radSq_nonneg : ∀ k, 0 ≤ radSq k

constructive_injectivity CoeffChannel

namespace CoeffChannel

/-- A Gaussian rational `a` is compatible with channel `ch` at precision stage `k` when
`normSq (a - ch.observe k) ≤ ch.radSq k`. -/
@[expose] def CompatibleAt (ch : CoeffChannel) (k : Nat) (a : Canonical) : Prop :=
  normSq (a - ch.observe k) ≤ ch.radSq k

/-- Every channel's own observation at stage `k` is compatible at stage `k`. -/
theorem observe_compatible (ch : CoeffChannel) (k : Nat) : ch.CompatibleAt k (ch.observe k) := by
  unfold CompatibleAt
  have hSub : ch.observe k - ch.observe k = 0 := by
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;>
      change _ - _ = (0 : Rational) <;> ring1
  rw [hSub, Gaussian.Norm.Basic.normSq_zero]
  exact ch.radSq_nonneg k

/-- Construct a constant exact channel from a single Gaussian rational `a`. -/
@[expose] def ofExact (a : Canonical) : CoeffChannel where
  observe _ := a
  radSq _ := 0
  radSq_nonneg _ := le_refl 0

/-- Construct a progressive channel from rational real/imaginary box enclosures
`[reLo k, reHi k] × [imLo k, imHi k]`. -/
@[expose] def ofBox (reLo reHi imLo imHi : Nat → Rational) : CoeffChannel where
  observe k := ⟨(reLo k + reHi k) / 2, (imLo k + imHi k) / 2⟩
  radSq k := ((reHi k - reLo k) / 2) ^ 2 + ((imHi k - imLo k) / 2) ^ 2
  radSq_nonneg _ := add_nonneg (sq_nonneg_direct _) (sq_nonneg_direct _)

/-- Helper: if `lo ≤ x ≤ hi`, then `(x - (lo + hi)/2)^2 ≤ ((hi - lo)/2)^2`. -/
private theorem sq_sub_midpoint_le {lo hi x : Rational} (hLo : lo ≤ x) (hHi : x ≤ hi) :
    (x - (lo + hi) / 2) ^ 2 ≤ ((hi - lo) / 2) ^ 2 := by
  have h1 : 0 ≤ x - lo := by
    have h := add_le_add_right_direct hLo (-lo)
    calc (0 : Rational) = lo + -lo := by ring1
      _ ≤ x + -lo := h
      _ = x - lo := by ring1
  have h2 : 0 ≤ hi - x := by
    have h := add_le_add_right_direct hHi (-x)
    calc (0 : Rational) = x + -x := by ring1
      _ ≤ hi + -x := h
      _ = hi - x := by ring1
  have hProd : 0 ≤ 4 * (x - lo) * (hi - x) :=
    mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) h1) h2
  have hId : (hi - lo) ^ 2 - (2 * x - (lo + hi)) ^ 2 = 4 * (x - lo) * (hi - x) := by ring1
  have hScaled : (2 * x - (lo + hi)) ^ 2 ≤ (hi - lo) ^ 2 := by
    have hAdd := add_le_add_right_direct (hId ▸ hProd) ((2 * x - (lo + hi)) ^ 2)
    calc
      (2 * x - (lo + hi)) ^ 2 = 0 + (2 * x - (lo + hi)) ^ 2 := by ring1
      _ ≤ ((hi - lo) ^ 2 - (2 * x - (lo + hi)) ^ 2) + (2 * x - (lo + hi)) ^ 2 := hAdd
      _ = (hi - lo) ^ 2 := by ring1
  have h2Ne : (2 : Rational) ≠ 0 := by decide
  have hL : (x - (lo + hi) / 2) ^ 2 * 4 = (2 * x - (lo + hi)) ^ 2 := by
    have hMul2 : (x - (lo + hi) / 2) * 2 = 2 * x - (lo + hi) := by
      calc
        (x - (lo + hi) / 2) * 2 = 2 * x - ((lo + hi) / 2) * 2 := by ring1
        _ = 2 * x - (lo + hi) := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ h2Ne]
    calc
      (x - (lo + hi) / 2) ^ 2 * 4 = ((x - (lo + hi) / 2) * 2) ^ 2 := by ring1
      _ = (2 * x - (lo + hi)) ^ 2 := by rw [hMul2]
  have hR : ((hi - lo) / 2) ^ 2 * 4 = (hi - lo) ^ 2 := by
    calc
      ((hi - lo) / 2) ^ 2 * 4 = (((hi - lo) / 2) * 2) ^ 2 := by ring1
      _ = (hi - lo) ^ 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ h2Ne]
  apply le_of_mul_le_mul_right_direct (c := (4 : Rational)) _ (by decide)
  rw [hL, hR]
  exact hScaled

/-- Every Gaussian rational inside the coordinate box `[reLo k, reHi k] × [imLo k, imHi k]`
is compatible with `CoeffChannel.ofBox` at stage `k`. -/
theorem ofBox_compatible (reLo reHi imLo imHi : Nat → Rational) (k : Nat) (a : Canonical)
    (hReLo : reLo k ≤ a.re) (hReHi : a.re ≤ reHi k)
    (hImLo : imLo k ≤ a.im) (hImHi : a.im ≤ imHi k) :
    (ofBox reLo reHi imLo imHi).CompatibleAt k a := by
  unfold CompatibleAt ofBox normSq
  exact add_le_add (sq_sub_midpoint_le hReLo hReHi) (sq_sub_midpoint_le hImLo hImHi)

end CoeffChannel

/-! ## Finite-support progressive Laurent symbols -/

/-- Build the finite Laurent polynomial `∑_{j=0}^{d} c_j z^{j - poleOrder}` with explicit signed support. -/
@[expose] def coeffsLaurent {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical) : LaurentPolynomial :=
  ⟨List.ofFn fun j : Fin (d + 1) =>
    LaurentTerm.mk (c j) (Data.Int.Exponent.ofInt ((j.val : Int) - (poleOrder : Int)))⟩

/-- Build the normalized dense polynomial `∑_{j=0}^{d} c_j z^j` corresponding to `z^{poleOrder} * coeffsLaurent`. -/
@[expose] def coeffsPoly {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical) : CoefficientPolynomial :=
  ((coeffsLaurent poleOrder c).polynomialize poleOrder).normalize

/-- Every displayed negative exponent in `coeffsLaurent poleOrder c` has magnitude at most `poleOrder`. -/
theorem rawShift_coeffsLaurent_le {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical) :
    (coeffsLaurent poleOrder c).rawShift ≤ poleOrder := by
  unfold LaurentPolynomial.rawShift coeffsLaurent
  dsimp only
  suffices h : ∀ (m : Nat) (g : Fin m → LaurentTerm),
      (∀ i, (g i).exponent.negativeMagnitude ≤ poleOrder) →
      LaurentPolynomial.rawShiftTerms (List.ofFn g) ≤ poleOrder by
    apply h (d + 1)
    intro j
    dsimp only
    cases hInt : ((j.val : Int) - (poleOrder : Int)) with
    | ofNat _ => exact Nat.zero_le _
    | negSucc pred =>
        change pred + 1 ≤ poleOrder
        omega0
  intro m
  induction m with
  | zero =>
      intro g _
      change 0 ≤ poleOrder
      exact Nat.zero_le _
  | succ k ih =>
      intro g hg
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      unfold LaurentPolynomial.rawShiftTerms
      have hHead := hg 0
      have hTail := ih (fun i => g i.succ) (fun i => hg i.succ)
      exact Data.Nat.Order.max_le hHead hTail

/-- Evaluating `polynomializeTerms` on `List.ofFn` matches `sumFin`. -/
private theorem eval_polynomializeTerms_ofFn (poleOrder : Nat) :
    ∀ (m : Nat) (g : Fin m → LaurentTerm) (z : Canonical),
      (LaurentPolynomial.polynomializeTerms poleOrder (List.ofFn g)).eval z =
        sumFin fun j : Fin m => (g j).coefficient * z ^ (g j).exponent.shifted poleOrder
  | 0, _, _ => by
      change (0 : CoefficientPolynomial).eval _ = 0
      exact DensePolynomial.eval_zero _
  | k + 1, g, z => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      unfold LaurentPolynomial.polynomializeTerms
      rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
        eval_polynomializeTerms_ofFn poleOrder k (fun i => g i.succ) z, sumFin_succ]

/-- Direct evaluation of `coeffsPoly` equals `∑_{j=0}^{d} c_j z^j`. -/
theorem eval_coeffsPoly {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical) (z : Canonical) :
    (coeffsPoly poleOrder c).eval z = sumFin fun j : Fin (d + 1) => c j * z ^ j.val := by
  unfold coeffsPoly LaurentPolynomial.polynomialize coeffsLaurent
  rw [DensePolynomial.eval_normalize, eval_polynomializeTerms_ofFn]
  apply sumFin_congr; intro j
  have hShift : (Data.Int.Exponent.ofInt ((j.val : Int) - (poleOrder : Int))).shifted poleOrder = j.val := by
    cases hInt : ((j.val : Int) - (poleOrder : Int)) with
    | ofNat n =>
        have hEq : (j.val : Int) - (poleOrder : Int) = (n : Int) := hInt
        change poleOrder + n = j.val
        omega0
    | negSucc pred =>
        have hEq : (j.val : Int) - (poleOrder : Int) = -((pred : Int) + 1) := hInt
        change poleOrder - (pred + 1) = j.val
        omega0
  rw [hShift]

/-- Helper: every natural number cast to `Rational` is nonnegative. -/
private theorem natCast_nonneg_rat (n : Nat) : (0 : Rational) ≤ (n : Rational) := by
  induction n with
  | zero => exact le_refl _
  | succ k ih =>
      have h1 : (0 : Rational) ≤ 1 := by decide
      calc
        (0 : Rational) = 0 + 0 := by ring1
        _ ≤ (k : Rational) + 1 := add_le_add ih h1
        _ = ((k + 1 : Nat) : Rational) := by rfl

/-- Helper: every positive natural number `k + 1` cast to `Rational` is strictly positive. -/
private theorem natCast_succ_pos_rat (k : Nat) : (0 : Rational) < ((k + 1 : Nat) : Rational) :=
  add_pos_of_nonneg_of_pos_direct (natCast_nonneg_rat k) (by decide : (0 : Rational) < 1)

set_option genInjectivity false in
/-- A finite-support Laurent symbol whose coefficients are supplied by progressive rational channels. -/
structure ProgressiveSymbol where
  /-- Explicit finite negative-exponent support bound `p`. -/
  poleOrder : Nat
  /-- Explicit finite polynomial degree bound `d` (giving `d + 1` channels for `z^{-p}, …, z^{d-p}`). -/
  degree : Nat
  /-- Progressive rational-enclosure channels for coefficients `c_0, …, c_d`. -/
  channels : Fin (degree + 1) → CoeffChannel

constructive_injectivity ProgressiveSymbol

namespace ProgressiveSymbol

/-- Sample coefficient vector observed at precision stage `k`. -/
@[expose] def sampleCoeffs (sym : ProgressiveSymbol) (k : Nat) : Fin (sym.degree + 1) → Canonical :=
  fun j => (sym.channels j).observe k

/-- Sampled Laurent symbol at precision stage `k`. -/
@[expose] def sampleLaurent (sym : ProgressiveSymbol) (k : Nat) : LaurentPolynomial :=
  coeffsLaurent sym.poleOrder (sym.sampleCoeffs k)

/-- Sampled normalized dense polynomial `z^{poleOrder} * sampleLaurent k` at precision stage `k`. -/
@[expose] def samplePoly (sym : ProgressiveSymbol) (k : Nat) : CoefficientPolynomial :=
  coeffsPoly sym.poleOrder (sym.sampleCoeffs k)

/-- A concrete coefficient vector `c` is compatible with `sym` at precision stage `k` when every
coordinate lies inside its channel enclosure at stage `k`. -/
@[expose] def CompatibleCoeffs (sym : ProgressiveSymbol) (k : Nat)
    (c : Fin (sym.degree + 1) → Canonical) : Prop :=
  ∀ j : Fin (sym.degree + 1), (sym.channels j).CompatibleAt k (c j)

/-- Combined Cauchy–Schwarz squared-radius perturbation bound on `S¹` at stage `k`:
`(d + 1) * ∑_{j=0}^{d} radSq_j(k)`. -/
@[expose] def totalRadiusSq (sym : ProgressiveSymbol) (k : Nat) : Rational :=
  ((sym.degree + 1 : Nat) : Rational) * sumFin (fun j : Fin (sym.degree + 1) => (sym.channels j).radSq k)

/-- Derived sufficient per-coefficient squared radius from whole-circle margin `margin` and degree `degree`:
`margin / (16 * (degree + 1)^2)`. -/
@[expose] def sufficientCoeffRadSq (margin : Rational) (degree : Nat) : Rational :=
  margin / (16 * (((degree + 1 : Nat) : Rational) ^ 2))

/-- Uniform per-coefficient precision `radSq_j(k) ≤ sufficientCoeffRadSq margin degree` implies
the whole-circle closeness threshold `totalRadiusSq k ≤ margin / 16`. -/
theorem totalRadiusSq_le_of_uniform (sym : ProgressiveSymbol) (k : Nat) {margin : Rational}
    (hUnif : ∀ j : Fin (sym.degree + 1),
      (sym.channels j).radSq k ≤ sufficientCoeffRadSq margin sym.degree) :
    sym.totalRadiusSq k ≤ margin / 16 := by
  unfold totalRadiusSq sufficientCoeffRadSq at *
  have hDegPos : (0 : Rational) < ((sym.degree + 1 : Nat) : Rational) :=
    natCast_succ_pos_rat sym.degree
  have hDenPos : (0 : Rational) < 16 * (((sym.degree + 1 : Nat) : Rational) ^ 2) :=
    mul_pos_direct (by decide) (pow_pos_direct hDegPos 2)
  have hTermCleared : ∀ j : Fin (sym.degree + 1),
      (sym.channels j).radSq k * (16 * (((sym.degree + 1 : Nat) : Rational) ^ 2)) ≤ margin :=
    fun j => (Field.le_div_iff_pos hDenPos).mp (hUnif j)
  have hSumCleared : sumFin (fun j : Fin (sym.degree + 1) => (sym.channels j).radSq k) *
      (16 * (((sym.degree + 1 : Nat) : Rational) ^ 2)) ≤
      margin * ((sym.degree + 1 : Nat) : Rational) := by
    rw [← sumFin_mul_right]
    calc
      sumFin (fun j : Fin (sym.degree + 1) =>
          (sym.channels j).radSq k * (16 * (((sym.degree + 1 : Nat) : Rational) ^ 2))) ≤
          sumFin (fun _ : Fin (sym.degree + 1) => margin) := sumFin_le_sumFin hTermCleared
      _ = ((sym.degree + 1 : Nat) : Rational) * margin := sumFin_const_rat (sym.degree + 1) margin
      _ = margin * ((sym.degree + 1 : Nat) : Rational) := by ring1
  apply (Field.le_div_iff_pos (by decide : (0 : Rational) < 16)).mpr
  apply le_of_mul_le_mul_right_direct (c := ((sym.degree + 1 : Nat) : Rational)) _ hDegPos
  calc
    ((((sym.degree + 1 : Nat) : Rational) *
          sumFin (fun j : Fin (sym.degree + 1) => (sym.channels j).radSq k)) * 16) *
        ((sym.degree + 1 : Nat) : Rational) =
        sumFin (fun j : Fin (sym.degree + 1) => (sym.channels j).radSq k) *
          (16 * (((sym.degree + 1 : Nat) : Rational) ^ 2)) := by ring1
    _ ≤ margin * ((sym.degree + 1 : Nat) : Rational) := hSumCleared

/-- Quantitative Cauchy–Schwarz perturbation bound on the unit circle: every compatible reading `c`
at stage `k` differs from `samplePoly k` on `S¹` by at most `totalRadiusSq k` in squared norm. -/
theorem normSq_eval_sub_le (sym : ProgressiveSymbol) (k : Nat)
    {c : Fin (sym.degree + 1) → Canonical} (hCompat : sym.CompatibleCoeffs k c)
    {z : Canonical} (hUnit : z.normSq = 1) :
    normSq ((coeffsPoly sym.poleOrder c).eval z - (sym.samplePoly k).eval z) ≤ sym.totalRadiusSq k := by
  unfold samplePoly sampleCoeffs totalRadiusSq
  rw [eval_coeffsPoly, eval_coeffsPoly, ← sumFin_sub]
  have hDiff : (sumFin fun j : Fin (sym.degree + 1) =>
      c j * z ^ j.val - (sym.channels j).observe k * z ^ j.val) =
      sumFin fun j : Fin (sym.degree + 1) => (c j - (sym.channels j).observe k) * z ^ j.val := by
    apply sumFin_congr; intro j; ring1
  rw [hDiff]
  have hCS := normSq_sumFin_le (fun j : Fin (sym.degree + 1) => (c j - (sym.channels j).observe k) * z ^ j.val)
  have hDegNonneg : (0 : Rational) ≤ ((sym.degree + 1 : Nat) : Rational) :=
    natCast_nonneg_rat (sym.degree + 1)
  have hTermBound : sumFin (fun j : Fin (sym.degree + 1) =>
      normSq ((c j - (sym.channels j).observe k) * z ^ j.val)) ≤
      sumFin (fun j : Fin (sym.degree + 1) => (sym.channels j).radSq k) := by
    apply sumFin_le_sumFin; intro j
    rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
      Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow, Rat.Fraction.Field.mul_one_direct]
    exact hCompat j
  exact hCS.trans (mul_le_mul_of_nonneg_left_direct hTermBound hDegNonneg)

/-- Sufficiency bridge to `Certificate.Close`: whenever `totalRadiusSq k ≤ cert.bound / 16`,
every compatible reading `c` satisfies `cert.Close (coeffsPoly sym.poleOrder c)`. -/
theorem close_of_sufficient (sym : ProgressiveSymbol) (k : Nat)
    (cert : Certificate (sym.samplePoly k))
    (hSuff : sym.totalRadiusSq k ≤ cert.bound / 16)
    {c : Fin (sym.degree + 1) → Canonical} (hCompat : sym.CompatibleCoeffs k c) :
    cert.Close (coeffsPoly sym.poleOrder c) := by
  intro z hUnit
  exact (sym.normSq_eval_sub_le k hCompat hUnit).trans hSuff

end ProgressiveSymbol

/-! ## Exact reading realization and cross-reading index invariance -/

/-- Extract a `Normalized` Laurent symbol from a whole-circle `Certificate` on `coeffsPoly`. -/
@[expose] def normalizedOfCert {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical)
    (cert : Certificate (coeffsPoly poleOrder c)) :
    Normalized (coeffsLaurent poleOrder c) :=
  match hPrep : (coeffsLaurent poleOrder c).prepare with
  | .normalized norm => norm
  | .zero obs => False.elim <| by
      have hContact := obs.boundary_contact
      have hEval1 : (coeffsPoly poleOrder c).eval 1 = (coeffsLaurent poleOrder c).eval 1 := by
        unfold coeffsPoly
        rw [DensePolynomial.eval_normalize,
          (coeffsLaurent poleOrder c).eval_polynomialize poleOrder
            (rawShift_coeffsLaurent_le poleOrder c) 1
            ((coeffsLaurent poleOrder c).definedAt_of_nonzero (by decide)),
          one_pow, Gaussian.Basic.one_mul]
      have hZero : (coeffsPoly poleOrder c).eval 1 = 0 := hEval1.trans hContact
      exact cert.eval_ne normSq_one hZero

/-- Transport a whole-circle `Certificate` from `coeffsPoly` to `normalized.polynomial`. -/
@[expose] def normalizedCert {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical)
    (cert : Certificate (coeffsPoly poleOrder c)) (norm : Normalized (coeffsLaurent poleOrder c)) :
    Certificate norm.polynomial where
  bound := cert.bound
  positive := cert.positive
  lower := by
    intro z hUnit
    have hNormEq : normSq (norm.polynomial.eval z) = normSq ((coeffsPoly poleOrder c).eval z) := by
      have hNz : z ≠ 0 := by
        intro hz
        rw [hz, normSq_zero] at hUnit
        exact (by decide : (0 : Rational) ≠ 1) hUnit
      have h1 := norm.polynomial_normSq z hUnit
      have h2 : (coeffsPoly poleOrder c).eval z = z ^ poleOrder * (coeffsLaurent poleOrder c).eval z := by
        unfold coeffsPoly
        rw [DensePolynomial.eval_normalize]
        exact (coeffsLaurent poleOrder c).eval_polynomialize poleOrder
          (rawShift_coeffsLaurent_le poleOrder c) z
          ((coeffsLaurent poleOrder c).definedAt_of_nonzero hNz)
      rw [h1, h2, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
        Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow, Rat.Fraction.Field.one_mul]
    rw [hNormEq]
    exact cert.lower z hUnit

set_option genInjectivity false in
/-- Complete certified realization of one concrete compatible coefficient reading `c`, retaining
its actual `Normalized` symbol, whole-circle `Certificate`, and full `Toeplitz.Comparison`. -/
structure PreparedReading {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical) where
  /-- Whole-circle clearance of `coeffsPoly poleOrder c`. -/
  polyCert : Certificate (coeffsPoly poleOrder c)
  /-- Normalized minimal Laurent representation of `coeffsLaurent poleOrder c`. -/
  normalized : Normalized (coeffsLaurent poleOrder c)
  /-- Boundary substitutions for the minimal polynomialization. -/
  paths : Boundary.Substitutions normalized.polynomial
  /-- Boundary substitutions come from the standard constructor. -/
  paths_eq : paths = Boundary.Substitutions.prepare normalized.polynomial
  /-- Boundary clearance transferred from `polyCert`. -/
  clearance : Boundary.Clearance paths
  /-- Actual recurrence boundary ledger and independent quotient winding. -/
  toeplitz : Toeplitz.Comparison normalized paths clearance
  /-- The Toeplitz ledger is the exact standard constructor output. -/
  toeplitz_eq : toeplitz = Toeplitz.Comparison.prepare normalized paths clearance

namespace PreparedReading

/-- Construct a `PreparedReading` directly from a whole-circle `Certificate (coeffsPoly poleOrder c)`. -/
@[expose] def ofCert {d : Nat} (poleOrder : Nat) (c : Fin (d + 1) → Canonical)
    (polyCert : Certificate (coeffsPoly poleOrder c)) : PreparedReading poleOrder c :=
  let normalized := normalizedOfCert poleOrder c polyCert
  let paths := Boundary.Substitutions.prepare normalized.polynomial
  let clearance := (normalizedCert poleOrder c polyCert normalized).onBoundary paths
  let toeplitz := Toeplitz.Comparison.prepare normalized paths clearance
  { polyCert, normalized, paths, paths_eq := rfl, clearance, toeplitz, toeplitz_eq := rfl }

/-- Exact link between `4 * (-toeplitz.index)` and the raw circle winding of `coeffsPoly`. -/
theorem four_mul_winding_eq {d : Nat} {poleOrder : Nat} {c : Fin (d + 1) → Canonical}
    (r : PreparedReading poleOrder c) :
    4 * r.toeplitz.circle.reading.winding =
      circleRaw (Boundary.Substitutions.prepare (coeffsPoly poleOrder c)) - 4 * (poleOrder : Int) := by
  have hLe : r.normalized.poleOrder ≤ poleOrder := by
    rw [r.normalized.poleOrder_spec, r.normalized.rawShift_spec]
    exact (Nat.sub_le _ _).trans (rawShift_coeffsLaurent_le poleOrder c)
  have hShiftEq : coeffsPoly poleOrder c =
      DensePolynomial.shift (poleOrder - r.normalized.poleOrder) r.normalized.polynomial :=
    r.normalized.polynomialize_eq_shift poleOrder (rawShift_coeffsLaurent_le poleOrder c)
  let shiftPaths := Boundary.Substitutions.prepare
    (DensePolynomial.shift (poleOrder - r.normalized.poleOrder) r.normalized.polynomial)
  let polyPaths := Boundary.Substitutions.prepare (coeffsPoly poleOrder c)
  have hEvalEq := raw_eq_of_eval_eq r.polyCert polyPaths shiftPaths (fun z _ => by rw [hShiftEq])
  have hRawShift := raw_shift (normalizedCert poleOrder c r.polyCert r.normalized)
    r.paths (poleOrder - r.normalized.poleOrder) shiftPaths
  have hPolyRaw : circleRaw r.paths = 4 * (r.toeplitz.circle.polynomial.inventory.insideCount : Int) :=
    r.toeplitz.circle.polynomial.raw_eq
  have hW : r.toeplitz.circle.reading.winding =
      (r.toeplitz.circle.polynomial.inventory.insideCount : Int) - (r.normalized.poleOrder : Int) :=
    r.toeplitz.circle.winding_eq
  rw [hW]
  have hCombine : circleRaw polyPaths =
      4 * (r.toeplitz.circle.polynomial.inventory.insideCount : Int) +
        4 * ((poleOrder - r.normalized.poleOrder : Nat) : Int) := by
    rw [← hEvalEq, hRawShift, hPolyRaw]
  rw [hCombine]
  omega0

/-- Any two `PreparedReading`s with the same `poleOrder` whose dense polynomials are close
(`r₁.polyCert.Close (coeffsPoly poleOrder c₂)`) have identical `Toeplitz.Comparison.index`
and identical independent quotient winding. -/
theorem index_and_winding_eq_of_close {d : Nat} {poleOrder : Nat} {c₁ c₂ : Fin (d + 1) → Canonical}
    (r₁ : PreparedReading poleOrder c₁) (r₂ : PreparedReading poleOrder c₂)
    (hClose : r₁.polyCert.Close (coeffsPoly poleOrder c₂)) :
    r₂.toeplitz.index = r₁.toeplitz.index ∧
    r₂.toeplitz.circle.reading.winding = r₁.toeplitz.circle.reading.winding := by
  have hRaw := raw_eq_of_close r₁.polyCert
    (Boundary.Substitutions.prepare (coeffsPoly poleOrder c₁))
    (Boundary.Substitutions.prepare (coeffsPoly poleOrder c₂)) hClose
  have h4W : 4 * r₂.toeplitz.circle.reading.winding = 4 * r₁.toeplitz.circle.reading.winding := by
    rw [r₂.four_mul_winding_eq, r₁.four_mul_winding_eq, hRaw]
  have hW := Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) h4W
  have hIdx : r₂.toeplitz.index = r₁.toeplitz.index := by
    rw [r₂.toeplitz.index_eq_neg_winding, r₁.toeplitz.index_eq_neg_winding, hW]
  exact ⟨hIdx, hW⟩

end PreparedReading

/-! ## Typed executable preparation with finite budgets and unresolved diagnostics -/

set_option genInjectivity false in
/-- Explicit finite execution budget for progressive Laurent index certification. -/
structure ProgressiveRequest where
  /-- Maximum precision stage `k ≤ maxPrecision` to sample from the channels. -/
  maxPrecision : Nat
  /-- Bounded cover refinement depth for unit-circle boundary clearance. -/
  circleDepth : Nat
deriving DecidableEq

constructive_injectivity ProgressiveRequest

set_option genInjectivity false in
/-- Complete progressive index certificate certifying every compatible coefficient reading
at precision stage `stage ≤ req.maxPrecision`. -/
structure ProgressiveCertificate (sym : ProgressiveSymbol) (req : ProgressiveRequest) where
  /-- Certified precision stage `k`. -/
  stage : Nat
  /-- Stage lies within the requested finite precision budget. -/
  stage_le : stage ≤ req.maxPrecision
  /-- Retained unit-circle clearance attempt at `stage`. -/
  attempt : Boundary.Attempt (sym.samplePoly stage)
  /-- Whole-circle clearance certificate on the sampled polynomial. -/
  clearance : Boundary.Clearance attempt.paths
  /-- Retained uniform circle margin of the sampled polynomial. -/
  margin : Margin attempt.paths clearance
  /-- Sufficient precision witness: Cauchy–Schwarz radius is within `margin / 16`. -/
  sufficient : sym.totalRadiusSq stage ≤ margin.bound / 16
  /-- Complete `PreparedReading` (normalized symbol, winding, and recurrence ledger) of the sample. -/
  sampleReading : PreparedReading sym.poleOrder (sym.sampleCoeffs stage)
  /-- Exact link confirming `sampleReading.polyCert` carries the retained `margin`. -/
  sampleReading_cert_eq : sampleReading.polyCert = margin.toCertificate

namespace ProgressiveCertificate

variable {sym : ProgressiveSymbol} {req : ProgressiveRequest}

/-- Certified Toeplitz index of the progressive symbol. -/
@[expose] def index (cert : ProgressiveCertificate sym req) : Int :=
  cert.sampleReading.toeplitz.index

/-- Certified unit-circle quotient winding of the progressive symbol. -/
@[expose] def winding (cert : ProgressiveCertificate sym req) : Int :=
  cert.sampleReading.toeplitz.circle.reading.winding

/-- Certify ANY compatible coefficient reading `c` at `cert.stage`, constructing its full
`Normalized`, `Boundary.Clearance`, `Circle.Comparison`, and `Toeplitz.Comparison`. -/
@[expose] def certifyReading (cert : ProgressiveCertificate sym req)
    (c : Fin (sym.degree + 1) → Canonical) (hCompat : sym.CompatibleCoeffs cert.stage c) :
    PreparedReading sym.poleOrder c :=
  let hClose : cert.margin.toCertificate.Close (coeffsPoly sym.poleOrder c) :=
    sym.close_of_sufficient cert.stage cert.margin.toCertificate cert.sufficient hCompat
  PreparedReading.ofCert sym.poleOrder c (cert.margin.toCertificate.perturbation hClose)

/-- **Universal cross-reading index certification theorem (arbitrary `PreparedReading`):**
every compatible coefficient reading `c` at `cert.stage`, under ANY independently constructed
`PreparedReading sym.poleOrder c`, has the exact same actual `Toeplitz.Comparison.index` and
independent quotient winding as the certified sample. -/
theorem compatible_reading_index_eq (cert : ProgressiveCertificate sym req)
    (c : Fin (sym.degree + 1) → Canonical) (hCompat : sym.CompatibleCoeffs cert.stage c)
    (r : PreparedReading sym.poleOrder c) :
    r.toeplitz.index = cert.index ∧
    r.toeplitz.circle.reading.winding = cert.winding := by
  have hClose : cert.sampleReading.polyCert.Close (coeffsPoly sym.poleOrder c) := by
    rw [cert.sampleReading_cert_eq]
    exact sym.close_of_sufficient cert.stage cert.margin.toCertificate cert.sufficient hCompat
  exact PreparedReading.index_and_winding_eq_of_close cert.sampleReading r hClose

/-- **Universal cross-reading index certification theorem:**
every compatible coefficient reading `c` at `cert.stage` has the exact same actual
`Toeplitz.Comparison.index` and independent quotient winding as the certified sample. -/
theorem compatible_index_eq (cert : ProgressiveCertificate sym req)
    (c : Fin (sym.degree + 1) → Canonical) (hCompat : sym.CompatibleCoeffs cert.stage c) :
    (cert.certifyReading c hCompat).toeplitz.index = cert.index ∧
    (cert.certifyReading c hCompat).toeplitz.circle.reading.winding = cert.winding :=
  cert.compatible_reading_index_eq c hCompat (cert.certifyReading c hCompat)

/-- **Stage-refinement / cross-certificate agreement theorem:**
any two `ProgressiveCertificate`s for the same progressive symbol (possibly certified at different
stages or circle depths) that admit a common compatible reading `c` certify the exact same
Toeplitz index and unit-circle quotient winding. -/
theorem cross_certificate_agree {req₁ req₂ : ProgressiveRequest}
    (cert₁ : ProgressiveCertificate sym req₁) (cert₂ : ProgressiveCertificate sym req₂)
    (c : Fin (sym.degree + 1) → Canonical)
    (hCompat₁ : sym.CompatibleCoeffs cert₁.stage c)
    (hCompat₂ : sym.CompatibleCoeffs cert₂.stage c) :
    cert₁.index = cert₂.index ∧ cert₁.winding = cert₂.winding := by
  let r := cert₁.certifyReading c hCompat₁
  have h1 := cert₁.compatible_index_eq c hCompat₁
  have h2 := cert₂.compatible_reading_index_eq c hCompat₂ r
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

end ProgressiveCertificate

set_option genInjectivity false in
/-- Typed unresolved failure diagnostics for bounded progressive certification.

Distinguishes an exact displayed unit-circle zero at the sampled reading (possible
boundary zero), an unresolved finite circle cover at `circleDepth`, and an exceeded
channel precision budget where `totalRadiusSq` remained above `margin / 16`. -/
inductive UnresolvedReason (sym : ProgressiveSymbol) (req : ProgressiveRequest) where
  /-- Sampled reading vanishes at an explicit unit-circle point (possible boundary zero). -/
  | boundaryContact (stage : Nat) (hStage : stage ≤ req.maxPrecision)
      (point : Canonical) (unit : point.normSq = 1)
      (zero : (sym.samplePoly stage).eval point = 0)
  /-- Bounded circle cover at `circleDepth` left unresolved boundary leaves. -/
  | insufficientCircleCover (stage : Nat) (hStage : stage ≤ req.maxPrecision)
      (attempt : Boundary.Attempt (sym.samplePoly stage))
      (primaryLeaves : List (Purelib.Polynomial.Clearance.Pair.Cover.UnresolvedLeaf attempt.primary.source))
      (reciprocalLeaves : List (Purelib.Polynomial.Clearance.Pair.Cover.UnresolvedLeaf attempt.reciprocal.source))
      (remaining : primaryLeaves ≠ [] ∨ reciprocalLeaves ≠ [])
  /-- Sampled reading is boundary-clear, but channel enclosure radius still exceeds `margin / 16`. -/
  | precisionExceeded (stage : Nat) (hStage : stage ≤ req.maxPrecision)
      (margin : Rational) (marginPos : 0 < margin)
      (radiusSq : Rational) (notClose : ¬ (radiusSq ≤ margin / 16))

set_option genInjectivity false in
/-- Complete typed outcome of bounded progressive Laurent certification. -/
inductive ProgressiveOutcome (sym : ProgressiveSymbol) (req : ProgressiveRequest) where
  /-- Index and winding certified across every compatible reading at a stage within budget. -/
  | certified (cert : ProgressiveCertificate sym req)
  /-- Finite budget exhausted without certification; retains exact diagnostic witness. -/
  | unresolved (reason : UnresolvedReason sym req)

/-- Check one concrete precision stage `k ≤ req.maxPrecision`. -/
@[expose] def checkStage (sym : ProgressiveSymbol) (req : ProgressiveRequest)
    (k : Nat) (hLe : k ≤ req.maxPrecision) : ProgressiveOutcome sym req :=
  let attempt := Boundary.Attempt.prepare (sym.samplePoly k) req.circleDepth
  match attempt.check with
  | .contact point unit zero =>
      .unresolved (.boundaryContact k hLe point unit zero)
  | .inconclusive primaryLeaves reciprocalLeaves _ _ remaining =>
      .unresolved (.insufficientCircleCover k hLe attempt primaryLeaves reciprocalLeaves remaining)
  | .clear clearance =>
      let margin := Margin.prepare attempt.paths clearance
      if hSuff : sym.totalRadiusSq k ≤ margin.bound / 16 then
        let sampleReading := PreparedReading.ofCert sym.poleOrder (sym.sampleCoeffs k) margin.toCertificate
        .certified
          { stage := k
            stage_le := hLe
            attempt
            clearance
            margin
            sufficient := hSuff
            sampleReading
            sampleReading_cert_eq := rfl }
      else
        .unresolved (.precisionExceeded k hLe margin.bound margin.positive (sym.totalRadiusSq k) hSuff)

/-- Structural recursion scanning precision stages `k, k + 1, …, req.maxPrecision` using remaining fuel. -/
@[expose] def scanStages (sym : ProgressiveSymbol) (req : ProgressiveRequest) :
    (fuel k : Nat) → k + fuel = req.maxPrecision → ProgressiveOutcome sym req
  | 0, k, hEq =>
      checkStage sym req k (by omega0)
  | fuel + 1, k, hEq =>
      match checkStage sym req k (by omega0) with
      | .certified cert => .certified cert
      | .unresolved _ => scanStages sym req fuel (k + 1) (by omega0)

/-- Executable bounded progressive certification scanning precision stages `0, …, req.maxPrecision`. -/
@[expose] def prepare (sym : ProgressiveSymbol) (req : ProgressiveRequest) :
    ProgressiveOutcome sym req :=
  scanStages sym req req.maxPrecision 0 (by omega0)

/-! ## Parameter stability & crossing jumps via `Laurent.Crossing` -/

/-- Build an `EndpointLedger` for `path` at parameter `t` from a `ProgressiveCertificate` whose
sampled Laurent symbol agrees pointwise on the unit circle `S¹` with `path.symbol t`. -/
def endpointLedgerOfEvalEq {sym : ProgressiveSymbol} {req : ProgressiveRequest}
    (cert : ProgressiveCertificate sym req) {path : Laurent.Path} {t : Rational}
    (hEval : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol t).eval z = (sym.sampleLaurent cert.stage).eval z) :
    EndpointLedger path t :=
  let normalized : Normalized (path.symbol t) :=
    match hPrep : (path.symbol t).prepare with
    | .normalized norm => norm
    | .zero obs => False.elim <| by
        have hContact := obs.boundary_contact
        have hEq1 := hEval 1 normSq_one
        have hEval1 : (sym.samplePoly cert.stage).eval 1 = (sym.sampleLaurent cert.stage).eval 1 := by
          unfold ProgressiveSymbol.samplePoly ProgressiveSymbol.sampleLaurent coeffsPoly
          rw [DensePolynomial.eval_normalize,
            (coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).eval_polynomialize sym.poleOrder
              (rawShift_coeffsLaurent_le sym.poleOrder (sym.sampleCoeffs cert.stage)) 1
              ((coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).definedAt_of_nonzero (by decide)),
            one_pow, Gaussian.Basic.one_mul]
        have hZero : (sym.samplePoly cert.stage).eval 1 = 0 := hEval1.trans (hEq1.symm.trans hContact)
        exact cert.margin.toCertificate.eval_ne normSq_one hZero
  let normCert : Certificate normalized.polynomial :=
    { bound := cert.margin.toCertificate.bound
      positive := cert.margin.toCertificate.positive
      lower := fun z hUnit => by
        have hNz : z ≠ 0 := by
          intro hz
          rw [hz, normSq_zero] at hUnit
          exact (by decide : (0 : Rational) ≠ 1) hUnit
        have h1 := normalized.polynomial_normSq z hUnit
        have h2 : (sym.samplePoly cert.stage).eval z =
            z ^ sym.poleOrder * (sym.sampleLaurent cert.stage).eval z := by
          unfold ProgressiveSymbol.samplePoly ProgressiveSymbol.sampleLaurent coeffsPoly
          rw [DensePolynomial.eval_normalize]
          exact (coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).eval_polynomialize sym.poleOrder
            (rawShift_coeffsLaurent_le sym.poleOrder (sym.sampleCoeffs cert.stage)) z
            ((coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).definedAt_of_nonzero hNz)
        have hNormEq : normSq (normalized.polynomial.eval z) =
            normSq ((sym.samplePoly cert.stage).eval z) := by
          rw [h1, hEval z hUnit, h2, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
            Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow, Rat.Fraction.Field.one_mul]
        rw [hNormEq]
        exact cert.margin.toCertificate.lower z hUnit }
  let paths := Boundary.Substitutions.prepare normalized.polynomial
  let clearance := normCert.onBoundary paths
  let ledger := Toeplitz.Comparison.prepare normalized paths clearance
  { normalized, paths, paths_eq := rfl, clearance, ledger, ledger_eq := rfl }

/-- The `EndpointLedger` constructed from a `ProgressiveCertificate` via pointwise `S¹` evaluation
agreement preserves the exact certified index. -/
theorem endpointLedgerOfEvalEq_index {sym : ProgressiveSymbol} {req : ProgressiveRequest}
    (cert : ProgressiveCertificate sym req) {path : Laurent.Path} {t : Rational}
    (hEval : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol t).eval z = (sym.sampleLaurent cert.stage).eval z) :
    (endpointLedgerOfEvalEq cert hEval).ledger.index = cert.index := by
  let ep := endpointLedgerOfEvalEq cert hEval
  change ep.ledger.index = cert.index
  have hIdx1 : ep.ledger.index = -ep.ledger.circle.reading.winding := ep.ledger.index_eq_neg_winding
  have hIdx2 : cert.index = -cert.winding := cert.sampleReading.toeplitz.index_eq_neg_winding
  rw [hIdx1, hIdx2]
  apply congrArg Neg.neg
  let lhs := DensePolynomial.shift ep.normalized.poleOrder (sym.samplePoly cert.stage)
  let rhs := DensePolynomial.shift sym.poleOrder ep.normalized.polynomial
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhs.eval z = lhs.eval z := by
    intro z hUnit
    have hNz : z ≠ 0 := by
      intro hz
      rw [hz, normSq_zero] at hUnit
      exact (by decide : (0 : Rational) ≠ 1) hUnit
    unfold lhs rhs
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift,
      ep.normalized.polynomial_eval z ((path.symbol t).definedAt_of_nonzero hNz),
      hEval z hUnit]
    have hSample : (sym.samplePoly cert.stage).eval z =
        z ^ sym.poleOrder * (sym.sampleLaurent cert.stage).eval z := by
      unfold ProgressiveSymbol.samplePoly ProgressiveSymbol.sampleLaurent coeffsPoly
      rw [DensePolynomial.eval_normalize]
      exact (coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).eval_polynomialize sym.poleOrder
        (rawShift_coeffsLaurent_le sym.poleOrder (sym.sampleCoeffs cert.stage)) z
        ((coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).definedAt_of_nonzero hNz)
    rw [hSample]; ring1
  have hRawEq := raw_eq_of_eval_eq (cert.margin.toCertificate.shift ep.normalized.poleOrder)
    (Boundary.Substitutions.prepare lhs) (Boundary.Substitutions.prepare rhs) hEvalEq
  have hShL := raw_shift cert.margin.toCertificate
    (Boundary.Substitutions.prepare (sym.samplePoly cert.stage))
    ep.normalized.poleOrder (Boundary.Substitutions.prepare lhs)
  let epCert : Certificate ep.normalized.polynomial :=
    { bound := cert.margin.toCertificate.bound
      positive := cert.margin.toCertificate.positive
      lower := fun z hUnit => by
        have hNz : z ≠ 0 := by
          intro hz
          rw [hz, normSq_zero] at hUnit
          exact (by decide : (0 : Rational) ≠ 1) hUnit
        have h1 := ep.normalized.polynomial_normSq z hUnit
        have h2 : (sym.samplePoly cert.stage).eval z =
            z ^ sym.poleOrder * (sym.sampleLaurent cert.stage).eval z := by
          unfold ProgressiveSymbol.samplePoly ProgressiveSymbol.sampleLaurent coeffsPoly
          rw [DensePolynomial.eval_normalize]
          exact (coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).eval_polynomialize sym.poleOrder
            (rawShift_coeffsLaurent_le sym.poleOrder (sym.sampleCoeffs cert.stage)) z
            ((coeffsLaurent sym.poleOrder (sym.sampleCoeffs cert.stage)).definedAt_of_nonzero hNz)
        have hNormEq : normSq (ep.normalized.polynomial.eval z) =
            normSq ((sym.samplePoly cert.stage).eval z) := by
          rw [h1, hEval z hUnit, h2, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
            Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow, Rat.Fraction.Field.one_mul]
        rw [hNormEq]
        exact cert.margin.toCertificate.lower z hUnit }
  have hShR := raw_shift epCert ep.paths sym.poleOrder (Boundary.Substitutions.prepare rhs)
  have hEpRaw : circleRaw ep.paths = 4 * (ep.ledger.circle.polynomial.inventory.insideCount : Int) :=
    ep.ledger.circle.polynomial.raw_eq
  have hEpWind : ep.ledger.circle.reading.winding =
      (ep.ledger.circle.polynomial.inventory.insideCount : Int) - (ep.normalized.poleOrder : Int) :=
    ep.ledger.circle.winding_eq
  have hCertWind : 4 * cert.sampleReading.toeplitz.circle.reading.winding =
      circleRaw (Boundary.Substitutions.prepare (sym.samplePoly cert.stage)) - 4 * (sym.poleOrder : Int) :=
    cert.sampleReading.four_mul_winding_eq
  have hComb : circleRaw (Boundary.Substitutions.prepare (sym.samplePoly cert.stage)) +
        4 * (ep.normalized.poleOrder : Int) =
      circleRaw ep.paths + 4 * (sym.poleOrder : Int) := by
    rw [← hShL, ← hRawEq, hShR]
  rw [hEpRaw] at hComb
  exact Purelib.Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by
    change 4 * ep.ledger.circle.reading.winding = 4 * cert.sampleReading.toeplitz.circle.reading.winding
    rw [hEpWind, hCertWind]
    omega0)

/-- Build an `EndpointLedger` for `path` at parameter `t` from a `ProgressiveCertificate` whose
sampled Laurent symbol matches `path.symbol t`. -/
def endpointLedgerOfCert {sym : ProgressiveSymbol} {req : ProgressiveRequest}
    (cert : ProgressiveCertificate sym req) {path : Laurent.Path} {t : Rational}
    (hSym : path.symbol t = sym.sampleLaurent cert.stage) : EndpointLedger path t :=
  endpointLedgerOfEvalEq cert (fun z _ => by rw [hSym])

/-- The `EndpointLedger` constructed from a `ProgressiveCertificate` preserves the exact certified index. -/
theorem endpointLedgerOfCert_index {sym : ProgressiveSymbol} {req : ProgressiveRequest}
    (cert : ProgressiveCertificate sym req) {path : Laurent.Path} {t : Rational}
    (hSym : path.symbol t = sym.sampleLaurent cert.stage) :
    (endpointLedgerOfCert cert hSym).ledger.index = cert.index :=
  endpointLedgerOfEvalEq_index cert (fun z _ => by rw [hSym])

/-- **Progressive parameter-crossing theorem consuming `Laurent.Crossing.CrossingInventory`:**
if a 1-parameter `Laurent.Path` agrees pointwise on `S¹` at `lo` and `hi` with the certified
sample readings of `startSym` and `endSym` and has certified transverse crossing inventory `inv`,
then for EVERY compatible reading `c₀` of `startSym` and EVERY compatible reading `c₁` of `endSym`,
the actual Toeplitz index jump equals `inv.signedCrossings`. -/
theorem progressive_path_index_jump
    {startSym endSym : ProgressiveSymbol} {reqStart reqEnd : ProgressiveRequest}
    (startCert : ProgressiveCertificate startSym reqStart)
    (endCert : ProgressiveCertificate endSym reqEnd)
    {path : Laurent.Path} {lo hi : Rational}
    (hStart : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol lo).eval z = (startSym.sampleLaurent startCert.stage).eval z)
    (hEnd : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol hi).eval z = (endSym.sampleLaurent endCert.stage).eval z)
    (inv : CrossingInventory path lo hi)
    (c₀ : Fin (startSym.degree + 1) → Canonical) (hCompat₀ : startSym.CompatibleCoeffs startCert.stage c₀)
    (c₁ : Fin (endSym.degree + 1) → Canonical) (hCompat₁ : endSym.CompatibleCoeffs endCert.stage c₁) :
    (endCert.certifyReading c₁ hCompat₁).toeplitz.index -
      (startCert.certifyReading c₀ hCompat₀).toeplitz.index = inv.signedCrossings := by
  have hJump := inv.index_jump_eq_signedCrossings
    (endpointLedgerOfEvalEq startCert hStart) (endpointLedgerOfEvalEq endCert hEnd)
  rw [endpointLedgerOfEvalEq_index startCert hStart, endpointLedgerOfEvalEq_index endCert hEnd] at hJump
  rw [(startCert.compatible_index_eq c₀ hCompat₀).1, (endCert.compatible_index_eq c₁ hCompat₁).1]
  exact hJump

/-- **Progressive higher-order isolated-crossing theorem consuming `IsolatedCrossingInventory`:**
covers arbitrary finite-order odd crossings and even-order tangencies along a 1-parameter
`Laurent.Path` agreeing pointwise on `S¹` at `lo` and `hi` with the certified sample readings. -/
theorem progressive_path_isolated_index_jump
    {startSym endSym : ProgressiveSymbol} {reqStart reqEnd : ProgressiveRequest}
    (startCert : ProgressiveCertificate startSym reqStart)
    (endCert : ProgressiveCertificate endSym reqEnd)
    {path : Laurent.Path} {lo hi : Rational}
    (hStart : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol lo).eval z = (startSym.sampleLaurent startCert.stage).eval z)
    (hEnd : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol hi).eval z = (endSym.sampleLaurent endCert.stage).eval z)
    (inv : IsolatedCrossingInventory path lo hi)
    (c₀ : Fin (startSym.degree + 1) → Canonical) (hCompat₀ : startSym.CompatibleCoeffs startCert.stage c₀)
    (c₁ : Fin (endSym.degree + 1) → Canonical) (hCompat₁ : endSym.CompatibleCoeffs endCert.stage c₁) :
    (endCert.certifyReading c₁ hCompat₁).toeplitz.index -
      (startCert.certifyReading c₀ hCompat₀).toeplitz.index = inv.signedCrossings := by
  have hJump := inv.index_jump_eq_signedCrossings
    (endpointLedgerOfEvalEq startCert hStart) (endpointLedgerOfEvalEq endCert hEnd)
  rw [endpointLedgerOfEvalEq_index startCert hStart, endpointLedgerOfEvalEq_index endCert hEnd] at hJump
  rw [(startCert.compatible_index_eq c₀ hCompat₀).1, (endCert.compatible_index_eq c₁ hCompat₁).1]
  exact hJump

/-- **Progressive parameter-stability corollary:** along a certified boundary-clear segment
`ClearSegment path lo hi`, every compatible reading at `lo` and every compatible reading at `hi`
have the exact same actual Toeplitz index. -/
theorem progressive_path_stable
    {startSym endSym : ProgressiveSymbol} {reqStart reqEnd : ProgressiveRequest}
    (startCert : ProgressiveCertificate startSym reqStart)
    (endCert : ProgressiveCertificate endSym reqEnd)
    {path : Laurent.Path} {lo hi : Rational}
    (hStart : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol lo).eval z = (startSym.sampleLaurent startCert.stage).eval z)
    (hEnd : ∀ z : Canonical, z.normSq = 1 →
      (path.symbol hi).eval z = (endSym.sampleLaurent endCert.stage).eval z)
    (seg : ClearSegment path lo hi)
    (c₀ : Fin (startSym.degree + 1) → Canonical) (hCompat₀ : startSym.CompatibleCoeffs startCert.stage c₀)
    (c₁ : Fin (endSym.degree + 1) → Canonical) (hCompat₁ : endSym.CompatibleCoeffs endCert.stage c₁) :
    (endCert.certifyReading c₁ hCompat₁).toeplitz.index =
      (startCert.certifyReading c₀ hCompat₀).toeplitz.index := by
  have hJump := progressive_path_index_jump startCert endCert hStart hEnd (.clear seg)
    c₀ hCompat₀ c₁ hCompat₁
  change _ - _ = (0 : Int) at hJump
  omega0

end Purelib.Polynomial.Laurent.Progressive
