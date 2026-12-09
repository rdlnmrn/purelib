module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Norm.Sum.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
public import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Polynomial.Dense.Reflection
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.Map
import Purelib.RootIsolation.Track.AdmissionAccelerated
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

/-!
# Checked Taylor-antiderivative integration on clear affine segments

An untrusted dyadic-rounded recurrence proposes a compact polynomial `H(u)`
approximating `1 / √f(m + u h)` on the unit real interval `u ∈ [-1, 1]`.
A single exact rational Cauchy-Schwarz bound on `f(m + u h) H(u)^2 - 1`
simultaneously certifies continuous sheet preservation along the segment,
uniform pointwise inverse-root accuracy, and exact `DensePrimitive`
antiderivative integration for every differential `x^k dx / y`.
-/

namespace Purelib.Riemann.Periods.FastTaylorPrimitive

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianNormSqSum gaussianSum)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Substitution.Affine (composeLine eval_composeLine)
open Purelib.RootIsolation.Track.AdmissionAccelerated (dyadicDenomPos roundToDenom)

/-- The degenerate Gaussian box representing the closed real interval `[-1, 1]`. -/
@[expose] public def unitRealBox : Box where
  xLower := -1
  xUpper := 1
  yLower := 0
  yUpper := 0
  x_valid := by decide
  y_valid := by decide

/-- Any real rational `u ∈ [-1, 1]` embeds into `unitRealBox`. -/
public theorem ofCoordinate_mem_unitRealBox {u : Rational} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    unitRealBox.Contains (ofCoordinate u) :=
  ⟨by simpa only [unitRealBox, Cast.ofCoordinate_re] using hlo,
   by simpa only [unitRealBox, Cast.ofCoordinate_re] using hhi,
   by simp only [unitRealBox, Cast.ofCoordinate_im]; exact le_rfl,
   by simp only [unitRealBox, Cast.ofCoordinate_im]; exact le_rfl⟩

/-- Any rational `u ∈ [-1, 1]` satisfies `u^2 ≤ 1`. -/
private theorem sq_le_one_of_unitInterval {u : Rational} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    u ^ 2 ≤ 1 := by
  by_cases h0 : 0 ≤ u
  · have h := Arithmetic.mul_le_mul_direct hhi hhi h0 (by decide)
    simpa only [pow_two, Fraction.Field.one_mul] using h
  · have hneg : 0 ≤ -u := by
      have hlt : u < 0 := lt_of_not_ge h0
      have h' := Arithmetic.neg_lt_neg_direct hlt
      have hz : -(0 : Rational) = 0 := by ring1
      rw [hz] at h'
      exact h'.le
    have hle : -u ≤ 1 := by
      have h' := Arithmetic.neg_le_neg_direct hlo
      have h1 : -(-1 : Rational) = 1 := by ring1
      rw [h1] at h'
      exact h'
    have h := Arithmetic.mul_le_mul_direct hle hle hneg (by decide)
    have hsq : (-u) * (-u) = u ^ 2 := by ring1
    rw [hsq] at h
    simpa only [Fraction.Field.one_mul] using h

/-- The squared norm of `(ofCoordinate u)^k` is at most `1` for `u ∈ [-1, 1]`. -/
private theorem normSq_pow_ofCoordinate_le_one {u : Rational} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    ∀ k : Nat, normSq (ofCoordinate u ^ k) ≤ 1
  | 0 => by
      change normSq (1 : Canonical) ≤ 1
      rw [Norm.Basic.normSq_one]
  | k + 1 => by
      rw [pow_succ, Norm.Basic.normSq_mul]
      have h1 : normSq (ofCoordinate u) ≤ 1 := by
        rw [normSq_eq_canonical]
        change u * u + 0 * 0 ≤ 1
        have hs : u * u + 0 * 0 = u ^ 2 := by ring1
        rw [hs]
        exact sq_le_one_of_unitInterval hlo hhi
      have hk := normSq_pow_ofCoordinate_le_one hlo hhi k
      have hm := Arithmetic.mul_le_mul_direct hk h1 (Norm.Basic.normSq_nonneg _) (by decide)
      simpa only [Fraction.Field.one_mul] using hm

/-- Expand Horner evaluation of a coefficient list as a `gaussianSum` of monomial terms. -/
private def evalTerms (z : Canonical) : List Canonical → List Canonical
  | [] => []
  | c :: cs => (c * z ^ cs.length) :: evalTerms z cs

/-- The length of `evalTerms z cs` equals `cs.length`. -/
private theorem evalTerms_length (z : Canonical) : ∀ cs : List Canonical, (evalTerms z cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg Nat.succ (evalTerms_length z cs)

/-- Horner fold from an accumulator equals `acc * z^cs.length + gaussianSum (evalTerms z cs)`. -/
private theorem foldl_horner_eq_gaussianSum (z : Canonical) :
    ∀ (cs : List Canonical) (acc : Canonical),
      cs.foldl (fun a c => a * z + c) acc = acc * z ^ cs.length + gaussianSum (evalTerms z cs)
  | [], acc => by
      change acc = acc * 1 + 0
      ring1
  | c :: cs, acc => by
      simp only [List.foldl_cons, evalTerms, gaussianSum, List.length_cons]
      rw [foldl_horner_eq_gaussianSum z cs (acc * z + c)]
      ring1

/-- The sum of term squared norms for `u ∈ [-1, 1]` is bounded by `gaussianNormSqSum cs`. -/
private theorem gaussianNormSqSum_evalTerms_le {u : Rational} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    ∀ cs : List Canonical, gaussianNormSqSum (evalTerms (ofCoordinate u) cs) ≤ gaussianNormSqSum cs
  | [] => le_rfl
  | c :: cs => by
      simp only [evalTerms, gaussianNormSqSum]
      have hterm : Canonical.normSq (c * ofCoordinate u ^ cs.length) ≤ Canonical.normSq c := by
        rw [← normSq_eq_canonical, ← normSq_eq_canonical, Norm.Basic.normSq_mul]
        have hpow := normSq_pow_ofCoordinate_le_one hlo hhi cs.length
        have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hpow (Norm.Basic.normSq_nonneg c)
        have h1 : normSq c * 1 = normSq c := by ring1
        rwa [h1] at h
      exact Arithmetic.add_le_add_direct hterm (gaussianNormSqSum_evalTerms_le hlo hhi cs)

/-- Convert a natural number to `Rational` in `O(1)` via `Fraction.Cast.fromInt`. -/
@[expose] public def natToRatFast (n : Nat) : Rational :=
  Fraction.Cast.fromInt (n : Int)

/-- `natToRatFast n` agrees with the standard natural cast `(n : Rational)`. -/
public theorem natToRatFast_eq_cast (n : Nat) : natToRatFast n = (n : Rational) :=
  (Fraction.Cast.natCast_eq_fromInt n).symm

/-- Nonnegativity of natural casts in `Rational`. -/
private theorem natCast_nonneg : ∀ n : Nat, (0 : Rational) ≤ (n : Rational)
  | 0 => le_rfl
  | n + 1 => by
      rw [Nat.cast_succ]
      have h := Arithmetic.add_le_add_direct (natCast_nonneg n) (by decide : (0 : Rational) ≤ 1)
      have hz : (0 : Rational) + 0 = 0 := by ring1
      rwa [hz] at h

/-- Exact Cauchy-Schwarz upper bound on `normSq (p.eval (ofCoordinate u))` for `u ∈ [-1, 1]`. -/
@[expose] public def unitIntervalBound (p : CoefficientPolynomial) : Rational :=
  natToRatFast p.coeffs.length * gaussianNormSqSum p.coeffs

/-- Every evaluation of `p` on `u ∈ [-1, 1]` has squared norm at most `unitIntervalBound p`. -/
public theorem normSq_eval_le_unitIntervalBound (p : CoefficientPolynomial) {u : Rational}
    (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    normSq (p.eval (ofCoordinate u)) ≤ unitIntervalBound p := by
  have heval : p.eval (ofCoordinate u) = gaussianSum (evalTerms (ofCoordinate u) p.coeffs) := by
    change p.coeffs.foldl (fun a c => a * ofCoordinate u + c) 0 = _
    rw [foldl_horner_eq_gaussianSum]
    ring1
  rw [heval, unitIntervalBound, natToRatFast_eq_cast, normSq_eq_canonical]
  have hcs := Norm.Sum.Basic.normSq_gaussianSum_le (evalTerms (ofCoordinate u) p.coeffs)
  rw [evalTerms_length] at hcs
  exact hcs.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (gaussianNormSqSum_evalTerms_le hlo hhi p.coeffs) (natCast_nonneg p.coeffs.length))

/-! ## Algebraic sheet isolation and inverse-root accuracy -/

/-- Strict squaring monotonicity for positive rationals. -/
private theorem sq_lt_sq_of_pos {a b : Rational} (ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  rw [pow_two, pow_two]
  have h1 := Arithmetic.mul_lt_mul_of_pos_left_direct ha hab
  have h2 := Arithmetic.mul_lt_mul_of_pos_right_direct hab (ha.trans hab)
  exact h1.trans h2

/-- If `normSq (w^2 - 1) < 9 / 16`, then `w` lies strictly outside the strip `|Re w| ≤ 1 / 2`. -/
public theorem re_gt_half_or_lt_neg_half_of_sq_sub_one_lt {w : Canonical}
    (hsmall : normSq (w * w - 1) < 9 / 16) :
    1 / 2 < w.re ∨ w.re < -(1 / 2) := by
  by_cases hgt : 1 / 2 < w.re
  · exact Or.inl hgt
  · by_cases hlt : w.re < -(1 / 2)
    · exact Or.inr hlt
    · exfalso
      have hupper : w.re ≤ 1 / 2 := le_of_not_gt hgt
      have hlower : -(1 / 2) ≤ w.re := le_of_not_gt hlt
      have hreSq : w.re ^ 2 ≤ 1 / 4 := by
        have hscaled : (2 * w.re) ^ 2 ≤ 1 := by
          apply sq_le_one_of_unitInterval
          · have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hlower (by decide : (0 : Rational) ≤ 2)
            have h2 : (2 : Rational) * -(1 / 2) = -1 := by decide
            rwa [h2] at h1
          · have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hupper (by decide : (0 : Rational) ≤ 2)
            have h2 : (2 : Rational) * (1 / 2) = 1 := by decide
            rwa [h2] at h1
        have hdiv := Arithmetic.mul_le_mul_of_nonneg_left_direct hscaled
          (by decide : (0 : Rational) ≤ 1 / 4)
        have h4 : (1 / 4 : Rational) * 4 = 1 := by decide
        have hl : (1 / 4 : Rational) * (2 * w.re) ^ 2 = w.re ^ 2 := by
          calc
            (1 / 4 : Rational) * (2 * w.re) ^ 2 = ((1 / 4 : Rational) * 4) * w.re ^ 2 := by ring1
            _ = 1 * w.re ^ 2 := by rw [h4]
            _ = w.re ^ 2 := by ring1
        have hr : (1 / 4 : Rational) * 1 = 1 / 4 := by ring1
        rwa [hl, hr] at hdiv
      have himSq : 0 ≤ w.im ^ 2 := Arithmetic.sq_nonneg_direct w.im
      have hrealPart : 3 / 4 ≤ 1 + w.im ^ 2 - w.re ^ 2 := by
        have h1 := Arithmetic.sub_le_sub_left_direct hreSq (1 : Rational)
        have h2 : (1 : Rational) - 1 / 4 = 3 / 4 := by decide
        rw [h2] at h1
        have h3 := Arithmetic.add_le_add_direct h1 himSq
        have h4 : (3 / 4 : Rational) + 0 = 3 / 4 := by ring1
        have h5 : (1 - w.re ^ 2) + w.im ^ 2 = 1 + w.im ^ 2 - w.re ^ 2 := by ring1
        rwa [h4, h5] at h3
      have hsqLower : 9 / 16 ≤ (1 + w.im ^ 2 - w.re ^ 2) ^ 2 := by
        have h := Arithmetic.mul_le_mul_direct hrealPart hrealPart (by decide)
          ((by decide : (0 : Rational) ≤ 3 / 4).trans hrealPart)
        have hl : (3 / 4 : Rational) * (3 / 4) = 9 / 16 := by decide
        rw [hl, ← pow_two] at h
        exact h
      have hnormEq : normSq (w * w - 1) = (1 + w.im ^ 2 - w.re ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2 := by
        rw [normSq_eq_canonical]
        change (w.re * w.re - w.im * w.im - 1) * (w.re * w.re - w.im * w.im - 1) +
            (w.re * w.im + w.im * w.re - 0) * (w.re * w.im + w.im * w.re - 0) = _
        ring1
      have hge : 9 / 16 ≤ normSq (w * w - 1) := by
        rw [hnormEq]
        have h0 : 0 ≤ (2 * w.re * w.im) ^ 2 := Arithmetic.sq_nonneg_direct _
        have hsum := Arithmetic.add_le_add_direct hsqLower h0
        have hz : (9 / 16 : Rational) + 0 = 9 / 16 := by ring1
        rwa [hz] at hsum
      exact not_lt_of_ge hge hsmall

/-- On the matching sheet `1 / 2 < (y * val).re`, the residual `normSq (f(z) val^2 - 1) ≤ delta`
directly controls `normSq (val - y⁻¹) ≤ (4 / 9) * (delta / normSq y)`. -/
public theorem normSq_inv_sub_le {fz y val : Canonical} {delta : Rational}
    (hsq : y * y = fz) (hne : y ≠ 0)
    (hres : normSq (fz * (val * val) - 1) ≤ delta)
    (hsheet : 1 / 2 < (y * val).re) :
    normSq (val - Canonical.inv y) ≤ (4 / 9) * (delta / normSq y) := by
  have hyNormPos : 0 < normSq y := Norm.Basic.normSq_pos hne
  let w := y * val
  have hwSq : fz * (val * val) - 1 = (w - 1) * (w + 1) := by
    dsimp only [w]
    rw [← hsq]
    ring1
  have hwPlus : 9 / 4 < normSq (w + 1) := by
    have hre : 3 / 2 < (w + 1).re := by
      change 3 / 2 < w.re + 1
      have h := Arithmetic.add_lt_add_right_direct hsheet 1
      have h1 : (1 / 2 : Rational) + 1 = 3 / 2 := by decide
      rwa [h1] at h
    have hsq1 : 9 / 4 < (w + 1).re ^ 2 := by
      have h := sq_lt_sq_of_pos (by decide : (0 : Rational) < 3 / 2) hre
      have hl : (3 / 2 : Rational) ^ 2 = 9 / 4 := by decide
      rwa [hl] at h
    rw [normSq_eq_canonical]
    change 9 / 4 < (w + 1).re * (w + 1).re + (w + 1).im * (w + 1).im
    rw [← pow_two, ← pow_two]
    have him := Arithmetic.sq_nonneg_direct (w + 1).im
    have hsum := (Arithmetic.add_lt_add_right_direct hsq1 0).trans_le
      (Arithmetic.add_le_add_direct (le_refl ((w + 1).re ^ 2)) him)
    have hz : (9 / 4 : Rational) + 0 = 9 / 4 := by ring1
    rwa [hz] at hsum
  have hwSub : normSq (w - 1) ≤ (4 / 9) * delta := by
    have hmul : normSq (w - 1) * (9 / 4) ≤ delta := by
      calc
        normSq (w - 1) * (9 / 4) ≤ normSq (w - 1) * normSq (w + 1) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct hwPlus.le (Norm.Basic.normSq_nonneg _)
        _ = normSq ((w - 1) * (w + 1)) := (Norm.Basic.normSq_mul _ _).symm
        _ = normSq (fz * (val * val) - 1) := by rw [hwSq]
        _ ≤ delta := hres
    have hscaled := Arithmetic.mul_le_mul_of_nonneg_right_direct hmul (by decide : (0 : Rational) ≤ 4 / 9)
    have hleft : normSq (w - 1) * (9 / 4) * (4 / 9) = normSq (w - 1) := by
      have h1 : (9 / 4 : Rational) * (4 / 9) = 1 := by decide
      calc
        normSq (w - 1) * (9 / 4) * (4 / 9) = normSq (w - 1) * ((9 / 4) * (4 / 9)) := by ring1
        _ = normSq (w - 1) * 1 := by rw [h1]
        _ = normSq (w - 1) := by ring1
    rw [hleft] at hscaled
    simpa only [Fraction.Field.mul_comm delta (4 / 9)] using hscaled
  have hdiff : val - Canonical.inv y = Canonical.inv y * (w - 1) := by
    dsimp only [w]
    have hinv : Canonical.inv y * y = 1 := by
      rw [Canonical.mul_comm]
      exact Canonical.mul_inv_cancel y hne
    calc
      val - Canonical.inv y = 1 * val - Canonical.inv y := by ring1
      _ = (Canonical.inv y * y) * val - Canonical.inv y := by rw [hinv]
      _ = Canonical.inv y * (y * val - 1) := by ring1
  rw [hdiff, Norm.Basic.normSq_mul]
  have hinvNorm : normSq (Canonical.inv y) = (normSq y)⁻¹ := by
    have h1 := Norm.Basic.normSq_mul (Canonical.inv y) y
    have hcancel : Canonical.inv y * y = 1 := by
      rw [Canonical.mul_comm]
      exact Canonical.mul_inv_cancel y hne
    rw [hcancel, Norm.Basic.normSq_one] at h1
    have hmul : normSq (Canonical.inv y) * normSq y * (normSq y)⁻¹ = 1 * (normSq y)⁻¹ :=
      congrArg (fun q : Rational => q * (normSq y)⁻¹) h1.symm
    rw [Fraction.Field.mul_assoc,
      Fraction.Field.mul_inv_cancel (normSq y) hyNormPos.ne',
      show normSq (Canonical.inv y) * 1 = normSq (Canonical.inv y) by ring1,
      Fraction.Field.one_mul] at hmul
    exact hmul
  rw [hinvNorm]
  have hbound := Arithmetic.mul_le_mul_of_nonneg_left_direct hwSub (Field.inv_pos_direct hyNormPos).le
  have hrew : (normSq y)⁻¹ * ((4 / 9) * delta) = (4 / 9) * (delta / normSq y) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rwa [hrew] at hbound

/-- If two points satisfy `normSq (w_i^2 - 1) < 9 / 16` and `normSq (w_2 - w_1) < 1`,
then `1 / 2 < w_1.re` implies `1 / 2 < w_2.re`. -/
public theorem sheet_preserved_of_close {w1 w2 : Canonical}
    (h2 : normSq (w2 * w2 - 1) < 9 / 16)
    (h1re : 1 / 2 < w1.re)
    (hclose : normSq (w2 - w1) < 1) :
    1 / 2 < w2.re := by
  rcases re_gt_half_or_lt_neg_half_of_sq_sub_one_lt h2 with hpos | hneg
  · exact hpos
  · exfalso
    have hdiff : 1 < w1.re - w2.re := by
      have hneg' := Arithmetic.neg_lt_neg_direct hneg
      have h1 : -(-(1 / 2 : Rational)) = 1 / 2 := by decide
      rw [h1] at hneg'
      have hsum := Arithmetic.add_lt_add_direct h1re hneg'
      have h2 : (1 / 2 : Rational) + 1 / 2 = 1 := by decide
      have h3 : w1.re + -w2.re = w1.re - w2.re := by ring1
      rwa [h2, h3] at hsum
    have hsq : 1 < (w2.re - w1.re) ^ 2 := by
      have h := sq_lt_sq_of_pos (by decide : (0 : Rational) < 1) hdiff
      have hl : (1 : Rational) ^ 2 = 1 := by decide
      have hr : (w1.re - w2.re) ^ 2 = (w2.re - w1.re) ^ 2 := by ring1
      rwa [hl, hr] at h
    have hnorm : 1 < normSq (w2 - w1) := by
      rw [normSq_eq_canonical]
      change 1 < (w2.re - w1.re) * (w2.re - w1.re) + (w2.im - w1.im) * (w2.im - w1.im)
      rw [← pow_two, ← pow_two]
      have him := Arithmetic.sq_nonneg_direct (w2.im - w1.im)
      have hsum := (Arithmetic.add_lt_add_right_direct hsq 0).trans_le
        (Arithmetic.add_le_add_direct (le_refl ((w2.re - w1.re) ^ 2)) him)
      have hz : (1 : Rational) + 0 = 1 := by ring1
      rwa [hz] at hsum
    exact not_lt_of_ge hclose.le hnorm

/-! ## Fast dyadic-rounded Taylor producer -/

/-- Round a Gaussian rational to the nearest multiple of `1 / denom` in both coordinates. -/
private def roundGaussian (z : Canonical) (denom : { d : Nat // 0 < d }) : Canonical :=
  ⟨roundToDenom z.re denom, roundToDenom z.im denom⟩

/-- Structural helper summing `∑_{k=1}^{count} (2 n - k) q_k h_{n - k}` for the inverse-root recurrence. -/
private def proposeSumTerms (qNorm acc : Array Canonical) (n : Nat) :
    Nat → Nat → Canonical → Canonical
  | 0, _, s => s
  | remaining + 1, k, s =>
      let qk := qNorm.getD k 0
      let hPrev := acc.getD (n - k) 0
      let weight : Rational := natToRatFast (2 * n - k)
      let term : Canonical := ⟨weight * (qk * hPrev).re, weight * (qk * hPrev).im⟩
      proposeSumTerms qNorm acc n remaining (k + 1) (s + term)

/-- Structural helper generating `remaining` successive normalized inverse-root Taylor coefficients. -/
private def proposeLoop (qNorm : Array Canonical) (denom : { d : Nat // 0 < d }) (deg : Nat) :
    Nat → (n : Nat) → 0 < n → Array Canonical → Array Canonical
  | 0, _, _, acc => acc
  | remaining + 1, n, hnPos, acc =>
      let maxK := min (deg - 1) n
      let total := proposeSumTerms qNorm acc n maxK 1 0
      let inv2n : Rational := Fraction.normalize ⟨1, 2 * n, Nat.mul_pos (by decide) hnPos⟩
      let hn : Canonical := roundGaussian ⟨-(total.re * inv2n), -(total.im * inv2n)⟩ denom
      proposeLoop qNorm denom deg remaining (n + 1) (Nat.succ_pos n) (acc.push hn)

/-- Propose a dyadic-rounded polynomial approximating `1 / √(f_u(u))` on `u ∈ [-1, 1]`
using the `O(N · d)` recurrence `2 Q H' + Q' H = 0`. -/
public def proposeInverseSqrtUnit (fUnit : CoefficientPolynomial) (invY0 : Canonical)
    (order bits : Nat) : CoefficientPolynomial :=
  let denom := dyadicDenomPos bits
  let ascList := fUnit.coeffs.reverse
  let q0 := ascList.headD 0
  let nq0 := normSq q0
  if nq0 = 0 then DensePolynomial.constant invY0
  else
    let invQ0 : Canonical := ⟨q0.re / nq0, -q0.im / nq0⟩
    let qNorm : Array Canonical := (ascList.map (fun c => roundGaussian (c * invQ0) denom)).toArray
    let normCoeffs := proposeLoop qNorm denom qNorm.size order 1 Nat.zero_lt_one #[1]
    let scaled := normCoeffs.toList.map (fun c => roundGaussian (c * invY0) denom)
    ⟨scaled.reverse⟩

/-! ## Kernel-checked Taylor subsegment certificates -/

/-- The midpoint `(start + finish) / 2` of an affine subsegment. -/
@[expose] public def subsegmentMidpoint (start finish : Canonical) : Canonical :=
  ⟨(start.re + finish.re) / 2, (start.im + finish.im) / 2⟩

/-- The half-vector `(finish - start) / 2` of an affine subsegment. -/
@[expose] public def subsegmentHalfVec (start finish : Canonical) : Canonical :=
  ⟨(finish.re - start.re) / 2, (finish.im - start.im) / 2⟩

/-- The dense polynomial representing the constant `1`. -/
@[expose] public def onePoly : CoefficientPolynomial :=
  DensePolynomial.constant 1

set_option genInjectivity false in
/-- A kernel-checked Taylor inverse-root certificate on an affine subsegment `[start, finish]`.

Let `m = (start + finish) / 2` and `h = (finish - start) / 2`, so `z(u) = m + u h` traces
`[start, finish]` as `u` runs over `[-1, 1]`. The polynomial `invRoot` approximates
`1 / √f(z(u))` uniformly with certified squared residual at most `delta < 9 / 16`. -/
public structure TaylorSubsegmentCert (f : CoefficientPolynomial) (start finish : Canonical)
    (delta : Rational) where
  /-- The approximate inverse square root polynomial in the unit parameter `u ∈ [-1, 1]`. -/
  invRoot : CoefficientPolynomial
  /-- Exact rational residual bound `normSq (f(m + u h) invRoot(u)^2 - 1) ≤ delta` on `u ∈ [-1, 1]`. -/
  residual_le :
    unitIntervalBound
      (composeLine f (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) *
        (invRoot * invRoot) - onePoly) ≤ delta
  /-- The residual bound stays strictly below the sheet-isolation threshold `9 / 16`. -/
  delta_lt : delta < 9 / 16
  /-- Certified starting square-root approximation matching `invRoot(-1)`. -/
  startApprox : Canonical
  /-- Starting sheet alignment `1 / 2 < Re (startApprox * invRoot(-1))`. -/
  start_aligned : 1 / 2 < (startApprox * invRoot.eval (ofCoordinate (-1))).re
  /-- Certified ending square-root approximation matching `invRoot(1)`. -/
  endApprox : Canonical
  /-- Ending sheet alignment `1 / 2 < Re (endApprox * invRoot(1))`. -/
  end_aligned : 1 / 2 < (endApprox * invRoot.eval (ofCoordinate 1)).re

constructive_injectivity TaylorSubsegmentCert

namespace TaylorSubsegmentCert

variable {f : CoefficientPolynomial} {start finish : Canonical} {delta : Rational}

/-- Point along the subsegment at unit parameter `u ∈ [-1, 1]`. -/
@[expose] public def pointAt (start finish : Canonical) (u : Rational) : Canonical :=
  Affine.line (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) u

/-- Rational helper `(a + b) / 2 + (b - a) / 2 * (-1) = a`. -/
private theorem mid_sub_half (a b : Rational) : (a + b) / 2 + (b - a) / 2 * (-1) = a := by
  have h2 : (2 : Rational)⁻¹ * 2 = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    (a + b) * (2 : Rational)⁻¹ + (b - a) * (2 : Rational)⁻¹ * (-1) =
        ((2 : Rational)⁻¹ * 2) * a := by ring1
    _ = 1 * a := by rw [h2]
    _ = a := by ring1

/-- Rational helper `(a + b) / 2 + (b - a) / 2 * 1 = b`. -/
private theorem mid_add_half (a b : Rational) : (a + b) / 2 + (b - a) / 2 * 1 = b := by
  have h2 : (2 : Rational)⁻¹ * 2 = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    (a + b) * (2 : Rational)⁻¹ + (b - a) * (2 : Rational)⁻¹ * 1 =
        ((2 : Rational)⁻¹ * 2) * b := by ring1
    _ = 1 * b := by rw [h2]
    _ = b := by ring1

/-- At `u = -1`, `pointAt` equals `start`. -/
public theorem pointAt_neg_one (start finish : Canonical) : pointAt start finish (-1) = start := by
  apply Basic.ext <;>
    simp only [pointAt, subsegmentMidpoint, subsegmentHalfVec, Affine.line,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  · calc
      _ = (start.re + finish.re) / 2 + (finish.re - start.re) / 2 * (-1) := by ring1
      _ = start.re := mid_sub_half start.re finish.re
  · calc
      _ = (start.im + finish.im) / 2 + (finish.im - start.im) / 2 * (-1) := by ring1
      _ = start.im := mid_sub_half start.im finish.im

/-- At `u = 1`, `pointAt` equals `finish`. -/
public theorem pointAt_one (start finish : Canonical) : pointAt start finish 1 = finish := by
  apply Basic.ext <;>
    simp only [pointAt, subsegmentMidpoint, subsegmentHalfVec, Affine.line,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  · calc
      _ = (start.re + finish.re) / 2 + (finish.re - start.re) / 2 * 1 := by ring1
      _ = finish.re := mid_add_half start.re finish.re
  · calc
      _ = (start.im + finish.im) / 2 + (finish.im - start.im) / 2 * 1 := by ring1
      _ = finish.im := mid_add_half start.im finish.im

/-- Pointwise residual inequality on every `u ∈ [-1, 1]`. -/
public theorem residual_at (cert : TaylorSubsegmentCert f start finish delta) {u : Rational}
    (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    normSq (f.eval (pointAt start finish u) *
      (cert.invRoot.eval (ofCoordinate u) * cert.invRoot.eval (ofCoordinate u)) - 1) ≤ delta := by
  have hb := normSq_eval_le_unitIntervalBound
    (composeLine f (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) *
      (cert.invRoot * cert.invRoot) - onePoly)
    hlo hhi
  have hev : (composeLine f (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) *
      (cert.invRoot * cert.invRoot) - onePoly).eval (ofCoordinate u) =
      f.eval (pointAt start finish u) *
        (cert.invRoot.eval (ofCoordinate u) * cert.invRoot.eval (ofCoordinate u)) - 1 := by
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      eval_composeLine, onePoly, DensePolynomial.eval_constant]
    rfl
  rw [hev] at hb
  exact hb.trans cert.residual_le

/-- Build the monomial `x^k` as a dense Gaussian polynomial. -/
@[expose] public def monomialX (k : Nat) : CoefficientPolynomial :=
  DensePolynomial.shift k onePoly

/-- Evaluating `monomialX k` at `z` gives `z^k`. -/
public theorem eval_monomialX (k : Nat) (z : Canonical) : (monomialX k).eval z = z ^ k := by
  rw [monomialX, onePoly, DensePolynomial.eval_shift, DensePolynomial.eval_constant, Basic.one_mul]

/-- The exact integrand polynomial `h * (m + u h)^k * invRoot(u)` in the unit parameter `u ∈ [-1, 1]`. -/
@[expose] public def integrandPoly (cert : TaylorSubsegmentCert f start finish delta) (k : Nat) :
    CoefficientPolynomial :=
  DensePolynomial.scale (subsegmentHalfVec start finish)
    (composeLine (monomialX k) (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) * cert.invRoot)

/-- Evaluation of `integrandPoly k` at `u` equals `halfVec * (pointAt u)^k * invRoot(u)`. -/
public theorem eval_integrandPoly (cert : TaylorSubsegmentCert f start finish delta) (k : Nat)
    (u : Rational) :
    (cert.integrandPoly k).eval (ofCoordinate u) =
      subsegmentHalfVec start finish * (pointAt start finish u ^ k * cert.invRoot.eval (ofCoordinate u)) := by
  rw [integrandPoly, DensePolynomial.eval_scale, DensePolynomial.eval_mul, eval_composeLine, eval_monomialX]
  rfl

/-- Retained `DensePrimitive` antiderivative of `integrandPoly k` on `unitRealBox`. -/
@[expose] public def primitive (cert : TaylorSubsegmentCert f start finish delta) (k : Nat) :
    DensePrimitive (cert.integrandPoly k) unitRealBox :=
  DensePrimitive.ofPolynomial (cert.integrandPoly k) unitRealBox

/-- Exact fast rational integral `P(1) - P(-1)` of `x^k dx / y` on `[start, finish]`. -/
@[expose] public def integral (cert : TaylorSubsegmentCert f start finish delta) (k : Nat) : Canonical :=
  let prim := cert.primitive k
  prim.value.eval (ofCoordinate 1) - prim.value.eval (ofCoordinate (-1))

/-- Compute both the exact rational integral and the squared-error bound for `x^k dx / y` in one pass,
building `integrandPoly k` once. -/
public def integralAndErrorSq (cert : TaylorSubsegmentCert f start finish delta) (k : Nat) :
    Canonical × Rational :=
  let poly := cert.integrandPoly k
  let prim := DensePrimitive.ofPolynomial poly unitRealBox
  let val := prim.value.eval (ofCoordinate 1) - prim.value.eval (ofCoordinate (-1))
  let err := (64 / 9) * unitIntervalBound poly * delta
  (val, err)

/-- Alternate signs on odd-degree entries of a descending coefficient list (`u ↦ -u`). -/
private def negateArgCoeffs {K : Type*} [Neg K] : List K → List K
  | [] => []
  | c :: cs => (if cs.length % 2 = 1 then -c else c) :: negateArgCoeffs cs

/-- Substitute `u ↦ -u` into a dense polynomial in `O(N)` sign flips without polynomial multiplication. -/
private def negateArg {K : Type*} [Neg K] (p : DensePolynomial K) : DensePolynomial K :=
  ⟨negateArgCoeffs p.coeffs⟩

private theorem negateArgCoeffs_length {K : Type*} [Neg K] :
    ∀ cs : List K, (negateArgCoeffs cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg Nat.succ (negateArgCoeffs_length cs)

private theorem gaussianNormSqSum_negateArgCoeffs :
    ∀ cs : List Canonical, gaussianNormSqSum (negateArgCoeffs cs) = gaussianNormSqSum cs
  | [] => rfl
  | c :: cs => by
      simp only [negateArgCoeffs, gaussianNormSqSum]
      rw [gaussianNormSqSum_negateArgCoeffs cs]
      by_cases hodd : cs.length % 2 = 1
      · rw [ite_eq_left hodd]
        have hneg : Canonical.normSq (-c) = Canonical.normSq c := by
          rw [← normSq_eq_canonical, ← normSq_eq_canonical, Norm.Basic.normSq_neg]
        rw [hneg]
      · rw [ite_eq_right hodd]

/-- Substituting `u ↦ -u` preserves `unitIntervalBound` identically. -/
private theorem unitIntervalBound_negateArg (p : CoefficientPolynomial) :
    unitIntervalBound (negateArg p) = unitIntervalBound p := by
  unfold unitIntervalBound negateArg
  rw [negateArgCoeffs_length, gaussianNormSqSum_negateArgCoeffs]

private theorem foldl_negateArgCoeffs {K : Type*} [CommRing K] (x : K) :
    ∀ (cs : List K) (acc : K),
      (negateArgCoeffs cs).foldl (fun a c => a * x + c) acc =
        cs.foldl (fun a c => a * (-x) + c) (if cs.length % 2 = 1 then -acc else acc)
  | [], acc => rfl
  | c :: cs, acc => by
      simp only [negateArgCoeffs, List.foldl_cons, List.length_cons]
      by_cases hodd : cs.length % 2 = 1
      · have heven : (cs.length + 1) % 2 ≠ 1 := by
          rw [Nat.add_mod, hodd]
          decide
        rw [ite_eq_left hodd, ite_eq_right heven, foldl_negateArgCoeffs x cs (acc * x + -c), ite_eq_left hodd]
        have hacc : -(acc * x + -c) = acc * -x + c := by ring1
        rw [hacc]
      · have hzero : cs.length % 2 = 0 := by
          have hlt := Nat.mod_lt cs.length (by decide : 0 < 2)
          cases hmod : cs.length % 2 with
          | zero => rfl
          | succ m =>
              cases m with
              | zero => exact False.elim (hodd hmod)
              | succ m' =>
                  rw [hmod] at hlt
                  exact False.elim (Nat.not_lt_zero m' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
        have hnext : (cs.length + 1) % 2 = 1 := by
          rw [Nat.add_mod, hzero]
        rw [ite_eq_right hodd, ite_eq_left hnext, foldl_negateArgCoeffs x cs (acc * x + c), ite_eq_right hodd]
        have hacc : acc * x + c = -acc * -x + c := by ring1
        rw [hacc]

/-- Evaluating `negateArg p` at `x` equals evaluating `p` at `-x`. -/
private theorem eval_negateArg {K : Type*} [CommRing K] (p : DensePolynomial K) (x : K) :
    (negateArg p).eval x = p.eval (-x) := by
  change (negateArgCoeffs p.coeffs).foldl (fun a c => a * x + c) 0 =
    p.coeffs.foldl (fun a c => a * (-x) + c) 0
  rw [foldl_negateArgCoeffs x p.coeffs 0]
  by_cases hodd : p.coeffs.length % 2 = 1
  · rw [ite_eq_left hodd, neg_zero]
  · rw [ite_eq_right hodd]

private theorem dropWhile_negateArgCoeffs :
    ∀ cs : List Canonical,
      (negateArgCoeffs cs).dropWhile (· = 0) = negateArgCoeffs (cs.dropWhile (· = 0))
  | [] => rfl
  | c :: cs => by
      simp only [negateArgCoeffs]
      by_cases hc : c = 0
      · have hsigned : (if cs.length % 2 = 1 then -c else c) = 0 := by
          by_cases hodd : cs.length % 2 = 1
          · rw [ite_eq_left hodd, hc, neg_zero]
          · rw [ite_eq_right hodd, hc]
        rw [Purelib.Data.List.DropWhile.cons_of_true (fun v : Canonical => decide (v = 0))
              _ _ (decide_eq_true hsigned),
            Purelib.Data.List.DropWhile.cons_of_true (fun v : Canonical => decide (v = 0))
              c cs (decide_eq_true hc)]
        exact dropWhile_negateArgCoeffs cs
      · have hsigned : (if cs.length % 2 = 1 then -c else c) ≠ 0 := by
          by_cases hodd : cs.length % 2 = 1
          · rw [ite_eq_left hodd]
            intro hneg
            apply hc
            calc
              c = -(-c) := (neg_neg c).symm
              _ = -(0 : Canonical) := congrArg (fun v : Canonical => -v) hneg
              _ = 0 := neg_zero
          · rw [ite_eq_right hodd]
            exact hc
        rw [Purelib.Data.List.DropWhile.cons_of_false (fun v : Canonical => decide (v = 0))
              _ _ (decide_eq_false hsigned),
            Purelib.Data.List.DropWhile.cons_of_false (fun v : Canonical => decide (v = 0))
              c cs (decide_eq_false hc)]
        rfl

private theorem normalize_negateArg (p : CoefficientPolynomial) :
    (negateArg p).normalize = negateArg p.normalize := by
  apply DensePolynomial.ext
  exact dropWhile_negateArgCoeffs p.coeffs

section ReflectionHelpers

open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Substitution.Affine (mulLine composeLineCoeffs)
open Purelib.Algebra.Monogenic
open Purelib.Algebra.Monogenic.Cyclic (Element)

private theorem map_negateArgCoeffs {K L : Type*} [Neg K] [Neg L]
    (fn : K → L) (hneg : ∀ a, fn (-a) = -fn a) :
    ∀ cs : List K, (negateArgCoeffs cs).map fn = negateArgCoeffs (cs.map fn)
  | [] => rfl
  | c :: cs => by
      simp only [negateArgCoeffs, List.map_cons, Purelib.Data.List.Map.length_map]
      rw [map_negateArgCoeffs fn hneg cs]
      by_cases hodd : cs.length % 2 = 1
      · rw [ite_eq_left hodd, ite_eq_left hodd, hneg c]
      · rw [ite_eq_right hodd, ite_eq_right hodd]

private theorem map_negateArg {K L : Type*} [Neg K] [Neg L]
    (fn : K → L) (hneg : ∀ a, fn (-a) = -fn a) (p : DensePolynomial K) :
    Map.map fn (negateArg p) = negateArg (Map.map fn p) := by
  apply DensePolynomial.ext
  exact map_negateArgCoeffs fn hneg p.coeffs

private theorem eval_map_composeLineCoeffs {L : Type*} [CommRing L] [DecidableEq L]
    (fn : Canonical → L) (h0 : fn 0 = 0) (hinj : Function.Injective fn)
    (hadd : ∀ a b, fn (a + b) = fn a + fn b) (hmul : ∀ a b, fn (a * b) = fn a * fn b)
    (origin dir : Canonical) (z : L) :
    ∀ (cs : List Canonical) (acc : CoefficientPolynomial),
      (Map.map fn
        (cs.foldl (fun a c =>
          mulLine origin dir a + DensePolynomial.constant c) acc)).eval z =
        (cs.map fn).foldl (fun a c => a * (fn origin + z * fn dir) + c)
          ((Map.map fn acc).eval z)
  | [], acc => rfl
  | c :: cs, acc => by
      simp only [List.foldl_cons, List.map_cons]
      rw [eval_map_composeLineCoeffs fn h0 hinj hadd hmul origin dir z cs]
      have hstep :
          (Map.map fn (mulLine origin dir acc + DensePolynomial.constant c)).eval z =
            (Map.map fn acc).eval z * (fn origin + z * fn dir) + fn c := by
        unfold mulLine
        rw [Map.map_add fn h0 hinj hadd,
          Map.map_add fn h0 hinj hadd,
          Map.map_scale fn h0 hinj hmul,
          Map.map_shift fn h0 hinj,
          Map.map_scale fn h0 hinj hmul,
          Map.map_constant fn c,
          DensePolynomial.eval_add, DensePolynomial.eval_add,
          DensePolynomial.eval_scale, DensePolynomial.eval_shift,
          DensePolynomial.eval_scale, DensePolynomial.eval_constant]
        ring1
      rw [hstep]

private theorem eval_map_composeLine {L : Type*} [CommRing L] [DecidableEq L]
    (fn : Canonical → L) (h0 : fn 0 = 0) (hinj : Function.Injective fn)
    (hadd : ∀ a b, fn (a + b) = fn a + fn b) (hmul : ∀ a b, fn (a * b) = fn a * fn b)
    (p : CoefficientPolynomial) (origin dir : Canonical) (z : L) :
    (Map.map fn (composeLine p origin dir)).eval z =
      (Map.map fn p).eval (fn origin + z * fn dir) := by
  unfold composeLine composeLineCoeffs
  rw [eval_map_composeLineCoeffs fn h0 hinj hadd hmul origin dir z p.coeffs 0]
  have hz : (Map.map fn (0 : CoefficientPolynomial)).eval z = 0 := by
    rw [Map.map_zero_polynomial fn, DensePolynomial.eval_zero]
  rw [hz]
  rfl

private theorem neg_mul_neg_poly (p : CoefficientPolynomial) : (-p) * (-p) = p * p := by
  have hnorm : ((-p) * (-p)).normalize = (p * p).normalize := by
    apply Reflection.normalize_eq
    let left := (-p) * (-p)
    let right := p * p
    let dim := Nat.max left.coeffs.length right.coeffs.length + 1
    let cyclic := Cyclic.shift Canonical dim (Nat.zero_lt_succ _)
    let fn := Element.scalar cyclic
    let pt := Element.root cyclic
    have h0 := Element.scalar_zero cyclic
    have hinj : Function.Injective fn := fun _ _ h => Element.scalar_injective cyclic h
    have hadd := Element.scalar_add cyclic
    have hmul := Element.scalar_mul cyclic
    have hneg : ∀ a : Canonical, fn (-a) = -fn a := fun a => by
      have hsum : fn a + fn (-a) = 0 := by
        rw [← hadd, add_neg_cancel, h0]
      exact eq_neg_of_add_eq_zero_right hsum
    change (Map.map fn left).eval pt = (Map.map fn right).eval pt
    dsimp only [left, right]
    rw [Map.map_mul fn h0 hinj hadd hmul,
      Map.map_mul fn h0 hinj hadd hmul,
      Map.map_neg fn h0 hinj hneg,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_neg]
    ring1
  exact (DensePolynomial.normalize_mul _ _).symm.trans (hnorm.trans (DensePolynomial.normalize_mul _ _))

private theorem subsegmentMidpoint_comm (a b : Canonical) :
    subsegmentMidpoint b a = subsegmentMidpoint a b := by
  apply Basic.ext
  · simp only [subsegmentMidpoint, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · simp only [subsegmentMidpoint, Fraction.Field.div_eq_mul_inv_direct]
    ring1

private theorem subsegmentHalfVec_swap (a b : Canonical) :
    subsegmentHalfVec b a = -subsegmentHalfVec a b := by
  apply Basic.ext
  · simp only [subsegmentHalfVec, Basic.neg_re, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · simp only [subsegmentHalfVec, Basic.neg_im, Fraction.Field.div_eq_mul_inv_direct]
    ring1

private theorem reverse_residual_poly (f : CoefficientPolynomial) (start finish : Canonical)
    (invRoot : CoefficientPolynomial) :
    composeLine f (subsegmentMidpoint finish start) (subsegmentHalfVec finish start) *
        (negateArg invRoot * negateArg invRoot) - onePoly =
      negateArg
        (composeLine f (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) *
          (invRoot * invRoot) - onePoly) := by
  let lhs := composeLine f (subsegmentMidpoint finish start) (subsegmentHalfVec finish start) *
    (negateArg invRoot * negateArg invRoot) - onePoly
  let base := composeLine f (subsegmentMidpoint start finish) (subsegmentHalfVec start finish) *
    (invRoot * invRoot) - onePoly
  let rhs := negateArg base
  have hLNorm : lhs.normalize = lhs := DensePolynomial.normalize_add _ _
  have hRNorm : rhs.normalize = rhs := by
    dsimp only [rhs]
    rw [normalize_negateArg]
    exact congrArg negateArg (DensePolynomial.normalize_add _ _)
  have hnorm : lhs.normalize = rhs.normalize := by
    apply Reflection.normalize_eq
    let dim := Nat.max lhs.coeffs.length rhs.coeffs.length + 1
    let cyclic := Cyclic.shift Canonical dim (Nat.zero_lt_succ _)
    let fn := Element.scalar cyclic
    let pt := Element.root cyclic
    have h0 := Element.scalar_zero cyclic
    have hinj : Function.Injective fn := fun _ _ h => Element.scalar_injective cyclic h
    have hadd := Element.scalar_add cyclic
    have hmul := Element.scalar_mul cyclic
    have hneg : ∀ a : Canonical, fn (-a) = -fn a := fun a => by
      have hsum : fn a + fn (-a) = 0 := by
        rw [← hadd, add_neg_cancel, h0]
      exact eq_neg_of_add_eq_zero_right hsum
    change (Map.map fn lhs).eval pt = (Map.map fn rhs).eval pt
    dsimp only [lhs, rhs, base]
    rw [map_negateArg fn hneg, eval_negateArg,
      Map.map_sub fn h0 hinj hadd hneg,
      Map.map_sub fn h0 hinj hadd hneg,
      Map.map_mul fn h0 hinj hadd hmul,
      Map.map_mul fn h0 hinj hadd hmul,
      Map.map_mul fn h0 hinj hadd hmul,
      Map.map_mul fn h0 hinj hadd hmul,
      map_negateArg fn hneg,
      DensePolynomial.eval_sub, DensePolynomial.eval_sub,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      eval_negateArg,
      eval_map_composeLine fn h0 hinj hadd hmul,
      eval_map_composeLine fn h0 hinj hadd hmul,
      subsegmentMidpoint_comm start finish, subsegmentHalfVec_swap start finish,
      hneg (subsegmentHalfVec start finish)]
    have hOne : (Map.map fn onePoly).eval pt = (Map.map fn onePoly).eval (-pt) := by
      unfold onePoly
      rw [Map.map_constant fn 1, DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    have hArg : fn (subsegmentMidpoint start finish) + pt * -fn (subsegmentHalfVec start finish) =
        fn (subsegmentMidpoint start finish) + -pt * fn (subsegmentHalfVec start finish) := by ring1
    rw [hOne, hArg]
  exact hLNorm.symm.trans (hnorm.trans hRNorm)

end ReflectionHelpers

/-- Replace the starting square-root approximation of a certified subsegment with any aligned one. -/
public def realignStart (cert : TaylorSubsegmentCert f start finish delta)
    (newStart : Canonical)
    (hAligned : 1 / 2 < (newStart * cert.invRoot.eval (ofCoordinate (-1))).re) :
    TaylorSubsegmentCert f start finish delta where
  invRoot := cert.invRoot
  residual_le := cert.residual_le
  delta_lt := cert.delta_lt
  startApprox := newStart
  start_aligned := hAligned
  endApprox := cert.endApprox
  end_aligned := cert.end_aligned

/-- Negate a certified subsegment onto the opposite square-root sheet in `O(N)` without recomputing. -/
public def negate (cert : TaylorSubsegmentCert f start finish delta) :
    TaylorSubsegmentCert f start finish delta where
  invRoot := -cert.invRoot
  residual_le := by
    rw [neg_mul_neg_poly]
    exact cert.residual_le
  delta_lt := cert.delta_lt
  startApprox := -cert.startApprox
  start_aligned := by
    rw [DensePolynomial.eval_neg]
    have hmul : -cert.startApprox * -cert.invRoot.eval (ofCoordinate (-1)) =
        cert.startApprox * cert.invRoot.eval (ofCoordinate (-1)) := by ring1
    rw [hmul]
    exact cert.start_aligned
  endApprox := -cert.endApprox
  end_aligned := by
    rw [DensePolynomial.eval_neg]
    have hmul : -cert.endApprox * -cert.invRoot.eval (ofCoordinate 1) =
        cert.endApprox * cert.invRoot.eval (ofCoordinate 1) := by ring1
    rw [hmul]
    exact cert.end_aligned

/-- Reverse a certified subsegment from `[start, finish]` to `[finish, start]` via `u ↦ -u` in `O(N)`. -/
public def reverse (cert : TaylorSubsegmentCert f start finish delta) :
    TaylorSubsegmentCert f finish start delta where
  invRoot := negateArg cert.invRoot
  residual_le := by
    rw [reverse_residual_poly, unitIntervalBound_negateArg]
    exact cert.residual_le
  delta_lt := cert.delta_lt
  startApprox := cert.endApprox
  start_aligned := by
    rw [eval_negateArg]
    have h1 : -ofCoordinate (-1 : Rational) = ofCoordinate 1 := by decide
    rw [h1]
    exact cert.end_aligned
  endApprox := cert.startApprox
  end_aligned := by
    rw [eval_negateArg]
    have h1 : -ofCoordinate (1 : Rational) = ofCoordinate (-1) := by decide
    rw [h1]
    exact cert.start_aligned

end TaylorSubsegmentCert

/-- Check a proposed `invRoot` polynomial and endpoints to construct a `TaylorSubsegmentCert`. -/
public def checkSubsegment (f : CoefficientPolynomial) (start finish : Canonical)
    (delta : Rational) (invRoot : CoefficientPolynomial)
    (startApprox endApprox : Canonical) :
    Option (TaylorSubsegmentCert f start finish delta) :=
  let mid := subsegmentMidpoint start finish
  let half := subsegmentHalfVec start finish
  let resPoly := composeLine f mid half * (invRoot * invRoot) - onePoly
  if hres : unitIntervalBound resPoly ≤ delta then
    if hlt : delta < 9 / 16 then
      if hs : 1 / 2 < (startApprox * invRoot.eval (ofCoordinate (-1))).re then
        if he : 1 / 2 < (endApprox * invRoot.eval (ofCoordinate 1)).re then
          some
            { invRoot := invRoot
              residual_le := hres
              delta_lt := hlt
              startApprox := startApprox
              start_aligned := hs
              endApprox := endApprox
              end_aligned := he }
        else none
      else none
    else none
  else none

/-- Fast Heron square-root polish starting from `guess` for `w`, rounded to `denom`. -/
private def polishSqrt (w guess : Canonical) (denom : { d : Nat // 0 < d }) : Nat → Canonical
  | 0 => guess
  | n + 1 =>
      let ng := normSq guess
      if ng = 0 then guess
      else
        let invG : Canonical := ⟨guess.re / ng, -guess.im / ng⟩
        let quot := w * invG
        let avg : Canonical := ⟨(guess.re + quot.re) / 2, (guess.im + quot.im) / 2⟩
        polishSqrt w (roundGaussian avg denom) denom n

/-- Invert a nonzero Gaussian rational, returning `0` if zero. -/
private def invApprox (z : Canonical) (denom : { d : Nat // 0 < d }) : Canonical :=
  let nz := normSq z
  if nz = 0 then 0
  else roundGaussian ⟨z.re / nz, -z.im / nz⟩ denom

/-- Try to certify one subsegment `[start, finish]` with degree `order` and `bits`-bit dyadic rounding. -/
public def tryCertifySubsegment (f : CoefficientPolynomial) (start finish startApprox : Canonical)
    (delta : Rational) (order bits : Nat) :
    Option (TaylorSubsegmentCert f start finish delta) :=
  let denom := dyadicDenomPos bits
  let mid := subsegmentMidpoint start finish
  let half := subsegmentHalfVec start finish
  let fUnit := composeLine f mid half
  let yMid := polishSqrt (f.eval mid) startApprox denom 6
  let invYMid := invApprox yMid denom
  let invRoot := proposeInverseSqrtUnit fUnit invYMid order bits
  let endInv := invRoot.eval (ofCoordinate 1)
  let endApprox := polishSqrt (f.eval finish) (invApprox endInv denom) denom 4
  checkSubsegment f start finish delta invRoot startApprox endApprox

set_option genInjectivity false in
/-- A certified chain of adjacent `TaylorSubsegmentCert`s covering `[start, finish]` with
matching sheet alignment at every interior junction. -/
public inductive TaylorChain (f : CoefficientPolynomial) (delta : Rational) :
    Canonical → Canonical → Type where
  /-- A single certified subsegment from `a` to `b`. -/
  | single {a b : Canonical} (cert : TaylorSubsegmentCert f a b delta) : TaylorChain f delta a b
  /-- A certified head subsegment from `a` to `m` followed by a certified tail from `m` to `b`. -/
  | cons {a m b : Canonical} (head : TaylorSubsegmentCert f a m delta)
      (tail : TaylorChain f delta m b) : TaylorChain f delta a b

constructive_injectivity TaylorChain

namespace TaylorChain

variable {f : CoefficientPolynomial} {delta : Rational}

/-- Sum the fast Taylor integrals of `x^k dx / y` across the certified chain. -/
@[expose] public def integral (k : Nat) : {a b : Canonical} → TaylorChain f delta a b → Canonical
  | _, _, .single cert => cert.integral k
  | _, _, .cons head tail => head.integral k + tail.integral k

/-- Number of certified subsegments in the chain. -/
@[expose] public def length : {a b : Canonical} → TaylorChain f delta a b → Nat
  | _, _, .single _ => 1
  | _, _, .cons _ tail => 1 + tail.length

/-- Starting square-root approximation of the chain. -/
@[expose] public def startApprox : {a b : Canonical} → TaylorChain f delta a b → Canonical
  | _, _, .single cert => cert.startApprox
  | _, _, .cons head _ => head.startApprox

/-- Ending square-root approximation of the chain. -/
@[expose] public def endApprox : {a b : Canonical} → TaylorChain f delta a b → Canonical
  | _, _, .single cert => cert.endApprox
  | _, _, .cons _ tail => tail.endApprox

/-- Concatenate two adjacent certified Taylor chains. -/
@[expose] public def append : {a m b : Canonical} →
    TaylorChain f delta a m → TaylorChain f delta m b → TaylorChain f delta a b
  | _, _, _, .single h, t => .cons h t
  | _, _, _, .cons h r, t => .cons h (append r t)

/-- Evaluation of the first subsegment's `invRoot` polynomial at `u = -1`. -/
@[expose] public def headStartInvRoot : {a b : Canonical} → TaylorChain f delta a b → Canonical
  | _, _, .single cert => cert.invRoot.eval (ofCoordinate (-1))
  | _, _, .cons head _ => head.invRoot.eval (ofCoordinate (-1))

/-- Evaluation of the last subsegment's `invRoot` polynomial at `u = 1`. -/
@[expose] public def tailEndInvRoot : {a b : Canonical} → TaylorChain f delta a b → Canonical
  | _, _, .single cert => cert.invRoot.eval (ofCoordinate 1)
  | _, _, .cons _ tail => tail.tailEndInvRoot

/-- Compute both the fast Taylor integral and per-subsegment error sum of `x^k dx / y` in one pass. -/
public def integralAndErrorSum (k : Nat) : {a b : Canonical} → TaylorChain f delta a b →
    Canonical × Rational
  | _, _, .single cert => cert.integralAndErrorSq k
  | _, _, .cons head tail =>
      let (v1, e1) := head.integralAndErrorSq k
      let (v2, e2) := tail.integralAndErrorSum k
      (v1 + v2, e1 + e2)

/-- Realign the starting square-root approximation of a certified chain with any aligned value. -/
public def realignStart : {a b : Canonical} → (chain : TaylorChain f delta a b) →
    (newStart : Canonical) → 1 / 2 < (newStart * chain.headStartInvRoot).re →
    TaylorChain f delta a b
  | _, _, .single cert, newStart, h => .single (cert.realignStart newStart h)
  | _, _, .cons head tail, newStart, h => .cons (head.realignStart newStart h) tail

/-- Negate every subsegment of a certified chain onto the opposite square-root sheet in `O(N)`. -/
public def negate : {a b : Canonical} → TaylorChain f delta a b → TaylorChain f delta a b
  | _, _, .single cert => .single cert.negate
  | _, _, .cons head tail => .cons head.negate tail.negate

/-- Reverse a certified chain from `[a, b]` to `[b, a]` in `O(N)` without recomputing Taylor expansions. -/
public def reverse : {a b : Canonical} → TaylorChain f delta a b → TaylorChain f delta b a
  | _, _, .single cert => .single cert.reverse
  | _, _, .cons head tail => append tail.reverse (.single head.reverse)

end TaylorChain

/-- Adaptively bisect `[start, finish]` (up to `maxDepth`) until every subsegment passes
`tryCertifySubsegment` with residual `≤ delta`, chaining the ending root approximation into the
next subsegment. -/
public def certifySegment (f : CoefficientPolynomial) (start finish startApprox : Canonical)
    (delta : Rational) (order bits : Nat) : Nat → Option (TaylorChain f delta start finish)
  | 0 =>
      match tryCertifySubsegment f start finish startApprox delta order bits with
      | some cert => some (.single cert)
      | none => none
  | depth + 1 =>
      match tryCertifySubsegment f start finish startApprox delta order bits with
      | some cert => some (.single cert)
      | none =>
          let mid := subsegmentMidpoint start finish
          match certifySegment f start mid startApprox delta order bits depth with
          | none => none
          | some left =>
              match certifySegment f mid finish left.endApprox delta order bits depth with
              | none => none
              | some right => some (TaylorChain.append left right)

end Purelib.Riemann.Periods.FastTaylorPrimitive
