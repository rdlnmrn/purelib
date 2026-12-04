module

public import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Division
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact rational Dedekind sums and reciprocity

Defines the sawtooth function `((k / p))`, the classical Dedekind sum
`s(q, p) = ∑_{k=1}^{p-1} ((k / p)) ((q k / p))` over canonical rationals, and its fast
Euclidean evaluation via Dedekind's reciprocity law.

All laws — including Dedekind reciprocity
`12 p q (s(q, p) + s(p, q)) = p² + q² + 1 - 3 p q` for coprime `p, q > 0` — are proved
constructively over `ℤ` and `ℚ` by finite lattice-point double sums with zero axioms.
-/

namespace Purelib.NumberTheory.DedekindSum

open Purelib.Data
open Purelib.Data.Int
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Cast

public section

/-! ## Definitions -/

/-- Exact rational sawtooth function `((k / p)) = (k mod p) / p - 1 / 2` when `p > 0` and
`p ∤ k`, and `0` otherwise. -/
@[expose] def sawtoothRat (k : Int) (p : Nat) : Rational :=
  if p = 0 then 0
  else
    let r := Int.emod k (p : Int)
    if r = 0 then 0
    else (r : Rational) / (p : Rational) - (1 : Rational) / (2 : Rational)

/-- Finite sum `∑_{k=0}^{n-1} f k` over canonical rationals. -/
@[expose] def sumRangeRat : Nat → (Nat → Rational) → Rational
  | 0, _ => 0
  | n + 1, f => sumRangeRat n f + f n

/-- Classical Dedekind sum `s(q, p) = ∑_{k=1}^{p-1} ((k / p)) ((q k / p))` in `ℚ`. -/
@[expose] def dedekindSum (q : Int) (p : Nat) : Rational :=
  sumRangeRat p (fun k => sawtoothRat (k : Int) p * sawtoothRat (q * (k : Int)) p)

/-- Structurally recursive Euclidean evaluation of `s(q, p)` for coprime `0 ≤ q < p` using
Dedekind reciprocity. -/
@[expose] def dedekindSumFastAux : Nat → Nat → Nat → Rational
  | 0, _, _ => 0
  | fuel + 1, q, p =>
      if p ≤ 1 then 0
      else
        let r := q % p
        if r = 0 then 0
        else
          let pR : Rational := (p : Rational)
          let rR : Rational := (r : Rational)
          (pR * pR + rR * rR + 1 - 3 * pR * rR) / (12 * pR * rR) -
            dedekindSumFastAux fuel (p % r) r

/-- Fast Euclidean evaluation of the Dedekind sum `s(q, p)` for arbitrary `(q, p)`. -/
@[expose] def dedekindSumFast (q : Int) (p : Nat) : Rational :=
  if p ≤ 1 then 0
  else
    let r := (Int.emod q (p : Int)).toNat
    let g := Scalar.gcd r p
    dedekindSumFastAux (p / g + 1) (r / g) (p / g)

/-! ## Integer helper sums -/

/-- Scaled integer sawtooth `2 p · ((k / p))`: equals `2 (k mod p) - p` when `p > 0` and
`p ∤ k`, and `0` otherwise. -/
@[expose] def sawInt (k : Int) (p : Nat) : Int :=
  if p = 0 then 0
  else
    let r := Int.emod k (p : Int)
    if r = 0 then 0
    else 2 * r - (p : Int)

/-- Finite sum `∑_{k=0}^{n-1} f k` over integers. -/
@[expose] def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

/-- Integer-scaled Dedekind sum `4 p² · s(q, p) = ∑_{k=0}^{p-1} sawInt k p * sawInt (q k) p`. -/
@[expose] def dedekindSum4p2 (q : Int) (p : Nat) : Int :=
  sumRangeInt p (fun k => sawInt (k : Int) p * sawInt (q * (k : Int)) p)

end

/-! ## Basic finite-sum lemmas -/

private theorem sumRangeRat_congr (n : Nat) (f g : Nat → Rational)
    (hEq : ∀ k < n, f k = g k) : sumRangeRat n f = sumRangeRat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumRangeRat m f + f m = sumRangeRat m g + g m
      rw [ih (fun k hk => hEq k (Nat.lt_succ_of_lt hk)), hEq m (Nat.lt_succ_self m)]

private theorem sumRangeInt_congr (n : Nat) (f g : Nat → Int)
    (hEq : ∀ k < n, f k = g k) : sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumRangeInt m f + f m = sumRangeInt m g + g m
      rw [ih (fun k hk => hEq k (Nat.lt_succ_of_lt hk)), hEq m (Nat.lt_succ_self m)]

private theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k + g k) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumRangeInt m (fun k => f k + g k) + (f m + g m) =
        (sumRangeInt m f + f m) + (sumRangeInt m g + g m)
      rw [ih]; ring1

private theorem sumRangeInt_sub (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k - g k) = sumRangeInt n f - sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumRangeInt m (fun k => f k - g k) + (f m - g m) =
        (sumRangeInt m f + f m) - (sumRangeInt m g + g m)
      rw [ih]; ring1

private theorem sumRangeInt_neg (n : Nat) (f : Nat → Int) :
    sumRangeInt n (fun k => -f k) = -sumRangeInt n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumRangeInt m (fun k => -f k) + (-f m) = -(sumRangeInt m f + f m)
      rw [ih]; ring1

private theorem sumRangeInt_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumRangeInt n (fun k => c * f k) = c * sumRangeInt n f := by
  induction n with
  | zero => change (0 : Int) = c * 0; ring1
  | succ m ih =>
      change sumRangeInt m (fun k => c * f k) + c * f m = c * (sumRangeInt m f + f m)
      rw [ih]; ring1

private theorem sumRangeInt_const (n : Nat) (c : Int) :
    sumRangeInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => change (0 : Int) = 0 * c; ring1
  | succ m ih =>
      change sumRangeInt m (fun _ => c) + c = ((m + 1 : Nat) : Int) * c
      rw [ih, Int.natCast_succ]; ring1

private theorem sumRangeInt_zero (n : Nat) :
    sumRangeInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumRangeInt m (fun _ => 0) + 0 = 0
      rw [ih]; rfl

private theorem sumRangeInt_fubini (m n : Nat) (f : Nat → Nat → Int) :
    sumRangeInt m (fun i => sumRangeInt n (fun j => f i j)) =
      sumRangeInt n (fun j => sumRangeInt m (fun i => f i j)) := by
  induction m with
  | zero =>
      change 0 = sumRangeInt n (fun _ => 0)
      exact (sumRangeInt_zero n).symm
  | succ k ih =>
      change sumRangeInt k (fun i => sumRangeInt n (fun j => f i j)) +
          sumRangeInt n (fun j => f k j) =
        sumRangeInt n (fun j => sumRangeInt k (fun i => f i j) + f k j)
      rw [ih, sumRangeInt_add]

private theorem sumRangeInt_update (n idx : Nat) (hIdx : idx < n) (f : Nat → Int) (v : Int) :
    sumRangeInt n (fun k => if k = idx then v else f k) = sumRangeInt n f - f idx + v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero idx hIdx)
  | succ m ih =>
      change sumRangeInt m (fun k => if k = idx then v else f k) +
          (if m = idx then v else f m) =
        (sumRangeInt m f + f m) - f idx + v
      cases decEq m idx with
      | isTrue hEq =>
          subst hEq
          have hSub : sumRangeInt m (fun k => if k = m then v else f k) = sumRangeInt m f := by
            apply sumRangeInt_congr
            intro k hk
            have hNe : k ≠ m := Nat.ne_of_lt hk
            rw [ite_eq_right hNe]
          rw [hSub, ite_eq_left rfl]; ring1
      | isFalse hNe =>
          have hLt : idx < m := by omega0
          rw [ite_eq_right hNe, ih hLt]; ring1

/-- Reindexing an integer finite sum by a constructive bijection on `{0, ..., n - 1}`. -/
private theorem sumRangeInt_bijection (n : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ k < n, σ k < n) (hτ : ∀ k < n, τ k < n)
    (hLeft : ∀ k < n, τ (σ k) = k) (hRight : ∀ k < n, σ (τ k) = k)
    (f : Nat → Int) :
    sumRangeInt n (fun k => f (σ k)) = sumRangeInt n f := by
  induction n generalizing σ τ with
  | zero => rfl
  | succ m ih =>
      change sumRangeInt m (fun k => f (σ k)) + f (σ m) = sumRangeInt m f + f m
      cases decEq (σ m) m with
      | isTrue hFix =>
          have hσ' : ∀ k < m, σ k < m := by
            intro k hk
            have hLt := hσ k (Nat.lt_succ_of_lt hk)
            have hNe : σ k ≠ m := by
              intro hEq
              have h1 : k = τ (σ k) := (hLeft k (Nat.lt_succ_of_lt hk)).symm
              have h2 : m = τ (σ m) := (hLeft m (Nat.lt_succ_self m)).symm
              rw [hEq] at h1
              rw [hFix] at h2
              have hKm : k = m := h1.trans h2.symm
              omega0
            omega0
          have hτ' : ∀ k < m, τ k < m := by
            intro k hk
            have hLt := hτ k (Nat.lt_succ_of_lt hk)
            have hNe : τ k ≠ m := by
              intro hEq
              have h1 : k = σ (τ k) := (hRight k (Nat.lt_succ_of_lt hk)).symm
              rw [hEq, hFix] at h1
              omega0
            omega0
          have hSum := ih σ τ hσ' hτ'
            (fun k hk => hLeft k (Nat.lt_succ_of_lt hk))
            (fun k hk => hRight k (Nat.lt_succ_of_lt hk))
          rw [hSum, hFix]
      | isFalse hNotFix =>
          set a : Nat := σ m
          set b : Nat := τ m
          have haLt : a < m := by
            have h1 := hσ m (Nat.lt_succ_self m); omega0
          have hbLt : b < m := by
            have h1 := hτ m (Nat.lt_succ_self m)
            have hNe : b ≠ m := by
              intro hEq
              have h2 : m = σ (τ m) := (hRight m (Nat.lt_succ_self m)).symm
              change m = σ b at h2
              rw [hEq] at h2
              exact hNotFix h2.symm
            omega0
          have hσb : σ b = m := hRight m (Nat.lt_succ_self m)
          have hτa : τ a = m := hLeft m (Nat.lt_succ_self m)
          let σ' : Nat → Nat := fun k => if k = b then a else σ k
          let τ' : Nat → Nat := fun k => if k = a then b else τ k
          have hσ' : ∀ k < m, σ' k < m := by
            intro k hk
            dsimp only [σ']
            cases decEq k b with
            | isTrue hkb => rw [ite_eq_left hkb]; exact haLt
            | isFalse hkb =>
                rw [ite_eq_right hkb]
                have hLt := hσ k (Nat.lt_succ_of_lt hk)
                have hNe : σ k ≠ m := by
                  intro hEq
                  have h1 : k = τ (σ k) := (hLeft k (Nat.lt_succ_of_lt hk)).symm
                  rw [hEq] at h1
                  exact hkb h1
                omega0
          have hτ' : ∀ k < m, τ' k < m := by
            intro k hk
            dsimp only [τ']
            cases decEq k a with
            | isTrue hka => rw [ite_eq_left hka]; exact hbLt
            | isFalse hka =>
                rw [ite_eq_right hka]
                have hLt := hτ k (Nat.lt_succ_of_lt hk)
                have hNe : τ k ≠ m := by
                  intro hEq
                  have h1 : k = σ (τ k) := (hRight k (Nat.lt_succ_of_lt hk)).symm
                  rw [hEq] at h1
                  exact hka h1
                omega0
          have hLeft' : ∀ k < m, τ' (σ' k) = k := by
            intro k hk
            dsimp only [σ', τ']
            cases decEq k b with
            | isTrue hkb =>
                rw [ite_eq_left hkb, ite_eq_left rfl, hkb]
            | isFalse hkb =>
                rw [ite_eq_right hkb]
                have hNe : σ k ≠ a := by
                  intro hEq
                  have h1 : k = τ (σ k) := (hLeft k (Nat.lt_succ_of_lt hk)).symm
                  rw [hEq, hτa] at h1
                  omega0
                rw [ite_eq_right hNe, hLeft k (Nat.lt_succ_of_lt hk)]
          have hRight' : ∀ k < m, σ' (τ' k) = k := by
            intro k hk
            dsimp only [σ', τ']
            cases decEq k a with
            | isTrue hka =>
                rw [ite_eq_left hka, ite_eq_left rfl, hka]
            | isFalse hka =>
                rw [ite_eq_right hka]
                have hNe : τ k ≠ b := by
                  intro hEq
                  have h1 : k = σ (τ k) := (hRight k (Nat.lt_succ_of_lt hk)).symm
                  rw [hEq, hσb] at h1
                  omega0
                rw [ite_eq_right hNe, hRight k (Nat.lt_succ_of_lt hk)]
          have hIH : sumRangeInt m (fun k => f (σ' k)) = sumRangeInt m f :=
            ih σ' τ' hσ' hτ' hLeft' hRight'
          have hUpd : sumRangeInt m (fun k => f (σ' k)) =
              sumRangeInt m (fun k => f (σ k)) - f (σ b) + f a := by
            have hEqFn : sumRangeInt m (fun k => f (σ' k)) =
                sumRangeInt m (fun k => if k = b then f a else f (σ k)) := by
              apply sumRangeInt_congr
              intro k _
              dsimp only [σ']
              cases decEq k b with
              | isTrue h => rw [ite_eq_left h, ite_eq_left h]
              | isFalse h => rw [ite_eq_right h, ite_eq_right h]
            rw [hEqFn, sumRangeInt_update m b hbLt (fun k => f (σ k)) (f a)]
          rw [hσb] at hUpd
          have hLin : sumRangeInt m (fun k => f (σ k)) + f a = sumRangeInt m f + f m := by
            omega0
          exact hLin

private theorem two_mul_sumRangeInt_id (n : Nat) :
    2 * sumRangeInt n (fun k => (k : Int)) = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change 2 * (sumRangeInt m (fun k => (k : Int)) + (m : Int)) =
        ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) - 1)
      have h1 : 2 * (sumRangeInt m (fun k => (k : Int)) + (m : Int)) =
          2 * sumRangeInt m (fun k => (k : Int)) + 2 * (m : Int) := by ring1
      rw [h1, ih, Int.natCast_succ]; ring1

private theorem six_mul_sumRangeInt_sq (n : Nat) :
    6 * sumRangeInt n (fun k => (k : Int) * (k : Int)) =
      (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change 6 * (sumRangeInt m (fun k => (k : Int) * (k : Int)) + (m : Int) * (m : Int)) =
        ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) - 1) * (2 * ((m + 1 : Nat) : Int) - 1)
      have h1 : 6 * (sumRangeInt m (fun k => (k : Int) * (k : Int)) + (m : Int) * (m : Int)) =
          6 * sumRangeInt m (fun k => (k : Int) * (k : Int)) + 6 * ((m : Int) * (m : Int)) := by ring1
      rw [h1, ih, Int.natCast_succ]; ring1

private theorem sumRangeInt_linear_tail (n c : Nat) (hc : c < n) :
    sumRangeInt n (fun k => if c < k then 2 * (k : Int) else 0) =
      (n : Int) * ((n : Int) - 1) - (c : Int) * ((c : Int) + 1) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero c hc)
  | succ m ih =>
      change sumRangeInt m (fun k => if c < k then 2 * (k : Int) else 0) +
          (if c < m then 2 * (m : Int) else 0) =
        ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) - 1) - (c : Int) * ((c : Int) + 1)
      cases decEq c m with
      | isTrue hEq =>
          subst hEq
          have hZero : sumRangeInt c (fun k => if c < k then 2 * (k : Int) else 0) = 0 := by
            have hC : sumRangeInt c (fun k => if c < k then 2 * (k : Int) else 0) =
                sumRangeInt c (fun _ => 0) := by
              apply sumRangeInt_congr
              intro k hk
              have hNot : ¬ (c < k) := by omega0
              rw [ite_eq_right hNot]
            rw [hC, sumRangeInt_zero]
          have hNotSelf : ¬ (c < c) := by omega0
          rw [hZero, ite_eq_right hNotSelf, Int.natCast_succ]; ring1
      | isFalse hNe =>
          have hLt : c < m := by omega0
          rw [ite_eq_left hLt, ih hLt, Int.natCast_succ]; ring1

/-! ## Bridge between `Rational` and `Int` casts -/

private theorem natCast_ne_zero_rat {n : Nat} (hn : 0 < n) : (n : Rational) ≠ 0 := by
  intro hEq
  have hZero : n = 0 := Cast.Order.natCast_injective_direct (hEq.trans Nat.cast_zero.symm)
  exact Nat.ne_of_gt hn hZero

private theorem intCast_sub_direct (a b : Int) :
    ((a - b : Int) : Rational) = (a : Rational) - (b : Rational) := by
  have h : ((a - b : Int) : Rational) + (b : Rational) = (a : Rational) := by
    rw [← intCast_add_direct]
    have hEq : a - b + b = a := by ring1
    rw [hEq]
  have h2 : ((a - b : Int) : Rational) = ((a - b : Int) : Rational) + (b : Rational) - (b : Rational) := by
    ring1
  rw [h2, h]

private theorem intCast_neg_direct (a : Int) :
    ((-a : Int) : Rational) = -(a : Rational) := by
  have h := intCast_sub_direct 0 a
  have h0 : (0 - a : Int) = -a := by ring1
  rw [h0] at h
  rw [h]
  change ((0 : Int) : Rational) - (a : Rational) = -(a : Rational)
  have hz : ((0 : Int) : Rational) = 0 := rfl
  rw [hz]; ring1

private theorem natCast_eq_intCast_rat (n : Nat) :
    (n : Rational) = ((n : Int) : Rational) := by
  rw [natCast_eq_fromInt, intCast_eq_fromInt]

private theorem two_p_mul_sawtoothRat (k : Int) (p : Nat) (hp : 0 < p) :
    (2 : Rational) * (p : Rational) * sawtoothRat k p = (sawInt k p : Rational) := by
  have hpNe : p ≠ 0 := Nat.ne_of_gt hp
  have hpRatNe : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
  have h2Ne : (2 : Rational) ≠ 0 := by decide
  unfold sawtoothRat sawInt
  rw [ite_eq_right hpNe, ite_eq_right hpNe]
  set r : Int := Int.emod k (p : Int)
  cases decEq r 0 with
  | isTrue hr0 =>
      rw [ite_eq_left hr0, ite_eq_left hr0]
      change (2 : Rational) * (p : Rational) * 0 = 0
      ring1
  | isFalse hrNe =>
      rw [ite_eq_right hrNe, ite_eq_right hrNe]
      have hLeft : (2 : Rational) * (p : Rational) * ((r : Rational) / (p : Rational)) =
          (2 : Rational) * (r : Rational) := by
        calc
          (2 : Rational) * (p : Rational) * ((r : Rational) / (p : Rational)) =
              (2 : Rational) * ((r : Rational) / (p : Rational) * (p : Rational)) := by ring1
          _ = (2 : Rational) * (r : Rational) := by rw [div_mul_cancel_of_ne (r : Rational) (p : Rational) hpRatNe]
      have hRight : (2 : Rational) * (p : Rational) * ((1 : Rational) / (2 : Rational)) =
          (p : Rational) := by
        calc
          (2 : Rational) * (p : Rational) * ((1 : Rational) / (2 : Rational)) =
              (p : Rational) * ((1 : Rational) / (2 : Rational) * (2 : Rational)) := by ring1
          _ = (p : Rational) * 1 := by rw [div_mul_cancel_of_ne 1 2 h2Ne]
          _ = (p : Rational) := by ring1
      have hDist : (2 : Rational) * (p : Rational) *
            ((r : Rational) / (p : Rational) - (1 : Rational) / (2 : Rational)) =
          (2 : Rational) * (p : Rational) * ((r : Rational) / (p : Rational)) -
            (2 : Rational) * (p : Rational) * ((1 : Rational) / (2 : Rational)) := by ring1
      rw [hDist, hLeft, hRight, intCast_sub_direct, intCast_mul_direct, ← natCast_eq_intCast_rat]
      rfl

private theorem sumRangeRat_mul_left (c : Rational) (n : Nat) (f : Nat → Rational) :
    c * sumRangeRat n f = sumRangeRat n (fun k => c * f k) := by
  induction n with
  | zero => change c * 0 = 0; ring1
  | succ m ih =>
      change c * (sumRangeRat m f + f m) = sumRangeRat m (fun k => c * f k) + c * f m
      have hDist : c * (sumRangeRat m f + f m) = c * sumRangeRat m f + c * f m := by ring1
      rw [hDist, ih]

private theorem sumRangeInt_cast_rat (n : Nat) (f : Nat → Int) :
    ((sumRangeInt n f : Int) : Rational) = sumRangeRat n (fun k => (f k : Rational)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change ((sumRangeInt m f + f m : Int) : Rational) =
        sumRangeRat m (fun k => (f k : Rational)) + (f m : Rational)
      rw [intCast_add_direct, ih]

/-- Scaling `dedekindSum q p` by `4 p²` yields the exact integer sum `dedekindSum4p2 q p`. -/
public theorem four_mul_sq_mul_dedekindSum (q : Int) (p : Nat) :
    (4 : Rational) * (p : Rational) * (p : Rational) * dedekindSum q p =
      (dedekindSum4p2 q p : Rational) := by
  cases decEq p 0 with
  | isTrue hp0 =>
      subst hp0
      change (4 : Rational) * 0 * 0 * 0 = 0
      ring1
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      unfold dedekindSum dedekindSum4p2
      rw [sumRangeRat_mul_left, sumRangeInt_cast_rat]
      apply sumRangeRat_congr
      intro k _
      have h1 := two_p_mul_sawtoothRat (k : Int) p hp
      have h2 := two_p_mul_sawtoothRat (q * (k : Int)) p hp
      calc
        (4 : Rational) * (p : Rational) * (p : Rational) *
            (sawtoothRat (k : Int) p * sawtoothRat (q * (k : Int)) p) =
          ((2 : Rational) * (p : Rational) * sawtoothRat (k : Int) p) *
            ((2 : Rational) * (p : Rational) * sawtoothRat (q * (k : Int)) p) := by ring1
        _ = (sawInt (k : Int) p : Rational) * (sawInt (q * (k : Int)) p : Rational) := by
          rw [h1, h2]
        _ = ((sawInt (k : Int) p * sawInt (q * (k : Int)) p : Int) : Rational) :=
          (intCast_mul_direct _ _).symm

/-! ## Elementary laws of `dedekindSum` -/

private theorem int_toNat_cast_of_nonneg {a : Int} (h : 0 ≤ a) : (a.toNat : Int) = a := by
  cases a with
  | ofNat _ => rfl
  | negSucc _ => omega0

private theorem nat_lt_of_mul_lt_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.decLt b c with
  | isTrue hLt => exact hLt
  | isFalse hNotLt =>
      have hLe : c ≤ b := by omega0
      have hMul : a * c ≤ a * b := Nat.mul_le_mul_left a hLe
      omega0

private theorem int_emod_nonneg_pos (k : Int) {p : Nat} (hp : 0 < p) :
    0 ≤ Int.emod k (p : Int) := by
  change 0 ≤ k % (p : Int)
  rw [Division.remNat_cast k hp]
  exact Int.natCast_nonneg _

private theorem int_emod_lt_pos (k : Int) {p : Nat} (hp : 0 < p) :
    Int.emod k (p : Int) < (p : Int) := by
  change k % (p : Int) < (p : Int)
  rw [Division.remNat_cast k hp]
  have hLt : Division.remNat k p < p := Division.remNat_lt k hp
  change ((Division.remNat k p : Nat) : Int) < (p : Int)
  omega0

private theorem int_ediv_add_emod_pos (k : Int) {p : Nat} (hp : 0 < p) :
    (p : Int) * (k / (p : Int)) + Int.emod k (p : Int) = k := by
  have h := Division.ediv_add_remNat k hp
  have hCast : Int.emod k (p : Int) = ((Division.remNat k p : Nat) : Int) :=
    Division.remNat_cast k hp
  rw [hCast]; exact h

private theorem int_mul_eq_small_zero {p : Nat} (_hp : 0 < p) {d r : Int}
    (hEq : (p : Int) * d = r) (hLo : -((p : Int)) < r) (hHi : r < (p : Int)) :
    d = 0 := by
  cases d with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
          have h1 : (p : Int) ≤ (p : Int) * ((m + 1 : Nat) : Int) := by
            have hNat : p ≤ p * (m + 1) := by
              rw [Nat.mul_succ]; omega0
            have hCast : (p : Int) ≤ ((p * (m + 1) : Nat) : Int) := Int.ofNat_le.mpr hNat
            rw [Int.natCast_mul] at hCast; exact hCast
          have hEq' : (p : Int) * ((m + 1 : Nat) : Int) = r := hEq
          omega0
  | negSucc m =>
      have h1 : (p : Int) * Int.negSucc m ≤ -(p : Int) := by
        have hNat : p ≤ p * (m + 1) := by
          rw [Nat.mul_succ]; omega0
        have hCast : (p : Int) ≤ ((p * (m + 1) : Nat) : Int) := Int.ofNat_le.mpr hNat
        rw [Int.natCast_mul] at hCast
        have hNeg : (p : Int) * Int.negSucc m = -((p : Int) * ((m + 1 : Nat) : Int)) := by
          change (p : Int) * (-((m + 1 : Nat) : Int)) = -((p : Int) * ((m + 1 : Nat) : Int))
          ring1
        omega0
      omega0

private theorem int_emod_unique (a q r : Int) {p : Nat} (hp : 0 < p)
    (h0 : 0 ≤ r) (hLt : r < (p : Int)) (hEq : a = (p : Int) * q + r) :
    Int.emod a (p : Int) = r := by
  have hDiv := int_ediv_add_emod_pos a hp
  have h0' := int_emod_nonneg_pos a hp
  have hLt' := int_emod_lt_pos a hp
  have hMul : (p : Int) * (a / (p : Int) - q) = r - Int.emod a (p : Int) := by
    have hDiff : (p : Int) * (a / (p : Int)) + Int.emod a (p : Int) = (p : Int) * q + r :=
      hDiv.trans hEq
    have hL : (p : Int) * (a / (p : Int) - q) = (p : Int) * (a / (p : Int)) - (p : Int) * q := by
      ring1
    omega0
  have hd0 := int_mul_eq_small_zero hp hMul (by omega0) (by omega0)
  rw [hd0] at hMul
  have hZ : (p : Int) * 0 = 0 := by ring1
  omega0

private theorem int_emod_eq_of_lt_pos (k : Int) {p : Nat} (hp : 0 < p)
    (h0 : 0 ≤ k) (hLt : k < (p : Int)) : Int.emod k (p : Int) = k :=
  int_emod_unique k 0 k hp h0 hLt (by ring1)

private theorem int_add_mul_emod_pos (a m : Int) {p : Nat} (hp : 0 < p) :
    Int.emod (a + m * (p : Int)) (p : Int) = Int.emod a (p : Int) := by
  have hDiv := int_ediv_add_emod_pos a hp
  refine int_emod_unique (a + m * (p : Int)) (a / (p : Int) + m) (Int.emod a (p : Int)) hp
    (int_emod_nonneg_pos a hp) (int_emod_lt_pos a hp) ?_
  have h1 : a + m * (p : Int) = ((p : Int) * (a / (p : Int)) + Int.emod a (p : Int)) + m * (p : Int) := by
    rw [hDiv]
  rw [h1]; ring1

private theorem int_mul_emod_pos (a b : Int) {p : Nat} (hp : 0 < p) :
    Int.emod (a * b) (p : Int) =
      Int.emod (Int.emod a (p : Int) * Int.emod b (p : Int)) (p : Int) := by
  have ha := int_ediv_add_emod_pos a hp
  have hb := int_ediv_add_emod_pos b hp
  have hab := int_ediv_add_emod_pos (Int.emod a (p : Int) * Int.emod b (p : Int)) hp
  refine int_emod_unique (a * b)
    ((a / (p : Int)) * b + Int.emod a (p : Int) * (b / (p : Int)) +
      (Int.emod a (p : Int) * Int.emod b (p : Int)) / (p : Int))
    (Int.emod (Int.emod a (p : Int) * Int.emod b (p : Int)) (p : Int)) hp
    (int_emod_nonneg_pos _ hp) (int_emod_lt_pos _ hp) ?_
  calc
    a * b = ((p : Int) * (a / (p : Int)) + Int.emod a (p : Int)) * b := by rw [ha]
    _ = (p : Int) * ((a / (p : Int)) * b) +
          Int.emod a (p : Int) * ((p : Int) * (b / (p : Int)) + Int.emod b (p : Int)) := by
      rw [hb]; ring1
    _ = (p : Int) * ((a / (p : Int)) * b + Int.emod a (p : Int) * (b / (p : Int))) +
          ((p : Int) * ((Int.emod a (p : Int) * Int.emod b (p : Int)) / (p : Int)) +
            Int.emod (Int.emod a (p : Int) * Int.emod b (p : Int)) (p : Int)) := by
      rw [hab]; ring1
    _ = _ := by ring1

private theorem int_emod_emod_pos (a : Int) {p : Nat} (hp : 0 < p) :
    Int.emod (Int.emod a (p : Int)) (p : Int) = Int.emod a (p : Int) :=
  int_emod_eq_of_lt_pos _ hp (int_emod_nonneg_pos a hp) (int_emod_lt_pos a hp)

private theorem int_natCast_emod_pos (n : Nat) {p : Nat} (hp : 0 < p) :
    Int.emod (n : Int) (p : Int) = ((n % p : Nat) : Int) := by
  have hDiv := Nat.Division.mod_add_div n p
  have hRemLt : n % p < p := by
    have hLt := Division.remNat_lt (n : Int) hp
    have hRemEq : Division.remNat (n : Int) p = n % p := by
      unfold Division.remNat
      cases p with
      | zero => exact False.elim (Nat.not_lt_zero 0 hp)
      | succ p' => rfl
    rw [← hRemEq]; exact hLt
  refine int_emod_unique (n : Int) ((n / p : Nat) : Int) ((n % p : Nat) : Int) hp
    (Int.natCast_nonneg _) (by omega0) ?_
  have hCast : ((n % p + p * (n / p) : Nat) : Int) = (n : Int) := congrArg Nat.cast hDiv
  rw [Int.natCast_add, Int.natCast_mul] at hCast
  omega0

private theorem nat_mod_lt_pos (n : Nat) {p : Nat} (hp : 0 < p) : n % p < p := by
  have hLt := Division.remNat_lt (n : Int) hp
  have hRemEq : Division.remNat (n : Int) p = n % p := by
    unfold Division.remNat
    cases p with
    | zero => exact False.elim (Nat.not_lt_zero 0 hp)
    | succ p' => rfl
  rw [← hRemEq]; exact hLt

private theorem nat_div_add_mod_eq (n p : Nat) : p * (n / p) + n % p = n := by
  have h := Nat.Division.mod_add_div n p; omega0

private theorem nat_mul_mod_pos (a b : Nat) {p : Nat} (hp : 0 < p) :
    (a * b) % p = ((a % p) * (b % p)) % p := by
  have h := int_mul_emod_pos (a : Int) (b : Int) hp
  rw [← Int.natCast_mul, int_natCast_emod_pos (a * b) hp,
      int_natCast_emod_pos a hp, int_natCast_emod_pos b hp,
      ← Int.natCast_mul, int_natCast_emod_pos ((a % p) * (b % p)) hp] at h
  exact Int.ofNat.inj h

private theorem nat_mul_mod_mod_pos (a b : Nat) {p : Nat} (hp : 0 < p) :
    (a * (b % p)) % p = (a * b) % p := by
  rw [nat_mul_mod_pos a (b % p) hp,
      Remainder.mod_eq_of_lt (nat_mod_lt_pos b hp),
      ← nat_mul_mod_pos a b hp]

private theorem nat_mul_mod_right_pos (a : Nat) {p : Nat} (hp : 0 < p) :
    (p * a) % p = 0 := by
  have h := Remainder.mul_add_mod p a 0
  rw [Nat.add_zero] at h
  rw [h, Remainder.mod_eq_of_lt hp]

private theorem nat_eq_one_of_dvd_one_clean {d : Nat} (h : d ∣ 1) : d = 1 := by
  rcases h with ⟨k, hk⟩
  cases d with
  | zero => rw [Nat.zero_mul] at hk; omega0
  | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
          cases k with
          | zero => rw [Nat.mul_zero] at hk; omega0
          | succ k' =>
              have h1 : 2 ≤ (d'' + 1 + 1) * (k' + 1) := by
                rw [Nat.mul_succ]; omega0
              omega0

private theorem int_emod_neg_eq {k : Int} {p : Nat} (hp : 0 < p) (hr : Int.emod k (p : Int) ≠ 0) :
    Int.emod (-k) (p : Int) = (p : Int) - Int.emod k (p : Int) := by
  have hGe : 0 ≤ Int.emod k (p : Int) := int_emod_nonneg_pos k hp
  have hLt : Int.emod k (p : Int) < (p : Int) := int_emod_lt_pos k hp
  have hDiv : (p : Int) * (k / (p : Int)) + Int.emod k (p : Int) = k :=
    int_ediv_add_emod_pos k hp
  refine int_emod_unique (-k) (-(k / (p : Int)) - 1) ((p : Int) - Int.emod k (p : Int)) hp
    (by omega0) (by omega0) ?_
  have h1 : -k = -((p : Int) * (k / (p : Int)) + Int.emod k (p : Int)) := by rw [hDiv]
  rw [h1]; ring1

private theorem sawInt_neg (k : Int) (p : Nat) :
    sawInt (-k) p = -sawInt k p := by
  unfold sawInt
  cases decEq p 0 with
  | isTrue hp0 => rw [ite_eq_left hp0, ite_eq_left hp0]; rfl
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      rw [ite_eq_right hpNe, ite_eq_right hpNe]
      cases decEq (Int.emod k (p : Int)) 0 with
      | isTrue hr0 =>
          have hDiv : (p : Int) * (k / (p : Int)) = k := by
            have h := int_ediv_add_emod_pos k hp
            rw [hr0] at h; omega0
          have hNeg0 : Int.emod (-k) (p : Int) = 0 := by
            refine int_emod_unique (-k) (-(k / (p : Int))) 0 hp (by omega0) (by omega0) ?_
            have h1 : -k = -((p : Int) * (k / (p : Int))) := by rw [hDiv]
            rw [h1]; ring1
          rw [ite_eq_left hNeg0, ite_eq_left hr0]; rfl
      | isFalse hrNe =>
          have hNeg := int_emod_neg_eq hp hrNe
          have hLt : Int.emod k (p : Int) < (p : Int) := int_emod_lt_pos k hp
          have hNegNe : Int.emod (-k) (p : Int) ≠ 0 := by
            rw [hNeg]; omega0
          rw [ite_eq_right hNegNe, ite_eq_right hrNe, hNeg]; ring1

private theorem sawInt_mod (a b : Int) (p : Nat) (hEq : Int.emod a (p : Int) = Int.emod b (p : Int)) :
    sawInt a p = sawInt b p := by
  unfold sawInt
  cases decEq p 0 with
  | isTrue hp0 => rw [ite_eq_left hp0, ite_eq_left hp0]
  | isFalse hpNe =>
      rw [ite_eq_right hpNe, ite_eq_right hpNe, hEq]

public section

/-- The Dedekind sum with denominator `0` vanishes by convention: `s(q, 0) = 0`. -/
theorem dedekindSum_zero_den (q : Int) : dedekindSum q 0 = 0 := rfl

/-- The Dedekind sum with denominator `1` vanishes: `s(q, 1) = 0`. -/
theorem dedekindSum_one (q : Int) : dedekindSum q 1 = 0 := by
  change (0 : Rational) + sawtoothRat 0 1 * sawtoothRat (q * 0) 1 = 0
  have h0 : sawtoothRat 0 1 = 0 := by decide
  rw [h0]; ring1

/-- The Dedekind sum with numerator `0` vanishes: `s(0, p) = 0`. -/
theorem dedekindSum_zero_num (p : Nat) : dedekindSum 0 p = 0 := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; rfl
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have h4p2 : (4 : Rational) * (p : Rational) * (p : Rational) ≠ 0 := by
        have hpR : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
        have h4 : (4 : Rational) ≠ 0 := by decide
        exact mul_ne_zero_direct (mul_ne_zero_direct h4 hpR) hpR
      apply mul_left_cancel_of_nonzero h4p2
      rw [four_mul_sq_mul_dedekindSum 0 p]
      have hZero : dedekindSum4p2 0 p = 0 := by
        unfold dedekindSum4p2
        conv_rhs => rw [← sumRangeInt_zero p]
        apply sumRangeInt_congr
        intro k _
        have hArg : (0 : Int) * (k : Int) = 0 := by ring1
        have hSaw0 : sawInt 0 p = 0 := by
          unfold sawInt
          rw [ite_eq_right hpNe]
          have hMod0 : Int.emod 0 (p : Int) = 0 :=
            int_emod_eq_of_lt_pos 0 hp (by omega0) (by omega0)
          rw [ite_eq_left hMod0]
        rw [hArg, hSaw0]; ring1
      rw [hZero]; change (0 : Rational) = (4 : Rational) * (p : Rational) * (p : Rational) * 0
      ring1

/-- Negating the numerator negates the Dedekind sum: `s(-q, p) = -s(q, p)`. -/
theorem dedekindSum_neg (q : Int) (p : Nat) : dedekindSum (-q) p = -dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; change (0 : Rational) = -(0 : Rational); ring1
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have h4p2 : (4 : Rational) * (p : Rational) * (p : Rational) ≠ 0 := by
        have hpR : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
        have h4 : (4 : Rational) ≠ 0 := by decide
        exact mul_ne_zero_direct (mul_ne_zero_direct h4 hpR) hpR
      apply mul_left_cancel_of_nonzero h4p2
      have hNegMul : (4 : Rational) * (p : Rational) * (p : Rational) * (-dedekindSum q p) =
          -((4 : Rational) * (p : Rational) * (p : Rational) * dedekindSum q p) := by ring1
      rw [hNegMul, four_mul_sq_mul_dedekindSum (-q) p, four_mul_sq_mul_dedekindSum q p,
        ← intCast_neg_direct]
      congr 1
      unfold dedekindSum4p2
      rw [← sumRangeInt_neg]
      apply sumRangeInt_congr
      intro k _
      have hMul : (-q) * (k : Int) = -(q * (k : Int)) := by ring1
      rw [hMul, sawInt_neg]; ring1

/-- Periodicity of the Dedekind sum modulo `p`: `s(q + m p, p) = s(q, p)`. -/
theorem dedekindSum_mod (q m : Int) (p : Nat) :
    dedekindSum (q + m * (p : Int)) p = dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; rfl
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have h4p2 : (4 : Rational) * (p : Rational) * (p : Rational) ≠ 0 := by
        have hpR : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
        have h4 : (4 : Rational) ≠ 0 := by decide
        exact mul_ne_zero_direct (mul_ne_zero_direct h4 hpR) hpR
      apply mul_left_cancel_of_nonzero h4p2
      rw [four_mul_sq_mul_dedekindSum (q + m * (p : Int)) p, four_mul_sq_mul_dedekindSum q p]
      congr 1
      unfold dedekindSum4p2
      apply sumRangeInt_congr
      intro k _
      have hArg : (q + m * (p : Int)) * (k : Int) = q * (k : Int) + (m * (k : Int)) * (p : Int) := by
        ring1
      have hMod : Int.emod ((q + m * (p : Int)) * (k : Int)) (p : Int) =
          Int.emod (q * (k : Int)) (p : Int) := by
        rw [hArg]
        exact int_add_mul_emod_pos (q * (k : Int)) (m * (k : Int)) hp
      rw [sawInt_mod _ _ p hMod]

/-- Periodicity with `Int.emod`: `s(q mod p, p) = s(q, p)` for all `p`. -/
theorem dedekindSum_emod (q : Int) (p : Nat) :
    dedekindSum (Int.emod q (p : Int)) p = dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; rfl
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have hEq : q = Int.emod q (p : Int) + (q / (p : Int)) * (p : Int) := by
        have hDiv := int_ediv_add_emod_pos q hp
        have hMul : (p : Int) * (q / (p : Int)) = (q / (p : Int)) * (p : Int) := by ring1
        omega0
      conv_rhs => rw [hEq]
      exact (dedekindSum_mod (Int.emod q (p : Int)) (q / (p : Int)) p).symm

/-- The Dedekind sum with denominator `2` vanishes identically: `s(q, 2) = 0`. -/
theorem dedekindSum_two (q : Int) : dedekindSum q 2 = 0 := by
  rw [← dedekindSum_emod q 2]
  have hGe : 0 ≤ Int.emod q ((2 : Nat) : Int) := int_emod_nonneg_pos q (by decide : 0 < 2)
  have hLt : Int.emod q ((2 : Nat) : Int) < ((2 : Nat) : Int) := int_emod_lt_pos q (by decide : 0 < 2)
  have hCases : Int.emod q ((2 : Nat) : Int) = 0 ∨ Int.emod q ((2 : Nat) : Int) = 1 := by omega0
  rcases hCases with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- Multiplicative inverse invariance: if `q · q' ≡ 1 (mod p)`, then `s(q', p) = s(q, p)`. -/
theorem dedekindSum_inv (q q' : Int) (p : Nat)
    (hInv : Int.emod (q * q') (p : Int) = Int.emod 1 (p : Int)) :
    dedekindSum q' p = dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; rfl
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have h4p2 : (4 : Rational) * (p : Rational) * (p : Rational) ≠ 0 := by
        have hpR : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
        have h4 : (4 : Rational) ≠ 0 := by decide
        exact mul_ne_zero_direct (mul_ne_zero_direct h4 hpR) hpR
      apply mul_left_cancel_of_nonzero h4p2
      rw [four_mul_sq_mul_dedekindSum q' p, four_mul_sq_mul_dedekindSum q p]
      congr 1
      unfold dedekindSum4p2
      let a : Nat := (Int.emod q (p : Int)).toNat
      let b : Nat := (Int.emod q' (p : Int)).toNat
      have haCast : (a : Int) = Int.emod q (p : Int) :=
        int_toNat_cast_of_nonneg (int_emod_nonneg_pos q hp)
      have hbCast : (b : Int) = Int.emod q' (p : Int) :=
        int_toNat_cast_of_nonneg (int_emod_nonneg_pos q' hp)
      have hab : (a * b) % p = 1 % p := by
        have h1 : Int.emod ((a : Int) * (b : Int)) (p : Int) = Int.emod (q * q') (p : Int) := by
          rw [haCast, hbCast]
          exact (int_mul_emod_pos q q' hp).symm
        have h2 : Int.emod (((a * b : Nat) : Int)) (p : Int) =
            Int.emod ((1 : Nat) : Int) (p : Int) := by
          rw [Int.natCast_mul, h1, hInv]; rfl
        rw [int_natCast_emod_pos (a * b) hp, int_natCast_emod_pos 1 hp] at h2
        exact Int.ofNat.inj h2
      have hba : (b * a) % p = 1 % p := by
        rw [Nat.mul_comm]; exact hab
      let σ : Nat → Nat := fun k => (a * k) % p
      let τ : Nat → Nat := fun k => (b * k) % p
      have hσ : ∀ k < p, σ k < p := fun k _ => nat_mod_lt_pos (a * k) hp
      have hτ : ∀ k < p, τ k < p := fun k _ => nat_mod_lt_pos (b * k) hp
      have hLeft : ∀ k < p, τ (σ k) = k := by
        intro k hk
        dsimp only [σ, τ]
        calc
          (b * ((a * k) % p)) % p = (b * (a * k)) % p := nat_mul_mod_mod_pos b (a * k) hp
          _ = ((b * a) * k) % p := by rw [Nat.mul_assoc]
          _ = (((b * a) % p) * (k % p)) % p := nat_mul_mod_pos (b * a) k hp
          _ = ((1 % p) * (k % p)) % p := by rw [hba]
          _ = (1 * k) % p := (nat_mul_mod_pos 1 k hp).symm
          _ = k % p := by rw [Nat.one_mul]
          _ = k := Remainder.mod_eq_of_lt hk
      have hRight : ∀ k < p, σ (τ k) = k := by
        intro k hk
        dsimp only [σ, τ]
        calc
          (a * ((b * k) % p)) % p = (a * (b * k)) % p := nat_mul_mod_mod_pos a (b * k) hp
          _ = ((a * b) * k) % p := by rw [Nat.mul_assoc]
          _ = (((a * b) % p) * (k % p)) % p := nat_mul_mod_pos (a * b) k hp
          _ = ((1 % p) * (k % p)) % p := by rw [hab]
          _ = (1 * k) % p := (nat_mul_mod_pos 1 k hp).symm
          _ = k % p := by rw [Nat.one_mul]
          _ = k := Remainder.mod_eq_of_lt hk
      have hReidx := sumRangeInt_bijection p σ τ hσ hτ hLeft hRight
        (fun k => sawInt (k : Int) p * sawInt (q' * (k : Int)) p)
      rw [← hReidx]
      apply sumRangeInt_congr
      intro k hk
      have hFirst : sawInt ((σ k : Nat) : Int) p = sawInt (q * (k : Int)) p := by
        apply sawInt_mod
        dsimp only [σ]
        rw [← int_natCast_emod_pos (a * k) hp, Int.natCast_mul, haCast,
            int_emod_emod_pos _ hp]
        have hKMod : Int.emod (k : Int) (p : Int) = (k : Int) :=
          int_emod_eq_of_lt_pos (k : Int) hp (by omega0) (by omega0)
        conv_rhs => rw [int_mul_emod_pos q (k : Int) hp, hKMod]
      have hSecond : sawInt (q' * ((σ k : Nat) : Int)) p = sawInt (k : Int) p := by
        apply sawInt_mod
        have hStep1 : Int.emod (q' * ((σ k : Nat) : Int)) (p : Int) =
            Int.emod ((q' * q) * (k : Int)) (p : Int) := by
          dsimp only [σ]
          rw [← int_natCast_emod_pos (a * k) hp, Int.natCast_mul, haCast]
          rw [int_mul_emod_pos q' _ hp, int_emod_emod_pos _ hp, ← int_mul_emod_pos q' _ hp]
          have hAssoc : q' * (Int.emod q (p : Int) * (k : Int)) =
              (q' * Int.emod q (p : Int)) * (k : Int) := by ring1
          rw [hAssoc]
          rw [int_mul_emod_pos (q' * Int.emod q (p : Int)) (k : Int) hp,
              int_mul_emod_pos q' (Int.emod q (p : Int)) hp, int_emod_emod_pos q hp,
              ← int_mul_emod_pos q' q hp, ← int_mul_emod_pos (q' * q) (k : Int) hp]
        rw [hStep1]
        have hComm : q' * q = q * q' := by ring1
        rw [hComm, int_mul_emod_pos (q * q') (k : Int) hp, hInv,
            ← int_mul_emod_pos 1 (k : Int) hp, Int.one_mul]
      rw [hFirst, hSecond]; ring1

/-- Anti-inverse antisymmetry: if `q · q' ≡ -1 (mod p)`, then `s(q', p) = -s(q, p)`. -/
theorem dedekindSum_neg_inv (q q' : Int) (p : Nat)
    (hInv : Int.emod (q * q') (p : Int) = Int.emod (-1) (p : Int)) :
    dedekindSum q' p = -dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; change (0 : Rational) = -(0 : Rational); ring1
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have hPosInv : Int.emod (q * (-q')) (p : Int) = Int.emod 1 (p : Int) := by
        have hEq : q * (-q') = (-1) * (q * q') := by ring1
        rw [hEq, int_mul_emod_pos (-1) (q * q') hp, hInv, ← int_mul_emod_pos (-1) (-1) hp]
        have h1 : (-1 : Int) * (-1) = 1 := by ring1
        rw [h1]
      have hNeg := dedekindSum_inv q (-q') p hPosInv
      rw [dedekindSum_neg] at hNeg
      have hStep : dedekindSum q' p = -(-dedekindSum q' p) := by ring1
      rw [hStep, hNeg]

end

/-! ## Constructive lattice-sum proof of Dedekind reciprocity -/

/-- From `GCD.Scalar.gcd q p = 1` and `p > 0`, extract a natural modular inverse `q'` with
`(q * q') % p = 1 % p`. -/
private theorem exists_mod_inv_of_gcd_one {q p : Nat} (hp : 0 < p) (hCop : Scalar.gcd q p = 1) :
    ∃ q' : Nat, (q * q') % p = 1 % p := by
  have hSpec := Extended.compute_spec q p
  have hGcd : (Extended.compute q p).gcd = 1 := by
    rw [← Scalar.gcd_eq_compute]; exact hCop
  have hBez : (1 : Int) = (Extended.compute q p).left * (q : Int) +
      (Extended.compute q p).right * (p : Int) := by
    have h := hSpec.1; rw [hGcd] at h; exact h
  let q' : Nat := (Int.emod (Extended.compute q p).left (p : Int)).toNat
  refine ⟨q', ?_⟩
  have hq'Cast : (q' : Int) = Int.emod (Extended.compute q p).left (p : Int) :=
    int_toNat_cast_of_nonneg (int_emod_nonneg_pos _ hp)
  have hMod : Int.emod (((q * q' : Nat) : Int)) (p : Int) = Int.emod ((1 : Nat) : Int) (p : Int) := by
    rw [Int.natCast_mul, hq'Cast]
    rw [int_mul_emod_pos (q : Int) _ hp, int_emod_emod_pos _ hp, ← int_mul_emod_pos (q : Int) _ hp]
    have hComm : (q : Int) * (Extended.compute q p).left =
        (Extended.compute q p).left * (q : Int) := by ring1
    rw [hComm]
    have hEq : (Extended.compute q p).left * (q : Int) =
        1 + (-(Extended.compute q p).right) * (p : Int) := by rw [hBez]; ring1
    rw [hEq]
    exact int_add_mul_emod_pos 1 (-(Extended.compute q p).right) hp
  rw [int_natCast_emod_pos (q * q') hp, int_natCast_emod_pos 1 hp] at hMod
  exact Int.ofNat.inj hMod

/-- For coprime `(q, p)` with `p > 0` and `0 < k < p`, `p` does not divide `q * k`. -/
private theorem mod_ne_zero_of_coprime {q p k : Nat} (hp : 0 < p) (hCop : Scalar.gcd q p = 1)
    (hk0 : 0 < k) (hkp : k < p) : (q * k) % p ≠ 0 := by
  intro hZero
  rcases exists_mod_inv_of_gcd_one hp hCop with ⟨q', hInv⟩
  have h1 : (q' * (q * k)) % p = 0 := by
    rw [nat_mul_mod_pos q' (q * k) hp, hZero, Nat.mul_zero,
        Remainder.mod_eq_of_lt hp]
  have h2 : (q' * (q * k)) % p = k := by
    calc
      (q' * (q * k)) % p = ((q * q') * k) % p := by
        have h : q' * (q * k) = (q * q') * k := by
          rw [Nat.mul_comm q q', Nat.mul_assoc]
        rw [h]
      _ = (((q * q') % p) * (k % p)) % p := nat_mul_mod_pos (q * q') k hp
      _ = ((1 % p) * (k % p)) % p := by rw [hInv]
      _ = (1 * k) % p := (nat_mul_mod_pos 1 k hp).symm
      _ = k % p := by rw [Nat.one_mul]
      _ = k := Remainder.mod_eq_of_lt hkp
  rw [h2] at h1
  omega0

/-- Summing any `f` over `k ↦ (q * k) % p` on `{0, ..., p - 1}` equals summing `f` on
`{0, ..., p - 1}` whenever `gcd(q, p) = 1`. -/
private theorem sumRangeInt_mul_mod {q p : Nat} (hp : 0 < p) (hCop : Scalar.gcd q p = 1)
    (f : Nat → Int) :
    sumRangeInt p (fun k => f ((q * k) % p)) = sumRangeInt p f := by
  rcases exists_mod_inv_of_gcd_one hp hCop with ⟨q', hInv⟩
  have hInv' : (q' * q) % p = 1 % p := by rw [Nat.mul_comm]; exact hInv
  let σ : Nat → Nat := fun k => (q * k) % p
  let τ : Nat → Nat := fun k => (q' * k) % p
  apply sumRangeInt_bijection p σ τ (fun k _ => nat_mod_lt_pos _ hp) (fun k _ => nat_mod_lt_pos _ hp)
  · intro k hk
    dsimp only [σ, τ]
    calc
      (q' * ((q * k) % p)) % p = (q' * (q * k)) % p := nat_mul_mod_mod_pos q' (q * k) hp
      _ = ((q' * q) * k) % p := by rw [Nat.mul_assoc]
      _ = (((q' * q) % p) * (k % p)) % p := nat_mul_mod_pos (q' * q) k hp
      _ = ((1 % p) * (k % p)) % p := by rw [hInv']
      _ = (1 * k) % p := (nat_mul_mod_pos 1 k hp).symm
      _ = k % p := by rw [Nat.one_mul]
      _ = k := Remainder.mod_eq_of_lt hk
  · intro k hk
    dsimp only [σ, τ]
    calc
      (q * ((q' * k) % p)) % p = (q * (q' * k)) % p := nat_mul_mod_mod_pos q (q' * k) hp
      _ = ((q * q') * k) % p := by rw [Nat.mul_assoc]
      _ = (((q * q') % p) * (k % p)) % p := nat_mul_mod_pos (q * q') k hp
      _ = ((1 % p) * (k % p)) % p := by rw [hInv]
      _ = (1 * k) % p := (nat_mul_mod_pos 1 k hp).symm
      _ = k % p := by rw [Nat.one_mul]
      _ = k := Remainder.mod_eq_of_lt hk

/-- Lattice quotient sum `F1(q, p) = ∑_{x=0}^{p-1} ⌊q x / p⌋`. -/
private def latF1 (q p : Nat) : Int :=
  sumRangeInt p (fun x => (((q * x) / p : Nat) : Int))

/-- Lattice squared-quotient sum `F2(q, p) = ∑_{x=0}^{p-1} ⌊q x / p⌋²`. -/
private def latF2 (q p : Nat) : Int :=
  sumRangeInt p (fun x => (((q * x) / p : Nat) : Int) * (((q * x) / p : Nat) : Int))

/-- Lattice moment sum `B(q, p) = ∑_{x=0}^{p-1} x · ⌊q x / p⌋`. -/
private def latB (q p : Nat) : Int :=
  sumRangeInt p (fun x => (x : Int) * (((q * x) / p : Nat) : Int))

/-- Identity 1: `3 · dedekindSum4p2 q p = p (2 q (p - 1) (2 p - 1) - 12 B(q, p) - 3 p (p - 1))`. -/
private theorem three_mul_dedekindSum4p2_eq {q p : Nat} (hp : 0 < p) (hCop : Scalar.gcd q p = 1) :
    3 * dedekindSum4p2 (q : Int) p =
      (p : Int) * (2 * (q : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1) -
        12 * latB q p - 3 * (p : Int) * ((p : Int) - 1)) := by
  have hpNe : p ≠ 0 := Nat.ne_of_gt hp
  have hStep : dedekindSum4p2 (q : Int) p =
      sumRangeInt p (fun k =>
        4 * (k : Int) * (((q * k) % p : Nat) : Int) -
          2 * (p : Int) * (k : Int) -
          2 * (p : Int) * (((q * k) % p : Nat) : Int) +
          (if k = 0 then 0 else (p : Int) * (p : Int))) := by
    unfold dedekindSum4p2
    apply sumRangeInt_congr
    intro k hk
    cases decEq k 0 with
    | isTrue hk0 =>
        subst hk0
        have hSaw0 : sawInt ((0 : Nat) : Int) p = 0 := by
          unfold sawInt
          rw [ite_eq_right hpNe]
          have h0 : Int.emod ((0 : Nat) : Int) (p : Int) = 0 :=
            int_emod_eq_of_lt_pos ((0 : Nat) : Int) hp (by omega0) (by omega0)
          rw [ite_eq_left h0]
        rw [hSaw0, ite_eq_left rfl]
        change 0 * _ = 4 * 0 * ((0 % p : Nat) : Int) - 2 * (p : Int) * 0 -
          2 * (p : Int) * ((0 % p : Nat) : Int) + 0
        rw [Remainder.mod_eq_of_lt hp]
        change 0 * _ = 4 * 0 * 0 - 2 * (p : Int) * 0 - 2 * (p : Int) * 0 + 0
        ring1
    | isFalse hkNe =>
        have hkPos : 0 < k := by omega0
        have hrkNe : (q * k) % p ≠ 0 := mod_ne_zero_of_coprime hp hCop hkPos hk
        have hModK : Int.emod (k : Int) (p : Int) = (k : Int) :=
          int_emod_eq_of_lt_pos (k : Int) hp (by omega0) (by omega0)
        have hModKNe : Int.emod (k : Int) (p : Int) ≠ 0 := by rw [hModK]; omega0
        have hModQK : Int.emod ((q : Int) * (k : Int)) (p : Int) = (((q * k) % p : Nat) : Int) := by
          rw [← Int.natCast_mul]
          exact int_natCast_emod_pos (q * k) hp
        have hModQKNe : Int.emod ((q : Int) * (k : Int)) (p : Int) ≠ 0 := by
          rw [hModQK]; omega0
        unfold sawInt
        rw [ite_eq_right hpNe, ite_eq_right hpNe, ite_eq_right hModKNe, ite_eq_right hModQKNe,
          hModK, hModQK, ite_eq_right hkNe]
        ring1
  have hConstSum : sumRangeInt p (fun k => if k = 0 then 0 else (p : Int) * (p : Int)) =
      (p : Int) * (p : Int) * ((p : Int) - 1) := by
    have hUpd := sumRangeInt_update p 0 hp (fun _ => (p : Int) * (p : Int)) 0
    rw [hUpd, sumRangeInt_const]; ring1
  have hSumR : sumRangeInt p (fun k => (((q * k) % p : Nat) : Int)) =
      sumRangeInt p (fun k => (k : Int)) :=
    sumRangeInt_mul_mod hp hCop (fun k => (k : Int))
  have hKR : sumRangeInt p (fun k => (k : Int) * (((q * k) % p : Nat) : Int)) =
      (q : Int) * sumRangeInt p (fun k => (k : Int) * (k : Int)) - (p : Int) * latB q p := by
    unfold latB
    rw [← sumRangeInt_mul_left (q : Int), ← sumRangeInt_mul_left (p : Int), ← sumRangeInt_sub]
    apply sumRangeInt_congr
    intro k _
    have hDiv : (p : Int) * (((q * k) / p : Nat) : Int) + (((q * k) % p : Nat) : Int) =
        (q : Int) * (k : Int) := by
      have hNat := nat_div_add_mod_eq (q * k) p
      have hCast : ((p * ((q * k) / p) + (q * k) % p : Nat) : Int) = ((q * k : Nat) : Int) :=
        congrArg Nat.cast hNat
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hCast
      exact hCast
    have hRem : (((q * k) % p : Nat) : Int) =
        (q : Int) * (k : Int) - (p : Int) * (((q * k) / p : Nat) : Int) := by omega0
    rw [hRem]; ring1
  have hExpand : dedekindSum4p2 (q : Int) p =
      4 * sumRangeInt p (fun k => (k : Int) * (((q * k) % p : Nat) : Int)) -
        2 * (p : Int) * sumRangeInt p (fun k => (k : Int)) -
        2 * (p : Int) * sumRangeInt p (fun k => (((q * k) % p : Nat) : Int)) +
        sumRangeInt p (fun k => if k = 0 then 0 else (p : Int) * (p : Int)) := by
    rw [hStep]
    rw [sumRangeInt_add, sumRangeInt_sub, sumRangeInt_sub]
    have h4 : sumRangeInt p (fun k => 4 * (k : Int) * (((q * k) % p : Nat) : Int)) =
        4 * sumRangeInt p (fun k => (k : Int) * (((q * k) % p : Nat) : Int)) := by
      rw [← sumRangeInt_mul_left 4]
      apply sumRangeInt_congr; intro k _; ring1
    have h2k : sumRangeInt p (fun k => 2 * (p : Int) * (k : Int)) =
        2 * (p : Int) * sumRangeInt p (fun k => (k : Int)) := by
      rw [← sumRangeInt_mul_left (2 * (p : Int))]
    have h2r : sumRangeInt p (fun k => 2 * (p : Int) * (((q * k) % p : Nat) : Int)) =
        2 * (p : Int) * sumRangeInt p (fun k => (((q * k) % p : Nat) : Int)) := by
      rw [← sumRangeInt_mul_left (2 * (p : Int))]
    rw [h4, h2k, h2r]
  rw [hExpand, hSumR, hKR, hConstSum]
  have hS1 := two_mul_sumRangeInt_id p
  have hS2 := six_mul_sumRangeInt_sq p
  set s1 : Int := sumRangeInt p (fun k => (k : Int))
  set s2 : Int := sumRangeInt p (fun k => (k : Int) * (k : Int))
  have hAlg : 3 * (4 * ((q : Int) * s2 - (p : Int) * latB q p) -
        2 * (p : Int) * s1 - 2 * (p : Int) * s1 + (p : Int) * (p : Int) * ((p : Int) - 1)) =
      2 * (q : Int) * (6 * s2) - 12 * (p : Int) * latB q p -
        6 * (p : Int) * (2 * s1) + 3 * (p : Int) * (p : Int) * ((p : Int) - 1) := by ring1
  rw [hAlg, hS1, hS2]; ring1

/-- Identity 2: `2 · F1(q, p) = (p - 1) (q - 1)` for coprime `p, q > 0`. -/
private theorem two_mul_latF1 {p q : Nat} (hp : 0 < p) (hq : 0 < q) (hCop : Scalar.gcd q p = 1) :
    2 * latF1 q p = ((p : Int) - 1) * ((q : Int) - 1) := by
  have hPair : ∀ x, 0 < x → x < p →
      (((q * x) / p : Nat) : Int) + (((q * (p - x)) / p : Nat) : Int) = (q : Int) - 1 := by
    intro x hx0 hxp
    have hrPos : 0 < (q * x) % p := by
      have hNe := mod_ne_zero_of_coprime hp hCop hx0 hxp; omega0
    have hDiv1 := nat_div_add_mod_eq (q * x) p
    have hDiv2 := nat_div_add_mod_eq (q * (p - x)) p
    have hSum : q * x + q * (p - x) = q * p := by
      have h1 : q * x + q * (p - x) = q * (x + (p - x)) := (Nat.mul_add q x (p - x)).symm
      have h2 : x + (p - x) = p := by omega0
      rw [h1, h2]
    have hRemLt1 : (q * x) % p < p := nat_mod_lt_pos _ hp
    have hRemLt2 : (q * (p - x)) % p < p := nat_mod_lt_pos _ hp
    have hRemPos2 : 0 < (q * (p - x)) % p := by
      have hNe := mod_ne_zero_of_coprime hp hCop (by omega0 : 0 < p - x) (by omega0 : p - x < p)
      omega0
    have hNatEq : p * ((q * x) / p + (q * (p - x)) / p) + ((q * x) % p + (q * (p - x)) % p) =
        p * q := by
      have h1 : p * ((q * x) / p + (q * (p - x)) / p) =
          p * ((q * x) / p) + p * ((q * (p - x)) / p) := Nat.mul_add _ _ _
      have h2 : p * q = q * p := Nat.mul_comm p q
      omega0
    have hRemSum : (q * x) % p + (q * (p - x)) % p = p := by
      set s : Nat := (q * x) % p + (q * (p - x)) % p
      have hMod : s % p = 0 := by
        have h3 : (p * ((q * x) / p + (q * (p - x)) / p) + s) % p = 0 := by
          rw [hNatEq, nat_mul_mod_right_pos q hp]
        rw [Remainder.mul_add_mod] at h3
        exact h3
      have hGe : 0 < s := by omega0
      have hLt2p : s < 2 * p := by omega0
      have hDivS := nat_div_add_mod_eq s p
      rw [hMod, Nat.add_zero] at hDivS
      have hQ1 : s / p = 1 := by
        cases h0 : s / p with
        | zero => rw [h0, Nat.mul_zero] at hDivS; omega0
        | succ d =>
            cases d with
            | zero => rfl
            | succ d' =>
                rw [h0] at hDivS
                have hBig : 2 * p ≤ p * (d' + 1 + 1) := by
                  have h1 : p * 2 ≤ p * (d' + 1 + 1) := Nat.mul_le_mul_left p (by omega0)
                  have h2 : p * 2 = 2 * p := Nat.mul_comm p 2
                  omega0
                omega0
      rw [hQ1, Nat.mul_one] at hDivS
      exact hDivS.symm
    have hQSum : (q * x) / p + (q * (p - x)) / p = q - 1 := by
      have hMul : p * ((q * x) / p + (q * (p - x)) / p + 1) = p * q := by
        have h1 : p * ((q * x) / p + (q * (p - x)) / p + 1) =
            p * ((q * x) / p + (q * (p - x)) / p) + p := by
          rw [Nat.mul_add, Nat.mul_one]
        omega0
      have hCancel := Nat.eq_of_mul_eq_mul_left hp hMul
      omega0
    omega0
  -- Reindex `x ↦ if x = 0 then 0 else p - x` on `{0, ..., p - 1}`
  let σ : Nat → Nat := fun x => if x = 0 then 0 else p - x
  have hσ : ∀ x < p, σ x < p := by
    intro x hx; dsimp only [σ]
    cases decEq x 0 with
    | isTrue h => rw [ite_eq_left h]; exact hp
    | isFalse h => rw [ite_eq_right h]; omega0
  have hInv : ∀ x < p, σ (σ x) = x := by
    intro x hx; dsimp only [σ]
    cases decEq x 0 with
    | isTrue h => rw [ite_eq_left h, ite_eq_left rfl, h]
    | isFalse h =>
        rw [ite_eq_right h]
        have hNe : p - x ≠ 0 := by omega0
        rw [ite_eq_right hNe]; omega0
  have hRev : latF1 q p = sumRangeInt p (fun x => (((q * σ x) / p : Nat) : Int)) :=
    (sumRangeInt_bijection p σ σ hσ hσ hInv hInv (fun x => (((q * x) / p : Nat) : Int))).symm
  have hAdd : 2 * latF1 q p =
      sumRangeInt p (fun x => if x = 0 then 0 else (q : Int) - 1) := by
    have h2 : 2 * latF1 q p = latF1 q p + latF1 q p := by ring1
    rw [h2]
    conv_lhs => rhs; rw [hRev]
    unfold latF1
    rw [← sumRangeInt_add]
    apply sumRangeInt_congr
    intro x hx
    cases decEq x 0 with
    | isTrue hx0 =>
        subst hx0
        dsimp only [σ]
        rw [ite_eq_left rfl, ite_eq_left rfl, Nat.mul_zero, Nat.Division.zero_div]
        rfl
    | isFalse hxNe =>
        dsimp only [σ]
        rw [ite_eq_right hxNe, ite_eq_right hxNe]
        exact hPair x (by omega0) hx
  rw [hAdd]
  have hUpd := sumRangeInt_update p 0 hp (fun _ => (q : Int) - 1) 0
  rw [hUpd, sumRangeInt_const]; ring1

private theorem nat_sub_one_le {a b : Nat} (h : a ≤ b) : a - 1 ≤ b := by omega0
private theorem nat_add_one_sub_one_le {a b : Nat} (h : a ≤ b) : a + 1 - 1 ≤ b := by omega0
private theorem nat_not_add_one_sub_one_le {a b : Nat} (h : ¬ a ≤ b) : ¬ a + 1 - 1 ≤ b := by omega0
private theorem nat_eq_of_sub_one_le_not_le {a b : Nat} (h1 : a - 1 ≤ b) (h2 : ¬ a ≤ b) :
    a - 1 = b := by omega0
private theorem nat_sub_one_cast_add_one {r : Nat} (hr : r ≠ 0) :
    ((r - 1 : Nat) : Int) + 1 = ((r + 1 - 1 : Nat) : Int) := by omega0
private theorem nat_lt_of_mul_lt_div_add {p r q x : Nat}
    (hDiv : p * ((q * x) / p) + (q * x) % p = q * x) (hRem : (q * x) % p < p)
    (hLt : p * r < q * x) : r ≤ (q * x) / p := by
  have h1 : p * r < p * ((q * x) / p + 1) := by
    have hExp : p * ((q * x) / p + 1) = p * ((q * x) / p) + p := by
      rw [Nat.mul_add, Nat.mul_one]
    omega0
  have h2 : r < (q * x) / p + 1 := nat_lt_of_mul_lt_left h1
  omega0
private theorem nat_mul_lt_of_le_div {p r q x : Nat}
    (hDiv : p * ((q * x) / p) + (q * x) % p = q * x) (hRemNe : (q * x) % p ≠ 0)
    (hLe : r ≤ (q * x) / p) : p * r < q * x := by
  have h1 : p * r ≤ p * ((q * x) / p) := Nat.mul_le_mul_left p hLe
  omega0
private theorem nat_div_lt_of_mul_lt {p q x : Nat} (hq : 0 < q) (hx : x < p)
    (hDiv : p * ((q * x) / p) + (q * x) % p = q * x) : (q * x) / p ≤ q - 1 := by
  have hMulLt : q * x < p * q := by
    have h1 : q * x < q * p := Nat.mul_lt_mul_of_pos_left hx hq
    rw [Nat.mul_comm q p] at h1; exact h1
  have h1 : p * ((q * x) / p) < p * q := by omega0
  have h2 : (q * x) / p < q := nat_lt_of_mul_lt_left h1
  omega0
private theorem nat_div_lt_of_lt_mul {p q y : Nat} (hp : 0 < p) (hy : y < q)
    (hDiv : q * ((p * y) / q) + (p * y) % q = p * y) : (p * y) / q < p := by
  have h1 : p * y < q * p := by
    have h2 : p * y < p * q := Nat.mul_lt_mul_of_pos_left hy hp
    rw [Nat.mul_comm p q] at h2; exact h2
  have h3 : q * ((p * y) / q) < q * p := by omega0
  exact nat_lt_of_mul_lt_left h3
private theorem nat_div_lt_x_of_mul_lt {p q x y : Nat}
    (hDiv : q * ((p * y) / q) + (p * y) % q = p * y) (hLt : p * y < q * x) :
    (p * y) / q < x := by
  have h1 : q * ((p * y) / q) < q * x := by omega0
  exact nat_lt_of_mul_lt_left h1
private theorem nat_mul_lt_of_div_lt {p q x y : Nat}
    (hDiv : q * ((p * y) / q) + (p * y) % q = p * y) (hRem : (p * y) % q < q)
    (hGt : (p * y) / q < x) : p * y < q * x := by
  have h1 : q * ((p * y) / q + 1) ≤ q * x := Nat.mul_le_mul_left q hGt
  have hExp : q * ((p * y) / q + 1) = q * ((p * y) / q) + q := by
    rw [Nat.mul_add, Nat.mul_one]
  omega0

/-- Identity 3 (Fubini): `2 · B(q, p) = (q - 1) (p - 1) p - F2(p, q) - F1(p, q)` for coprime
`p, q > 0`. -/
private theorem two_mul_latB_fubini {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (hCop : Scalar.gcd q p = 1) :
    2 * latB q p = ((q : Int) - 1) * ((p : Int) - 1) * (p : Int) - latF2 p q - latF1 p q := by
  let term : Nat → Nat → Int := fun x y =>
    if y = 0 then 0 else if p * y < q * x then 2 * (x : Int) else 0
  have hWay1 : sumRangeInt p (fun x => sumRangeInt q (fun y => term x y)) = 2 * latB q p := by
    unfold latB
    rw [← sumRangeInt_mul_left 2]
    apply sumRangeInt_congr
    intro x hx
    have hCount : ∀ m, m ≤ q →
        sumRangeInt m (fun y => term x y) =
          (if m = 0 then 0 else
            (if m - 1 ≤ (q * x) / p then ((m - 1 : Nat) : Int)
             else (((q * x) / p : Nat) : Int)) * (2 * (x : Int))) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ r ih =>
          intro hr
          change sumRangeInt r (fun y => term x y) + term x r = _
          rw [ih (Nat.le_of_succ_le hr)]
          cases decEq r 0 with
          | isTrue hr0 =>
              subst hr0
              dsimp only [term]
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : (1 : Nat) ≠ 0),
                  ite_eq_left (Nat.zero_le _)]
              change (0 : Int) + 0 = ((0 : Nat) : Int) * (2 * (x : Int))
              ring1
          | isFalse hrNe =>
              dsimp only [term]
              rw [ite_eq_right hrNe, ite_eq_right hrNe, ite_eq_right (Nat.succ_ne_zero r)]
              cases Nat.decLe r ((q * x) / p) with
              | isTrue hLe =>
                  have hLt : p * r < q * x := by
                    cases decEq x 0 with
                    | isTrue hx0 =>
                        subst hx0
                        rw [Nat.mul_zero, Nat.Division.zero_div] at hLe
                        exact False.elim (hrNe (Nat.le_zero.mp hLe))
                    | isFalse hxNe =>
                        exact nat_mul_lt_of_le_div (nat_div_add_mod_eq (q * x) p)
                          (mod_ne_zero_of_coprime hp hCop (Nat.pos_of_ne_zero hxNe) hx) hLe
                  rw [ite_eq_left hLt, ite_eq_left (nat_sub_one_le hLe),
                      ite_eq_left (nat_add_one_sub_one_le hLe)]
                  have hCast1 := nat_sub_one_cast_add_one hrNe
                  calc
                    ((r - 1 : Nat) : Int) * (2 * (x : Int)) + 2 * (x : Int) =
                        (((r - 1 : Nat) : Int) + 1) * (2 * (x : Int)) := by ring1
                    _ = ((r + 1 - 1 : Nat) : Int) * (2 * (x : Int)) := by rw [hCast1]
              | isFalse hNotLe =>
                  have hNotLt : ¬ (p * r < q * x) := fun h =>
                    hNotLe (nat_lt_of_mul_lt_div_add (nat_div_add_mod_eq (q * x) p)
                      (nat_mod_lt_pos (q * x) hp) h)
                  rw [ite_eq_right hNotLt, ite_eq_right (nat_not_add_one_sub_one_le hNotLe)]
                  cases Nat.decLe (r - 1) ((q * x) / p) with
                  | isTrue hEqCase =>
                      rw [ite_eq_left hEqCase, nat_eq_of_sub_one_le_not_le hEqCase hNotLe]
                      ring1
                  | isFalse hGtCase =>
                      rw [ite_eq_right hGtCase]; ring1
    rw [hCount q (Nat.le_refl q), ite_eq_right (Nat.ne_of_gt hq)]
    have hDivLt : (q * x) / p ≤ q - 1 :=
      nat_div_lt_of_mul_lt hq hx (nat_div_add_mod_eq (q * x) p)
    cases Nat.decLe (q - 1) ((q * x) / p) with
    | isTrue hEq =>
        rw [ite_eq_left hEq, Nat.le_antisymm hEq hDivLt]; ring1
    | isFalse hLt =>
        rw [ite_eq_right hLt]; ring1
  have hWay2 : sumRangeInt q (fun y => sumRangeInt p (fun x => term x y)) =
      ((q : Int) - 1) * ((p : Int) - 1) * (p : Int) - latF2 p q - latF1 p q := by
    have hEach : sumRangeInt q (fun y => sumRangeInt p (fun x => term x y)) =
        sumRangeInt q (fun y =>
          if y = 0 then 0
          else (p : Int) * ((p : Int) - 1) -
            (((p * y) / q : Nat) : Int) * ((((p * y) / q : Nat) : Int) + 1)) := by
      apply sumRangeInt_congr
      intro y hy
      cases decEq y 0 with
      | isTrue hy0 =>
          subst hy0
          rw [ite_eq_left rfl]
          have hZ : sumRangeInt p (fun x => term x 0) = sumRangeInt p (fun _ => 0) := by
            apply sumRangeInt_congr; intro x _; dsimp only [term]; rw [ite_eq_left rfl]
          rw [hZ, sumRangeInt_zero]
      | isFalse hyNe =>
          rw [ite_eq_right hyNe]
          have hDivLt : (p * y) / q < p :=
            nat_div_lt_of_lt_mul hp hy (nat_div_add_mod_eq (p * y) q)
          have hEqTerm : sumRangeInt p (fun x => term x y) =
              sumRangeInt p (fun x => if (p * y) / q < x then 2 * (x : Int) else 0) := by
            apply sumRangeInt_congr
            intro x _
            dsimp only [term]
            rw [ite_eq_right hyNe]
            cases Nat.decLt ((p * y) / q) x with
            | isTrue h =>
                rw [ite_eq_left (nat_mul_lt_of_div_lt (nat_div_add_mod_eq (p * y) q)
                      (nat_mod_lt_pos (p * y) hq) h),
                    ite_eq_left h]
            | isFalse h =>
                have hNot : ¬ (p * y < q * x) := fun h' =>
                  h (nat_div_lt_x_of_mul_lt (nat_div_add_mod_eq (p * y) q) h')
                rw [ite_eq_right hNot, ite_eq_right h]
          rw [hEqTerm, sumRangeInt_linear_tail p ((p * y) / q) hDivLt]
    rw [hEach]
    have hSplit : sumRangeInt q (fun y =>
          if y = 0 then 0
          else (p : Int) * ((p : Int) - 1) -
            (((p * y) / q : Nat) : Int) * ((((p * y) / q : Nat) : Int) + 1)) =
        sumRangeInt q (fun y => if y = 0 then 0 else (p : Int) * ((p : Int) - 1)) -
          latF2 p q - latF1 p q := by
      unfold latF2 latF1
      rw [← sumRangeInt_sub, ← sumRangeInt_sub]
      apply sumRangeInt_congr
      intro y _
      cases decEq y 0 with
      | isTrue hy0 =>
          subst hy0
          rw [ite_eq_left rfl, ite_eq_left rfl, Nat.mul_zero, Nat.Division.zero_div]
          rfl
      | isFalse hyNe =>
          rw [ite_eq_right hyNe, ite_eq_right hyNe]; ring1
    rw [hSplit]
    have hConst := sumRangeInt_update q 0 hq (fun _ => (p : Int) * ((p : Int) - 1)) 0
    rw [hConst, sumRangeInt_const]; ring1
  rw [← hWay1, sumRangeInt_fubini, hWay2]

/-- Identity 4 (squaring `q x - p ⌊q x / p⌋ = (q x) mod p`):
`6 p² F2(q, p) = 12 p q B(q, p) - (q² - 1) p (p - 1) (2 p - 1)`. -/
private theorem six_sq_mul_latF2 {q p : Nat} (hp : 0 < p) (hCop : Scalar.gcd q p = 1) :
    6 * (p : Int) * (p : Int) * latF2 q p =
      12 * (p : Int) * (q : Int) * latB q p -
        ((q : Int) * (q : Int) - 1) * (p : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1) := by
  have hSqSum : sumRangeInt p (fun k => (((q * k) % p : Nat) : Int) * (((q * k) % p : Nat) : Int)) =
      sumRangeInt p (fun k => (k : Int) * (k : Int)) :=
    sumRangeInt_mul_mod hp hCop (fun k => (k : Int) * (k : Int))
  have hExpand : sumRangeInt p (fun k => (((q * k) % p : Nat) : Int) * (((q * k) % p : Nat) : Int)) =
      (q : Int) * (q : Int) * sumRangeInt p (fun k => (k : Int) * (k : Int)) -
        2 * (p : Int) * (q : Int) * latB q p +
        (p : Int) * (p : Int) * latF2 q p := by
    unfold latB latF2
    rw [← sumRangeInt_mul_left ((q : Int) * (q : Int)),
        ← sumRangeInt_mul_left (2 * (p : Int) * (q : Int)),
        ← sumRangeInt_mul_left ((p : Int) * (p : Int)),
        ← sumRangeInt_sub, ← sumRangeInt_add]
    apply sumRangeInt_congr
    intro k _
    have hDiv : (p : Int) * (((q * k) / p : Nat) : Int) + (((q * k) % p : Nat) : Int) =
        (q : Int) * (k : Int) := by
      have hNat := nat_div_add_mod_eq (q * k) p
      have hCast : ((p * ((q * k) / p) + (q * k) % p : Nat) : Int) = ((q * k : Nat) : Int) :=
        congrArg Nat.cast hNat
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hCast
      exact hCast
    have hRem : (((q * k) % p : Nat) : Int) =
        (q : Int) * (k : Int) - (p : Int) * (((q * k) / p : Nat) : Int) := by omega0
    rw [hRem]; ring1
  have hEq : (q : Int) * (q : Int) * sumRangeInt p (fun k => (k : Int) * (k : Int)) -
        2 * (p : Int) * (q : Int) * latB q p + (p : Int) * (p : Int) * latF2 q p =
      sumRangeInt p (fun k => (k : Int) * (k : Int)) := hExpand.symm.trans hSqSum
  have hS2 := six_mul_sumRangeInt_sq p
  set s2 : Int := sumRangeInt p (fun k => (k : Int) * (k : Int))
  have h6 : 6 * (p : Int) * (p : Int) * latF2 q p =
      12 * (p : Int) * (q : Int) * latB q p - ((q : Int) * (q : Int) - 1) * (6 * s2) := by
    have h0 : 6 * ((q : Int) * (q : Int) * s2 - 2 * (p : Int) * (q : Int) * latB q p +
        (p : Int) * (p : Int) * latF2 q p) = 6 * s2 := congrArg (6 * ·) hEq
    have h1 : 6 * ((q : Int) * (q : Int) * s2 - 2 * (p : Int) * (q : Int) * latB q p +
        (p : Int) * (p : Int) * latF2 q p) - 6 * s2 = 0 := by omega0
    have h2 : 6 * (p : Int) * (p : Int) * latF2 q p -
        (12 * (p : Int) * (q : Int) * latB q p - ((q : Int) * (q : Int) - 1) * (6 * s2)) =
      6 * ((q : Int) * (q : Int) * s2 - 2 * (p : Int) * (q : Int) * latB q p +
        (p : Int) * (p : Int) * latF2 q p) - 6 * s2 := by ring1
    omega0
  rw [h6, hS2]; ring1

/-- Symmetry of `GCD.Scalar.gcd q p = 1`. -/
private theorem gcd_comm_one {q p : Nat} (hCop : Scalar.gcd q p = 1) : Scalar.gcd p q = 1 := by
  have hSpec := Extended.compute_spec p q
  have hDvdP : (Extended.compute p q).gcd ∣ p := hSpec.2.1
  have hDvdQ : (Extended.compute p q).gcd ∣ q := hSpec.2.2
  have hDvd1 : (Extended.compute p q).gcd ∣ (Extended.compute q p).gcd :=
    Extended.commonDivisor_dvd_compute_gcd q p (Extended.compute p q).gcd hDvdQ hDvdP
  rw [← Scalar.gcd_eq_compute q p] at hDvd1
  rw [hCop] at hDvd1
  have hEq1 : (Extended.compute p q).gcd = 1 := nat_eq_one_of_dvd_one_clean hDvd1
  rw [Scalar.gcd_eq_compute]; exact hEq1

/-- Combined lattice identity:
`12 q B(q, p) + 12 p B(p, q) = 3 p (p - 1) (q - 1) (2 q - 1) + (q² - 1) (p - 1) (2 p - 1)`. -/
private theorem twelve_latB_sum {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (hCop : Scalar.gcd q p = 1) :
    12 * (q : Int) * latB q p + 12 * (p : Int) * latB p q =
      3 * (p : Int) * ((p : Int) - 1) * ((q : Int) - 1) * (2 * (q : Int) - 1) +
        ((q : Int) * (q : Int) - 1) * ((p : Int) - 1) * (2 * (p : Int) - 1) := by
  have hCop' : Scalar.gcd p q = 1 := gcd_comm_one hCop
  have hF1 := two_mul_latF1 hp hq hCop
  have hFub := two_mul_latB_fubini hq hp hCop'
  have hSq := six_sq_mul_latF2 hp hCop
  have hPNe : (p : Int) ≠ 0 := by omega0
  apply Arithmetic.eq_of_mul_eq_mul_left hPNe
  have hElim : 6 * (p : Int) * (p : Int) * latF2 q p =
      6 * (p : Int) * (p : Int) * (((p : Int) - 1) * ((q : Int) - 1) * (q : Int) - 2 * latB p q) -
        3 * (p : Int) * (p : Int) * (2 * latF1 q p) := by
    have hF2 : latF2 q p = ((p : Int) - 1) * ((q : Int) - 1) * (q : Int) - 2 * latB p q - latF1 q p := by
      omega0
    rw [hF2]; ring1
  rw [hF1] at hElim
  have hComb : 12 * (p : Int) * (q : Int) * latB q p -
        ((q : Int) * (q : Int) - 1) * (p : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1) =
      6 * (p : Int) * (p : Int) * (((p : Int) - 1) * ((q : Int) - 1) * (q : Int) - 2 * latB p q) -
        3 * (p : Int) * (p : Int) * (((p : Int) - 1) * ((q : Int) - 1)) :=
    hSq.symm.trans hElim
  have hDiff : (p : Int) * (12 * (q : Int) * latB q p + 12 * (p : Int) * latB p q) -
        (p : Int) * (3 * (p : Int) * ((p : Int) - 1) * ((q : Int) - 1) * (2 * (q : Int) - 1) +
          ((q : Int) * (q : Int) - 1) * ((p : Int) - 1) * (2 * (p : Int) - 1)) =
      (12 * (p : Int) * (q : Int) * latB q p -
          ((q : Int) * (q : Int) - 1) * (p : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1)) -
        (6 * (p : Int) * (p : Int) * (((p : Int) - 1) * ((q : Int) - 1) * (q : Int) - 2 * latB p q) -
          3 * (p : Int) * (p : Int) * (((p : Int) - 1) * ((q : Int) - 1))) := by ring1
  omega0

public section

/-- **Dedekind reciprocity law** (proved constructively over `ℤ` and `ℚ` via finite lattice
double sums, zero axioms): for coprime positive naturals `p, q`,
`12 p q (s(q, p) + s(p, q)) = p² + q² + 1 - 3 p q`. -/
theorem dedekindSum_reciprocity (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hCop : Scalar.gcd q p = 1) :
    (12 : Rational) * (p : Rational) * (q : Rational) *
        (dedekindSum (q : Int) p + dedekindSum (p : Int) q) =
      (p : Rational) * (p : Rational) + (q : Rational) * (q : Rational) + 1 -
        3 * (p : Rational) * (q : Rational) := by
  have hCop' : Scalar.gcd p q = 1 := gcd_comm_one hCop
  have hpR : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
  have hqR : (q : Rational) ≠ 0 := natCast_ne_zero_rat hq
  have hpqR : (p : Rational) * (q : Rational) ≠ 0 := mul_ne_zero_direct hpR hqR
  apply mul_left_cancel_of_nonzero hpqR
  have hLHS : (p : Rational) * (q : Rational) *
        ((12 : Rational) * (p : Rational) * (q : Rational) *
          (dedekindSum (q : Int) p + dedekindSum (p : Int) q)) =
      (3 : Rational) * (q : Rational) * (q : Rational) *
          ((4 : Rational) * (p : Rational) * (p : Rational) * dedekindSum (q : Int) p) +
        (3 : Rational) * (p : Rational) * (p : Rational) *
          ((4 : Rational) * (q : Rational) * (q : Rational) * dedekindSum (p : Int) q) := by
    ring1
  rw [hLHS, four_mul_sq_mul_dedekindSum (q : Int) p, four_mul_sq_mul_dedekindSum (p : Int) q]
  have hIntEq :
      3 * (q : Int) * (q : Int) * dedekindSum4p2 (q : Int) p +
        3 * (p : Int) * (p : Int) * dedekindSum4p2 (p : Int) q =
      (p : Int) * (q : Int) *
        ((p : Int) * (p : Int) + (q : Int) * (q : Int) + 1 - 3 * (p : Int) * (q : Int)) := by
    have h1 := three_mul_dedekindSum4p2_eq hp hCop
    have h2 := three_mul_dedekindSum4p2_eq hq hCop'
    have hB := twelve_latB_sum hp hq hCop
    have hStep1 : 3 * (q : Int) * (q : Int) * dedekindSum4p2 (q : Int) p =
        (q : Int) * (q : Int) * (3 * dedekindSum4p2 (q : Int) p) := by ring1
    have hStep2 : 3 * (p : Int) * (p : Int) * dedekindSum4p2 (p : Int) q =
        (p : Int) * (p : Int) * (3 * dedekindSum4p2 (p : Int) q) := by ring1
    rw [hStep1, hStep2, h1, h2]
    have hFactor :
        (q : Int) * (q : Int) * ((p : Int) *
            (2 * (q : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1) -
              12 * latB q p - 3 * (p : Int) * ((p : Int) - 1))) +
          (p : Int) * (p : Int) * ((q : Int) *
            (2 * (p : Int) * ((q : Int) - 1) * (2 * (q : Int) - 1) -
              12 * latB p q - 3 * (q : Int) * ((q : Int) - 1))) =
        (p : Int) * (q : Int) * (2 * (q : Int) * (q : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1) +
          2 * (p : Int) * (p : Int) * ((q : Int) - 1) * (2 * (q : Int) - 1) -
          3 * (p : Int) * (q : Int) * ((p : Int) + (q : Int) - 2) -
          (12 * (q : Int) * latB q p + 12 * (p : Int) * latB p q)) := by ring1
    rw [hFactor, hB]; ring1
  have hRatCast :
      ((3 * (q : Int) * (q : Int) * dedekindSum4p2 (q : Int) p +
          3 * (p : Int) * (p : Int) * dedekindSum4p2 (p : Int) q : Int) : Rational) =
      (((p : Int) * (q : Int) *
          ((p : Int) * (p : Int) + (q : Int) * (q : Int) + 1 - 3 * (p : Int) * (q : Int)) : Int) :
        Rational) :=
    congrArg (fun x : Int => (x : Rational)) hIntEq
  have hCastL :
      ((3 * (q : Int) * (q : Int) * dedekindSum4p2 (q : Int) p +
          3 * (p : Int) * (p : Int) * dedekindSum4p2 (p : Int) q : Int) : Rational) =
      (3 : Rational) * (q : Rational) * (q : Rational) * (dedekindSum4p2 (q : Int) p : Rational) +
        (3 : Rational) * (p : Rational) * (p : Rational) * (dedekindSum4p2 (p : Int) q : Rational) := by
    rw [intCast_add_direct, intCast_mul_direct, intCast_mul_direct, intCast_mul_direct,
        intCast_mul_direct, intCast_mul_direct, intCast_mul_direct,
        ← natCast_eq_intCast_rat p, ← natCast_eq_intCast_rat q]
    rfl
  have hCastR :
      (((p : Int) * (q : Int) *
          ((p : Int) * (p : Int) + (q : Int) * (q : Int) + 1 - 3 * (p : Int) * (q : Int)) : Int) :
        Rational) =
      (p : Rational) * (q : Rational) *
        ((p : Rational) * (p : Rational) + (q : Rational) * (q : Rational) + 1 -
          3 * (p : Rational) * (q : Rational)) := by
    rw [intCast_mul_direct, intCast_mul_direct, intCast_sub_direct, intCast_add_direct,
        intCast_add_direct, intCast_mul_direct, intCast_mul_direct, intCast_mul_direct,
        intCast_mul_direct, ← natCast_eq_intCast_rat p, ← natCast_eq_intCast_rat q]
    rfl
  rw [← hCastL, ← hCastR]; exact hRatCast

/-- Closed form for `q = 1`: `12 p · s(1, p) = (p - 1)(p - 2)` for every `p > 0`. -/
theorem dedekindSum_one_num (p : Nat) (hp : 0 < p) :
    (12 : Rational) * (p : Rational) * dedekindSum 1 p =
      ((p : Rational) - 1) * ((p : Rational) - 2) := by
  have hCop : Scalar.gcd 1 p = 1 := by
    have hSpec := Extended.compute_spec 1 p
    have hDvd : (Extended.compute 1 p).gcd ∣ 1 := hSpec.2.1
    rw [Scalar.gcd_eq_compute]
    exact nat_eq_one_of_dvd_one_clean hDvd
  have hRec := dedekindSum_reciprocity p 1 hp (by decide : 0 < 1) hCop
  rw [dedekindSum_one] at hRec
  have h1Int : ((1 : Nat) : Int) = (1 : Int) := rfl
  rw [h1Int] at hRec
  have hL : (12 : Rational) * (p : Rational) * dedekindSum 1 p =
      (12 : Rational) * (p : Rational) * (1 : Nat) * (dedekindSum 1 p + 0) := by
    change (12 : Rational) * (p : Rational) * dedekindSum 1 p =
      (12 : Rational) * (p : Rational) * 1 * (dedekindSum 1 p + 0)
    ring1
  rw [hL, hRec]
  change (p : Rational) * (p : Rational) + 1 * 1 + 1 - 3 * (p : Rational) * 1 =
    ((p : Rational) - 1) * ((p : Rational) - 2)
  ring1

end

/-! ## Homogeneity, non-coprime reciprocity, and denominator bound -/

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a' =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero 0 hb)
      | succ b' => rw [Nat.mul_succ]; omega0

private theorem nat_succ_mul (m p : Nat) : (m + 1) * p = m * p + p := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm]

private theorem nat_lt_of_int_lt {r p : Nat} (h : (r : Int) < (p : Int)) : r < p := by
  omega0

private theorem nat_mul_lt_cast {d r p : Nat} (hd : 0 < d) (hr : r < p) :
    ((d * r : Nat) : Int) < ((d * p : Nat) : Int) := by
  have hLe : r + 1 ≤ p := by omega0
  have hNat : d * (r + 1) ≤ d * p := Nat.mul_le_mul_left d hLe
  rw [Nat.mul_succ] at hNat
  omega0

private theorem int_emod_mul_left (a : Int) {d p : Nat} (hd : 0 < d) (hp : 0 < p) :
    Int.emod ((d : Int) * a) ((d * p : Nat) : Int) = (d : Int) * Int.emod a (p : Int) := by
  have hdp : 0 < d * p := nat_mul_pos hd hp
  have hGe := int_emod_nonneg_pos a hp
  have hLt := int_emod_lt_pos a hp
  have hDiv := int_ediv_add_emod_pos a hp
  let r : Nat := (Int.emod a (p : Int)).toNat
  have hrCast : (r : Int) = Int.emod a (p : Int) := int_toNat_cast_of_nonneg hGe
  have hrLt : r < p := nat_lt_of_int_lt (hrCast.symm ▸ hLt)
  have hMulNonneg : 0 ≤ (d : Int) * Int.emod a (p : Int) := by
    rw [← hrCast, ← Int.natCast_mul]
    exact Int.natCast_nonneg (d * r)
  have hMulLt : (d : Int) * Int.emod a (p : Int) < ((d * p : Nat) : Int) := by
    rw [← hrCast, ← Int.natCast_mul]
    exact nat_mul_lt_cast hd hrLt
  refine int_emod_unique ((d : Int) * a) (a / (p : Int)) ((d : Int) * Int.emod a (p : Int)) hdp
    hMulNonneg hMulLt ?_
  rw [Int.natCast_mul]
  calc
    (d : Int) * a = (d : Int) * ((p : Int) * (a / (p : Int)) + Int.emod a (p : Int)) := by
      rw [hDiv]
    _ = (d : Int) * (p : Int) * (a / (p : Int)) + (d : Int) * Int.emod a (p : Int) := by ring1

private theorem sawInt_mul_left (a : Int) {d p : Nat} (hd : 0 < d) (hp : 0 < p) :
    sawInt ((d : Int) * a) (d * p) = (d : Int) * sawInt a p := by
  have hdpPos : 0 < d * p := nat_mul_pos hd hp
  have hdpNe : d * p ≠ 0 := by omega0
  have hpNe : p ≠ 0 := by omega0
  unfold sawInt
  rw [ite_eq_right hdpNe, ite_eq_right hpNe, int_emod_mul_left a hd hp]
  cases decEq (Int.emod a (p : Int)) 0 with
  | isTrue hr0 =>
      rw [hr0]
      have hMul0 : (d : Int) * 0 = 0 := by ring1
      rw [hMul0, ite_eq_left rfl, ite_eq_left rfl]; ring1
  | isFalse hrNe =>
      have hdNe : (d : Int) ≠ 0 := by omega0
      have hMulNe : (d : Int) * Int.emod a (p : Int) ≠ 0 := fun h =>
        hrNe (Arithmetic.eq_of_mul_eq_mul_left hdNe (h.trans (Int.mul_zero (d : Int)).symm))
      rw [ite_eq_right hMulNe, ite_eq_right hrNe, Int.natCast_mul]; ring1

private theorem sumRangeInt_add_range (a b : Nat) (f : Nat → Int) :
    sumRangeInt (a + b) f = sumRangeInt a f + sumRangeInt b (fun r => f (a + r)) := by
  induction b with
  | zero =>
      rw [Nat.add_zero]
      change sumRangeInt a f = sumRangeInt a f + 0
      ring1
  | succ m ih =>
      have hAssoc : a + (m + 1) = (a + m) + 1 := Nat.add_assoc a m 1
      rw [hAssoc]
      change sumRangeInt (a + m) f + f (a + m) =
        sumRangeInt a f + (sumRangeInt m (fun r => f (a + r)) + f (a + m))
      rw [ih]; ring1

private theorem sumRangeInt_mul_range (d p : Nat) (f : Nat → Int) :
    sumRangeInt (d * p) f = sumRangeInt d (fun j => sumRangeInt p (fun r => f (j * p + r))) := by
  induction d with
  | zero =>
      rw [Nat.zero_mul]; rfl
  | succ m ih =>
      rw [nat_succ_mul m p, sumRangeInt_add_range (m * p) p f, ih]
      rfl

/-- Constructive integer Raabe identity for the scaled sawtooth function:
`∑_{j=0}^{d-1} sawInt (j p + r) (d p) = d · sawInt r p` for `d, p > 0` and `r < p`. -/
private theorem sumRangeInt_sawInt_raabe (d p r : Nat) (hd : 0 < d) (hp : 0 < p) (hr : r < p) :
    sumRangeInt d (fun j => sawInt (((j * p + r : Nat) : Int)) (d * p)) =
      (d : Int) * sawInt (r : Int) p := by
  have hdpPos : 0 < d * p := nat_mul_pos hd hp
  have hdpNe : d * p ≠ 0 := by omega0
  have hpNe : p ≠ 0 := by omega0
  have hTermLt : ∀ j < d, j * p + r < d * p := by
    intro j hj
    have hLe : j + 1 ≤ d := by omega0
    have hMul := Nat.mul_le_mul_right p hLe
    rw [nat_succ_mul j p] at hMul
    omega0
  cases decEq r 0 with
  | isTrue hr0 =>
      subst hr0
      have hSaw0 : sawInt ((0 : Nat) : Int) p = 0 := by
        unfold sawInt
        rw [ite_eq_right hpNe]
        have hMod0 : Int.emod ((0 : Nat) : Int) (p : Int) = 0 :=
          int_emod_eq_of_lt_pos 0 hp (by omega0) (by omega0)
        rw [ite_eq_left hMod0]
      rw [hSaw0, Int.mul_zero]
      have hRew : sumRangeInt d (fun j => sawInt (((j * p + 0 : Nat) : Int)) (d * p)) =
          sumRangeInt d (fun j =>
            if j = 0 then (0 : Int)
            else 2 * (j : Int) * (p : Int) - (d : Int) * (p : Int)) := by
        apply sumRangeInt_congr
        intro j hj
        have hLt := hTermLt j hj
        have hMod : Int.emod (((j * p + 0 : Nat) : Int)) ((d * p : Nat) : Int) =
            ((j * p + 0 : Nat) : Int) :=
          int_emod_eq_of_lt_pos _ hdpPos (Int.natCast_nonneg _) (by omega0)
        unfold sawInt
        rw [ite_eq_right hdpNe, hMod]
        cases decEq j 0 with
        | isTrue hj0 =>
            subst hj0
            have h0 : ((0 * p + 0 : Nat) : Int) = 0 := by rw [Nat.zero_mul]; rfl
            rw [h0, ite_eq_left rfl, ite_eq_left rfl]
        | isFalse hjNe =>
            have hPos : 0 < j * p + 0 := by
              have h1 : 0 < j * p := nat_mul_pos (by omega0) hp
              omega0
            have hNe : ((j * p + 0 : Nat) : Int) ≠ 0 := by omega0
            rw [ite_eq_right hNe, ite_eq_right hjNe]
            rw [Nat.add_zero, Int.natCast_mul, Int.natCast_mul]; ring1
      rw [hRew]
      have hUpd := sumRangeInt_update d 0 hd
        (fun j => 2 * (j : Int) * (p : Int) - (d : Int) * (p : Int)) 0
      rw [hUpd, sumRangeInt_sub, sumRangeInt_const]
      have hLin : sumRangeInt d (fun j => 2 * (j : Int) * (p : Int)) =
          (p : Int) * (2 * sumRangeInt d (fun j => (j : Int))) := by
        rw [← sumRangeInt_mul_left (2 : Int), ← sumRangeInt_mul_left (p : Int)]
        apply sumRangeInt_congr; intro j _; ring1
      rw [hLin, two_mul_sumRangeInt_id d]; ring1
  | isFalse hrNe =>
      have hrPos : 0 < r := by omega0
      have hSawR : sawInt (r : Int) p = 2 * (r : Int) - (p : Int) := by
        unfold sawInt
        rw [ite_eq_right hpNe]
        have hMod : Int.emod (r : Int) (p : Int) = (r : Int) :=
          int_emod_eq_of_lt_pos (r : Int) hp (by omega0) (by omega0)
        have hNe : (r : Int) ≠ 0 := by omega0
        rw [hMod, ite_eq_right hNe]
      rw [hSawR]
      have hRew : sumRangeInt d (fun j => sawInt (((j * p + r : Nat) : Int)) (d * p)) =
          sumRangeInt d (fun j =>
            2 * (j : Int) * (p : Int) + (2 * (r : Int) - (d : Int) * (p : Int))) := by
        apply sumRangeInt_congr
        intro j hj
        have hLt := hTermLt j hj
        have hMod : Int.emod (((j * p + r : Nat) : Int)) ((d * p : Nat) : Int) =
            ((j * p + r : Nat) : Int) :=
          int_emod_eq_of_lt_pos _ hdpPos (Int.natCast_nonneg _) (by omega0)
        have hNe : ((j * p + r : Nat) : Int) ≠ 0 := by omega0
        unfold sawInt
        rw [ite_eq_right hdpNe, hMod, ite_eq_right hNe,
            Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
        ring1
      rw [hRew, sumRangeInt_add, sumRangeInt_const]
      have hLin : sumRangeInt d (fun j => 2 * (j : Int) * (p : Int)) =
          (p : Int) * (2 * sumRangeInt d (fun j => (j : Int))) := by
        rw [← sumRangeInt_mul_left (2 : Int), ← sumRangeInt_mul_left (p : Int)]
        apply sumRangeInt_congr; intro j _; ring1
      rw [hLin, two_mul_sumRangeInt_id d]; ring1

private theorem gcd_quotients_spec {a b : Nat} (hb : 0 < b) :
    let g := Scalar.gcd a b
    0 < g ∧ g * (a / g) = a ∧ g * (b / g) = b ∧ 0 < b / g ∧ Scalar.gcd (a / g) (b / g) = 1 := by
  dsimp only
  set g : Nat := Scalar.gcd a b
  have hSpec := Extended.compute_spec a b
  have hgEq : (Extended.compute a b).gcd = g := (Scalar.gcd_eq_compute a b).symm
  have hDvdA : g ∣ a := by rw [← hgEq]; exact hSpec.2.1
  have hDvdB : g ∣ b := by rw [← hgEq]; exact hSpec.2.2
  have hgPos : 0 < g := by
    cases decEq g 0 with
    | isTrue hg0 =>
        rcases hDvdB with ⟨k, hk⟩
        rw [hg0, Nat.zero_mul] at hk
        omega0
    | isFalse hgNe => omega0
  have hMulA : g * (a / g) = a := by
    rcases hDvdA with ⟨k, hk⟩
    have hMod : a % g = 0 := by
      rw [hk, nat_mul_mod_right_pos k hgPos]
    have hDiv := nat_div_add_mod_eq a g
    rw [hMod, Nat.add_zero] at hDiv
    exact hDiv
  have hMulB : g * (b / g) = b := by
    rcases hDvdB with ⟨k, hk⟩
    have hMod : b % g = 0 := by
      rw [hk, nat_mul_mod_right_pos k hgPos]
    have hDiv := nat_div_add_mod_eq b g
    rw [hMod, Nat.add_zero] at hDiv
    exact hDiv
  have hb'Pos : 0 < b / g := by
    cases h : b / g with
    | zero => rw [h, Nat.mul_zero] at hMulB; omega0
    | succ m => exact Nat.succ_pos m
  have hCop : Scalar.gcd (a / g) (b / g) = 1 := by
    set d : Nat := (Extended.compute (a / g) (b / g)).gcd
    have hdSpec := Extended.compute_spec (a / g) (b / g)
    have hdA : d ∣ a / g := hdSpec.2.1
    have hdB : d ∣ b / g := hdSpec.2.2
    have hgdA : g * d ∣ a := by
      rcases hdA with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [Nat.mul_assoc, ← hk, hMulA]
    have hgdB : g * d ∣ b := by
      rcases hdB with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [Nat.mul_assoc, ← hk, hMulB]
    have hgdDvdG : g * d ∣ g := by
      conv_rhs => rw [← hgEq]
      exact Extended.commonDivisor_dvd_compute_gcd a b (g * d) hgdA hgdB
    have hdDvd1 : d ∣ 1 := by
      rcases hgdDvdG with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hMul : g * (d * k) = g * 1 := by
        rw [← Nat.mul_assoc, ← hk, Nat.mul_one]
      exact (Nat.eq_of_mul_eq_mul_left hgPos hMul).symm
    have hd1 : d = 1 := nat_eq_one_of_dvd_one_clean hdDvd1
    rw [Scalar.gcd_eq_compute]; exact hd1
  exact ⟨hgPos, hMulA, hMulB, hb'Pos, hCop⟩

public section

/-- **Dedekind homogeneity**: cancelling a common positive factor `d > 0` leaves the Dedekind
sum unchanged: `s(d · q, d · p) = s(q, p)`. -/
theorem dedekindSum_mul_cancel (q : Int) (p d : Nat) (hd : 0 < d) :
    dedekindSum ((d : Int) * q) (d * p) = dedekindSum q p := by
  cases decEq p 0 with
  | isTrue hp0 => subst hp0; rw [Nat.mul_zero]; rfl
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      have hdp : 0 < d * p := nat_mul_pos hd hp
      have h4dp2 : (4 : Rational) * ((d * p : Nat) : Rational) * ((d * p : Nat) : Rational) ≠ 0 := by
        have hdpR : ((d * p : Nat) : Rational) ≠ 0 := natCast_ne_zero_rat hdp
        have h4 : (4 : Rational) ≠ 0 := by decide
        exact mul_ne_zero_direct (mul_ne_zero_direct h4 hdpR) hdpR
      apply mul_left_cancel_of_nonzero h4dp2
      rw [four_mul_sq_mul_dedekindSum ((d : Int) * q) (d * p)]
      have hRHS :
          (4 : Rational) * ((d * p : Nat) : Rational) * ((d * p : Nat) : Rational) *
              dedekindSum q p =
          (((d : Int) * (d : Int) * dedekindSum4p2 q p : Int) : Rational) := by
        have hCastDP : ((d * p : Nat) : Rational) = (d : Rational) * (p : Rational) := by
          rw [natCast_eq_intCast_rat, Int.natCast_mul, intCast_mul_direct,
              ← natCast_eq_intCast_rat, ← natCast_eq_intCast_rat]
        rw [hCastDP]
        have hRearr : (4 : Rational) * ((d : Rational) * (p : Rational)) *
              ((d : Rational) * (p : Rational)) * dedekindSum q p =
            (d : Rational) * (d : Rational) *
              ((4 : Rational) * (p : Rational) * (p : Rational) * dedekindSum q p) := by ring1
        rw [hRearr, four_mul_sq_mul_dedekindSum q p,
            intCast_mul_direct, intCast_mul_direct, ← natCast_eq_intCast_rat d]
      rw [hRHS]
      congr 1
      unfold dedekindSum4p2
      rw [sumRangeInt_mul_range d p, sumRangeInt_fubini d p, ← sumRangeInt_mul_left ((d : Int) * (d : Int))]
      apply sumRangeInt_congr
      intro r hr
      have hInner :
          sumRangeInt d (fun j =>
            sawInt (((j * p + r : Nat) : Int)) (d * p) *
              sawInt ((d : Int) * q * ((j * p + r : Nat) : Int)) (d * p)) =
          ((d : Int) * sawInt (q * (r : Int)) p) *
            sumRangeInt d (fun j => sawInt (((j * p + r : Nat) : Int)) (d * p)) := by
        rw [← sumRangeInt_mul_left]
        apply sumRangeInt_congr
        intro j _
        have hArg : (d : Int) * q * ((j * p + r : Nat) : Int) =
            (d : Int) * (q * ((j * p + r : Nat) : Int)) := by ring1
        rw [hArg, sawInt_mul_left _ hd hp]
        have hMod : Int.emod (q * ((j * p + r : Nat) : Int)) (p : Int) =
            Int.emod (q * (r : Int)) (p : Int) := by
          have hSplit : q * ((j * p + r : Nat) : Int) =
              q * (r : Int) + (q * (j : Int)) * (p : Int) := by
            rw [Int.natCast_add, Int.natCast_mul]; ring1
          rw [hSplit]
          exact int_add_mul_emod_pos (q * (r : Int)) (q * (j : Int)) hp
        rw [sawInt_mod _ _ p hMod]; ring1
      rw [hInner, sumRangeInt_sawInt_raabe d p r hd hp hr]; ring1

/-- **Generalized (non-coprime) Dedekind reciprocity law**: for ALL positive naturals `p, q > 0`
with `g = gcd(q, p)`, `12 p q (s(q, p) + s(p, q)) = p² + q² + g² - 3 p q`. -/
theorem dedekindSum_reciprocity_general (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    (12 : Rational) * (p : Rational) * (q : Rational) *
        (dedekindSum (q : Int) p + dedekindSum (p : Int) q) =
      (p : Rational) * (p : Rational) + (q : Rational) * (q : Rational) +
        (Scalar.gcd q p : Rational) * (Scalar.gcd q p : Rational) -
        3 * (p : Rational) * (q : Rational) := by
  have ⟨hgPos, hMulQ, hMulP, hp'Pos, hCop'⟩ := gcd_quotients_spec (a := q) (b := p) hp
  set g : Nat := Scalar.gcd q p
  set q' : Nat := q / g
  set p' : Nat := p / g
  have hq'Pos : 0 < q' := by
    cases h : q' with
    | zero => rw [h, Nat.mul_zero] at hMulQ; omega0
    | succ m => exact Nat.succ_pos m
  have hS1 : dedekindSum (q : Int) p = dedekindSum (q' : Int) p' := by
    conv_lhs => rw [← hMulQ, ← hMulP, Int.natCast_mul]
    exact dedekindSum_mul_cancel (q' : Int) p' g hgPos
  have hS2 : dedekindSum (p : Int) q = dedekindSum (p' : Int) q' := by
    conv_lhs => rw [← hMulP, ← hMulQ, Int.natCast_mul]
    exact dedekindSum_mul_cancel (p' : Int) q' g hgPos
  have hRec := dedekindSum_reciprocity p' q' hp'Pos hq'Pos hCop'
  have hpCast : (p : Rational) = (g : Rational) * (p' : Rational) := by
    conv_lhs => rw [← hMulP]
    rw [natCast_eq_intCast_rat, Int.natCast_mul, intCast_mul_direct,
        ← natCast_eq_intCast_rat, ← natCast_eq_intCast_rat]
  have hqCast : (q : Rational) = (g : Rational) * (q' : Rational) := by
    conv_lhs => rw [← hMulQ]
    rw [natCast_eq_intCast_rat, Int.natCast_mul, intCast_mul_direct,
        ← natCast_eq_intCast_rat, ← natCast_eq_intCast_rat]
  rw [hS1, hS2, hpCast, hqCast]
  have hFactorL :
      (12 : Rational) * ((g : Rational) * (p' : Rational)) *
          ((g : Rational) * (q' : Rational)) *
          (dedekindSum (q' : Int) p' + dedekindSum (p' : Int) q') =
      (g : Rational) * (g : Rational) *
        ((12 : Rational) * (p' : Rational) * (q' : Rational) *
          (dedekindSum (q' : Int) p' + dedekindSum (p' : Int) q')) := by ring1
  rw [hFactorL, hRec]; ring1

/-- **Denominator bound** (Rademacher–Grosswald): for every `q : ℤ` and `p : ℕ`, `6 p · s(q, p)`
is an exact integer. -/
theorem six_mul_p_mul_dedekindSum_isInt (q : Int) (p : Nat) :
    ∃ n : Int, (6 : Rational) * (p : Rational) * dedekindSum q p = (n : Rational) := by
  cases decEq p 0 with
  | isTrue hp0 =>
      subst hp0
      refine ⟨0, ?_⟩
      change (6 : Rational) * 0 * 0 = 0
      ring1
  | isFalse hpNe =>
      have hp : 0 < p := by omega0
      set r : Nat := (Int.emod q (p : Int)).toNat
      have hrCast : (r : Int) = Int.emod q (p : Int) :=
        int_toNat_cast_of_nonneg (int_emod_nonneg_pos q hp)
      have ⟨hgPos, hMulR, hMulP, hp'Pos, hCop'⟩ := gcd_quotients_spec (a := r) (b := p) hp
      set g : Nat := Scalar.gcd r p
      set r' : Nat := r / g
      set p' : Nat := p / g
      have hSEq : dedekindSum q p = dedekindSum (r' : Int) p' := by
        rw [← dedekindSum_emod q p, ← hrCast]
        conv_lhs => rw [← hMulR, ← hMulP, Int.natCast_mul]
        exact dedekindSum_mul_cancel (r' : Int) p' g hgPos
      have h3 := three_mul_dedekindSum4p2_eq hp'Pos hCop'
      have hEven : ∃ t : Int, (p' : Int) * ((p' : Int) - 1) = 2 * t := by
        have hMod : (p' : Int) % 2 = 0 ∨ (p' : Int) % 2 = 1 := by omega0
        rcases hMod with h0 | h1
        · refine ⟨((p' : Int) / 2) * ((p' : Int) - 1), ?_⟩
          have hDiv : (p' : Int) = 2 * ((p' : Int) / 2) := by omega0
          conv_lhs => lhs; rw [hDiv]
          ring1
        · refine ⟨(p' : Int) * (((p' : Int) - 1) / 2), ?_⟩
          have hDiv : (p' : Int) - 1 = 2 * (((p' : Int) - 1) / 2) := by omega0
          conv_lhs => rhs; rw [hDiv]
          ring1
      rcases hEven with ⟨t, ht⟩
      set m : Int := (r' : Int) * ((p' : Int) - 1) * (2 * (p' : Int) - 1) -
        6 * latB r' p' - 3 * t
      have h3Factor : 3 * dedekindSum4p2 (r' : Int) p' = 2 * (p' : Int) * m := by
        rw [h3]
        have hSub : 3 * (p' : Int) * ((p' : Int) - 1) = 3 * (2 * t) := by
          have hAssoc : 3 * (p' : Int) * ((p' : Int) - 1) = 3 * ((p' : Int) * ((p' : Int) - 1)) := by
            ring1
          rw [hAssoc, ht]
        rw [hSub]; dsimp only [m]; ring1
      have hCopRat : (6 : Rational) * (p' : Rational) * dedekindSum (r' : Int) p' = (m : Rational) := by
        have h2p' : (2 : Rational) * (p' : Rational) ≠ 0 := by
          have hp'R : (p' : Rational) ≠ 0 := natCast_ne_zero_rat hp'Pos
          have h2 : (2 : Rational) ≠ 0 := by decide
          exact mul_ne_zero_direct h2 hp'R
        apply mul_left_cancel_of_nonzero h2p'
        have hL : (2 : Rational) * (p' : Rational) *
              ((6 : Rational) * (p' : Rational) * dedekindSum (r' : Int) p') =
            (3 : Rational) *
              ((4 : Rational) * (p' : Rational) * (p' : Rational) * dedekindSum (r' : Int) p') := by
          ring1
        rw [hL, four_mul_sq_mul_dedekindSum (r' : Int) p']
        have hCast :
            ((3 * dedekindSum4p2 (r' : Int) p' : Int) : Rational) =
              ((2 * (p' : Int) * m : Int) : Rational) := congrArg (fun x : Int => (x : Rational)) h3Factor
        rw [intCast_mul_direct, intCast_mul_direct, intCast_mul_direct,
            ← natCast_eq_intCast_rat p'] at hCast
        exact hCast
      have hpCast : (p : Rational) = (g : Rational) * (p' : Rational) := by
        conv_lhs => rw [← hMulP]
        rw [natCast_eq_intCast_rat, Int.natCast_mul, intCast_mul_direct,
            ← natCast_eq_intCast_rat, ← natCast_eq_intCast_rat]
      refine ⟨(g : Int) * m, ?_⟩
      rw [hSEq, hpCast]
      have hRearr : (6 : Rational) * ((g : Rational) * (p' : Rational)) * dedekindSum (r' : Int) p' =
          (g : Rational) * ((6 : Rational) * (p' : Rational) * dedekindSum (r' : Int) p') := by
        ring1
      rw [hRearr, hCopRat, intCast_mul_direct, ← natCast_eq_intCast_rat g]

end

/-! ## Fast Euclidean evaluation correctness -/

private theorem gcd_mod_step {q p : Nat} (hCop : Scalar.gcd q p = 1) :
    Scalar.gcd (q % p) p = 1 := by
  have hSpec := Extended.compute_spec (q % p) p
  have hDvd1 : (Extended.compute (q % p) p).gcd ∣ q % p := hSpec.2.1
  have hDvd2 : (Extended.compute (q % p) p).gcd ∣ p := hSpec.2.2
  have hDvdQ : (Extended.compute (q % p) p).gcd ∣ q := by
    rcases hDvd1 with ⟨a, ha⟩
    rcases hDvd2 with ⟨b, hb⟩
    refine ⟨b * (q / p) + a, ?_⟩
    have hDiv := nat_div_add_mod_eq q p
    have h1 : p * (q / p) + q % p =
        (Extended.compute (q % p) p).gcd * (b * (q / p) + a) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← hb, ← ha]
    omega0
  have hDvdG : (Extended.compute (q % p) p).gcd ∣ (Extended.compute q p).gcd :=
    Extended.commonDivisor_dvd_compute_gcd q p (Extended.compute (q % p) p).gcd hDvdQ hDvd2
  rw [← Scalar.gcd_eq_compute q p] at hDvdG
  rw [hCop] at hDvdG
  have hEq1 : (Extended.compute (q % p) p).gcd = 1 := nat_eq_one_of_dvd_one_clean hDvdG
  rw [Scalar.gcd_eq_compute]; exact hEq1

private theorem dedekindSumFastAux_eq (fuel : Nat) :
    ∀ (q p : Nat), p < fuel → 0 < p → Scalar.gcd q p = 1 →
      dedekindSumFastAux fuel q p = dedekindSum (q : Int) p := by
  induction fuel with
  | zero => intro q p hpLt; exact False.elim (Nat.not_lt_zero p hpLt)
  | succ f ih =>
      intro q p hpLt hp hCop
      change (if p ≤ 1 then (0 : Rational)
        else
          let r := q % p
          if r = 0 then (0 : Rational)
          else
            let pR : Rational := (p : Rational)
            let rR : Rational := (r : Rational)
            (pR * pR + rR * rR + 1 - 3 * pR * rR) / (12 * pR * rR) -
              dedekindSumFastAux f (p % r) r) = dedekindSum (q : Int) p
      cases Nat.decLe p 1 with
      | isTrue hp1 =>
          rw [ite_eq_left hp1]
          have hpEq1 : p = 1 := by omega0
          subst hpEq1
          exact (dedekindSum_one (q : Int)).symm
      | isFalse hpGt1 =>
          rw [ite_eq_right hpGt1]
          set r : Nat := q % p
          have hCopR : Scalar.gcd r p = 1 := gcd_mod_step hCop
          have hrNe : r ≠ 0 := by
            intro hr0
            rw [hr0] at hCopR
            have hZeroGcd : Scalar.gcd 0 p = p := by
              rw [Scalar.gcd_eq_compute]
              exact Extended.compute_gcd_zero_left p
            rw [hZeroGcd] at hCopR
            omega0
          have hrPos : 0 < r := by omega0
          have hrLt : r < p := nat_mod_lt_pos q hp
          have hrFuel : r < f := by omega0
          rw [ite_eq_right hrNe]
          have hCopPR : Scalar.gcd p r = 1 := gcd_comm_one hCopR
          have hCopMod : Scalar.gcd (p % r) r = 1 := gcd_mod_step hCopPR
          rw [ih (p % r) r hrFuel hrPos hCopMod]
          have hModPR : dedekindSum ((p % r : Nat) : Int) r = dedekindSum (p : Int) r := by
            rw [← int_natCast_emod_pos p hrPos]
            exact dedekindSum_emod (p : Int) r
          have hModQP : dedekindSum (r : Int) p = dedekindSum (q : Int) p := by
            dsimp only [r]
            rw [← int_natCast_emod_pos q hp]
            exact dedekindSum_emod (q : Int) p
          rw [hModPR, ← hModQP]
          have hRec := dedekindSum_reciprocity p r hp hrPos hCopR
          have h12 : (12 : Rational) * (p : Rational) * (r : Rational) ≠ 0 := by
            have hpR : (p : Rational) ≠ 0 := natCast_ne_zero_rat hp
            have hrR : (r : Rational) ≠ 0 := natCast_ne_zero_rat hrPos
            have h12Ne : (12 : Rational) ≠ 0 := by decide
            exact mul_ne_zero_direct (mul_ne_zero_direct h12Ne hpR) hrR
          apply mul_left_cancel_of_nonzero h12
          have hStep :
              (12 : Rational) * (p : Rational) * (r : Rational) *
                  (((p : Rational) * (p : Rational) + (r : Rational) * (r : Rational) + 1 -
                      3 * (p : Rational) * (r : Rational)) /
                    (12 * (p : Rational) * (r : Rational)) - dedekindSum (p : Int) r) =
              ((p : Rational) * (p : Rational) + (r : Rational) * (r : Rational) + 1 -
                  3 * (p : Rational) * (r : Rational)) /
                (12 * (p : Rational) * (r : Rational)) *
                (12 * (p : Rational) * (r : Rational)) -
                (12 : Rational) * (p : Rational) * (r : Rational) * dedekindSum (p : Int) r := by
            ring1
          rw [hStep, div_mul_cancel_of_ne _ _ h12, ← hRec]
          ring1

public section

/-- Unconditional correctness of fast Euclidean evaluation: `dedekindSumFast q p = dedekindSum q p`
for every `q : ℤ` and `p : ℕ` (including `p = 0`, `p = 1`, and non-coprime `(q, p)`). -/
theorem dedekindSumFast_eq (q : Int) (p : Nat) :
    dedekindSumFast q p = dedekindSum q p := by
  unfold dedekindSumFast
  cases Nat.decLe p 1 with
  | isTrue hp1 =>
      rw [ite_eq_left hp1]
      cases p with
      | zero => exact (dedekindSum_zero_den q).symm
      | succ m =>
          have hm0 : m = 0 := by omega0
          subst hm0
          exact (dedekindSum_one q).symm
  | isFalse hpGt1 =>
      rw [ite_eq_right hpGt1]
      have hp : 0 < p := by omega0
      set r : Nat := (Int.emod q (p : Int)).toNat
      have ⟨hgPos, hMulR, hMulP, hp'Pos, hCop'⟩ := gcd_quotients_spec (a := r) (b := p) hp
      set g : Nat := Scalar.gcd r p
      rw [dedekindSumFastAux_eq (p / g + 1) (r / g) (p / g) (Nat.lt_succ_self _) hp'Pos hCop']
      have hCancel := dedekindSum_mul_cancel ((r / g : Nat) : Int) (p / g) g hgPos
      rw [← hCancel, ← Int.natCast_mul, hMulR, hMulP,
          int_toNat_cast_of_nonneg (int_emod_nonneg_pos q hp)]
      exact dedekindSum_emod q p

end

end Purelib.NumberTheory.DedekindSum
