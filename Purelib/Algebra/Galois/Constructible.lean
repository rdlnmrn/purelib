module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.Correspondence
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Modular.PrimeField
import Purelib.Data.Nat.Coprime.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Vector.Basic
import Purelib.NumberTheory.Prime.Factor
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Straightedge-and-compass constructibility: Wantzel impossibilities and Gauss–Wantzel

Defines quadratic field towers `QuadraticFieldTower` and proves Wantzel's degree
theorem (`dM = 2 ^ k`), yielding constructive impossibility theorems for doubling
the cube (`X^3 - 2`), trisecting `60°` (`8X^3 - 6X - 1`), and constructing the
regular `7`-gon and `9`-gon. In the positive direction, specializes Kummer
descent to `2`-groups (`PureRadicalTower.IsQuadratic`) to prove the Gauss–Wantzel
constructibility of every Fermat prime `p = 2^k + 1` (and its maximal real
subfield `ℚ(2 cos(2π/p))`), together with an explicit height-`3` quadratic tower
for the regular `17`-gon.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (intCast_add_direct intCast_mul_direct intCast_eq_fromInt
  natCast_eq_fromInt natCast_add_direct representative_mul_den)
open Purelib.Data.Rat.Fraction.Cast.Compatibility (intCast_injective_direct)
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.NumberTheory.Prime
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ## Section 1: Quadratic field towers and Wantzel's Degree Theorem -/

/-- The trivial degree-`1` field extension `K / K` on `Vec K 1`. -/
@[expose] def baseFieldExt (K : Type*) [ExplicitField K] [DecidableEq K] (h10 : (1 : K) ≠ 0) : FinFieldExt K 1 where
  one := vectorOfFn fun _ => 1
  mul x y := vectorOfFn fun _ => x 0 * y 0
  mul_assoc x y z := by
    apply vector_ext; intro i
    rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1
  mul_comm x y := by
    apply vector_ext; intro i
    rw [vectorOfFn_apply, vectorOfFn_apply]; ring1
  one_mul x := by
    apply vector_ext; intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega0)
    subst hi; rw [vectorOfFn_apply, vectorOfFn_apply, one_mul]
  mul_add_left x y z := by
    apply vector_ext; intro i
    rw [vectorOfFn_apply, vecAdd_apply, vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1
  mul_smul_left c x y := by
    apply vector_ext; intro i
    rw [vectorOfFn_apply, vecSmul_apply, vecSmul_apply, vectorOfFn_apply]; ring1
  inv x := if x 0 = 0 then vecZero 1 else vectorOfFn fun _ => (x 0)⁻¹
  inv_zero := by rw [vecZero_apply, ite_eq_left rfl]
  mul_inv_cancel x hx := by
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx; apply vector_ext; intro i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega0)
      subst hi; rw [vecZero_apply]; exact h0
    rw [ite_eq_right hx0]
    apply vector_ext; intro i
    rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    exact ExplicitField.mul_inv_cancel (x 0) hx0
  one_ne_zero h0 := h10 (by
    have h := congrArg (fun v : Vec K 1 => v 0) h0
    rw [vectorOfFn_apply, vecZero_apply] at h; exact h)

set_option genInjectivity false in
/-- A tower of height `h` of degree-`2` field extensions starting from `K`, realizing an
explicit `FinFieldExt K d` of degree `d = 2 ^ h`. -/
inductive QuadraticFieldTower (K : Type*) [ExplicitField K] [DecidableEq K] (h10 : (1 : K) ≠ 0) :
    (h d : Nat) → FinFieldExt K d → Type _ where
  /-- Height-`0` base field `K`. -/
  | nil : QuadraticFieldTower K h10 0 1 (baseFieldExt K h10)
  /-- Adjoin one degree-`2` field extension `E / F` via `towerFieldExt`. -/
  | step {h d : Nat} {F : FinFieldExt K d} (base : QuadraticFieldTower K h10 h d F)
      (E : FinFieldExt (AlgElem F.toFinAlgebra) 2) :
      QuadraticFieldTower K h10 (h + 1) (2 * d) (towerFieldExt F E)

/-- Every `QuadraticFieldTower` of height `h` has total degree `d = 2 ^ h` over `K`. -/
theorem QuadraticFieldTower.deg_eq {K : Type*} [ExplicitField K] [DecidableEq K] {h10 : (1 : K) ≠ 0} :
    {h d : Nat} → {F : FinFieldExt K d} → QuadraticFieldTower K h10 h d F → d = 2 ^ h
  | 0, 1, _, .nil => rfl
  | h + 1, _, _, .step base _ => by
      rw [base.deg_eq, pow_succ, Nat.mul_comm]

/-- Prime witness `NumberTheory.Prime 2`. -/
theorem prime_two : NumberTheory.Prime 2 :=
  Purelib.Algebra.Modular.PrimeField.prime_two

/-- Any prime dividing `2 ^ k` equals `2`. -/
theorem prime_dvd_two_pow {p : Nat} (hp : NumberTheory.Prime p) : (k : Nat) → p ∣ 2 ^ k → p = 2
  | 0, hDvd => by
      rw [pow_zero] at hDvd
      exact False.elim (hp.not_dvd_one hDvd)
  | k + 1, hDvd => by
      rw [pow_succ] at hDvd
      by_cases h2 : p ∣ 2
      · rcases prime_two.eq_one_or_self_of_dvd p h2 with h1 | hEq
        · exact False.elim (hp.ne_one h1)
        · exact hEq
      · exact prime_dvd_two_pow hp k
          (Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp h2 (by rw [Nat.mul_comm]; exact hDvd))

/-- Every divisor of `2 ^ h` is `2 ^ k` for some `k ≤ h`. -/
theorem dvd_two_pow_eq_two_pow : {d h : Nat} → d ∣ 2 ^ h → ∃ k : Nat, k ≤ h ∧ d = 2 ^ k
  | d, 0, hDvd => by
      rw [pow_zero] at hDvd
      have hLe := Divisibility.le_of_dvd (by decide : 0 < 1) hDvd
      obtain ⟨q, hq⟩ := hDvd
      cases d with
      | zero => rw [Nat.zero_mul] at hq; exact Nat.noConfusion hq
      | succ d' =>
          have hd1 : d' = 0 := by omega0
          subst hd1
          exact ⟨0, Nat.le_refl 0, rfl⟩
  | d, h + 1, hDvd => by
      by_cases hEven : 2 ∣ d
      · obtain ⟨d', rfl⟩ := hEven
        obtain ⟨q, hq⟩ := hDvd
        have hDvd' : d' ∣ 2 ^ h := ⟨q, by
          have h1 : 2 * (d' * q) = 2 * 2 ^ h := by
            calc 2 * (d' * q) = 2 * d' * q := (Nat.mul_assoc 2 d' q).symm
              _ = 2 ^ (h + 1) := hq.symm
              _ = 2 * 2 ^ h := by rw [pow_succ, Nat.mul_comm]
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1.symm⟩
        obtain ⟨k, hkLe, hkEq⟩ := dvd_two_pow_eq_two_pow hDvd'
        exact ⟨k + 1, Nat.succ_le_succ hkLe, by rw [hkEq, pow_succ, Nat.mul_comm]⟩
      · have hDvdH : d ∣ 2 ^ h := by
          obtain ⟨q, hq⟩ := hDvd
          have h2q : 2 ∣ q := by
            have h2dq : 2 ∣ d * q := ⟨2 ^ h, by rw [← hq, pow_succ, Nat.mul_comm]⟩
            exact Factor.prime_dvd_right_of_dvd_mul_of_not_dvd prime_two hEven h2dq
          obtain ⟨q', rfl⟩ := h2q
          refine ⟨q', ?_⟩
          have h1 : 2 * 2 ^ h = 2 * (d * q') := by
            calc 2 * 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ, Nat.mul_comm]
              _ = d * (2 * q') := hq
              _ = 2 * (d * q') := by ring1
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
        obtain ⟨k, hkLe, hkEq⟩ := dvd_two_pow_eq_two_pow hDvdH
        exact ⟨k, Nat.le_trans hkLe (Nat.le_succ h), hkEq⟩

/-- **Wantzel's Degree Theorem**: any finite field extension `M / K` of degree `dM` that embeds
into a `QuadraticFieldTower K h` satisfies `dM = 2 ^ k` for some `k ≤ h`. -/
theorem wantzel_degree_pow_two {K : Type*} [ExplicitField K] [DecidableEq K] {h10 : (1 : K) ≠ 0}
    {h d dM : Nat} {F : FinFieldExt K d} (T : QuadraticFieldTower K h10 h d F)
    (M : FinFieldExt K dM) (emb : AlgEmbedding M.toFinAlgebra F.toFinAlgebra) :
    ∃ k : Nat, k ≤ h ∧ dM = 2 ^ k := by
  obtain ⟨r, hr⟩ := finFieldExt_dim_dvd M F emb
  have hDvd : dM ∣ 2 ^ h := ⟨r, by rw [← T.deg_eq, ← hr, Nat.mul_comm]⟩
  exact dvd_two_pow_eq_two_pow hDvd

/-- **Wantzel's Irreducibility Obstruction**: if `m ∈ K[X]` is irreducible over `K` (`1 ≤ deg m`)
and `m.natDegree` is not a power of `2`, then `m` has no root in any `QuadraticFieldTower` over `K`. -/
theorem not_root_in_quadraticFieldTower_of_irred {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (hNotPow2 : ¬ ∃ k : Nat, m.natDegree = 2 ^ k)
    {h d : Nat} {F : FinFieldExt K d} (T : QuadraticFieldTower K (one_ne_zero_of_charZero hK) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg m α ≠ 0 := by
  intro hRoot
  let M := monogenicFieldExt hK m hNz hDeg hIrred
  let φ : AlgHom M.toFinAlgebra F.toFinAlgebra := monogenicHom hK m hNz hDeg hIrred α hRoot
  have hInj : ∀ {x y : AlgElem M.toFinAlgebra}, φ.toFun x = φ.toFun y → x = y := by
    intro x y hEq
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hSubNz : x - y ≠ 0 := fun h0 => hxy (by calc x = (x - y) + y := by ring1
        _ = y := by rw [h0, zero_add])
      have h1 : φ.toFun (x - y) = 0 := by rw [φ.map_sub, hEq]; ring1
      have hOne0 : (1 : AlgElem F.toFinAlgebra) = 0 := by
        calc (1 : AlgElem F.toFinAlgebra) = φ.toFun ((x - y) * (x - y)⁻¹) := by
              rw [ExplicitField.mul_inv_cancel _ hSubNz, φ.map_one]
          _ = φ.toFun (x - y) * φ.toFun (x - y)⁻¹ := φ.map_mul _ _
          _ = 0 := by rw [h1, zero_mul]
      exact F.one_ne_zero (congrArg AlgElem.val hOne0)
  obtain ⟨k, _, hkEq⟩ := wantzel_degree_pow_two T M ⟨φ, hInj⟩
  exact hNotPow2 ⟨k, hkEq⟩

/-! ## Section 2: Classical geometric impossibility theorems over `ℚ` -/

/-- `3` is not a power of `2`. -/
theorem three_ne_two_pow : ¬ ∃ k : Nat, 3 = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => exact Nat.noConfusion (Nat.succ.inj (hk : 3 = 1))
  | succ k =>
      cases k with
      | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (hk : 3 = 2)))
      | succ k =>
          have h4 : ∀ m : Nat, 4 ≤ 2 ^ (m + 2) := by
            intro m
            induction m with
            | zero => exact Nat.le_refl 4
            | succ m ih =>
                change 4 ≤ 2 ^ (m + 2) * 2
                rw [Nat.mul_two]
                exact Nat.le_trans ih (Nat.le_add_right _ _)
          have h4k := h4 k
          rw [← hk] at h4k
          exact Nat.not_succ_le_self 3 h4k

/-- `6` is not a power of `2`. -/
theorem six_ne_two_pow : ¬ ∃ k : Nat, 6 = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => exact Nat.noConfusion (Nat.succ.inj (hk : 6 = 1))
  | succ k =>
      cases k with
      | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (hk : 6 = 2)))
      | succ k =>
          cases k with
          | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (hk : 6 = 4)))))
          | succ k =>
              have h8 : ∀ m : Nat, 8 ≤ 2 ^ (m + 3) := by
                intro m
                induction m with
                | zero => exact Nat.le_refl 8
                | succ m ih =>
                    change 8 ≤ 2 ^ (m + 3) * 2
                    rw [Nat.mul_two]
                    exact Nat.le_trans ih (Nat.le_add_right _ _)
              have h8k := h8 k
              rw [← hk] at h8k
              exact Nat.not_succ_le_self 6 (Nat.le_trans (Nat.le_succ 7) h8k)

private theorem cubic_isZero_false {K : Type*} [CommRing K] [DecidableEq K]
    (a b c d : K) (ha : a ≠ 0) : (⟨[a, b, c, d]⟩ : DensePolynomial K).isZero = false := by
  unfold DensePolynomial.isZero DensePolynomial.normalize
  have hDrop : ([a, b, c, d] : List K).dropWhile (fun x => decide (x = 0)) = [a, b, c, d] := by
    change (match decide (a = 0) with | true => _ | false => _) = _
    rw [decide_eq_false ha]
  rw [hDrop]; rfl

private theorem cubic_natDegree {K : Type*} [CommRing K] [DecidableEq K]
    (a b c d : K) (ha : a ≠ 0) : (⟨[a, b, c, d]⟩ : DensePolynomial K).natDegree = 3 := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
  have hDrop : ([a, b, c, d] : List K).dropWhile (fun x => decide (x = 0)) = [a, b, c, d] := by
    change (match decide (a = 0) with | true => _ | false => _) = _
    rw [decide_eq_false ha]
  rw [hDrop]; rfl

/-- Any cubic polynomial over a characteristic-zero field with no root in the base field is irreducible. -/
theorem cubic_irred_of_no_root {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (f : DensePolynomial K) (hfDeg : f.natDegree = 3)
    (hNoRoot : ∀ r : K, f.eval r ≠ 0) :
    PolyIrreducible f := by
  intro a b haNz hbNz hFac
  have hSumDeg : a.natDegree + b.natDegree = 3 := by
    have hNormEq := charZero_normalize_eq_of_eval_eq hK (fun x =>
      (hFac x).trans (DensePolynomial.eval_mul a b x).symm)
    rw [← hfDeg, ← DensePolynomial.natDegree_normalize f, hNormEq, DensePolynomial.natDegree_normalize]
    exact (charZero_natDegree_mul haNz hbNz).symm
  have hDeg1NoFac : ∀ g : DensePolynomial K, g.isZero = false → g.natDegree = 1 →
      (∃ h : DensePolynomial K, ∀ x, f.eval x = g.eval x * h.eval x) → False := by
    intro g hgNz hgDeg ⟨h, hh⟩
    have hLen : g.normalize.coeffs.length = 2 := by
      have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hgNz
      rw [hgDeg] at hDC; exact hDC.symm
    cases hc : g.normalize.coeffs with
    | nil => rw [hc] at hLen; exact Nat.noConfusion hLen
    | cons c1 rest =>
        cases hr : rest with
        | nil => rw [hc, hr] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)
        | cons c0 tail =>
            cases ht : tail with
            | cons _ _ => rw [hc, hr, ht] at hLen; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hLen))
            | nil =>
                have hc1Nz : c1 ≠ 0 := by
                  have hLC := DensePolynomial.leadingCoeff_ne_zero hgNz
                  unfold DensePolynomial.leadingCoeff at hLC
                  rw [hc] at hLC; exact hLC
                let r0 : K := -c0 * c1⁻¹
                have hgR0 : g.eval r0 = 0 := by
                  rw [← DensePolynomial.eval_normalize]
                  change DensePolynomial.evalCoeffs r0 g.normalize.coeffs = 0
                  rw [hc, hr, ht]
                  change (0 * r0 + c1) * r0 + c0 = 0
                  dsimp only [r0]
                  calc (0 * (-c0 * c1⁻¹) + c1) * (-c0 * c1⁻¹) + c0
                      = -(c0 * (c1 * c1⁻¹)) + c0 := by ring1
                    _ = -(c0 * 1) + c0 := by rw [ExplicitField.mul_inv_cancel c1 hc1Nz]
                    _ = 0 := by ring1
                exact hNoRoot r0 (by rw [hh r0, hgR0, zero_mul])
  by_cases ha0 : a.natDegree = 0
  · exact Or.inl ha0
  · by_cases hb0 : b.natDegree = 0
    · exact Or.inr hb0
    · exfalso
      by_cases ha1 : a.natDegree = 1
      · exact hDeg1NoFac a haNz ha1 ⟨b, hFac⟩
      · have hb1 : b.natDegree = 1 := by omega0
        exact hDeg1NoFac b hbNz hb1 ⟨a, fun x => (hFac x).trans (mul_comm _ _)⟩

/-- A reduced rational `r = n / d` cannot have both `n` and `d` even. -/
private theorem rational_not_both_even (r : Rational) :
    ¬ (r.num % 2 = 0 ∧ (r.den : Int) % 2 = 0) := by
  rintro ⟨hn, hd⟩
  obtain ⟨cert⟩ := r.reduced
  have ha : r.num = 2 * (r.num / 2) := by omega0
  have hb : (r.den : Int) = 2 * ((r.den : Int) / 2) := by omega0
  have hDvdNum : 2 ∣ r.num.natAbs := by
    generalize r.num / 2 = a at ha
    cases a with
    | ofNat k =>
        rw [ha]; exact ⟨k, rfl⟩
    | negSucc k =>
        rw [ha]
        have hEq : (2 * Int.negSucc k).natAbs = 2 * (k + 1) := by
          change (Int.negOfNat (2 * (k + 1))).natAbs = 2 * (k + 1)
          cases hk : 2 * (k + 1) with
          | zero => omega0
          | succ m => rfl
        exact ⟨k + 1, hEq⟩
  have hDvdDen : 2 ∣ r.den := by
    generalize (r.den : Int) / 2 = b at hb
    cases b with
    | ofNat k => exact ⟨k, Int.ofNat.inj hb⟩
    | negSucc k =>
        have hNeg : 2 * Int.negSucc k < 0 := by omega0
        omega0
  have hEq1 := cert.eq_one_of_dvd hDvdNum hDvdDen
  omega0

/-- Clear denominators of a cubic polynomial equation `c3*r^3 + c2*r^2 + c1*r + c0 = 0` at `r : Rational`. -/
private theorem rational_cubic_clear_den (c3 c2 c1 c0 : Int) (r : Rational)
    (hZero : (c3 : Rational) * r ^ 3 + (c2 : Rational) * r ^ 2 + (c1 : Rational) * r + (c0 : Rational) = 0) :
    c3 * r.num ^ 3 + c2 * r.num ^ 2 * (r.den : Int) + c1 * r.num * (r.den : Int) ^ 2 +
      c0 * (r.den : Int) ^ 3 = 0 := by
  have hDenCast : ((r.den : Int) : Rational) = (r.den : Rational) := by
    rw [intCast_eq_fromInt, natCast_eq_fromInt]
  have hDenMul : r * ((r.den : Int) : Rational) = (r.num : Rational) := by
    rw [hDenCast]; exact representative_mul_den r
  have hPow : ∀ (a : Int) (k : Nat), ((a ^ k : Int) : Rational) = (a : Rational) ^ k := fun a k => by
    induction k with
    | zero =>
        rw [pow_zero, pow_zero, intCast_eq_fromInt]; rfl
    | succ k ih => rw [pow_succ, pow_succ, intCast_mul_direct, ih]
  have hScaled : ((c3 * r.num ^ 3 + c2 * r.num ^ 2 * (r.den : Int) + c1 * r.num * (r.den : Int) ^ 2 +
      c0 * (r.den : Int) ^ 3 : Int) : Rational) = 0 := by
    have hLHS : ((c3 * r.num ^ 3 + c2 * r.num ^ 2 * (r.den : Int) + c1 * r.num * (r.den : Int) ^ 2 +
        c0 * (r.den : Int) ^ 3 : Int) : Rational) =
        ((c3 : Rational) * r ^ 3 + (c2 : Rational) * r ^ 2 + (c1 : Rational) * r + (c0 : Rational)) *
          ((r.den : Int) : Rational) ^ 3 := by
      rw [intCast_add_direct, intCast_add_direct, intCast_add_direct,
        intCast_mul_direct, intCast_mul_direct, intCast_mul_direct,
        intCast_mul_direct, intCast_mul_direct, intCast_mul_direct,
        hPow, hPow, hPow, hPow, ← hDenMul]
      ring1
    rw [hLHS, hZero, zero_mul]
  exact intCast_injective_direct (hScaled.trans (by rw [intCast_eq_fromInt]; rfl))

/-- Polynomial `X^3 - 2` for doubling the cube. -/
@[expose] def doublingCubePoly : DensePolynomial Rational := ⟨[1, 0, 0, -2]⟩

/-- Polynomial `8X^3 - 6X - 1` for trisecting `60°` (`cos 20°`). -/
@[expose] def trisect60Poly : DensePolynomial Rational := ⟨[8, 0, -6, -1]⟩

/-- Polynomial `X^3 + X^2 - 2X - 1` (minimal polynomial of `2 cos(2π/7)`). -/
@[expose] def heptagonCosPoly : DensePolynomial Rational := ⟨[1, 1, -2, -1]⟩

/-- Polynomial `X^3 - 3X + 1` (minimal polynomial of `2 cos(2π/9)`). -/
@[expose] def nonagonCosPoly : DensePolynomial Rational := ⟨[1, 0, -3, 1]⟩

private theorem rat_one_ne_zero : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
private theorem rat_eight_ne_zero : (8 : Rational) ≠ 0 := by
  intro h0
  have h1 := intCast_injective_direct (left := (8 : Int)) (right := (0 : Int)) (by
    rw [intCast_eq_fromInt, intCast_eq_fromInt]; exact h0)
  omega0

/-- `X^3 - 2` is irreducible over `ℚ` (no rational root). -/
theorem doublingCubePoly_irred : PolyIrreducible doublingCubePoly := by
  apply cubic_irred_of_no_root charZero_rational doublingCubePoly (cubic_natDegree 1 0 0 (-2) rat_one_ne_zero)
  intro r hr
  have hEv : ((1 : Int) : Rational) * r ^ 3 + ((0 : Int) : Rational) * r ^ 2 +
      ((0 : Int) : Rational) * r + ((-2 : Int) : Rational) = 0 := by
    have h1 : doublingCubePoly.eval r = ((1 : Int) : Rational) * r ^ 3 + ((0 : Int) : Rational) * r ^ 2 +
        ((0 : Int) : Rational) * r + ((-2 : Int) : Rational) := by
      change (((0 * r + 1) * r + 0) * r + 0) * r + (-2) = _
      ring1
    rw [← h1]; exact hr
  have hInt := rational_cubic_clear_den 1 0 0 (-2) r hEv
  have hNumEven : r.num % 2 = 0 := by
    by_cases h : r.num % 2 = 0
    · exact h
    · exfalso
      let a := r.num / 2
      have ha : r.num = 2 * a + 1 := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - (r.den : Int) ^ 3) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - (r.den : Int) ^ 3) + 1
            = (2 * a + 1) ^ 3 - 2 * (r.den : Int) ^ 3 := by ring1
          _ = r.num ^ 3 - 2 * (r.den : Int) ^ 3 := by rw [← ha]
          _ = 1 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + 0 * r.num * (r.den : Int) ^ 2 +
                (-2) * (r.den : Int) ^ 3 := by ring1
          _ = 0 := hInt
      omega0
  have hDenEven : (r.den : Int) % 2 = 0 := by
    by_cases h : (r.den : Int) % 2 = 0
    · exact h
    · exfalso
      let a := r.num / 2
      let b := (r.den : Int) / 2
      have ha : r.num = 2 * a := by omega0
      have hb : (r.den : Int) = 2 * b + 1 := by omega0
      have hOdd : 2 * (2 * a ^ 3 - 4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1) + 1 = 0 := by
        have h2 : 2 * (4 * a ^ 3 - (2 * b + 1) ^ 3) = 0 := by
          calc 2 * (4 * a ^ 3 - (2 * b + 1) ^ 3)
              = (2 * a) ^ 3 - 2 * (2 * b + 1) ^ 3 := by ring1
            _ = r.num ^ 3 - 2 * (r.den : Int) ^ 3 := by rw [← ha, ← hb]
            _ = 1 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + 0 * r.num * (r.den : Int) ^ 2 +
                  (-2) * (r.den : Int) ^ 3 := by ring1
            _ = 0 := hInt
        have h4 : 4 * a ^ 3 - (2 * b + 1) ^ 3 = 0 := by omega0
        calc 2 * (2 * a ^ 3 - 4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1) + 1
            = 4 * a ^ 3 - (2 * b + 1) ^ 3 := by ring1
          _ = 0 := h4
      omega0
  exact rational_not_both_even r ⟨hNumEven, hDenEven⟩

/-- `8X^3 - 6X - 1` is irreducible over `ℚ` (no rational root). -/
theorem trisect60Poly_irred : PolyIrreducible trisect60Poly := by
  apply cubic_irred_of_no_root charZero_rational trisect60Poly (cubic_natDegree 8 0 (-6) (-1) rat_eight_ne_zero)
  intro r hr
  have hEv : ((8 : Int) : Rational) * r ^ 3 + ((0 : Int) : Rational) * r ^ 2 +
      ((-6 : Int) : Rational) * r + ((-1 : Int) : Rational) = 0 := by
    have h1 : trisect60Poly.eval r = ((8 : Int) : Rational) * r ^ 3 + ((0 : Int) : Rational) * r ^ 2 +
        ((-6 : Int) : Rational) * r + ((-1 : Int) : Rational) := by
      change (((0 * r + 8) * r + 0) * r + (-6)) * r + (-1) = _
      ring1
    rw [← h1]; exact hr
  have hInt := rational_cubic_clear_den 8 0 (-6) (-1) r hEv
  by_cases hd : (r.den : Int) % 2 = 0
  · let b := (r.den : Int) / 2
    have hb : (r.den : Int) = 2 * b := by omega0
    have h8 : 8 * (r.num ^ 3 - 3 * r.num * b ^ 2 - b ^ 3) = 0 := by
      calc 8 * (r.num ^ 3 - 3 * r.num * b ^ 2 - b ^ 3)
          = 8 * r.num ^ 3 + 0 * r.num ^ 2 * (2 * b) + (-6) * r.num * (2 * b) ^ 2 + (-1) * (2 * b) ^ 3 := by ring1
        _ = 8 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + (-6) * r.num * (r.den : Int) ^ 2 +
              (-1) * (r.den : Int) ^ 3 := by rw [← hb]
        _ = 0 := hInt
    have hRed : r.num ^ 3 - 3 * r.num * b ^ 2 - b ^ 3 = 0 := by omega0
    have hnOdd : r.num % 2 ≠ 0 := fun hn => rational_not_both_even r ⟨hn, hd⟩
    let a := r.num / 2
    have ha : r.num = 2 * a + 1 := by omega0
    let c := b / 2
    by_cases hb2 : b % 2 = 0
    · have hbc : b = 2 * c := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * c ^ 2 - 4 * c ^ 3) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * c ^ 2 - 4 * c ^ 3) + 1
            = (2 * a + 1) ^ 3 - 3 * (2 * a + 1) * (2 * c) ^ 2 - (2 * c) ^ 3 := by ring1
          _ = r.num ^ 3 - 3 * r.num * b ^ 2 - b ^ 3 := by rw [← ha, ← hbc]
          _ = 0 := hRed
      omega0
    · have hbc : b = 2 * c + 1 := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * (c ^ 2 + c) -
            3 * a - 4 * c ^ 3 - 6 * c ^ 2 - 3 * c - 2) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * (c ^ 2 + c) -
              3 * a - 4 * c ^ 3 - 6 * c ^ 2 - 3 * c - 2) + 1
            = (2 * a + 1) ^ 3 - 3 * (2 * a + 1) * (2 * c + 1) ^ 2 - (2 * c + 1) ^ 3 := by ring1
          _ = r.num ^ 3 - 3 * r.num * b ^ 2 - b ^ 3 := by rw [← ha, ← hbc]
          _ = 0 := hRed
      omega0
  · let b := (r.den : Int) / 2
    have hb : (r.den : Int) = 2 * b + 1 := by omega0
    have hOdd : 2 * (4 * r.num ^ 3 - 3 * r.num * (2 * b + 1) ^ 2 - 4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1) + 1 = 0 := by
      calc 2 * (4 * r.num ^ 3 - 3 * r.num * (2 * b + 1) ^ 2 - 4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1) + 1
          = 8 * r.num ^ 3 + 0 * r.num ^ 2 * (2 * b + 1) + (-6) * r.num * (2 * b + 1) ^ 2 +
              (-1) * (2 * b + 1) ^ 3 := by ring1
        _ = 8 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + (-6) * r.num * (r.den : Int) ^ 2 +
              (-1) * (r.den : Int) ^ 3 := by rw [← hb]
        _ = 0 := hInt
    omega0

/-- `X^3 + X^2 - 2X - 1` is irreducible over `ℚ` (no rational root). -/
theorem heptagonCosPoly_irred : PolyIrreducible heptagonCosPoly := by
  apply cubic_irred_of_no_root charZero_rational heptagonCosPoly (cubic_natDegree 1 1 (-2) (-1) rat_one_ne_zero)
  intro r hr
  have hEv : ((1 : Int) : Rational) * r ^ 3 + ((1 : Int) : Rational) * r ^ 2 +
      ((-2 : Int) : Rational) * r + ((-1 : Int) : Rational) = 0 := by
    have h1 : heptagonCosPoly.eval r = ((1 : Int) : Rational) * r ^ 3 + ((1 : Int) : Rational) * r ^ 2 +
        ((-2 : Int) : Rational) * r + ((-1 : Int) : Rational) := by
      change (((0 * r + 1) * r + 1) * r + (-2)) * r + (-1) = _
      ring1
    rw [← h1]; exact hr
  have hInt := rational_cubic_clear_den 1 1 (-2) (-1) r hEv
  let a := r.num / 2
  let b := (r.den : Int) / 2
  by_cases hn : r.num % 2 = 0
  · have ha : r.num = 2 * a := by omega0
    have hd : (r.den : Int) % 2 ≠ 0 := fun h => rational_not_both_even r ⟨hn, h⟩
    have hb : (r.den : Int) = 2 * b + 1 := by omega0
    have hOdd : 2 * (4 * a ^ 3 + 2 * a ^ 2 * (2 * b + 1) - 2 * a * (2 * b + 1) ^ 2 -
          4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1) + 1 = 0 := by
      calc 2 * (4 * a ^ 3 + 2 * a ^ 2 * (2 * b + 1) - 2 * a * (2 * b + 1) ^ 2 -
            4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1) + 1
          = (2 * a) ^ 3 + (2 * a) ^ 2 * (2 * b + 1) + (-2) * (2 * a) * (2 * b + 1) ^ 2 +
              (-1) * (2 * b + 1) ^ 3 := by ring1
        _ = 1 * r.num ^ 3 + 1 * r.num ^ 2 * (r.den : Int) + (-2) * r.num * (r.den : Int) ^ 2 +
              (-1) * (r.den : Int) ^ 3 := by rw [← ha, ← hb]; ring1
        _ = 0 := hInt
    omega0
  · have ha : r.num = 2 * a + 1 := by omega0
    by_cases hd : (r.den : Int) % 2 = 0
    · have hb : (r.den : Int) = 2 * b := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a + (2 * a + 1) ^ 2 * b -
            4 * (2 * a + 1) * b ^ 2 - 4 * b ^ 3) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a + (2 * a + 1) ^ 2 * b -
              4 * (2 * a + 1) * b ^ 2 - 4 * b ^ 3) + 1
            = (2 * a + 1) ^ 3 + (2 * a + 1) ^ 2 * (2 * b) + (-2) * (2 * a + 1) * (2 * b) ^ 2 +
                (-1) * (2 * b) ^ 3 := by ring1
          _ = 1 * r.num ^ 3 + 1 * r.num ^ 2 * (r.den : Int) + (-2) * r.num * (r.den : Int) ^ 2 +
                (-1) * (r.den : Int) ^ 3 := by rw [← ha, ← hb]; ring1
          _ = 0 := hInt
      omega0
    · have hb : (r.den : Int) = 2 * b + 1 := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a + 2 * (a ^ 2 + a) * (2 * b + 1) + b -
            (2 * a + 1) * (2 * b + 1) ^ 2 - 4 * b ^ 3 - 6 * b ^ 2 - 3 * b) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a + 2 * (a ^ 2 + a) * (2 * b + 1) + b -
              (2 * a + 1) * (2 * b + 1) ^ 2 - 4 * b ^ 3 - 6 * b ^ 2 - 3 * b) + 1
            = (2 * a + 1) ^ 3 + (2 * a + 1) ^ 2 * (2 * b + 1) + (-2) * (2 * a + 1) * (2 * b + 1) ^ 2 +
                (-1) * (2 * b + 1) ^ 3 := by ring1
          _ = 1 * r.num ^ 3 + 1 * r.num ^ 2 * (r.den : Int) + (-2) * r.num * (r.den : Int) ^ 2 +
                (-1) * (r.den : Int) ^ 3 := by rw [← ha, ← hb]; ring1
          _ = 0 := hInt
      omega0

/-- `X^3 - 3X + 1` is irreducible over `ℚ` (no rational root). -/
theorem nonagonCosPoly_irred : PolyIrreducible nonagonCosPoly := by
  apply cubic_irred_of_no_root charZero_rational nonagonCosPoly (cubic_natDegree 1 0 (-3) 1 rat_one_ne_zero)
  intro r hr
  have hEv : ((1 : Int) : Rational) * r ^ 3 + ((0 : Int) : Rational) * r ^ 2 +
      ((-3 : Int) : Rational) * r + ((1 : Int) : Rational) = 0 := by
    have h1 : nonagonCosPoly.eval r = ((1 : Int) : Rational) * r ^ 3 + ((0 : Int) : Rational) * r ^ 2 +
        ((-3 : Int) : Rational) * r + ((1 : Int) : Rational) := by
      change (((0 * r + 1) * r + 0) * r + (-3)) * r + 1 = _
      ring1
    rw [← h1]; exact hr
  have hInt := rational_cubic_clear_den 1 0 (-3) 1 r hEv
  let a := r.num / 2
  let b := (r.den : Int) / 2
  by_cases hn : r.num % 2 = 0
  · have ha : r.num = 2 * a := by omega0
    have hd : (r.den : Int) % 2 ≠ 0 := fun h => rational_not_both_even r ⟨hn, h⟩
    have hb : (r.den : Int) = 2 * b + 1 := by omega0
    have hOdd : 2 * (4 * a ^ 3 - 3 * a * (2 * b + 1) ^ 2 + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b) + 1 = 0 := by
      calc 2 * (4 * a ^ 3 - 3 * a * (2 * b + 1) ^ 2 + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b) + 1
          = (2 * a) ^ 3 + 0 * (2 * a) ^ 2 * (2 * b + 1) + (-3) * (2 * a) * (2 * b + 1) ^ 2 +
              1 * (2 * b + 1) ^ 3 := by ring1
        _ = 1 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + (-3) * r.num * (r.den : Int) ^ 2 +
              1 * (r.den : Int) ^ 3 := by rw [← ha, ← hb]; ring1
        _ = 0 := hInt
    omega0
  · have ha : r.num = 2 * a + 1 := by omega0
    by_cases hd : (r.den : Int) % 2 = 0
    · have hb : (r.den : Int) = 2 * b := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * b ^ 2 + 4 * b ^ 3) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * b ^ 2 + 4 * b ^ 3) + 1
            = (2 * a + 1) ^ 3 + 0 * (2 * a + 1) ^ 2 * (2 * b) + (-3) * (2 * a + 1) * (2 * b) ^ 2 +
                1 * (2 * b) ^ 3 := by ring1
          _ = 1 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + (-3) * r.num * (r.den : Int) ^ 2 +
                1 * (r.den : Int) ^ 3 := by rw [← ha, ← hb]; ring1
          _ = 0 := hInt
      omega0
    · have hb : (r.den : Int) = 2 * b + 1 := by omega0
      have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * (b ^ 2 + b) - 3 * a +
            4 * b ^ 3 + 6 * b ^ 2 + 3 * b - 1) + 1 = 0 := by
        calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * (b ^ 2 + b) - 3 * a +
              4 * b ^ 3 + 6 * b ^ 2 + 3 * b - 1) + 1
            = (2 * a + 1) ^ 3 + 0 * (2 * a + 1) ^ 2 * (2 * b + 1) +
                (-3) * (2 * a + 1) * (2 * b + 1) ^ 2 + 1 * (2 * b + 1) ^ 3 := by ring1
          _ = 1 * r.num ^ 3 + 0 * r.num ^ 2 * (r.den : Int) + (-3) * r.num * (r.den : Int) ^ 2 +
                1 * (r.den : Int) ^ 3 := by rw [← ha, ← hb]; ring1
          _ = 0 := hInt
      omega0

/-- **Impossibility of doubling the cube**: `X^3 - 2` has no root in any quadratic field tower over `ℚ`. -/
theorem doubling_cube_impossible {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg doublingCubePoly α ≠ 0 :=
  not_root_in_quadraticFieldTower_of_irred charZero_rational doublingCubePoly
    (cubic_isZero_false 1 0 0 (-2) rat_one_ne_zero)
    (by unfold doublingCubePoly; rw [cubic_natDegree 1 0 0 (-2) rat_one_ne_zero]; decide)
    doublingCubePoly_irred
    (by unfold doublingCubePoly; rw [cubic_natDegree 1 0 0 (-2) rat_one_ne_zero]; exact three_ne_two_pow) T α

/-- **Impossibility of trisecting `60°`**: `8X^3 - 6X - 1` has no root in any quadratic field tower over `ℚ`. -/
theorem trisecting_sixty_deg_impossible {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg trisect60Poly α ≠ 0 :=
  not_root_in_quadraticFieldTower_of_irred charZero_rational trisect60Poly
    (cubic_isZero_false 8 0 (-6) (-1) rat_eight_ne_zero)
    (by unfold trisect60Poly; rw [cubic_natDegree 8 0 (-6) (-1) rat_eight_ne_zero]; decide)
    trisect60Poly_irred
    (by unfold trisect60Poly; rw [cubic_natDegree 8 0 (-6) (-1) rat_eight_ne_zero]; exact three_ne_two_pow) T α

/-- **Impossibility of the regular `7`-gon (`2 cos(2π/7)`)**: `X^3 + X^2 - 2X - 1` has no root
in any quadratic field tower over `ℚ`. -/
theorem heptagon_nonconstructible {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg heptagonCosPoly α ≠ 0 :=
  not_root_in_quadraticFieldTower_of_irred charZero_rational heptagonCosPoly
    (cubic_isZero_false 1 1 (-2) (-1) rat_one_ne_zero)
    (by unfold heptagonCosPoly; rw [cubic_natDegree 1 1 (-2) (-1) rat_one_ne_zero]; decide)
    heptagonCosPoly_irred
    (by unfold heptagonCosPoly; rw [cubic_natDegree 1 1 (-2) (-1) rat_one_ne_zero]; exact three_ne_two_pow) T α

/-- **Impossibility of the regular `7`-gon (`Φ_7(X)`)**: `Φ_7(X)` has no root in any
quadratic field tower over `ℚ`. -/
theorem heptagon_cyclotomic_nonconstructible {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg (polySumOnes 7) α ≠ 0 := by
  have hp7 : NumberTheory.Prime 7 := NumberTheory.Prime.of_divisors (by decide) fun m hm => by
    have hLe := Divisibility.le_of_dvd (by decide : 0 < 7) hm
    obtain ⟨k, hk⟩ := hm
    match m with
    | 0 => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
    | 1 => exact Or.inl rfl
    | 2 | 3 | 4 | 5 | 6 => exact False.elim (by omega0)
    | 7 => exact Or.inr rfl
    | _ + 8 => exact False.elim (by omega0)
  exact not_root_in_quadraticFieldTower_of_irred charZero_rational (polySumOnes 7)
    (polySumOnes_isZero_false hp7.pos) (by rw [polySumOnes_natDegree hp7.pos]; decide)
    (polySumOnes_irred hp7)
    (by rw [polySumOnes_natDegree hp7.pos]; exact six_ne_two_pow) T α

/-- **Impossibility of the regular `9`-gon (`2 cos(2π/9)`)**: `X^3 - 3X + 1` has no root
in any quadratic field tower over `ℚ`. -/
theorem nonagon_nonconstructible {h d : Nat} {F : FinFieldExt Rational d}
    (T : QuadraticFieldTower Rational (one_ne_zero_of_charZero charZero_rational) h d F)
    (α : AlgElem F.toFinAlgebra) :
    evalPolyAlg nonagonCosPoly α ≠ 0 :=
  not_root_in_quadraticFieldTower_of_irred charZero_rational nonagonCosPoly
    (cubic_isZero_false 1 0 (-3) 1 rat_one_ne_zero)
    (by unfold nonagonCosPoly; rw [cubic_natDegree 1 0 (-3) 1 rat_one_ne_zero]; decide)
    nonagonCosPoly_irred
    (by unfold nonagonCosPoly; rw [cubic_natDegree 1 0 (-3) 1 rat_one_ne_zero]; exact three_ne_two_pow) T α

/-! ## Section 3: Positive Gauss–Wantzel & Purely Quadratic Towers for Fermat Primes -/

/-- Every prime in a `PrimeCyclicChain G K H` divides `H.card`. -/
theorem primeCyclicChain_primes_dvd_card {G : FinGroup} :
    {K H : Subgroup G} → (c : Subgroup.PrimeCyclicChain G K H) →
    ∀ p ∈ c.primes, p ∣ H.card
  | _, _, .refl _, _, hMem => False.elim (List.not_mem_nil hMem)
  | _, H, .cons (M := M) step rest, p, hMem => by
      cases hMem with
      | head =>
          have hStep : step.p ∣ M.card := ⟨_, step.card_eq⟩
          have hRestDvd : ∀ {A B : Subgroup G}, Subgroup.PrimeCyclicChain G A B → A.card ∣ B.card := by
            intro A B ch
            induction ch with
            | refl hEq =>
                have hC : _ = _ := countFin_congr hEq
                exact ⟨1, by rw [Nat.mul_one]; exact hC.symm⟩
            | cons st _ ih =>
                obtain ⟨q1, hq1⟩ := ih
                refine ⟨q1 * st.p, ?_⟩
                rw [hq1, st.card_eq]; ring1
          obtain ⟨q1, hq1⟩ := hStep
          obtain ⟨q2, hq2⟩ := hRestDvd rest
          exact ⟨q1 * q2, by rw [hq2, hq1]; ring1⟩
      | tail _ hTail =>
          exact primeCyclicChain_primes_dvd_card rest p hTail

/-- **Constructive `2`-Group Quadratic Tower Theorem**:
Any finite Galois extension `(L, G)` over a `CharZeroField K` whose Galois group is solvable
and has order dividing `2 ^ k` embeds into a **pure quadratic tower** (`T.IsQuadratic`, every
radical step has `deg = 2`, with no auxiliary cyclotomic base). -/
def quadratic_galois_radical_tower {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N : Nat} (L : FinFieldExt K N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {k d : Nat} (hOrdDvd : G.order ∣ 2 ^ k)
    (hSolv : Action.Trivial (derivedAt G.regularAction d)) :
    Σ (h r : Nat) (A : FinAlgebra K r),
      { T : PureRadicalTower K h r A // T.IsQuadratic } × AlgEmbedding L.toFinAlgebra A := by
  let chain := Subgroup.solvablePrimeChain G.toFinGroup hSolv
  have hAllTwo : ∀ p ∈ chain.primes, p = 2 := by
    intro p hp
    have hP : NumberTheory.Prime p := chain.primes_prime p hp
    have hDvdTop : p ∣ (Subgroup.top G.toFinGroup).card := primeCyclicChain_primes_dvd_card chain p hp
    have hTopCard : (Subgroup.top G.toFinGroup).card = G.order := by
      change countFin (fun _ : Fin G.order => true) = G.order
      exact countFin_true G.order
    rw [hTopCard] at hDvdTop
    obtain ⟨q1, hq1⟩ := hDvdTop
    obtain ⟨q2, hq2⟩ := hOrdDvd
    exact prime_dvd_two_pow hP k ⟨q1 * q2, by rw [hq2, hq1]; ring1⟩
  let Z := baseAlg K
  let TZ : PureRadicalTower K 0 1 Z := PureRadicalTower.nil
  let roots : (p : Nat) → p ∈ chain.primes → { ζ : AlgElem Z // sumFin (fun j : Fin p => ζ ^ j.val) = 0 } :=
    fun p hp =>
      have hp2 : p = 2 := hAllTwo p hp
      ⟨-(1 : AlgElem Z), by
        subst hp2
        rw [sumFin_succ, sumFin_succ]
        have hZ : sumFin (fun i : Fin 0 => (-(1 : AlgElem Z)) ^ i.succ.succ.val) = 0 := rfl
        rw [hZ, add_zero]
        change (-(1 : AlgElem Z)) ^ 0 + (-(1 : AlgElem Z)) ^ 1 = 0
        rw [pow_zero, pow_one]; ring1⟩
  let isoStart : AlgIso (tensorAlg (G.fixedField hK (Subgroup.top G.toFinGroup)).toFinAlgebra Z) Z :=
    (tensorIsoLeft (G.fixedFieldTopIso hK hGal).symm Z).trans (tensorBaseLeftIso Z)
  let res := extendTowerAlongChain hK G Z chain TZ isoStart roots
  have hQuad : res.2.2.2.1.IsQuadratic :=
    extendTowerAlongChain_allSteps hK G Z (fun q => q = 2) chain TZ isoStart roots trivial hAllTwo
  let A := res.2.2.1
  let TA := res.2.2.2.1
  let isoBot := res.2.2.2.2
  let botIso := (G.fixedFieldBotIso hK).symm
  let inlHom := tensorInl (G.fixedField hK (Subgroup.bot G.toFinGroup)).toFinAlgebra Z
  let hom : AlgHom L.toFinAlgebra A := isoBot.toHom.comp (inlHom.comp botIso.toHom)
  have hZ1 : Z.one ⟨0, Nat.zero_lt_one⟩ = 1 := PureRadicalTower.one_zero_eq_one TZ
  have hInj : ∀ {x y : AlgElem L.toFinAlgebra}, hom.toFun x = hom.toFun y → x = y := fun {x y} hEq => by
    have h1 : inlHom.toFun (botIso.toHom.toFun x) = inlHom.toFun (botIso.toHom.toFun y) := by
      have hInv := congrArg isoBot.invHom.toFun hEq
      change isoBot.invHom.toFun (isoBot.toHom.toFun (inlHom.toFun (botIso.toHom.toFun x))) =
        isoBot.invHom.toFun (isoBot.toHom.toFun (inlHom.toFun (botIso.toHom.toFun y))) at hInv
      rw [isoBot.left_inv, isoBot.left_inv] at hInv
      exact hInv
    have h2 : botIso.toHom.toFun x = botIso.toHom.toFun y :=
      tensorInl_injective _ Z hZ1 h1
    have h3 := congrArg botIso.invHom.toFun h2
    rw [botIso.left_inv, botIso.left_inv] at h3
    exact h3
  exact ⟨res.1, res.2.1, A, ⟨TA, hQuad⟩, ⟨hom, hInj⟩⟩

/-- **Positive Gauss–Wantzel Theorem (Fermat Primes)**:
For every Fermat prime `p` (`NumberTheory.Prime p` with `p - 1 = 2 ^ k`), the cyclotomic field
`ℚ(ζ_p)` embeds into an explicit purely quadratic tower (`T.IsQuadratic`) over `ℚ`, yielding a
primitive `p`-th root of unity `ζ ∈ A` (`1 + ζ + ... + ζ^{p-1} = 0`). -/
def fermat_prime_constructible (p : Nat) (hp : NumberTheory.Prime p) {k : Nat} (hFermat : p - 1 = 2 ^ k) :
    Σ (h r : Nat) (A : FinAlgebra Rational r),
      { T : PureRadicalTower Rational h r A // T.IsQuadratic } ×
        AlgEmbedding (cyclotomicField p hp).toFinAlgebra A ×
        { ζ : AlgElem A // sumFin (fun j : Fin p => ζ ^ j.val) = 0 } := by
  let L := cyclotomicField p hp
  let G := cyclotomicAutoGroup p hp
  have hOrd : G.order = 2 ^ k :=
    (AutoGroup.order_eq_of_isGalois charZero_rational G (cyclotomicAutoGroup_isGalois p hp)).trans
      ((polySumOnes_natDegree hp.pos).trans hFermat)
  let res := quadratic_galois_radical_tower charZero_rational L G
    (cyclotomicAutoGroup_isGalois p hp) ⟨1, by rw [hOrd, Nat.mul_one]⟩ (cyclotomicAutoGroup_solvable p hp)
  let emb := res.2.2.2.2
  let ζ : AlgElem res.2.2.1 := emb.toFun (cyclotomicGen p hp)
  have hZeta : sumFin (fun j : Fin p => ζ ^ j.val) = 0 := by
    have h1 : sumFin (fun j : Fin p => (emb.toFun (cyclotomicGen p hp)) ^ j.val) =
        emb.toAlgHom.toFun (sumFin fun j : Fin p => (cyclotomicGen p hp) ^ j.val) := by
      rw [emb.toAlgHom.map_sumFin]
      apply sumFin_congr; intro j; exact (emb.toAlgHom.map_pow _ _).symm
    rw [h1, sumFin_cyclotomicGen p hp, emb.toAlgHom.map_zero]
  exact ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, emb, ⟨ζ, hZeta⟩⟩

/-- **Maximal Real Subfield Gauss–Wantzel Theorem**:
For every odd Fermat prime `p` (`NumberTheory.Prime p` with `p - 1 = 2 ^ (k + 1)`), the maximal
real cyclotomic subfield `ℚ(ζ_p)^+` (fixed field of complex conjugation) is Galois over `ℚ` and
embeds into an explicit purely quadratic tower (`T.IsQuadratic`) over `ℚ`. -/
def fermat_prime_real_cos_constructible (p : Nat) (hp : NumberTheory.Prime p) {k : Nat}
    (hFermat : p - 1 = 2 ^ (k + 1)) :
    Σ (dPlus : Nat) (LPlus : FinFieldExt Rational dPlus) (h r : Nat) (A : FinAlgebra Rational r),
      { T : PureRadicalTower Rational h r A // T.IsQuadratic } ×
        AlgEmbedding LPlus.toFinAlgebra A ×
        AlgEmbedding LPlus.toFinAlgebra (cyclotomicField p hp).toFinAlgebra := by
  let L := cyclotomicField p hp
  let G := cyclotomicAutoGroup p hp
  have hOrd : G.order = 2 ^ (k + 1) :=
    (AutoGroup.order_eq_of_isGalois charZero_rational G (cyclotomicAutoGroup_isGalois p hp)).trans
      ((polySumOnes_natDegree hp.pos).trans hFermat)
  let conjSub : Subgroup G.toFinGroup :=
    Subgroup.generated G.toFinGroup (fun g => decide (g.val = 2 ^ k))
  have hAb : ∀ a b : Fin G.order, G.mul a b = G.mul b a := by
    intro a b
    have hBot := (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G.toFinGroup 1).mp
      (cyclotomicAutoGroup_solvable p hp)
    have hComm := hBot (G.comm a b) (by
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.derivedSubgroup_commIn (Subgroup.derivedSeries G.toFinGroup 0) a b
        (by rw [Subgroup.derivedSeries_zero]; rfl) (by rw [Subgroup.derivedSeries_zero]; rfl))
    unfold FinGroup.comm at hComm
    have h1 := congrArg (G.mul b) hComm
    rw [← G.mul_assoc, G.mul_inv, G.id_mul, G.mul_id] at h1
    have h2 := congrArg (G.mul a) h1
    rw [← G.mul_assoc, G.mul_inv, G.id_mul] at h2
    exact h2.symm
  have hNorm : conjSub.Normal (Subgroup.top G.toFinGroup) := by
    refine ⟨fun _ _ => rfl, fun h x _ hx => ?_⟩
    rw [hAb x (G.inv h), ← G.mul_assoc, G.mul_inv, G.id_mul]
    exact hx
  let LPlus := G.fixedField charZero_rational conjSub
  let GPlus := G.quotientAutoGroup charZero_rational conjSub hNorm
  have hGalPlus : GPlus.IsGalois :=
    G.quotientAutoGroup_isGalois charZero_rational (cyclotomicAutoGroup_isGalois p hp) conjSub hNorm
  have hGrpEq : GPlus.toFinGroup = conjSub.quotientGroup hNorm :=
    G.quotientAutoGroup_toFinGroup charZero_rational conjSub hNorm
  have hSolvPlus : Action.Trivial (derivedAt GPlus.regularAction 1) := by
    rw [hGrpEq]
    exact FinGroup.solvable_quotient conjSub hNorm (cyclotomicAutoGroup_solvable p hp)
  have hOrdPlusDvd : GPlus.order ∣ 2 ^ (k + 1) := by
    refine ⟨conjSub.card, ?_⟩
    have hO : GPlus.order = conjSub.index := congrArg FinGroup.order hGrpEq
    rw [hO, conjSub.index_mul_card, hOrd]
  let res := quadratic_galois_radical_tower charZero_rational LPlus GPlus hGalPlus hOrdPlusDvd hSolvPlus
  exact ⟨G.fixedDim conjSub, LPlus, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2,
    G.fixedFieldIncl charZero_rational conjSub⟩

/-! ## Section 4: Worked Fermat primes — Regular Pentagon (`5`-gon) and Regular `17`-gon -/

/-- Prime witness `NumberTheory.Prime 5`. -/
theorem prime_five : NumberTheory.Prime 5 :=
  Purelib.Algebra.Modular.PrimeField.prime_five

/-- Prime witness `NumberTheory.Prime 17`. -/
theorem prime_seventeen : NumberTheory.Prime 17 :=
  Purelib.Algebra.Modular.PrimeField.prime_seventeen

/-- Minimal polynomial `X^2 + X - 1` of `2 cos(2π/5)`. -/
@[expose] def pentagonCosPoly : DensePolynomial Rational := ⟨[1, 1, -1]⟩

/-- Minimal polynomial `X^8 + X^7 - 7X^6 - 6X^5 + 15X^4 + 10X^3 - 10X^2 - 4X + 1` of `2 cos(2π/17)`. -/
@[expose] def heptadecagonCosPoly : DensePolynomial Rational := ⟨[1, 1, -7, -6, 15, 10, -10, -4, 1]⟩

private theorem scalar_natCast_eq {d : Nat} {A : FinAlgebra Rational d} (n : Nat) :
    AlgElem.scalar (A := A) (n : Rational) = (n : AlgElem A) := by
  induction n with
  | zero => exact AlgElem.scalar_zero
  | succ n ih =>
      have h1 : ((n + 1 : Nat) : Rational) = (n : Rational) + 1 := natCast_add_direct n 1
      have h2 : ((n + 1 : Nat) : AlgElem A) = (n : AlgElem A) + 1 := Nat.cast_succ n
      rw [h1, h2, AlgElem.scalar_add, AlgElem.scalar_one, ih]

private theorem scalar_neg_eq {d : Nat} {A : FinAlgebra Rational d} (q : Rational) :
    AlgElem.scalar (A := A) (-q) = -(AlgElem.scalar (A := A) q) := by
  have h := AlgElem.scalar_add (A := A) (-q) q
  have h0 : (-q) + q = 0 := by ring1
  rw [h0, AlgElem.scalar_zero] at h
  calc AlgElem.scalar (-q) = (AlgElem.scalar (-q) + AlgElem.scalar q) - AlgElem.scalar q := by ring1
    _ = 0 - AlgElem.scalar q := by rw [← h]
    _ = -(AlgElem.scalar q) := by ring1

private theorem cancel_nat_mul {d : Nat} {A : FinAlgebra Rational d}
    (n : Nat) (hn : (n : Rational) ≠ 0) (y : AlgElem A) (hy : (n : AlgElem A) * y = 0) : y = 0 := by
  have hInv : (n : Rational)⁻¹ * (n : Rational) = 1 := by
    rw [mul_comm]; exact ExplicitField.mul_inv_cancel (n : Rational) hn
  have hSc : AlgElem.scalar (A := A) (n : Rational)⁻¹ * (n : AlgElem A) = 1 := by
    rw [← scalar_natCast_eq n, ← AlgElem.scalar_mul, hInv, AlgElem.scalar_one]
  calc y = (AlgElem.scalar (n : Rational)⁻¹ * (n : AlgElem A)) * y := by rw [hSc, one_mul]
    _ = AlgElem.scalar (n : Rational)⁻¹ * ((n : AlgElem A) * y) := by rw [mul_assoc]
    _ = 0 := by rw [hy, mul_zero]

private theorem nat_mul_smul_inv {d : Nat} {A : FinAlgebra Rational d}
    (n : Nat) (hn : (n : Rational) ≠ 0) (y : AlgElem A) :
    (n : AlgElem A) * AlgElem.smul (n : Rational)⁻¹ y = y := by
  have hInv : (n : Rational) * (n : Rational)⁻¹ = 1 := ExplicitField.mul_inv_cancel (n : Rational) hn
  rw [← scalar_natCast_eq n, ← AlgElem.scalar_mul_eq_smul, ← mul_assoc, ← AlgElem.scalar_mul,
    hInv, AlgElem.scalar_one, one_mul]

private theorem rat_nat_ne_zero (n : Nat) (hn : 0 < n) : (n : Rational) ≠ 0 := by
  intro h0
  have h1 : ((n : Int) : Rational) = ((0 : Int) : Rational) := by
    rw [intCast_eq_fromInt, intCast_eq_fromInt, ← natCast_eq_fromInt]; exact h0
  have h2 := intCast_injective_direct h1
  omega0

-- Pure commutative-ring steps for Gauss's regular 17-gon period tower (factored outside heavy contexts!)
private theorem gauss17_w_sq {R : Type*} [CommRing R] {u v w : R}
    (hu2 : u ^ 2 = 17) (hv2 : v ^ 2 = 34 - 2 * u) (hwRel : 68 * w = u * (17 + u) * v) :
    4624 * (w ^ 2 - (34 + 2 * u)) = 0 := by
  calc 4624 * (w ^ 2 - (34 + 2 * u))
      = (68 * w) ^ 2 - 4624 * (34 + 2 * u) := by ring1
    _ = (u * (17 + u) * v) ^ 2 - 4624 * (34 + 2 * u) := by rw [hwRel]
    _ = u ^ 2 * (17 + u) ^ 2 * v ^ 2 - 4624 * (34 + 2 * u) := by ring1
    _ = 17 * (17 + u) ^ 2 * (34 - 2 * u) - 4624 * (34 + 2 * u) := by rw [hu2, hv2]
    _ = 17 * (289 + 34 * u + u ^ 2) * (34 - 2 * u) - 4624 * (34 + 2 * u) := by ring1
    _ = 17 * (289 + 34 * u + 17) * (34 - 2 * u) - 4624 * (34 + 2 * u) := by rw [hu2]
    _ = 17 * (10404 + 544 * u - 68 * u ^ 2) - 4624 * (34 + 2 * u) := by ring1
    _ = 17 * (10404 + 544 * u - 68 * 17) - 4624 * (34 + 2 * u) := by rw [hu2]
    _ = 0 := by ring1

private theorem gauss17_vw {R : Type*} [CommRing R] {u v w : R}
    (hu2 : u ^ 2 = 17) (hv2 : v ^ 2 = 34 - 2 * u) (hwRel : 68 * w = u * (17 + u) * v) :
    68 * (v * w - 8 * u) = 0 := by
  calc 68 * (v * w - 8 * u)
      = v * (68 * w) - 544 * u := by ring1
    _ = v * (u * (17 + u) * v) - 544 * u := by rw [hwRel]
    _ = u * (17 + u) * v ^ 2 - 544 * u := by ring1
    _ = u * (17 + u) * (34 - 2 * u) - 544 * u := by rw [hv2]
    _ = 578 * u - 2 * u * u ^ 2 - 544 * u := by ring1
    _ = 578 * u - 2 * u * 17 - 544 * u := by rw [hu2]
    _ = 0 := by ring1

private theorem gauss17_step3 {R : Type*} [CommRing R] {u v w z x : R}
    (hu2 : u ^ 2 = 17) (hv2 : v ^ 2 = 34 - 2 * u)
    (hz2 : z ^ 2 = 68 + 12 * u + 2 * (u - 1) * v - 16 * w) (h8x : 8 * x = -1 + u + v + z) :
    16 * (4 * x ^ 2 - (-1 + u + v) * x + (-1 - u + w)) = 0 := by
  calc 16 * (4 * x ^ 2 - (-1 + u + v) * x + (-1 - u + w))
      = (8 * x) ^ 2 - 2 * (-1 + u + v) * (8 * x) + 16 * (-1 - u + w) := by ring1
    _ = (-1 + u + v + z) ^ 2 - 2 * (-1 + u + v) * (-1 + u + v + z) + 16 * (-1 - u + w) := by rw [h8x]
    _ = z ^ 2 - (-1 + u + v) ^ 2 + 16 * (-1 - u + w) := by ring1
    _ = (68 + 12 * u + 2 * (u - 1) * v - 16 * w) - (1 - 2 * u + u ^ 2 + v ^ 2 + 2 * (u - 1) * v) +
          16 * (-1 - u + w) := by rw [hz2]; ring1
    _ = (68 + 12 * u - 16 * w) - (1 - 2 * u + 17 + (34 - 2 * u)) + 16 * (-1 - u + w) := by
          rw [hu2, hv2]; ring1
    _ = 0 := by ring1

private theorem gauss17_poly_scaled {R : Type*} [CommRing R] {u v w x : R}
    (hu2 : u ^ 2 = 17) (hv2 : v ^ 2 = 34 - 2 * u) (hw2 : w ^ 2 = 34 + 2 * u) (hvw : v * w = 8 * u)
    (hStep3 : 4 * x ^ 2 - (-1 + u + v) * x + (-1 - u + w) = 0) :
    256 * (x ^ 8 + x ^ 7 - 7 * x ^ 6 - 6 * x ^ 5 + 15 * x ^ 4 + 10 * x ^ 3 - 10 * x ^ 2 - 4 * x + 1) = 0 := by
  have hVW : 4 * x ^ 2 + (1 - u) * x - 1 - u = v * x - w := by
    calc 4 * x ^ 2 + (1 - u) * x - 1 - u
        = (4 * x ^ 2 - (-1 + u + v) * x + (-1 - u + w)) + (v * x - w) := by ring1
      _ = v * x - w := by rw [hStep3, zero_add]
  have hElim1 : (4 * x ^ 2 + (1 - u) * x - 1 - u) ^ 2 =
      (34 - 2 * u) * x ^ 2 - 16 * u * x + (34 + 2 * u) := by
    rw [hVW]
    calc (v * x - w) ^ 2 = v ^ 2 * x ^ 2 - 2 * (v * w) * x + w ^ 2 := by ring1
      _ = (34 - 2 * u) * x ^ 2 - 2 * (8 * u) * x + (34 + 2 * u) := by rw [hv2, hvw, hw2]
      _ = (34 - 2 * u) * x ^ 2 - 16 * u * x + (34 + 2 * u) := by ring1
  have hDiff : (4 * x ^ 2 + (1 - u) * x - 1 - u) ^ 2 -
      ((34 - 2 * u) * x ^ 2 - 16 * u * x + (34 + 2 * u)) = 0 := by rw [hElim1]; ring1
  have hElim2 : 8 * (2 * x ^ 4 + x ^ 3 - 3 * x ^ 2 + 4 * x - 2) = 8 * (u * (x ^ 3 + x ^ 2 - 2 * x)) := by
    have hExp : 8 * (2 * x ^ 4 + x ^ 3 - 3 * x ^ 2 + 4 * x - 2) - 8 * (u * (x ^ 3 + x ^ 2 - 2 * x)) = 0 := by
      calc 8 * (2 * x ^ 4 + x ^ 3 - 3 * x ^ 2 + 4 * x - 2) - 8 * (u * (x ^ 3 + x ^ 2 - 2 * x))
          = (4 * x ^ 2 + (1 - u) * x - 1 - u) ^ 2 -
              ((34 - 2 * u) * x ^ 2 - 16 * u * x + (34 + 2 * u)) -
              (u ^ 2 - 17) * (x + 1) ^ 2 := by ring1
        _ = 0 := by rw [hDiff, hu2]; ring1
    calc 8 * (2 * x ^ 4 + x ^ 3 - 3 * x ^ 2 + 4 * x - 2)
        = (8 * (2 * x ^ 4 + x ^ 3 - 3 * x ^ 2 + 4 * x - 2) - 8 * (u * (x ^ 3 + x ^ 2 - 2 * x))) +
            8 * (u * (x ^ 3 + x ^ 2 - 2 * x)) := by ring1
      _ = 8 * (u * (x ^ 3 + x ^ 2 - 2 * x)) := by rw [hExp, zero_add]
  calc 256 * (x ^ 8 + x ^ 7 - 7 * x ^ 6 - 6 * x ^ 5 + 15 * x ^ 4 + 10 * x ^ 3 - 10 * x ^ 2 - 4 * x + 1)
      = (8 * (2 * x ^ 4 + x ^ 3 - 3 * x ^ 2 + 4 * x - 2)) ^ 2 -
          17 * (8 * (x ^ 3 + x ^ 2 - 2 * x)) ^ 2 := by ring1
    _ = (8 * (u * (x ^ 3 + x ^ 2 - 2 * x))) ^ 2 -
          17 * (8 * (x ^ 3 + x ^ 2 - 2 * x)) ^ 2 := by rw [hElim2]
    _ = (u ^ 2 - 17) * (8 * (x ^ 3 + x ^ 2 - 2 * x)) ^ 2 := by ring1
    _ = 0 := by rw [hu2]; ring1

/-- **Regular Pentagon (`2 cos(2π/5)`)**: explicit height-`1` purely quadratic tower over `ℚ`
solving `X^2 + X - 1 = 0`. -/
def regular_pentagon_constructible :
    Σ (A : FinAlgebra Rational 2),
      { T : PureRadicalTower Rational 1 2 A // T.IsQuadratic } ×
        { x : AlgElem A // evalPolyAlg pentagonCosPoly x = 0 } := by
  let T0 : PureRadicalTower Rational 0 1 (baseAlg Rational) := PureRadicalTower.nil
  let r1 : AlgElem (baseAlg Rational) := AlgElem.scalar 5
  let T1 := PureRadicalTower.snoc T0 2 (Nat.le_refl 2) r1
  let A := radicalStepAlg (baseAlg Rational) 2 (by decide) r1
  let u : AlgElem A := radicalGen (baseAlg Rational) 2 (Nat.le_refl 2) r1
  have hu2 : u ^ 2 = 5 := by
    have h := radicalGen_pow_eq (baseAlg Rational) 2 (Nat.le_refl 2) r1
    rw [h, (radicalBaseIncl (baseAlg Rational) 2 (by decide) r1).map_scalar 5]
    exact scalar_natCast_eq 5
  let x : AlgElem A := AlgElem.smul ((2 : Rational)⁻¹) (u - 1)
  have h2x : (2 : AlgElem A) * x = u - 1 :=
    nat_mul_smul_inv 2 (rat_nat_ne_zero 2 (by decide)) (u - 1)
  have hPoly0 : x ^ 2 + x - 1 = 0 := by
    apply cancel_nat_mul 4 (rat_nat_ne_zero 4 (by decide))
    calc (4 : AlgElem A) * (x ^ 2 + x - 1)
        = (2 * x) ^ 2 + 2 * (2 * x) - 4 := by ring1
      _ = (u - 1) ^ 2 + 2 * (u - 1) - 4 := by rw [h2x]
      _ = u ^ 2 - 5 := by ring1
      _ = 0 := by rw [hu2]; ring1
  have hxRoot : evalPolyAlg pentagonCosPoly x = 0 := by
    change ((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 1) * x + AlgElem.scalar (-1) = 0
    rw [scalar_neg_eq 1, AlgElem.scalar_one]
    calc ((0 * x + 1) * x + 1) * x + -1 = x ^ 2 + x - 1 := by ring1
      _ = 0 := hPoly0
  exact ⟨A, ⟨T1, ⟨rfl, trivial⟩⟩, ⟨x, hxRoot⟩⟩

/-- **Regular `17`-gon via Gauss's Explicit Height-`3` Real Quadratic Tower**:
Constructs an explicit height-`3` purely quadratic tower (`T.IsQuadratic`, rank `8 = 2^3`)
over `ℚ` via Gauss's period chain `u = √17`, `v = √(34 - 2u)`, `z = √(68 + 12u + 2(u-1)v - 16w)`
(where `w = u(17 + u)v / 68` satisfies `w^2 = 34 + 2u` inside `ℚ(u, v)`), and proves that
`x = (-1 + u + v + z) / 8` (`= 2 cos(2π/17)`) is an exact root of `heptadecagonCosPoly`. -/
def regular_heptadecagon_constructible :
    Σ (A : FinAlgebra Rational 8),
      { T : PureRadicalTower Rational 3 8 A // T.IsQuadratic } ×
        { x : AlgElem A // evalPolyAlg heptadecagonCosPoly x = 0 } := by
  let A0 := baseAlg Rational
  let T0 : PureRadicalTower Rational 0 1 A0 := PureRadicalTower.nil
  let r1 : AlgElem A0 := AlgElem.scalar 17
  let A1 := radicalStepAlg A0 2 (by decide) r1
  let T1 := PureRadicalTower.snoc T0 2 (Nat.le_refl 2) r1
  let u1 : AlgElem A1 := radicalGen A0 2 (Nat.le_refl 2) r1
  let r2 : AlgElem A1 := AlgElem.scalar 34 - AlgElem.smul 2 u1
  let A2 := radicalStepAlg A1 2 (by decide) r2
  let T2 := PureRadicalTower.snoc T1 2 (Nat.le_refl 2) r2
  let i12 : AlgHom A1 A2 := radicalBaseIncl A1 2 (by decide) r2
  let u2 : AlgElem A2 := i12.toFun u1
  let v2 : AlgElem A2 := radicalGen A1 2 (Nat.le_refl 2) r2
  let w2 : AlgElem A2 := AlgElem.smul ((68 : Rational)⁻¹) (u2 * (AlgElem.scalar 17 + u2) * v2)
  let r3 : AlgElem A2 := AlgElem.scalar 68 + AlgElem.smul 12 u2 +
    AlgElem.smul 2 ((u2 - 1) * v2) - AlgElem.smul 16 w2
  let A3 := radicalStepAlg A2 2 (by decide) r3
  let T3 := PureRadicalTower.snoc T2 2 (Nat.le_refl 2) r3
  let i23 : AlgHom A2 A3 := radicalBaseIncl A2 2 (by decide) r3
  let u : AlgElem A3 := i23.toFun u2
  let v : AlgElem A3 := i23.toFun v2
  let w : AlgElem A3 := i23.toFun w2
  let z : AlgElem A3 := radicalGen A2 2 (Nat.le_refl 2) r3
  have hu2 : u ^ 2 = 17 := by
    have h1 : u1 ^ 2 = AlgElem.scalar 17 := by
      have h := radicalGen_pow_eq A0 2 (Nat.le_refl 2) r1
      rw [h]; exact (radicalBaseIncl A0 2 (by decide) r1).map_scalar 17
    have h2 : u ^ 2 = AlgElem.scalar 17 := by
      dsimp only [u, u2]
      rw [← i23.map_pow, ← i12.map_pow, h1, i12.map_scalar, i23.map_scalar]
    rw [h2]; exact scalar_natCast_eq 17
  have hv2 : v ^ 2 = 34 - 2 * u := by
    have h1 : v2 ^ 2 = i12.toFun r2 := radicalGen_pow_eq A1 2 (Nat.le_refl 2) r2
    have h2 : v ^ 2 = i23.toFun (i12.toFun r2) := by
      dsimp only [v]; rw [← i23.map_pow, h1]
    dsimp only [r2] at h2
    rw [i12.map_sub, i12.map_scalar, i12.map_smul, i23.map_sub, i23.map_scalar, i23.map_smul,
      ← AlgElem.scalar_mul_eq_smul] at h2
    have h34 : AlgElem.scalar (A := A3) (34 : Rational) = 34 := scalar_natCast_eq 34
    have h2' : AlgElem.scalar (A := A3) (2 : Rational) = 2 := scalar_natCast_eq 2
    rw [h2, h34, h2']
  have hwRel : 68 * w = u * (17 + u) * v := by
    have hW : w = AlgElem.smul (68 : Rational)⁻¹ (u * (17 + u) * v) := by
      dsimp only [w, w2]
      have h17 : AlgElem.scalar (A := A3) (17 : Rational) = 17 := scalar_natCast_eq 17
      rw [i23.map_smul, i23.map_mul, i23.map_mul, i23.map_add, i23.map_scalar, h17]
    rw [hW]
    exact nat_mul_smul_inv 68 (rat_nat_ne_zero 68 (by decide)) (u * (17 + u) * v)
  have hw2 : w ^ 2 = 34 + 2 * u := by
    have h0 := cancel_nat_mul 4624 (rat_nat_ne_zero 4624 (by decide)) _ (gauss17_w_sq hu2 hv2 hwRel)
    calc w ^ 2 = (w ^ 2 - (34 + 2 * u)) + (34 + 2 * u) := by ring1
      _ = 34 + 2 * u := by rw [h0, zero_add]
  have hvw : v * w = 8 * u := by
    have h0 := cancel_nat_mul 68 (rat_nat_ne_zero 68 (by decide)) _ (gauss17_vw hu2 hv2 hwRel)
    calc v * w = (v * w - 8 * u) + 8 * u := by ring1
      _ = 8 * u := by rw [h0, zero_add]
  have hz2 : z ^ 2 = 68 + 12 * u + 2 * (u - 1) * v - 16 * w := by
    have h1 : z ^ 2 = i23.toFun r3 := radicalGen_pow_eq A2 2 (Nat.le_refl 2) r3
    dsimp only [r3] at h1
    rw [i23.map_sub, i23.map_add, i23.map_add, i23.map_scalar, i23.map_smul, i23.map_smul,
      i23.map_smul, i23.map_mul, i23.map_sub, i23.map_one,
      ← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul] at h1
    have h68c : AlgElem.scalar (A := A3) (68 : Rational) = 68 := scalar_natCast_eq 68
    have h12c : AlgElem.scalar (A := A3) (12 : Rational) = 12 := scalar_natCast_eq 12
    have h2c : AlgElem.scalar (A := A3) (2 : Rational) = 2 := scalar_natCast_eq 2
    have h16c : AlgElem.scalar (A := A3) (16 : Rational) = 16 := scalar_natCast_eq 16
    rw [h1, h68c, h12c, h2c, h16c]; dsimp only [u, v, w]; ring1
  let x : AlgElem A3 := AlgElem.smul ((8 : Rational)⁻¹) (-1 + u + v + z)
  have h8x : 8 * x = -1 + u + v + z :=
    nat_mul_smul_inv 8 (rat_nat_ne_zero 8 (by decide)) (-1 + u + v + z)
  have hStep3 : 4 * x ^ 2 - (-1 + u + v) * x + (-1 - u + w) = 0 :=
    cancel_nat_mul 16 (rat_nat_ne_zero 16 (by decide)) _ (gauss17_step3 hu2 hv2 hz2 h8x)
  have hPoly0 : x ^ 8 + x ^ 7 - 7 * x ^ 6 - 6 * x ^ 5 + 15 * x ^ 4 + 10 * x ^ 3 - 10 * x ^ 2 - 4 * x + 1 = 0 :=
    cancel_nat_mul 256 (rat_nat_ne_zero 256 (by decide)) _ (gauss17_poly_scaled hu2 hv2 hw2 hvw hStep3)
  have hxRoot : evalPolyAlg heptadecagonCosPoly x = 0 := by
    change (((((((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 1) * x + AlgElem.scalar (-7)) * x +
      AlgElem.scalar (-6)) * x + AlgElem.scalar 15) * x + AlgElem.scalar 10) * x +
      AlgElem.scalar (-10)) * x + AlgElem.scalar (-4)) * x + AlgElem.scalar 1) = 0
    have h7c : AlgElem.scalar (A := A3) (7 : Rational) = 7 := scalar_natCast_eq 7
    have h6c : AlgElem.scalar (A := A3) (6 : Rational) = 6 := scalar_natCast_eq 6
    have h15c : AlgElem.scalar (A := A3) (15 : Rational) = 15 := scalar_natCast_eq 15
    have h10c : AlgElem.scalar (A := A3) (10 : Rational) = 10 := scalar_natCast_eq 10
    have h4c : AlgElem.scalar (A := A3) (4 : Rational) = 4 := scalar_natCast_eq 4
    rw [scalar_neg_eq 7, scalar_neg_eq 6, scalar_neg_eq 10, scalar_neg_eq 4,
      AlgElem.scalar_one, h7c, h6c, h15c, h10c, h4c]
    calc ((((((((0 * x + 1) * x + 1) * x + -7) * x + -6) * x + 15) * x + 10) * x + -10) * x + -4) * x + 1
        = x ^ 8 + x ^ 7 - 7 * x ^ 6 - 6 * x ^ 5 + 15 * x ^ 4 + 10 * x ^ 3 - 10 * x ^ 2 - 4 * x + 1 := by ring1
      _ = 0 := hPoly0
  exact ⟨A3, ⟨T3, ⟨rfl, rfl, rfl, trivial⟩⟩, ⟨x, hxRoot⟩⟩

end Purelib.Algebra.Galois

end
