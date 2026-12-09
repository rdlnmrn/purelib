module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Algebra.Ring.Int
public import Purelib.Data.Nat.GCD.Scalar
public import Purelib.NumberTheory.Totient
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Data.List.Range.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Remainder
import Purelib.Data.Nat.Remainder.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact algebraic Dirichlet characters (`DirichletChar`)

Tier 0 constructive formalization of Dirichlet characters modulo `q ≥ 1` valued in any
commutative ring `R` (zero `ComplexVal`, zero roots of unity, zero quotients, zero axioms):

- `DirichletChar q R`: periodic modulo `q`, completely multiplicative, `val 1 = 1`, and
  vanishing whenever `gcd n q ≠ 1`. Real quadratic characters live natively in `ℤ` (and lift
  to `ℚ`, `ℚ(i)`, or any `CommRing R` via `mapInt`).
- Constructors: `trivial` (`q = 1`, Riemann `ζ`), `principal q`, explicit quadratic characters
  `chi3`, `chi4` (Leibniz), `chi5`, character product `mul`, and pushforward `mapInt`.
- **Exact algebraic character orthogonality**:
  - `periodSum_principal`: `∑_{a=0}^{q-1} χ₀(a) = totient q`.
  - `periodSum_eq_zero_of_nontrivial`: if `∃ u`, `gcd u q = 1` with `χ(u) - 1` a non-zero-divisor,
    then `∑_{a=0}^{q-1} χ(a) = 0` (proved by an explicit modular unit-shift bijection via
    `GCD.Extended.compute`, with zero complex exponentials).
- **Periodic partial-sum reduction**: `prefixSum_mod_of_periodSum_zero` reduces every partial sum
  `∑_{a=0}^{N-1} χ(a)` to `∑_{a=0}^{(N % q)-1} χ(a)` (key for exact Abel summation bounds on
  `Re(s) > 0`).
- **Exact algebraic Gauss sum**: `gaussSum χ ζ := ∑_{a=0}^{q-1} χ(a) ζ^a`.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.NumberTheory

set_option genInjectivity false in
/-- A Dirichlet character modulo `q ≥ 1` valued in a commutative ring `R`. -/
public structure DirichletChar (q : Nat) (R : Type*) [CommRing R] where
  /-- Modulus positivity witness. -/
  q_pos : 0 < q
  /-- Character evaluation on natural numbers. -/
  val : Nat → R
  /-- Completely multiplicative: `χ(m * n) = χ(m) * χ(n)`. -/
  val_mul : ∀ m n : Nat, val (m * n) = val m * val n
  /-- Normalization `χ(1) = 1`. -/
  val_one : val 1 = 1
  /-- Periodicity modulo `q`: `χ(n + q) = χ(n)`. -/
  val_periodic : ∀ n : Nat, val (n + q) = val n
  /-- Vanishing on non-coprime residues: `gcd q n ≠ 1 → χ(n) = 0`. -/
  val_eq_zero_of_not_coprime : ∀ n : Nat, Scalar.gcd q n ≠ 1 → val n = 0

constructive_injectivity DirichletChar

namespace DirichletChar

variable {q : Nat} {R : Type*} [CommRing R]

/-- Periodicity by any multiple `k * q`. -/
public theorem val_add_mul_mod (χ : DirichletChar q R) (n : Nat) :
    ∀ k : Nat, χ.val (n + k * q) = χ.val n
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1 => by
      have hStep : n + (k + 1) * q = (n + k * q) + q := by
        rw [Multiplication.right_distrib, Nat.one_mul, Nat.add_assoc]
      rw [hStep, χ.val_periodic, val_add_mul_mod χ n k]

/-- Character evaluation depends only on `n % q`. -/
public theorem val_mod (χ : DirichletChar q R) (n : Nat) :
    χ.val (n % q) = χ.val n := by
  have hDiv : n % q + (n / q) * q = n := by
    have h := Division.mod_add_div n q
    rw [Nat.mul_comm] at h
    exact h
  calc
    χ.val (n % q) = χ.val (n % q + (n / q) * q) := (χ.val_add_mul_mod (n % q) (n / q)).symm
    _ = χ.val n := by rw [hDiv]

/-- Character evaluation on natural powers: `χ(n^k) = χ(n)^k`. -/
public theorem val_pow (χ : DirichletChar q R) (n : Nat) :
    ∀ k : Nat, χ.val (n ^ k) = (χ.val n) ^ k
  | 0 => by rw [Nat.pow_zero, pow_zero, χ.val_one]
  | k + 1 => by rw [Nat.pow_succ, pow_succ, χ.val_mul, val_pow χ n k]

private def findHit (f : Nat → Nat) (target : Nat) : Nat → Option Nat
  | 0 => if f 0 = target then some 0 else none
  | k + 1 => if f (k + 1) = target then some (k + 1) else findHit f target k

private theorem findHit_some {f : Nat → Nat} {t : Nat} :
    ∀ {n k : Nat}, findHit f t n = some k → k ≤ n ∧ f k = t ∧ ∀ j, k < j → j ≤ n → f j ≠ t
  | 0, k, h => by
      unfold findHit at h
      by_cases hf : f 0 = t
      · rw [ite_eq_left hf] at h
        cases h
        exact ⟨Nat.le_refl 0, hf, fun j hj h0 => by omega0⟩
      · rw [ite_eq_right hf] at h; cases h
  | n + 1, k, h => by
      unfold findHit at h
      by_cases hf : f (n + 1) = t
      · rw [ite_eq_left hf] at h
        cases h
        exact ⟨Nat.le_refl _, hf, fun j hj hLe => by omega0⟩
      · rw [ite_eq_right hf] at h
        rcases findHit_some h with ⟨hkLe, hfk, hAbove⟩
        refine ⟨Nat.le_trans hkLe (Nat.le_succ n), hfk, fun j hkj hjLe => ?_⟩
        cases Nat.lt_or_eq_of_le hjLe with
        | inl hLt => exact hAbove j hkj (by omega0)
        | inr hEq => subst hEq; exact hf

private theorem findHit_none {f : Nat → Nat} {t : Nat} :
    ∀ {n : Nat}, findHit f t n = none → ∀ k, k ≤ n → f k ≠ t
  | 0, h, k, hk => by
      unfold findHit at h
      have hk0 : k = 0 := by omega0
      subst hk0
      by_cases hf : f 0 = t
      · rw [ite_eq_left hf] at h; cases h
      · exact hf
  | n + 1, h, k, hk => by
      unfold findHit at h
      by_cases hf : f (n + 1) = t
      · rw [ite_eq_left hf] at h; cases h
      · rw [ite_eq_right hf] at h
        cases Nat.lt_or_eq_of_le hk with
        | inl hLt => exact findHit_none h k (by omega0)
        | inr hEq => subst hEq; exact hf

private theorem finite_pigeonhole_nat :
    ∀ (m : Nat) (f : Nat → Nat), (∀ k, k ≤ m → f k < m) →
      ∃ i j : Nat, i < j ∧ j ≤ m ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | m + 1, f, hf => by
      by_cases hTop : f (m + 1) = m
      · cases hHit : findHit f m m with
        | some k =>
            rcases findHit_some hHit with ⟨hkLe, hfk, _⟩
            exact ⟨k, m + 1, by omega0, Nat.le_refl _, hfk.trans hTop.symm⟩
        | none =>
            have hBelow : ∀ k, k ≤ m → f k < m := fun k hk => by
              have hLt := hf k (Nat.le_trans hk (Nat.le_succ m))
              have hNe := findHit_none hHit k hk
              omega0
            rcases finite_pigeonhole_nat m f hBelow with ⟨i, j, hij, hjm, hEq⟩
            exact ⟨i, j, hij, Nat.le_trans hjm (Nat.le_succ m), hEq⟩
      · cases hHit : findHit f m m with
        | none =>
            have hBelow : ∀ k, k ≤ m → f k < m := fun k hk => by
              have hLt := hf k (Nat.le_trans hk (Nat.le_succ m))
              have hNe := findHit_none hHit k hk
              omega0
            rcases finite_pigeonhole_nat m f hBelow with ⟨i, j, hij, hjm, hEq⟩
            exact ⟨i, j, hij, Nat.le_trans hjm (Nat.le_succ m), hEq⟩
        | some k0 =>
            rcases findHit_some hHit with ⟨hk0Le, hfk0, hAbove⟩
            have hCheck : (∃ k1, k1 < k0 ∧ f k1 = m) ∨ (∀ k, k ≤ m → k ≠ k0 → f k ≠ m) := by
              cases k0 with
              | zero =>
                  exact Or.inr (fun k hk hNe => hAbove k (by omega0) hk)
              | succ k0' =>
                  cases hHit2 : findHit f m k0' with
                  | some k1 =>
                      rcases findHit_some hHit2 with ⟨hk1Le, hfk1, _⟩
                      exact Or.inl ⟨k1, by omega0, hfk1⟩
                  | none =>
                      refine Or.inr (fun k hk hNe => ?_)
                      cases Nat.lt_or_gt_of_ne hNe with
                      | inl hLt => exact findHit_none hHit2 k (by omega0)
                      | inr hGt => exact hAbove k hGt hk
            rcases hCheck with ⟨k1, hk1Lt, hfk1⟩ | hUnique
            · exact ⟨k1, k0, hk1Lt, Nat.le_trans hk0Le (Nat.le_succ m), hfk1.trans hfk0.symm⟩
            · let g : Nat → Nat := fun k => if k = k0 then f (m + 1) else f k
              have hgBelow : ∀ k, k ≤ m → g k < m := fun k hk => by
                dsimp only [g]
                by_cases hEq : k = k0
                · rw [ite_eq_left hEq]
                  have hLt := hf (m + 1) (Nat.le_refl _)
                  omega0
                · rw [ite_eq_right hEq]
                  have hLt := hf k (Nat.le_trans hk (Nat.le_succ m))
                  have hNe := hUnique k hk hEq
                  omega0
              rcases finite_pigeonhole_nat m g hgBelow with ⟨i, j, hij, hjm, hEq⟩
              dsimp only [g] at hEq
              by_cases hi : i = k0
              · have hj : j ≠ k0 := by omega0
                rw [ite_eq_left hi, ite_eq_right hj] at hEq
                exact ⟨j, m + 1, by omega0, Nat.le_refl _, hEq.symm⟩
              · by_cases hj : j = k0
                · rw [ite_eq_right hi, ite_eq_left hj] at hEq
                  exact ⟨i, m + 1, by omega0, Nat.le_refl _, hEq⟩
                · rw [ite_eq_right hi, ite_eq_right hj] at hEq
                  exact ⟨i, j, hij, Nat.le_trans hjm (Nat.le_succ m), hEq⟩

/-- **Universal Dirichlet character power recurrence** over any commutative ring `R`:
for every `χ : DirichletChar q R` and `n : Nat`, there exist `i < j ≤ q` such that
`(χ.val n) ^ j = (χ.val n) ^ i` (from constructive finite pigeonhole on `n ^ k % q`). -/
public theorem val_pow_eq_pow (χ : DirichletChar q R) (n : Nat) :
    ∃ i j : Nat, i < j ∧ j ≤ q ∧ (χ.val n) ^ j = (χ.val n) ^ i := by
  have hModLt : ∀ k, k ≤ q → n ^ k % q < q := fun k _ => Nat.mod_lt (n ^ k) χ.q_pos
  rcases finite_pigeonhole_nat q (fun k => n ^ k % q) hModLt with ⟨i, j, hij, hjq, hModEq⟩
  refine ⟨i, j, hij, hjq, ?_⟩
  calc
    (χ.val n) ^ j = χ.val (n ^ j) := (χ.val_pow n j).symm
    _ = χ.val (n ^ j % q) := (χ.val_mod (n ^ j)).symm
    _ = χ.val (n ^ i % q) := by rw [hModEq]
    _ = χ.val (n ^ i) := χ.val_mod (n ^ i)
    _ = (χ.val n) ^ i := χ.val_pow n i

/-- `χ(0) = 0` whenever `q ≥ 2` (and `χ(0) = 1` for the trivial mod-1 character). -/
public theorem val_zero_of_two_le (χ : DirichletChar q R) (hq : 2 ≤ q) : χ.val 0 = 0 := by
  apply χ.val_eq_zero_of_not_coprime 0
  have hGcd : Scalar.gcd q 0 = q := by
    rw [Scalar.gcd_eq_gcdAux]
    cases q with
    | zero => omega0
    | succ _ => rfl
  rw [hGcd]; omega0

/-- Even parity predicate: `χ(q - 1) = 1`. -/
public def IsEven (χ : DirichletChar q R) : Prop :=
  χ.val (q - 1) = 1

/-- Odd parity predicate: `χ(q - 1) = -1`. -/
public def IsOdd (χ : DirichletChar q R) : Prop :=
  χ.val (q - 1) = -1

/-- Parity symmetry: for every `1 ≤ a < q`, `χ(q - a) = χ(q - 1) * χ(a)`. -/
public theorem val_sub_eq_mul_parity (χ : DirichletChar q R) {a : Nat} (ha : a ≤ q) :
    χ.val (q - a) = χ.val (q - 1) * χ.val a := by
  have hMod : ((q - 1) * a) % q = (q - a) % q := by
    have hPos : 0 < q := χ.q_pos
    have hEq : (q - 1) * a + a = a * q := by
      calc (q - 1) * a + a = (q - 1) * a + 1 * a := by rw [Nat.one_mul]
        _ = ((q - 1) + 1) * a := (Multiplication.right_distrib (q - 1) 1 a).symm
        _ = q * a := by rw [Nat.sub_add_cancel hPos]
        _ = a * q := Nat.mul_comm q a
    cases Nat.eq_zero_or_pos a with
    | inl ha0 =>
        subst ha0; rw [Nat.mul_zero, Nat.sub_zero]
        have hqq : q % q = 0 := by
          have := Remainder.mul_add_mod q 1 0
          rw [Nat.mul_one, Nat.add_zero] at this
          exact this
        rw [hqq]; rfl
    | inr haPos =>
        have hDecomp : (q - 1) * a = (a - 1) * q + (q - a) := by
          have h1 : (a - 1) * q + q = a * q := by
            have := (Multiplication.right_distrib (a - 1) 1 q).symm
            rw [Nat.one_mul, Nat.sub_add_cancel haPos] at this
            exact this
          omega0
        rw [hDecomp]
        have hM := Remainder.mul_add_mod q (a - 1) (q - a)
        rw [Nat.mul_comm] at hM
        exact hM
  calc
    χ.val (q - a) = χ.val ((q - a) % q) := (χ.val_mod (q - a)).symm
    _ = χ.val (((q - 1) * a) % q) := by rw [← hMod]
    _ = χ.val ((q - 1) * a) := χ.val_mod ((q - 1) * a)
    _ = χ.val (q - 1) * χ.val a := χ.val_mul (q - 1) a

/-- Pushforward of an integer-valued Dirichlet character into any commutative ring `R`. -/
@[expose] public def mapInt {q : Nat} (χ : DirichletChar q Int) : DirichletChar q R where
  q_pos := χ.q_pos
  val n := (χ.val n : R)
  val_mul m n := by rw [χ.val_mul m n, Ring.IntCast.intCast_mul]
  val_one := by rw [χ.val_one, Int.cast_one]
  val_periodic n := by rw [χ.val_periodic n]
  val_eq_zero_of_not_coprime n h := by rw [χ.val_eq_zero_of_not_coprime n h, Ring.IntCast.cast_zero]

/-- Pointwise product of two Dirichlet characters of the same modulus. -/
@[expose] public def mul (χ₁ χ₂ : DirichletChar q R) : DirichletChar q R where
  q_pos := χ₁.q_pos
  val n := χ₁.val n * χ₂.val n
  val_mul m n := by rw [χ₁.val_mul, χ₂.val_mul]; ring1
  val_one := by rw [χ₁.val_one, χ₂.val_one, _root_.mul_one]
  val_periodic n := by rw [χ₁.val_periodic, χ₂.val_periodic]
  val_eq_zero_of_not_coprime n h := by
    rw [χ₁.val_eq_zero_of_not_coprime n h, MulZeroClass.zero_mul]

private theorem nat_dvd_of_int_dvd {a b : Nat} (h : (a : Int) ∣ (b : Int)) : a ∣ b := by
  rcases h with ⟨k, hk⟩
  cases k with
  | ofNat m =>
      refine ⟨m, ?_⟩
      apply Int.ofNat.inj
      change (b : Int) = ((a * m : Nat) : Int)
      rw [Int.natCast_mul]
      exact hk
  | negSucc m =>
      cases a with
      | zero =>
          rw [Int.natCast_zero, Purelib.Data.Int.Arithmetic.zero_mul] at hk
          have hb0 : b = 0 := Int.ofNat.inj hk
          subst hb0; exact Divisibility.refl 0
      | succ a' =>
          have hNeg : ((a' + 1 : Nat) : Int) * Int.negSucc m =
              -(((a' + 1) * (m + 1) : Nat) : Int) := by
            have hNS : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
            rw [hNS, Int.natCast_mul]; ring1
          rw [hNeg] at hk
          have hPos : 0 < (a' + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos a') (Nat.succ_pos m)
          omega0

private theorem nat_dvd_antisymm {a b : Nat} (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  cases Nat.eq_zero_or_pos a with
  | inl ha0 => subst ha0; exact (Nat.eq_zero_of_zero_dvd hab).symm
  | inr haPos =>
      cases Nat.eq_zero_or_pos b with
      | inl hb0 => subst hb0; exact Nat.eq_zero_of_zero_dvd hba
      | inr hbPos =>
          have h1 := Divisibility.le_of_dvd hbPos hab
          have h2 := Divisibility.le_of_dvd haPos hba
          omega0

private theorem gcd_add_left (q n : Nat) : Scalar.gcd q (n + q) = Scalar.gcd q n := by
  have h1 : Scalar.gcd q (n + q) = (Extended.compute q (n + q)).gcd := Scalar.gcd_eq_compute q (n + q)
  have h2 : Scalar.gcd q n = (Extended.compute q n).gcd := Scalar.gcd_eq_compute q n
  have hS1 := Extended.compute_spec q (n + q)
  have hS2 := Extended.compute_spec q n
  have hDvd12 : (Extended.compute q (n + q)).gcd ∣ (Extended.compute q n).gcd := by
    have hDq : (Extended.compute q (n + q)).gcd ∣ q := hS1.2.1
    have hDnq : (Extended.compute q (n + q)).gcd ∣ n + q := hS1.2.2
    have hDn : (Extended.compute q (n + q)).gcd ∣ n := by
      rcases hDq with ⟨a, ha⟩
      rcases hDnq with ⟨b, hb⟩
      refine ⟨b - a, ?_⟩
      have : (Extended.compute q (n + q)).gcd * b = n + (Extended.compute q (n + q)).gcd * a := by
        rw [← ha, ← hb]
      rw [Multiplication.left_sub_distrib]; omega0
    apply nat_dvd_of_int_dvd
    rw [hS2.1]
    rcases hDq with ⟨a, ha⟩
    rcases hDn with ⟨b, hb⟩
    refine ⟨(Extended.compute q n).left * (a : Int) + (Extended.compute q n).right * (b : Int), ?_⟩
    have ha' : (q : Int) = ((Extended.compute q (n + q)).gcd : Int) * (a : Int) :=
      (congrArg Int.ofNat ha).trans (Int.natCast_mul _ _)
    have hb' : (n : Int) = ((Extended.compute q (n + q)).gcd : Int) * (b : Int) :=
      (congrArg Int.ofNat hb).trans (Int.natCast_mul _ _)
    rw [ha', hb']; ring1
  have hDvd21 : (Extended.compute q n).gcd ∣ (Extended.compute q (n + q)).gcd := by
    have hDq : (Extended.compute q n).gcd ∣ q := hS2.2.1
    have hDn : (Extended.compute q n).gcd ∣ n := hS2.2.2
    have hDnq : (Extended.compute q n).gcd ∣ n + q := by
      rcases hDq with ⟨a, ha⟩; rcases hDn with ⟨b, hb⟩
      refine ⟨b + a, ?_⟩; rw [Nat.mul_add, ← ha, ← hb]
    apply nat_dvd_of_int_dvd
    rw [hS1.1]
    rcases hDq with ⟨a, ha⟩; rcases hDnq with ⟨b, hb⟩
    refine ⟨(Extended.compute q (n + q)).left * (a : Int) + (Extended.compute q (n + q)).right * (b : Int), ?_⟩
    have ha' : (q : Int) = ((Extended.compute q n).gcd : Int) * (a : Int) :=
      (congrArg Int.ofNat ha).trans (Int.natCast_mul _ _)
    have hb' : ((n + q : Nat) : Int) = ((Extended.compute q n).gcd : Int) * (b : Int) :=
      (congrArg Int.ofNat hb).trans (Int.natCast_mul _ _)
    rw [ha', hb']; ring1
  rw [h1, h2]
  exact nat_dvd_antisymm hDvd12 hDvd21

private theorem gcd_mul_eq_one_iff {q m n : Nat} :
    Scalar.gcd q (m * n) = 1 ↔ Scalar.gcd q m = 1 ∧ Scalar.gcd q n = 1 := by
  have hOneIff : ∀ x : Nat, Scalar.gcd q x = 1 ↔ ∃ a b : Int, a * (q : Int) + b * (x : Int) = 1 := by
    intro x
    constructor
    · intro h
      rw [Scalar.gcd_eq_compute] at h
      have hS := Extended.compute_spec q x
      exact ⟨(Extended.compute q x).left, (Extended.compute q x).right, by rw [← hS.1, h]; rfl⟩
    · rintro ⟨a, b, hab⟩
      rw [Scalar.gcd_eq_compute]
      have hS := Extended.compute_spec q x
      rcases hS.2.1 with ⟨kq, hkq⟩
      rcases hS.2.2 with ⟨kx, hkx⟩
      have hDvd1 : (Extended.compute q x).gcd ∣ 1 := by
        apply nat_dvd_of_int_dvd
        change ((Extended.compute q x).gcd : Int) ∣ (1 : Int)
        rw [← hab]
        refine ⟨a * (kq : Int) + b * (kx : Int), ?_⟩
        have h1 : (q : Int) = ((Extended.compute q x).gcd : Int) * (kq : Int) :=
          (congrArg Int.ofNat hkq).trans (Int.natCast_mul _ _)
        have h2 : (x : Int) = ((Extended.compute q x).gcd : Int) * (kx : Int) :=
          (congrArg Int.ofNat hkx).trans (Int.natCast_mul _ _)
        rw [h1, h2]; ring1
      exact Divisibility.eq_one_of_dvd_one hDvd1
  constructor
  · intro hmn
    rcases (hOneIff (m * n)).mp hmn with ⟨a, b, hab⟩
    rw [Int.natCast_mul] at hab
    refine ⟨(hOneIff m).mpr ⟨a, b * (n : Int), ?_⟩, (hOneIff n).mpr ⟨a, b * (m : Int), ?_⟩⟩
    · calc a * (q : Int) + b * (n : Int) * (m : Int) =
            a * (q : Int) + b * ((m : Int) * (n : Int)) := by ring1
        _ = 1 := hab
    · calc a * (q : Int) + b * (m : Int) * (n : Int) =
            a * (q : Int) + b * ((m : Int) * (n : Int)) := by ring1
        _ = 1 := hab
  · rintro ⟨hm, hn⟩
    rcases (hOneIff m).mp hm with ⟨a1, b1, h1⟩
    rcases (hOneIff n).mp hn with ⟨a2, b2, h2⟩
    apply (hOneIff (m * n)).mpr
    refine ⟨a1 * a2 * (q : Int) + a1 * b2 * (n : Int) + b1 * a2 * (m : Int), b1 * b2, ?_⟩
    rw [Int.natCast_mul]
    calc
      (a1 * a2 * (q : Int) + a1 * b2 * (n : Int) + b1 * a2 * (m : Int)) * (q : Int) +
          b1 * b2 * ((m : Int) * (n : Int)) =
        (a1 * (q : Int) + b1 * (m : Int)) * (a2 * (q : Int) + b2 * (n : Int)) := by ring1
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := by ring1

/-- The principal Dirichlet character `χ₀` modulo `q ≥ 1` (`1` if `gcd q n = 1`, else `0`). -/
@[expose] public def principal (q : Nat) (hq : 0 < q) : DirichletChar q R where
  q_pos := hq
  val n := if Scalar.gcd q n = 1 then 1 else 0
  val_mul m n := by
    by_cases hmn : Scalar.gcd q (m * n) = 1
    · rcases gcd_mul_eq_one_iff.mp hmn with ⟨hm, hn⟩
      rw [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn, _root_.mul_one]
    · rw [ite_eq_right hmn]
      by_cases hm : Scalar.gcd q m = 1
      · have hn : Scalar.gcd q n ≠ 1 := fun hn => hmn (gcd_mul_eq_one_iff.mpr ⟨hm, hn⟩)
        rw [ite_eq_left hm, ite_eq_right hn, MulZeroClass.mul_zero]
      · rw [ite_eq_right hm, MulZeroClass.zero_mul]
  val_one := by
    have h1 : Scalar.gcd q 1 = 1 := by
      rw [Scalar.gcd_eq_compute]
      have hS := Extended.compute_spec q 1
      exact Divisibility.eq_one_of_dvd_one hS.2.2
    rw [ite_eq_left h1]
  val_periodic n := by rw [gcd_add_left]
  val_eq_zero_of_not_coprime n h := ite_eq_right h

/-- The trivial Dirichlet character modulo `1` (gives the Riemann zeta function `ζ(s)`). -/
@[expose] public def trivial : DirichletChar 1 R :=
  principal 1 (Nat.zero_lt_one)

/-- `trivial.val n = 1` for every `n : Nat`. -/
@[simp] public theorem trivial_val (n : Nat) : (trivial (R := R)).val n = 1 := by
  unfold trivial principal
  have h1 : Scalar.gcd 1 n = 1 := by
    rw [Scalar.gcd_eq_compute]
    have hS := Extended.compute_spec 1 n
    exact Divisibility.eq_one_of_dvd_one hS.2.1
  exact ite_eq_left h1

/-! ### Explicit small quadratic characters over `ℤ` (lift to `ℚ`, `ℚ(i)`, or any ring via `mapInt`) -/

private theorem mul_mod_eq (m n q : Nat) : (m * n) % q = ((m % q) * (n % q)) % q := by
  rw [Remainder.Arithmetic.mul_mod_left, Remainder.Arithmetic.mul_mod_right]

private theorem gcd_mod_right (q n : Nat) : Scalar.gcd q (n % q) = Scalar.gcd q n := by
  have hDiv : n % q + (n / q) * q = n := by
    have := Division.mod_add_div n q; rw [Nat.mul_comm] at this; exact this
  have go : ∀ k r, Scalar.gcd q (r + k * q) = Scalar.gcd q r := by
    intro k r; induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ j ih =>
        have hStep : r + (j + 1) * q = (r + j * q) + q := by
          rw [Multiplication.right_distrib, Nat.one_mul, Nat.add_assoc]
        rw [hStep, gcd_add_left, ih]
  conv_rhs => rw [← hDiv]
  exact (go (n / q) (n % q)).symm

/-- Exact mod-3 odd quadratic character `χ₃ = (·/3)` over `ℤ`: `0, 1, -1`. -/
@[expose] public def chi3 : DirichletChar 3 Int where
  q_pos := by decide +kernel
  val n := match n % 3 with | 1 => 1 | 2 => -1 | _ => 0
  val_mul m n := by
    rw [mul_mod_eq]
    have hm : m % 3 < 3 := Nat.mod_lt m (by decide +kernel)
    have hn : n % 3 < 3 := Nat.mod_lt n (by decide +kernel)
    generalize m % 3 = a at hm ⊢
    generalize n % 3 = b at hn ⊢
    match a, b, hm, hn with
    | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
    | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
    | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => rfl
  val_one := rfl
  val_periodic n := by rw [Nat.add_mod_right]
  val_eq_zero_of_not_coprime n h := by
    rw [← gcd_mod_right 3 n] at h
    have hn : n % 3 < 3 := Nat.mod_lt n (by decide +kernel)
    generalize n % 3 = a at h hn ⊢
    match a, hn with
    | 0, _ => rfl
    | 1, _ => exact False.elim (h (by decide +kernel))
    | 2, _ => exact False.elim (h (by decide +kernel))

/-- Exact mod-4 odd quadratic character `χ₄` over `ℤ`: `0, 1, 0, -1` (Leibniz character). -/
@[expose] public def chi4 : DirichletChar 4 Int where
  q_pos := by decide +kernel
  val n := match n % 4 with | 1 => 1 | 3 => -1 | _ => 0
  val_mul m n := by
    rw [mul_mod_eq]
    have hm : m % 4 < 4 := Nat.mod_lt m (by decide +kernel)
    have hn : n % 4 < 4 := Nat.mod_lt n (by decide +kernel)
    generalize m % 4 = a at hm ⊢
    generalize n % 4 = b at hn ⊢
    match a, b, hm, hn with
    | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _
    | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _
    | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _
    | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 3, _, _ => rfl
  val_one := rfl
  val_periodic n := by rw [Nat.add_mod_right]
  val_eq_zero_of_not_coprime n h := by
    rw [← gcd_mod_right 4 n] at h
    have hn : n % 4 < 4 := Nat.mod_lt n (by decide +kernel)
    generalize n % 4 = a at h hn ⊢
    match a, hn with
    | 0, _ | 2, _ => rfl
    | 1, _ => exact False.elim (h (by decide +kernel))
    | 3, _ => exact False.elim (h (by decide +kernel))

/-- Exact mod-5 even quadratic character `χ₅ = (·/5)` over `ℤ`: `0, 1, -1, -1, 1`. -/
@[expose] public def chi5 : DirichletChar 5 Int where
  q_pos := by decide +kernel
  val n := match n % 5 with | 1 => 1 | 2 => -1 | 3 => -1 | 4 => 1 | _ => 0
  val_mul m n := by
    rw [mul_mod_eq]
    have hm : m % 5 < 5 := Nat.mod_lt m (by decide +kernel)
    have hn : n % 5 < 5 := Nat.mod_lt n (by decide +kernel)
    generalize m % 5 = a at hm ⊢
    generalize n % 5 = b at hn ⊢
    match a, b, hm, hn with
    | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _
    | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _ | 1, 4, _, _
    | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _ | 2, 4, _, _
    | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 3, _, _ | 3, 4, _, _
    | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 3, _, _ | 4, 4, _, _ => rfl
  val_one := rfl
  val_periodic n := by rw [Nat.add_mod_right]
  val_eq_zero_of_not_coprime n h := by
    rw [← gcd_mod_right 5 n] at h
    have hn : n % 5 < 5 := Nat.mod_lt n (by decide +kernel)
    generalize n % 5 = a at h hn ⊢
    match a, hn with
    | 0, _ => rfl
    | 1, _ => exact False.elim (h (by decide +kernel))
    | 2, _ => exact False.elim (h (by decide +kernel))
    | 3, _ => exact False.elim (h (by decide +kernel))
    | 4, _ => exact False.elim (h (by decide +kernel))

/-- `chi3` is odd (`chi3.val 2 = -1`). -/
public theorem chi3_isOdd : chi3.IsOdd := by rfl

/-- `chi4` is odd (`chi4.val 3 = -1`). -/
public theorem chi4_isOdd : chi4.IsOdd := by rfl

/-- `chi5` is even (`chi5.val 4 = 1`). -/
public theorem chi5_isEven : chi5.IsEven := by rfl

/-! ### Exact algebraic character orthogonality and periodic partial-sum reduction -/

/-- Complete period sum `∑_{a=0}^{q-1} χ(a)`. -/
@[expose] public def periodSum (χ : DirichletChar q R) : R :=
  Prefix.prefixSum q χ.val

private theorem prefixSum_eq_sumFin {K : Type*} [CommRing K] :
    ∀ (n : Nat) (f : Nat → K), Prefix.prefixSum n f = Fin.sumFin (fun i : _root_.Fin n => f i.val)
  | 0, _ => rfl
  | n + 1, f => by
      rw [Prefix.prefixSum_succ, Fin.sumFin_succ, prefixSum_eq_sumFin n (fun k => f (k + 1))]
      rfl

/-- Constructive modular inverse of `u` mod `q` from `Scalar.gcd q u = 1`: returns `v < q`
with `(u * v) % q = 1 % q`. -/
private theorem mod_inv_of_gcd_one {q u : Nat} (hq : 0 < q) (hGcd : Scalar.gcd q u = 1) :
    ∃ v : Nat, v < q ∧ (u * v) % q = 1 % q := by
  by_cases hq1 : q = 1
  · subst hq1; exact ⟨0, Nat.zero_lt_one, by rw [Nat.mul_zero]⟩
  have hq2 : 2 ≤ q := by omega0
  rw [Scalar.gcd_eq_compute] at hGcd
  have hBez := (Extended.compute_spec q u).1
  rw [hGcd] at hBez
  set a := (Extended.compute q u).left
  set b := (Extended.compute q u).right
  have hModInt : ∃ v : Nat, v < q ∧ ∃ k : Int, (v : Int) = b + k * (q : Int) := by
    cases hb : b with
    | ofNat m =>
        refine ⟨m % q, Nat.mod_lt m hq, -(Int.ofNat (m / q)), ?_⟩
        have hDiv := Division.mod_add_div m q
        have hInt : ((m % q : Nat) : Int) + (q : Int) * (((m / q : Nat) : Int)) = (m : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, hDiv]
        change ((m % q : Nat) : Int) = (m : Int) + -(((m / q : Nat) : Int)) * (q : Int)
        rw [← hInt]; ring1
    | negSucc m =>
        set r := (m + 1) % q
        by_cases hr0 : r = 0
        · refine ⟨0, hq, Int.ofNat ((m + 1) / q), ?_⟩
          have hDiv := Division.mod_add_div (m + 1) q
          have hMul : q * ((m + 1) / q) = m + 1 := by
            have : r = (m + 1) % q := rfl
            rw [hr0] at this; rw [← this, Nat.zero_add] at hDiv; exact hDiv
          have hInt : (q : Int) * (((m + 1) / q : Nat) : Int) = ((m + 1 : Nat) : Int) := by
            rw [← Int.natCast_mul, hMul]
          have hNeg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
          change (0 : Int) = Int.negSucc m + (((m + 1) / q : Nat) : Int) * (q : Int)
          rw [hNeg, ← hInt]; ring1
        · refine ⟨q - r, by have : r < q := Nat.mod_lt (m + 1) hq; omega0,
            Int.ofNat ((m + 1) / q + 1), ?_⟩
          have hDiv := Division.mod_add_div (m + 1) q
          have hRLt : r < q := Nat.mod_lt (m + 1) hq
          have hInt : ((r : Nat) : Int) + (q : Int) * (((m + 1) / q : Nat) : Int) =
              ((m + 1 : Nat) : Int) := by
            rw [← Int.natCast_mul, ← Int.natCast_add]; exact congrArg Int.ofNat hDiv
          have hSub : ((q - r : Nat) : Int) = (q : Int) - (r : Int) := by omega0
          have hNeg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
          have hCast : Int.ofNat ((m + 1) / q + 1) = (((m + 1) / q : Nat) : Int) + 1 :=
            Int.natCast_add ((m + 1) / q) 1
          rw [hSub, hNeg, hCast, ← hInt]; ring1
  rcases hModInt with ⟨v, hv, k, hvk⟩
  refine ⟨v, hv, ?_⟩
  have hUV : ((u * v : Nat) : Int) = 1 + (k * (u : Int) - a) * (q : Int) := by
    rw [Int.natCast_mul, hvk]
    calc (u : Int) * (b + k * (q : Int)) =
        (a * (q : Int) + b * (u : Int)) + (k * (u : Int) - a) * (q : Int) := by ring1
      _ = 1 + (k * (u : Int) - a) * (q : Int) := by rw [← hBez]; rfl
  cases hT : k * (u : Int) - a with
  | negSucc s =>
      rw [hT] at hUV
      have hNS : Int.negSucc s * (q : Int) = -(((s + 1) * q : Nat) : Int) := by
        have h1 : Int.negSucc s = -((s + 1 : Nat) : Int) := rfl
        rw [h1, Int.natCast_mul]; ring1
      rw [hNS] at hUV
      have hSq : 2 ≤ (s + 1) * q := by
        have : 1 * 2 ≤ (s + 1) * q := Nat.mul_le_mul (Nat.succ_pos s) hq2
        omega0
      omega0
  | ofNat t =>
      rw [hT] at hUV
      have hNat : u * v = 1 + t * q := by
        apply Int.ofNat.inj
        change ((u * v : Nat) : Int) = ((1 + t * q : Nat) : Int)
        rw [Int.natCast_add, Int.natCast_mul]
        exact hUV
      rw [hNat, Nat.add_comm]
      have hM := Remainder.mul_add_mod q t 1
      rw [Nat.mul_comm] at hM
      exact hM

/-- **Exact algebraic character orthogonality**:
if `χ` has a unit `u` (`gcd q u = 1`) such that `(χ.val u - 1)` is a non-zero-divisor in `R`,
then `∑_{a=0}^{q-1} χ(a) = 0`. Zero complex numbers or roots of unity are used. -/
public theorem periodSum_eq_zero_of_nontrivial (χ : DirichletChar q R) (u : Nat)
    (hGcd : Scalar.gcd q u = 1)
    (hCancel : ∀ x : R, (χ.val u - 1) * x = 0 → x = 0) :
    χ.periodSum = 0 := by
  rcases mod_inv_of_gcd_one χ.q_pos hGcd with ⟨v, _, huv⟩
  have hvu : (v * u) % q = 1 % q := by rw [Nat.mul_comm]; exact huv
  let bij : Data.Fin.Bijection q q := {
    forward := fun i => ⟨(u * i.val) % q, Nat.mod_lt _ χ.q_pos⟩
    backward := fun j => ⟨(v * j.val) % q, Nat.mod_lt _ χ.q_pos⟩
    backward_forward := fun i => by
      apply _root_.Fin.ext
      change (v * ((u * i.val) % q)) % q = i.val
      rw [Remainder.Arithmetic.mul_mod_right, ← Nat.mul_assoc,
        ← Remainder.Arithmetic.mul_mod_left, hvu,
        Remainder.Arithmetic.mul_mod_left, Nat.one_mul, Remainder.mod_eq_of_lt i.isLt]
    forward_backward := fun j => by
      apply _root_.Fin.ext
      change (u * ((v * j.val) % q)) % q = j.val
      rw [Remainder.Arithmetic.mul_mod_right, ← Nat.mul_assoc,
        ← Remainder.Arithmetic.mul_mod_left, huv,
        Remainder.Arithmetic.mul_mod_left, Nat.one_mul, Remainder.mod_eq_of_lt j.isLt]
  }
  have hShift : χ.val u * χ.periodSum = χ.periodSum := by
    unfold periodSum
    rw [prefixSum_eq_sumFin]
    have hDist : χ.val u * Fin.sumFin (fun i : _root_.Fin q => χ.val i.val) =
        Fin.sumFin (fun i : _root_.Fin q => χ.val u * χ.val i.val) := by
      have go : ∀ (n : Nat) (f : _root_.Fin n → R),
          χ.val u * Fin.sumFin f = Fin.sumFin (fun i => χ.val u * f i) := by
        intro n; induction n with
        | zero => intro _; exact MulZeroClass.mul_zero (χ.val u)
        | succ k ih =>
            intro f
            rw [Fin.sumFin_succ, Fin.sumFin_succ, _root_.mul_add, ih]
      exact go q (fun i => χ.val i.val)
    rw [hDist]
    have hCongr : Fin.sumFin (fun i : _root_.Fin q => χ.val u * χ.val i.val) =
        Fin.sumFin (fun i : _root_.Fin q => χ.val (bij.forward i).val) := by
      apply Fin.sumFin_congr; intro i
      rw [← χ.val_mul u i.val]
      exact (χ.val_mod (u * i.val)).symm
    rw [hCongr]
    exact Fin.sumFin_bijection bij (fun i : _root_.Fin q => χ.val i.val)
  apply hCancel
  calc
    (χ.val u - 1) * χ.periodSum = χ.val u * χ.periodSum - χ.periodSum := by ring1
    _ = χ.periodSum - χ.periodSum := by rw [hShift]
    _ = 0 := by ring1

/-- Exact period sum of the principal character modulo `q`: equals Euler's totient `φ(q)`. -/
public theorem periodSum_principal (q : Nat) (hq : 0 < q) :
    (principal (R := R) q hq).periodSum = (Totient.Basic.totient q : R) := by
  unfold periodSum principal Totient.Basic.totient
  have go : ∀ m : Nat,
      Prefix.prefixSum m (fun a => if Scalar.gcd q a = 1 then (1 : R) else 0) =
        (((List.range m).filter (fun a => Totient.Basic.gcdEquals q 1 a)).length : R) := by
    intro m; induction m with
    | zero =>
        rw [Prefix.prefixSum_zero]
        exact Nat.cast_zero.symm
    | succ k ih =>
        rw [Prefix.prefixSum_succ_last, ih, Data.List.Range.Basic.range_succ,
          Data.List.Filter.filter_append, List.length_append, NatCast.add]
        by_cases h1 : Scalar.gcd q k = 1
        · rw [ite_eq_left h1]
          have hEqT : Totient.Basic.gcdEquals q 1 k = true := by
            unfold Totient.Basic.gcdEquals; exact decide_eq_true h1
          have hLen : ([k].filter (fun a => Totient.Basic.gcdEquals q 1 a)).length = 1 := by
            rw [Data.List.Filter.filter_cons_of_pos hEqT]; rfl
          rw [hLen, Nat.cast_one]
        · rw [ite_eq_right h1]
          have hEqF : ¬ Totient.Basic.gcdEquals q 1 k = true := by
            unfold Totient.Basic.gcdEquals; intro ht; exact h1 (of_decide_eq_true ht)
          have hLen : ([k].filter (fun a => Totient.Basic.gcdEquals q 1 a)).length = 0 := by
            rw [Data.List.Filter.filter_cons_of_neg hEqF]; rfl
          rw [hLen, Nat.cast_zero]
  exact go q

/-- `periodSum chi3 = 0`, `periodSum chi4 = 0`, `periodSum chi5 = 0`. -/
public theorem periodSum_small_quadratics :
    chi3.periodSum = 0 ∧ chi4.periodSum = 0 ∧ chi5.periodSum = 0 := by decide +kernel

/-- Adding a full period `q` to a prefix sum adds `periodSum χ`. -/
public theorem prefixSum_add_period (χ : DirichletChar q R) (N : Nat) :
    Prefix.prefixSum (N + q) χ.val = Prefix.prefixSum N χ.val + χ.periodSum := by
  have hSplit : ∀ k : Nat,
      Prefix.prefixSum (N + k) χ.val =
        Prefix.prefixSum N χ.val + Prefix.prefixSum k (fun j => χ.val (N + j)) := by
    intro k; induction k with
    | zero => rw [Nat.add_zero, Prefix.prefixSum_zero, _root_.add_zero]
    | succ m ih =>
        rw [← Nat.add_assoc, Prefix.prefixSum_succ_last, ih, Prefix.prefixSum_succ_last,
          _root_.add_assoc]
  rw [hSplit q]
  congr 1
  -- `∑_{j=0}^{q-1} χ(N + j) = ∑_{a=0}^{q-1} χ(a)` via cyclic shift bijection `j ↦ (N + j) % q`.
  unfold periodSum
  rw [prefixSum_eq_sumFin, prefixSum_eq_sumFin]
  let rot : Data.Fin.Bijection q q := {
    forward := fun j => ⟨(N + j.val) % q, Nat.mod_lt _ χ.q_pos⟩
    backward := fun a => ⟨(a.val + (q - N % q)) % q, Nat.mod_lt _ χ.q_pos⟩
    backward_forward := fun j => by
      apply _root_.Fin.ext
      change ((N + j.val) % q + (q - N % q)) % q = j.val
      have hNLt : N % q < q := Nat.mod_lt N χ.q_pos
      rw [Remainder.Arithmetic.add_mod_left]
      have hSum : N + j.val + (q - N % q) = (N / q + 1) * q + j.val := by
        have hDiv := Division.mod_add_div N q
        have hMul : (N / q + 1) * q = q * (N / q) + q := by
          rw [Multiplication.right_distrib, Nat.one_mul, Nat.mul_comm]
        omega0
      rw [hSum]
      have hM := Remainder.mul_add_mod q (N / q + 1) j.val
      rw [Nat.mul_comm] at hM
      rw [hM, Remainder.mod_eq_of_lt j.isLt]
    forward_backward := fun a => by
      apply _root_.Fin.ext
      change (N + (a.val + (q - N % q)) % q) % q = a.val
      have hNLt : N % q < q := Nat.mod_lt N χ.q_pos
      rw [Remainder.Arithmetic.add_mod_right]
      have hSum : N + (a.val + (q - N % q)) = (N / q + 1) * q + a.val := by
        have hDiv := Division.mod_add_div N q
        have hMul : (N / q + 1) * q = q * (N / q) + q := by
          rw [Multiplication.right_distrib, Nat.one_mul, Nat.mul_comm]
        omega0
      rw [hSum]
      have hM := Remainder.mul_add_mod q (N / q + 1) a.val
      rw [Nat.mul_comm] at hM
      rw [hM, Remainder.mod_eq_of_lt a.isLt]
  }
  have hCongr : Fin.sumFin (fun j : _root_.Fin q => χ.val (N + j.val)) =
      Fin.sumFin (fun j : _root_.Fin q => χ.val (rot.forward j).val) := by
    apply Fin.sumFin_congr; intro j
    exact (χ.val_mod (N + j.val)).symm
  rw [hCongr]
  exact Fin.sumFin_bijection rot (fun a : _root_.Fin q => χ.val a.val)

/-- **Exact periodic partial-sum reduction**: whenever `periodSum χ = 0`, every prefix sum of
length `N` equals the short prefix sum of length `N % q < q`. -/
public theorem prefixSum_mod_of_periodSum_zero (χ : DirichletChar q R)
    (hZero : χ.periodSum = 0) (N : Nat) :
    Prefix.prefixSum N χ.val = Prefix.prefixSum (N % q) χ.val := by
  have go : ∀ k r : Nat, Prefix.prefixSum (r + k * q) χ.val = Prefix.prefixSum r χ.val := by
    intro k r; induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ m ih =>
        have hStep : r + (m + 1) * q = (r + m * q) + q := by
          rw [Multiplication.right_distrib, Nat.one_mul, Nat.add_assoc]
        rw [hStep, prefixSum_add_period, hZero, _root_.add_zero, ih]
  have hDiv : N % q + (N / q) * q = N := by
    have := Division.mod_add_div N q; rw [Nat.mul_comm] at this; exact this
  conv_lhs => rw [← hDiv]
  exact go (N / q) (N % q)

/-- Exact algebraic Gauss sum `τ(χ, ζ) = ∑_{a=0}^{q-1} χ(a) · ζ^a` in any ring `R`. -/
@[expose] public def gaussSum (χ : DirichletChar q R) (ζ : R) : R :=
  Prefix.prefixSum q (fun a => χ.val a * ζ ^ a)

/-- Evaluating `gaussSum` at `ζ = 1` recovers `periodSum χ`. -/
public theorem gaussSum_one (χ : DirichletChar q R) :
    χ.gaussSum 1 = χ.periodSum := by
  unfold gaussSum periodSum
  apply Prefix.prefixSum_congr
  intro a _
  rw [one_pow, _root_.mul_one]

end DirichletChar

end Purelib.NumberTheory.Dirichlet
