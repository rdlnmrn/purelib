module

public import Purelib.Data.Nat.Factorial.Basic
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.NumberTheory.Prime.Factor
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive prime selection above a threshold

Given any displayed natural threshold, `primeAbove` returns a prime strictly
greater than that threshold together with its primality certificate. A bounded
linear scan using `Factor.compute` finds the first prime quickly in practice,
falling back to a prime divisor of `threshold! + 1` to certify termination
without unbounded search.
-/

namespace Purelib.NumberTheory.Prime.Above

open Purelib.Data.Nat
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)

public section

set_option genInjectivity false in
/-- A prime strictly greater than the displayed natural threshold. -/
structure PrimeAbove (threshold : Nat) where
  /-- The retained natural prime value. -/
  value : Nat
  /-- Direct primality certificate for `value`. -/
  prime : NumberTheory.Prime value
  /-- Strict lower bound certifying `threshold < value`. -/
  above : threshold < value

constructive_injectivity PrimeAbove

/-- Every positive natural number up to `n` divides `factorial n`. -/
theorem dvd_factorial : ∀ {k n : Nat}, 1 ≤ k → k ≤ n → k ∣ factorial n
  | k, 0, hk, hkn => by omega0
  | k, n + 1, hk, hkn => by
      by_cases hEq : k = n + 1
      · subst hEq
        exact ⟨factorial n, by rw [factorial_succ, Nat.mul_comm]⟩
      · have hle : k ≤ n := by omega0
        obtain ⟨q, hq⟩ := dvd_factorial hk hle
        exact ⟨q * (n + 1), by rw [factorial_succ, hq, Nat.mul_assoc]⟩

/-- Euclid's fallback prime strictly above `threshold`, obtained as a prime factor of `threshold! + 1`. -/
@[expose] def euclidPrimeAbove (threshold : Nat) : PrimeAbove threshold :=
  let target := factorial threshold + 1
  have htwo : 2 ≤ target := by
    have hpos := factorial_pos threshold
    omega0
  let out := Factor.compute target htwo
  { value := out.factor
    prime := out.factorPrime
    above := by
      by_cases hgt : threshold < out.factor
      · exact hgt
      · exfalso
        have hle : out.factor ≤ threshold := by omega0
        have hpos : 1 ≤ out.factor := out.factorPrime.pos
        have hdvdFact : out.factor ∣ factorial threshold := dvd_factorial hpos hle
        have hdvdTarget : out.factor ∣ factorial threshold + 1 := out.factorDivides
        obtain ⟨a, ha⟩ := hdvdFact
        obtain ⟨b, hb⟩ := hdvdTarget
        have hab : a ≤ b := by
          cases Nat.lt_or_ge b a with
          | inl hlt =>
              have hmul : out.factor * b ≤ out.factor * a := Nat.mul_le_mul_left out.factor (Nat.le_of_lt hlt)
              omega0
          | inr hge => exact hge
        have h1 : out.factor ∣ 1 := by
          refine ⟨b - a, ?_⟩
          have hadd : a + (b - a) = b := Nat.add_sub_of_le hab
          have hdist : out.factor * a + out.factor * (b - a) = out.factor * b := by
            rw [← Nat.mul_add, hadd]
          omega0
        exact out.factorPrime.not_dvd_one h1 }

/-- Bounded upward scan for a prime strictly above `threshold`, using structural fuel. -/
@[expose] def searchPrime (threshold : Nat) : Nat → Nat → Option (PrimeAbove threshold)
  | _, 0 => none
  | candidate, fuel + 1 =>
      if htwo : 2 ≤ candidate then
        let out := Factor.compute candidate htwo
        if habove : threshold < out.factor then
          some ⟨out.factor, out.factorPrime, habove⟩
        else
          searchPrime threshold (candidate + 1) fuel
      else
        searchPrime threshold (candidate + 1) fuel

/-- Construct a prime strictly above `threshold`.

Scans linearly starting at `threshold + 1` for `threshold + 2` steps before
falling back to `euclidPrimeAbove`, keeping small inputs fast while proving
total constructive termination. -/
@[expose] def primeAbove (threshold : Nat) : PrimeAbove threshold :=
  match searchPrime threshold (threshold + 1) (threshold + 2) with
  | some found => found
  | none => euclidPrimeAbove threshold

/-- A prime does not divide any positive natural strictly smaller than itself. -/
theorem prime_not_dvd_of_lt {p a : Nat} (_hp : NumberTheory.Prime p)
    (ha : 0 < a) (hlt : a < p) : ¬ p ∣ a := by
  intro hdvd
  have hle : p ≤ a := Divisibility.le_of_dvd ha hdvd
  omega0

/-- A prime dividing neither factor does not divide their product. -/
theorem prime_not_dvd_mul {p a b : Nat} (hp : NumberTheory.Prime p)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b :=
  fun hdvd => hb (Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp ha hdvd)

/-- A prime not dividing `a` does not divide any natural power `a ^ k`. -/
theorem prime_not_dvd_pow {p a : Nat} (hp : NumberTheory.Prime p)
    (ha : ¬ p ∣ a) : ∀ k : Nat, ¬ p ∣ a ^ k
  | 0 => hp.not_dvd_one
  | k + 1 => by
      rw [Nat.pow_succ]
      exact prime_not_dvd_mul hp (prime_not_dvd_pow hp ha k) ha

/-- A prime strictly greater than `m` does not divide `factorial m`. -/
theorem prime_not_dvd_factorial {p : Nat} (hp : NumberTheory.Prime p) :
    ∀ {m : Nat}, m < p → ¬ p ∣ factorial m
  | 0, _ => hp.not_dvd_one
  | m + 1, hlt => by
      rw [factorial_succ]
      exact prime_not_dvd_mul hp
        (prime_not_dvd_factorial hp (by omega0))
        (prime_not_dvd_of_lt hp (Nat.zero_lt_succ m) hlt)

/-- Integer divisibility by a cast natural `p` reduces to natural divisibility on `Int.natAbs`. -/
theorem nat_dvd_natAbs_of_int_dvd {p : Nat} {z : Int} (hdvd : (p : Int) ∣ z) :
    p ∣ z.natAbs := by
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q.natAbs, ?_⟩
  have h := congrArg Int.natAbs hq
  rw [Data.Int.Arithmetic.natAbs_mul] at h
  exact h

/-- A prime `p` does not divide a nonzero integer `z` whose absolute value is strictly below `p`. -/
theorem prime_not_dvd_int_of_natAbs_lt {p : Nat} {z : Int} (hp : NumberTheory.Prime p)
    (hz : z ≠ 0) (hlt : z.natAbs < p) : ¬ (p : Int) ∣ z := by
  intro hdvd
  exact prime_not_dvd_of_lt hp (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hz) hlt
    (nat_dvd_natAbs_of_int_dvd hdvd)

private theorem int_dvd_of_nat_dvd_natAbs {p : Nat} {z : Int} (h : p ∣ z.natAbs) :
    (p : Int) ∣ z := by
  obtain ⟨q, hq⟩ := h
  cases z with
  | ofNat n =>
      exact ⟨(q : Int), by
        change Int.ofNat n = Int.ofNat p * Int.ofNat q
        change n = p * q at hq
        rw [hq]
        rfl⟩
  | negSucc n =>
      exact ⟨-(q : Int), by
        cases q with
        | zero =>
            change n + 1 = p * 0 at hq
            rw [Nat.mul_zero] at hq
            exact False.elim (Nat.noConfusion hq)
        | succ q =>
            change Int.negSucc n = Int.ofNat p * Int.negSucc q
            change n + 1 = p * (q + 1) at hq
            cases p with
            | zero =>
                rw [Nat.zero_mul] at hq
                exact False.elim (Nat.noConfusion hq)
            | succ p =>
                change Int.negSucc n = Int.negOfNat ((p + 1) * (q + 1))
                rw [← hq]
                rfl⟩

/-- A prime dividing neither integer factor does not divide their product. -/
theorem prime_not_dvd_int_mul {p : Nat} {a b : Int} (hp : NumberTheory.Prime p)
    (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) : ¬ (p : Int) ∣ a * b := by
  intro hdvd
  have hnat : p ∣ (a * b).natAbs := nat_dvd_natAbs_of_int_dvd hdvd
  rw [Data.Int.Arithmetic.natAbs_mul] at hnat
  exact prime_not_dvd_mul hp
    (fun h => ha (int_dvd_of_nat_dvd_natAbs h))
    (fun h => hb (int_dvd_of_nat_dvd_natAbs h))
    hnat

private theorem natAbs_int_pow (a : Int) (k : Nat) : (Int.pow a k).natAbs = a.natAbs ^ k := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
      change (if k % 2 = 0 then Int.ofNat ((n + 1) ^ k) else Int.negOfNat ((n + 1) ^ k)).natAbs =
        (n + 1) ^ k
      cases (Nat.decEq (k % 2) 0) with
      | isTrue h =>
          rw [ite_eq_left h]
          rfl
      | isFalse h =>
          rw [ite_eq_right h]
          exact Int.natAbs_negOfNat ((n + 1) ^ k)

/-- A prime not dividing integer `a` does not divide any natural power `Int.pow a k`. -/
theorem prime_not_dvd_int_pow {p : Nat} {a : Int} (hp : NumberTheory.Prime p)
    (ha : ¬ (p : Int) ∣ a) (k : Nat) : ¬ (p : Int) ∣ Int.pow a k := by
  intro hdvd
  have hnat : p ∣ (Int.pow a k).natAbs := nat_dvd_natAbs_of_int_dvd hdvd
  rw [natAbs_int_pow] at hnat
  exact prime_not_dvd_pow hp (fun h => ha (int_dvd_of_nat_dvd_natAbs h)) k hnat

/-- An integer not divisible by `p` is nonzero, hence has `1 ≤ z.natAbs`. -/
theorem one_le_natAbs_of_not_dvd {p : Nat} {z : Int} (hndvd : ¬ (p : Int) ∣ z) :
    1 ≤ z.natAbs := by
  have hz : z ≠ 0 := by
    intro h0
    subst h0
    exact hndvd ⟨0, by rw [Data.Int.Arithmetic.mul_comm, Data.Int.Arithmetic.zero_mul]⟩
  exact Data.Int.Arithmetic.natAbs_pos_of_ne_zero hz

end

end Purelib.NumberTheory.Prime.Above
