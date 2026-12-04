module

public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Field.Finite.Eleven
public import Purelib.Algebra.Field.Finite.Nineteen
public import Purelib.Algebra.Field.Finite.Thirteen
public import Purelib.Data.Function.Iterate
public import Purelib.Data.Rat.Fraction
public import Purelib.Dynamics.Rational.Chaos
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.Discriminant
public import Purelib.Dynamics.Rational.Entropy
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Recurrence.Spread.Basic
public import Purelib.Polynomial.Recurrence.Spread.FiniteResidue.Period
public import Purelib.Polynomial.Recurrence.Spread.Orbit
public import Purelib.Polynomial.Recurrence.Spread.Roots.Seven.Rational.Bounds
import Purelib.Data.Nat.Division
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Literal
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Recurrence.Chebyshev.First.Basic
import Purelib.Polynomial.Recurrence.Spread.Chebyshev
import Purelib.Polynomial.Recurrence.Spread.Composition
import Purelib.Polynomial.Recurrence.Spread.FiniteResidue.Frobenius
import Purelib.Polynomial.Recurrence.Spread.Period
import Purelib.Polynomial.Recurrence.Spread.Roots.Field.Nineteen
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Spread-polynomial chaos and characteristic-free periodicity (Route C)

Treats Wildberger's second spread polynomial `S₂(s) = 4s(1 - s)` as a dynamical
system over an arbitrary constructive explicit field `K` (`(2 : K) ≠ 0`):

1. **Exact index doubling:** `iterateMap (spreadPolynomial 2) n s = spreadPolynomial (2 ^ n) s`.
2. **Characteristic-free exact periodicity criterion:** if `s : K` has spread order
   `d ≥ 2` (`HasSpreadOrder s d`), then for every `n ≥ 1`,
   `iterateMap (spreadPolynomial 2) n s = s ↔ (2 ^ n % d = 1 ∨ 2 ^ n % d = d - 1)`.
   Thus the minimal period of `s` under `S₂` is the exact multiplicative order of `2`
   in `(ℤ / dℤ)ˣ / {±1}` in every characteristic `≠ 2`.
3. **Finite-field realizations (nonzero characteristic):**
   - `𝔽₁₁`: `s = 7` (`d = 5`), exact 2-cycle `7 ↦ 8 ↦ 7`.
   - `𝔽₁₃`: `s = 2` (heptagon `d = 7`), exact 3-cycle `2 ↦ 5 ↦ 11 ↦ 2`.
   - `𝔽₁₉`: `s = 3` (`d = 9`), exact 3-cycle `3 ↦ 14 ↦ 13 ↦ 3`, and `s = 9` (`d = 5`),
     exact 2-cycle `9 ↦ 16 ↦ 9`.
4. **Bridge to Route A over `ℚ`:** `spread2Poly = logisticPoly 4` inherits all-periods
   rational brackets (`RatThreeCover`), `fib (k + 2)` literal-`ℚ` separated entropy,
   and rational Li–Yorke chaos, alongside the heptagon cubic sign change on `[3/16, 1/5]`.
-/

public section

namespace Purelib.Dynamics.Rational.Spread

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Field.Finite
open Purelib.Data.Function (iterateMap)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Dynamics.Rational.Chaos
  (AvoidedPeriodicBracket StrictRatCover StrictRatFibonacciCover RatChaosStream
   FiniteHorizonLiYorke rationalChaosStream finiteHorizonLiYorke)
open Purelib.Dynamics.Rational.Covering (iterPoly eval_iterPoly)
open Purelib.Dynamics.Rational.Discriminant (logisticPoly eval_logisticPoly)
open Purelib.Dynamics.Rational.Entropy
  (RatFibonacciCover RatHorseshoeCover RatSeparatedFamily fibonacciSeparatedFamily
   horseshoeSeparatedFamily horseshoeSeparatedFamily_length)
open Purelib.Dynamics.Rational.OrbitBracket (RatPeriodicBracket)
open Purelib.Dynamics.Rational.PeriodThree (RatThreeCover periodThree_orbit)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Recurrence.Chebyshev.First.Basic
  (chebyshevFirst chebyshevFirst_zero chebyshevFirst_one chebyshevFirst_succ_succ)
open Purelib.Polynomial.Recurrence.Spread.Basic (spreadPolynomial)
open Purelib.Polynomial.Recurrence.Spread.Chebyshev (exercise_8_4_cleared)
open Purelib.Polynomial.Recurrence.Spread.Composition (spread_polynomial_composition)
open Purelib.Polynomial.Recurrence.Spread.FiniteResidue.Frobenius (prime_residue_fixed)
open Purelib.Polynomial.Recurrence.Spread.FiniteResidue.Period (gohPeriod prime_residue_period)
open Purelib.Polynomial.Recurrence.Spread.Orbit.Basic (HasSpreadOrder)
open Purelib.Polynomial.Recurrence.Spread.Period (spreadPolynomial_period)
open Purelib.Polynomial.Recurrence.Spread.Roots.Seven.Rational

/-! ### Exact index-doubling law for `S₂(s) = 4s(1 - s)` -/

/-- Closed formula for the second spread polynomial in any commutative ring:
`S₂(s) = 4 s (1 - s)`. -/
theorem spreadPolynomial_two {R : Type*} [CommRing R] (s : R) :
    spreadPolynomial 2 s = 4 * s * (1 - s) := by
  dsimp only [spreadPolynomial]
  ring1

/-- Iterating `S₂(s) = 4s(1 - s)` `n` times evaluates `S_{2^n}(s)` in any `ExplicitField`. -/
theorem iterateMap_spreadTwo_eq {K : Type*} [ExplicitField K] :
    ∀ (n : Nat) (s : K), iterateMap (spreadPolynomial 2) n s = spreadPolynomial (2 ^ n) s
  | 0, s => by
      change s = spreadPolynomial 1 s
      rfl
  | n + 1, s => by
      change iterateMap (spreadPolynomial 2) n (spreadPolynomial 2 s) =
        spreadPolynomial (2 ^ (n + 1)) s
      rw [iterateMap_spreadTwo_eq n (spreadPolynomial 2 s)]
      rw [spread_polynomial_composition (2 ^ n) 2 s]
      rfl

/-! ### Characteristic-free Chebyshev–Spread periodicity algebra -/

/-- Universal Chebyshev Pythagorean identity `T_{n+1}(c)² - 2c T_{n+1}(c) T_n(c) + T_n(c)² = 1 - c²`
in any `ExplicitField`. -/
private theorem chebyshev_pythagorean {K : Type*} [ExplicitField K] (c : K) :
    ∀ n : Nat,
      chebyshevFirst (n + 1) c ^ 2 - 2 * c * chebyshevFirst (n + 1) c * chebyshevFirst n c +
        chebyshevFirst n c ^ 2 = 1 - c ^ 2
  | 0 => by
      rw [chebyshevFirst_one, chebyshevFirst_zero]
      ring1
  | n + 1 => by
      have ih := chebyshev_pythagorean c n
      rw [chebyshevFirst_succ_succ]
      calc
        (2 * c * chebyshevFirst (n + 1) c - chebyshevFirst n c) ^ 2 -
            2 * c * (2 * c * chebyshevFirst (n + 1) c - chebyshevFirst n c) *
              chebyshevFirst (n + 1) c +
            chebyshevFirst (n + 1) c ^ 2 =
          chebyshevFirst (n + 1) c ^ 2 - 2 * c * chebyshevFirst (n + 1) c * chebyshevFirst n c +
            chebyshevFirst n c ^ 2 := by ring1
        _ = 1 - c ^ 2 := ih

/-- Universal Chebyshev Cassini identity `T_n(c) * T_{n+2}(c) = T_{n+1}(c)² + c² - 1`. -/
private theorem chebyshev_cassini {K : Type*} [ExplicitField K] (c : K) (n : Nat) :
    chebyshevFirst n c * chebyshevFirst (n + 2) c = chebyshevFirst (n + 1) c ^ 2 + c ^ 2 - 1 := by
  have hp := chebyshev_pythagorean c n
  rw [chebyshevFirst_succ_succ]
  calc
    chebyshevFirst n c * (2 * c * chebyshevFirst (n + 1) c - chebyshevFirst n c) =
      chebyshevFirst (n + 1) c ^ 2 -
        (chebyshevFirst (n + 1) c ^ 2 - 2 * c * chebyshevFirst (n + 1) c * chebyshevFirst n c +
          chebyshevFirst n c ^ 2) := by ring1
    _ = chebyshevFirst (n + 1) c ^ 2 - (1 - c ^ 2) := by rw [hp]
    _ = chebyshevFirst (n + 1) c ^ 2 + c ^ 2 - 1 := by ring1

private theorem eq_of_sq_sub_eq_zero {K : Type*} [ExplicitField K] [DecidableEq K] {a b : K}
    (h : (a - b) ^ 2 = 0) : a = b := by
  have hmul : (a - b) * (a - b) = 0 := by
    calc
      (a - b) * (a - b) = (a - b) ^ 2 := by ring1
      _ = 0 := h
  have hsub : a - b = 0 := by
    by_cases h0 : a - b = 0
    · exact h0
    · exact False.elim (ExplicitField.mul_ne_zero h0 h0 hmul)
  calc
    a = (a - b) + b := by ring1
    _ = 0 + b := by rw [hsub]
    _ = b := by ring1

private theorem chebyshev_eq_one_iff_spread_zero {K : Type*} [ExplicitField K]
    (twoNe : (2 : K) ≠ 0) (k : Nat) (s : K) :
    chebyshevFirst k (1 - 2 * s) = 1 ↔ spreadPolynomial k s = 0 := by
  have h := exercise_8_4_cleared k s
  constructor
  · intro hT
    rw [hT] at h
    have h2 : 2 * spreadPolynomial k s = 0 := by
      rw [h]; ring1
    exact ExplicitField.eq_zero_of_mul_eq_zero_left twoNe h2
  · intro hS
    rw [hS] at h
    calc
      chebyshevFirst k (1 - 2 * s) = 1 - (1 - chebyshevFirst k (1 - 2 * s)) := by ring1
      _ = 1 - 2 * 0 := by rw [← h]
      _ = 1 := by ring1

private theorem chebyshev_eq_center_iff_spread_self {K : Type*} [ExplicitField K]
    (twoNe : (2 : K) ≠ 0) (k : Nat) (s : K) :
    chebyshevFirst k (1 - 2 * s) = 1 - 2 * s ↔ spreadPolynomial k s = s := by
  have h := exercise_8_4_cleared k s
  constructor
  · intro hT
    rw [hT] at h
    have h2 : 2 * spreadPolynomial k s = 2 * s := by
      rw [h]; ring1
    exact ExplicitField.eq_of_mul_eq_mul_left twoNe h2
  · intro hS
    rw [hS] at h
    calc
      chebyshevFirst k (1 - 2 * s) = 1 - (1 - chebyshevFirst k (1 - 2 * s)) := by ring1
      _ = 1 - 2 * s := by rw [← h]

/-- If `S_d(s) = 0` (`d ≥ 1`) in an `ExplicitField` with `2 ≠ 0`, then both neighbors
satisfy `S_{d-1}(s) = s` and `S_{d+1}(s) = s`. -/
theorem spreadPolynomial_zero_implies_neighbors {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d : Nat} (hd : 1 ≤ d) {s : K}
    (hz : spreadPolynomial d s = 0) :
    spreadPolynomial (d - 1) s = s ∧ spreadPolynomial (d + 1) s = s := by
  let c : K := 1 - 2 * s
  have hTd : chebyshevFirst d c = 1 :=
    (chebyshev_eq_one_iff_spread_zero twoNe d s).mpr hz
  cases d with
  | zero => exact (Nat.not_lt_zero 0 hd).elim
  | succ d' =>
      have hp := chebyshev_pythagorean c d'
      rw [hTd] at hp
      have hsq : (chebyshevFirst d' c - c) ^ 2 = 0 := by
        calc
          (chebyshevFirst d' c - c) ^ 2 =
              (1 ^ 2 - 2 * c * 1 * chebyshevFirst d' c + chebyshevFirst d' c ^ 2) - (1 - c ^ 2) := by
                ring1
          _ = (1 - c ^ 2) - (1 - c ^ 2) := by rw [hp]
          _ = 0 := by ring1
      have hPrev : chebyshevFirst d' c = c := eq_of_sq_sub_eq_zero hsq
      have hNext : chebyshevFirst (d' + 2) c = c := by
        rw [chebyshevFirst_succ_succ, hTd, hPrev]
        ring1
      exact
        ⟨(chebyshev_eq_center_iff_spread_self twoNe d' s).mp hPrev,
         (chebyshev_eq_center_iff_spread_self twoNe (d' + 2) s).mp hNext⟩

/-- When `S_d(s) = 0` (`d ≥ 1`, `2 ≠ 0`), the spread sequence is strictly `d`-periodic:
`S_k(s) = S_{k % d}(s)` for every `k : Nat`. -/
theorem spreadPolynomial_mod_period {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d : Nat} (hd : 1 ≤ d) {s : K}
    (hz : spreadPolynomial d s = 0) (k : Nat) :
    spreadPolynomial k s = spreadPolynomial (k % d) s := by
  have hOne : spreadPolynomial (d + 1) s = s :=
    (spreadPolynomial_zero_implies_neighbors twoNe hd hz).2
  have hAddMul : ∀ (r q : Nat), spreadPolynomial (r + q * d) s = spreadPolynomial r s := by
    intro r q
    induction q with
    | zero =>
        rw [Nat.zero_mul, Nat.add_zero]
    | succ q ih =>
        have hEq : r + (q + 1) * d = (r + q * d) + d := by
          rw [Nat.succ_mul, Nat.add_assoc]
        rw [hEq, spreadPolynomial_period d s hz hOne (r + q * d), ih]
  have hDiv := Purelib.Data.Nat.Division.mod_add_div k d
  have hEq : k = k % d + (k / d) * d := by
    rw [Nat.mul_comm]; exact hDiv.symm
  calc
    spreadPolynomial k s = spreadPolynomial (k % d + (k / d) * d) s :=
      congrArg (fun m => spreadPolynomial m s) hEq
    _ = spreadPolynomial (k % d) s := hAddMul (k % d) (k / d)

/-- Reflection symmetry: when `S_d(s) = 0` (`d ≥ 1`, `2 ≠ 0`), `S_{d - k}(s) = S_k(s)`
for every `k ≤ d`. -/
theorem spreadPolynomial_reflect {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d : Nat} (hd : 1 ≤ d) {s : K}
    (hz : spreadPolynomial d s = 0) :
    ∀ k : Nat, k ≤ d → spreadPolynomial (d - k) s = spreadPolynomial k s := by
  let c : K := 1 - 2 * s
  have hTd : chebyshevFirst d c = 1 := (chebyshev_eq_one_iff_spread_zero twoNe d s).mpr hz
  have hTdm1 : chebyshevFirst (d - 1) c = c :=
    (chebyshev_eq_center_iff_spread_self twoNe (d - 1) s).mpr
      (spreadPolynomial_zero_implies_neighbors twoNe hd hz).1
  have hCheb : ∀ k : Nat,
      (k ≤ d → chebyshevFirst (d - k) c = chebyshevFirst k c) ∧
      (k + 1 ≤ d → chebyshevFirst (d - (k + 1)) c = chebyshevFirst (k + 1) c) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · rw [Nat.sub_zero, chebyshevFirst_zero]; exact hTd
        · rw [chebyshevFirst_one]; exact hTdm1
    | succ k ih =>
        refine ⟨ih.2, fun hk2 => ?_⟩
        have hEq1 : d - k = (d - (k + 2)) + 2 := by omega0
        have hEq2 : d - (k + 1) = (d - (k + 2)) + 1 := by omega0
        have hRec : chebyshevFirst (d - k) c =
            2 * c * chebyshevFirst (d - (k + 1)) c - chebyshevFirst (d - (k + 2)) c := by
          rw [hEq1, chebyshevFirst_succ_succ, ← hEq2]
        have hPrev0 := ih.1 (by omega0)
        have hPrev1 := ih.2 (by omega0)
        rw [chebyshevFirst_succ_succ]
        calc
          chebyshevFirst (d - (k + 2)) c =
              2 * c * chebyshevFirst (d - (k + 1)) c - chebyshevFirst (d - k) c := by
                rw [hRec]; ring1
          _ = 2 * c * chebyshevFirst (k + 1) c - chebyshevFirst k c := by
                rw [hPrev1, hPrev0]
  intro k hk
  have hEq : chebyshevFirst (d - k) c = chebyshevFirst k c := (hCheb k).1 hk
  have h1 := exercise_8_4_cleared (d - k) s
  have h2 := exercise_8_4_cleared k s
  have hDoubled : 2 * spreadPolynomial (d - k) s = 2 * spreadPolynomial k s := by
    rw [h1, h2]; exact congrArg (fun z => 1 - z) hEq
  exact ExplicitField.eq_of_mul_eq_mul_left twoNe hDoubled

/-- Converse algebraic identity: if `S_k(s) = s` (`k ≥ 1`, `2 ≠ 0`) in any `ExplicitField`,
then either `S_{k-1}(s) = 0` or `S_{k+1}(s) = 0`. -/
theorem spreadPolynomial_eq_self_implies_neighbor_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {k : Nat} (hk : 1 ≤ k) {s : K}
    (hfix : spreadPolynomial k s = s) :
    spreadPolynomial (k - 1) s = 0 ∨ spreadPolynomial (k + 1) s = 0 := by
  let c : K := 1 - 2 * s
  have hTk : chebyshevFirst k c = c := (chebyshev_eq_center_iff_spread_self twoNe k s).mpr hfix
  cases k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k' =>
      have hSum : chebyshevFirst (k' + 2) c + chebyshevFirst k' c = 2 * c ^ 2 := by
        rw [chebyshevFirst_succ_succ, hTk]
        ring1
      have hProd : chebyshevFirst k' c * chebyshevFirst (k' + 2) c = 2 * c ^ 2 - 1 := by
        rw [chebyshev_cassini c k', hTk]
        ring1
      have hFac : (chebyshevFirst k' c - 1) * (chebyshevFirst (k' + 2) c - 1) = 0 := by
        calc
          (chebyshevFirst k' c - 1) * (chebyshevFirst (k' + 2) c - 1) =
              chebyshevFirst k' c * chebyshevFirst (k' + 2) c -
                (chebyshevFirst (k' + 2) c + chebyshevFirst k' c) + 1 := by ring1
          _ = (2 * c ^ 2 - 1) - 2 * c ^ 2 + 1 := by rw [hProd, hSum]
          _ = 0 := by ring1
      by_cases h1 : chebyshevFirst k' c = 1
      · exact Or.inl ((chebyshev_eq_one_iff_spread_zero twoNe k' s).mp h1)
      · have hNe1 : chebyshevFirst k' c - 1 ≠ 0 := fun h0 => h1 (by
          calc
            chebyshevFirst k' c = (chebyshevFirst k' c - 1) + 1 := by ring1
            _ = 0 + 1 := by rw [h0]
            _ = 1 := by ring1)
        have h2Sub : chebyshevFirst (k' + 2) c - 1 = 0 :=
          ExplicitField.eq_zero_of_mul_eq_zero_left hNe1 hFac
        have h2 : chebyshevFirst (k' + 2) c = 1 := by
          calc
            chebyshevFirst (k' + 2) c = (chebyshevFirst (k' + 2) c - 1) + 1 := by ring1
            _ = 0 + 1 := by rw [h2Sub]
            _ = 1 := by ring1
        exact Or.inr ((chebyshev_eq_one_iff_spread_zero twoNe (k' + 2) s).mp h2)

/-- For an element `s : K` of exact spread order `d ≥ 1` (`HasSpreadOrder s d`, `2 ≠ 0`),
`S_m(s) = 0` holds if and only if `d ∣ m` (`m % d = 0`). -/
theorem spreadPolynomial_zero_iff_mod_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d : Nat} (hd : 1 ≤ d) {s : K}
    (hOrd : HasSpreadOrder s d) (m : Nat) :
    spreadPolynomial m s = 0 ↔ m % d = 0 := by
  rw [spreadPolynomial_mod_period twoNe hd hOrd.1 m]
  constructor
  · intro hz
    cases hr : m % d with
    | zero => rfl
    | succ r' =>
        exfalso
        have hrLt : r' + 1 < d := hr ▸ Nat.mod_lt m hd
        have hNe := hOrd.2 ⟨r', by omega0⟩
        rw [hr] at hz
        exact hNe hz
  · intro h0
    rw [h0]
    rfl

private theorem two_pow_ge_one : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have h := two_pow_ge_one n
      rw [Nat.pow_succ]
      omega0

/-- **Characteristic-Free Exact Periodicity Theorem for `S₂(s) = 4s(1 - s)`:**
Over any constructive `ExplicitField K` with `(2 : K) ≠ 0`, if `s : K` has exact spread
order `d ≥ 2` (`HasSpreadOrder s d`), then for every `n : Nat`,
`iterateMap (spreadPolynomial 2) n s = s ↔ (2 ^ n % d = 1 ∨ 2 ^ n % d = d - 1)`. -/
theorem spreadTwo_periodic_iff_mod_pm_one {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d : Nat} (hd : 2 ≤ d) {s : K}
    (hOrd : HasSpreadOrder s d) (n : Nat) :
    iterateMap (spreadPolynomial 2) n s = s ↔
      (2 ^ n % d = 1 ∨ 2 ^ n % d = d - 1) := by
  rw [iterateMap_spreadTwo_eq n s]
  have hd1 : 1 ≤ d := by omega0
  have hp1 : 1 ≤ 2 ^ n := two_pow_ge_one n
  constructor
  · intro hfix
    rcases spreadPolynomial_eq_self_implies_neighbor_zero twoNe hp1 hfix with hPrev | hNext
    · have h0 : (2 ^ n - 1) % d = 0 :=
        (spreadPolynomial_zero_iff_mod_zero twoNe hd1 hOrd (2 ^ n - 1)).mp hPrev
      left
      have hdiv := Purelib.Data.Nat.Division.mod_add_div (2 ^ n - 1) d
      rw [h0, Nat.zero_add] at hdiv
      have hEq : 2 ^ n = 1 + d * ((2 ^ n - 1) / d) := by omega0
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega0)]
    · have h0 : (2 ^ n + 1) % d = 0 :=
        (spreadPolynomial_zero_iff_mod_zero twoNe hd1 hOrd (2 ^ n + 1)).mp hNext
      right
      have hdiv := Purelib.Data.Nat.Division.mod_add_div (2 ^ n + 1) d
      rw [h0, Nat.zero_add] at hdiv
      have hqPos : 1 ≤ (2 ^ n + 1) / d := by
        cases hq : (2 ^ n + 1) / d with
        | zero => rw [hq, Nat.mul_zero] at hdiv; omega0
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hEq : 2 ^ n = (d - 1) + d * ((2 ^ n + 1) / d - 1) := by
        have hstep : d * ((2 ^ n + 1) / d) = d + d * ((2 ^ n + 1) / d - 1) := by
          have hs : (2 ^ n + 1) / d = ((2 ^ n + 1) / d - 1) + 1 := by omega0
          calc
            d * ((2 ^ n + 1) / d) = d * (((2 ^ n + 1) / d - 1) + 1) := congrArg (d * ·) hs
            _ = d * ((2 ^ n + 1) / d - 1) + d := Nat.mul_succ _ _
            _ = d + d * ((2 ^ n + 1) / d - 1) := Nat.add_comm _ _
        omega0
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega0)]
  · intro hmod
    rw [spreadPolynomial_mod_period twoNe hd1 hOrd.1 (2 ^ n)]
    rcases hmod with h1 | hm1
    · rw [h1]; rfl
    · rw [hm1]
      exact (spreadPolynomial_zero_implies_neighbors twoNe hd1 hOrd.1).1

/-! ### Exact periodic-orbit certificate for `S₂` over any explicit field -/

set_option genInjectivity false in
/-- An exact minimal `n`-cycle of Wildberger's spread map `S₂(s) = 4s(1 - s)` in an
arbitrary constructive `ExplicitField K`. -/
structure ExactSpreadOrbit (K : Type*) [ExplicitField K] (n : Nat) where
  /-- Period positivity `0 < n`. -/
  nPos : 0 < n
  /-- Exact periodic point `s : K`. -/
  point : K
  /-- Exact equality `S₂^[n](s) = s` in `K`. -/
  fixed : iterateMap (spreadPolynomial 2) n point = point
  /-- Exact minimal period: no smaller positive iterate fixes `s`. -/
  minimal : ∀ m : Nat, 0 < m → m < n → iterateMap (spreadPolynomial 2) m point ≠ point

constructive_injectivity ExactSpreadOrbit

/-- Construct an `ExactSpreadOrbit K n` purely from the algebraic spread order `HasSpreadOrder s d`
(`d ≥ 2`) and the multiplicative order condition `2 ^ n % d ∈ {1, d - 1}` in `(ℤ / dℤ)ˣ / {±1}`. -/
def exactSpreadOrbit_of_order {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d n : Nat} (hd : 2 ≤ d) (hn : 0 < n) {s : K}
    (hOrd : HasSpreadOrder s d)
    (hHit : 2 ^ n % d = 1 ∨ 2 ^ n % d = d - 1)
    (hMin : ∀ m : Nat, 0 < m → m < n → 2 ^ m % d ≠ 1 ∧ 2 ^ m % d ≠ d - 1) :
    ExactSpreadOrbit K n :=
  { nPos := hn
    point := s
    fixed := (spreadTwo_periodic_iff_mod_pm_one twoNe hd hOrd n).mpr hHit
    minimal := fun m hm1 hm2 hFix => by
      have hmod := (spreadTwo_periodic_iff_mod_pm_one twoNe hd hOrd m).mp hFix
      have hnot := hMin m hm1 hm2
      rcases hmod with h1 | hm1
      · exact hnot.1 h1
      · exact hnot.2 hm1 }

/-! ### Prime-characteristic uniform periodicity via `FiniteResidue` -/

/-- In any odd prime characteristic `p` (`(p : K) = 0`, `(2 : K) ≠ 0`), whenever
`2 ^ n % gohPeriod p = 1` or `2 ^ n % gohPeriod p = gohPeriod p - 1`, every natural
residue label `r : K` is fixed by `S₂^[n]`. -/
theorem spreadTwo_prime_residue_period {K : Type*} [ExplicitField K] [DecidableEq K]
    (p r n : Nat) (hp : Purelib.NumberTheory.Prime p)
    (hpZero : (p : K) = 0) (twoNe : (2 : K) ≠ 0)
    (hMod : 2 ^ n % gohPeriod p = 1 ∨ 2 ^ n % gohPeriod p = gohPeriod p - 1) :
    iterateMap (spreadPolynomial 2) n (r : K) = (r : K) := by
  rw [iterateMap_spreadTwo_eq n (r : K)]
  have hStep : ∀ (k q : Nat),
      spreadPolynomial (k + q * gohPeriod p) (r : K) = spreadPolynomial k (r : K) := by
    intro k q
    induction q with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ q ih =>
        have hEq : k + (q + 1) * gohPeriod p = (k + q * gohPeriod p) + gohPeriod p := by
          rw [Nat.succ_mul, Nat.add_assoc]
        rw [hEq, prime_residue_period p r (k + q * gohPeriod p) hp hpZero twoNe, ih]
  have hDiv := Purelib.Data.Nat.Division.mod_add_div (2 ^ n) (gohPeriod p)
  rcases hMod with h1 | hm1
  · rw [h1] at hDiv
    have hEq : 2 ^ n = 1 + (2 ^ n / gohPeriod p) * gohPeriod p := by
      rw [Nat.mul_comm]; exact hDiv.symm
    rw [hEq, hStep 1 (2 ^ n / gohPeriod p)]
    rfl
  · rw [hm1] at hDiv
    have hEq : 2 ^ n = (gohPeriod p - 1) + (2 ^ n / gohPeriod p) * gohPeriod p := by
      rw [Nat.mul_comm]; exact hDiv.symm
    rw [hEq, hStep (gohPeriod p - 1) (2 ^ n / gohPeriod p)]
    have hpNe2 : p ≠ 2 := fun h2 => by
      rw [h2] at hpZero
      have h2eq : ((2 : Nat) : K) = (2 : K) := by
        rw [Nat.cast_succ, Nat.cast_one]; ring1
      exact twoNe (h2eq.symm.trans hpZero)
    have hpGe3 : 3 ≤ p := by have := hp.two_le; omega0
    have hGohGe1 : 1 ≤ gohPeriod p := by
      unfold gohPeriod
      have hMul : 2 * 4 ≤ (p - 1) * (p + 1) :=
        Nat.mul_le_mul (by omega0) (by omega0)
      omega0
    have hZero : spreadPolynomial (gohPeriod p) (r : K) = 0 := by
      have h0 := prime_residue_period p r 0 hp hpZero twoNe
      rw [Nat.zero_add] at h0
      exact h0
    exact (spreadPolynomial_zero_implies_neighbors twoNe hGohGe1 hZero).1

/-- Re-export of the Frobenius fixed-point law `S_p(r) = r` in odd prime characteristic `p`. -/
theorem spreadPolynomial_prime_residue_fixed {K : Type*} [ExplicitField K]
    (p r : Nat) (hp : Purelib.NumberTheory.Prime p)
    (hpZero : (p : K) = 0) (twoNe : (2 : K) ≠ 0) :
    spreadPolynomial p (r : K) = (r : K) :=
  prime_residue_fixed p r hp hpZero twoNe

/-! ### Executable finite-field cycles (`𝔽₁₁`, `𝔽₁₃`, `𝔽₁₉`) -/

/-- In `𝔽₁₁`, `s = 7` has exact spread order `5` (`S₅(7) = 0`). -/
theorem spreadOrder_f11_7 : HasSpreadOrder (7 : Eleven.Element) 5 :=
  ⟨by decide, fun i => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact show spreadPolynomial 1 (7 : Eleven.Element) ≠ 0 by decide
    | succ iv1 =>
        cases iv1 with
        | zero => exact show spreadPolynomial 2 (7 : Eleven.Element) ≠ 0 by decide
        | succ iv2 =>
            cases iv2 with
            | zero => exact show spreadPolynomial 3 (7 : Eleven.Element) ≠ 0 by decide
            | succ iv3 =>
                cases iv3 with
                | zero => exact show spreadPolynomial 4 (7 : Eleven.Element) ≠ 0 by decide
                | succ _ => exfalso; omega0⟩

/-- Exact period-2 cycle `7 ↦ 8 ↦ 7` of `S₂` in `𝔽₁₁` (`2² ≡ -1 (mod 5)`). -/
def spreadTwo_f11_period2 : ExactSpreadOrbit Eleven.Element 2 :=
  exactSpreadOrbit_of_order (by decide) (by decide) (by decide) spreadOrder_f11_7
    (Or.inr (by decide))
    (fun m hm1 hm2 => by
      have hm : m = 1 := by omega0
      subst hm; exact ⟨by decide, by decide⟩)

/-- In `𝔽₁₃`, `s = 2` has exact heptagon spread order `7` (`S₇(2) = 0`). -/
theorem spreadOrder_f13_2 : HasSpreadOrder (2 : Thirteen.Element) 7 :=
  ⟨by decide, fun i => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact show spreadPolynomial 1 (2 : Thirteen.Element) ≠ 0 by decide
    | succ iv1 =>
        cases iv1 with
        | zero => exact show spreadPolynomial 2 (2 : Thirteen.Element) ≠ 0 by decide
        | succ iv2 =>
            cases iv2 with
            | zero => exact show spreadPolynomial 3 (2 : Thirteen.Element) ≠ 0 by decide
            | succ iv3 =>
                cases iv3 with
                | zero => exact show spreadPolynomial 4 (2 : Thirteen.Element) ≠ 0 by decide
                | succ iv4 =>
                    cases iv4 with
                    | zero => exact show spreadPolynomial 5 (2 : Thirteen.Element) ≠ 0 by decide
                    | succ iv5 =>
                        cases iv5 with
                        | zero => exact show spreadPolynomial 6 (2 : Thirteen.Element) ≠ 0 by decide
                        | succ _ => exfalso; omega0⟩

/-- Exact heptagon period-3 cycle `2 ↦ 5 ↦ 11 ↦ 2` of `S₂` in `𝔽₁₃` (`2³ ≡ 1 (mod 7)`). -/
def spreadTwo_f13_period3 : ExactSpreadOrbit Thirteen.Element 3 :=
  exactSpreadOrbit_of_order (by decide) (by decide) (by decide) spreadOrder_f13_2
    (Or.inl (by decide))
    (fun m hm1 hm2 => by
      cases m with
      | zero => exact (Nat.lt_irrefl 0 hm1).elim
      | succ m1 =>
          cases m1 with
          | zero => exact ⟨by decide, by decide⟩
          | succ m2 =>
              cases m2 with
              | zero => exact ⟨by decide, by decide⟩
              | succ _ => exfalso; omega0)

/-- Explicit 3-step orbit witness in `𝔽₁₃`: `2 ↦ 5 ↦ 11 ↦ 2`. -/
theorem spreadTwo_f13_orbit_values :
    spreadPolynomial 2 (2 : Thirteen.Element) = 5 ∧
    spreadPolynomial 2 (5 : Thirteen.Element) = 11 ∧
    spreadPolynomial 2 (11 : Thirteen.Element) = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- In `𝔽₁₉`, `s = 3` has exact nonagon spread order `9` (`S₉(3) = 0`). -/
theorem spreadOrder_f19_3 : HasSpreadOrder (3 : Nineteen.Element) 9 :=
  ⟨by decide, fun i => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact show spreadPolynomial 1 (3 : Nineteen.Element) ≠ 0 by decide
    | succ iv1 =>
        cases iv1 with
        | zero => exact show spreadPolynomial 2 (3 : Nineteen.Element) ≠ 0 by decide
        | succ iv2 =>
            cases iv2 with
            | zero => exact show spreadPolynomial 3 (3 : Nineteen.Element) ≠ 0 by decide
            | succ iv3 =>
                cases iv3 with
                | zero => exact show spreadPolynomial 4 (3 : Nineteen.Element) ≠ 0 by decide
                | succ iv4 =>
                    cases iv4 with
                    | zero => exact show spreadPolynomial 5 (3 : Nineteen.Element) ≠ 0 by decide
                    | succ iv5 =>
                        cases iv5 with
                        | zero => exact show spreadPolynomial 6 (3 : Nineteen.Element) ≠ 0 by decide
                        | succ iv6 =>
                            cases iv6 with
                            | zero => exact show spreadPolynomial 7 (3 : Nineteen.Element) ≠ 0 by decide
                            | succ iv7 =>
                                cases iv7 with
                                | zero => exact show spreadPolynomial 8 (3 : Nineteen.Element) ≠ 0 by decide
                                | succ _ => exfalso; omega0⟩

/-- Exact period-3 cycle `3 ↦ 14 ↦ 13 ↦ 3` of `S₂` in `𝔽₁₉` (`2³ ≡ -1 (mod 9)`). -/
def spreadTwo_f19_period3 : ExactSpreadOrbit Nineteen.Element 3 :=
  exactSpreadOrbit_of_order (by decide) (by decide) (by decide) spreadOrder_f19_3
    (Or.inr (by decide))
    (fun m hm1 hm2 => by
      cases m with
      | zero => exact (Nat.lt_irrefl 0 hm1).elim
      | succ m1 =>
          cases m1 with
          | zero => exact ⟨by decide, by decide⟩
          | succ m2 =>
              cases m2 with
              | zero => exact ⟨by decide, by decide⟩
              | succ _ => exfalso; omega0)

/-- Explicit 3-step orbit witness in `𝔽₁₉`: `3 ↦ 14 ↦ 13 ↦ 3`. -/
theorem spreadTwo_f19_orbit_values :
    spreadPolynomial 2 (3 : Nineteen.Element) = 14 ∧
    spreadPolynomial 2 (14 : Nineteen.Element) = 13 ∧
    spreadPolynomial 2 (13 : Nineteen.Element) = 3 :=
  ⟨by decide, by decide, by decide⟩

/-- In `𝔽₁₉`, `s = 9` has exact pentagon spread order `5` (`S₅(9) = 0`, matching
`Roots.Field.Nineteen.example_2_18_zeroes`). -/
theorem spreadOrder_f19_9 : HasSpreadOrder (9 : Nineteen.Element) 5 :=
  ⟨(Purelib.Polynomial.Recurrence.Spread.Roots.Field.Nineteen.example_2_18_zeroes
      Nineteen.nineteen_eq_zero (9 : Nineteen.Element)).mpr (Or.inr (Or.inl rfl)),
   fun i => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact show spreadPolynomial 1 (9 : Nineteen.Element) ≠ 0 by decide
    | succ iv1 =>
        cases iv1 with
        | zero => exact show spreadPolynomial 2 (9 : Nineteen.Element) ≠ 0 by decide
        | succ iv2 =>
            cases iv2 with
            | zero => exact show spreadPolynomial 3 (9 : Nineteen.Element) ≠ 0 by decide
            | succ iv3 =>
                cases iv3 with
                | zero => exact show spreadPolynomial 4 (9 : Nineteen.Element) ≠ 0 by decide
                | succ _ => exfalso; omega0⟩

/-- Exact pentagon period-2 cycle `9 ↦ 16 ↦ 9` of `S₂` in `𝔽₁₉` (`2² ≡ -1 (mod 5)`). -/
def spreadTwo_f19_period2 : ExactSpreadOrbit Nineteen.Element 2 :=
  exactSpreadOrbit_of_order (by decide) (by decide) (by decide) spreadOrder_f19_9
    (Or.inr (by decide))
    (fun m hm1 hm2 => by
      have hm : m = 1 := by omega0
      subst hm; exact ⟨by decide, by decide⟩)

/-! ### Bridge to Route A over `ℚ` for `S₂(x) = 4x(1 - x)` -/

/-- Wildberger's second spread polynomial `S₂(x) = 4x(1 - x)` as a dense rational polynomial. -/
@[expose] def spread2Poly : CoordinatePolynomial :=
  logisticPoly 4

/-- Pointwise agreement `spread2Poly.eval x = spreadPolynomial 2 x` over `ℚ`. -/
theorem spread2Poly_eval_eq_spreadTwo (x : Rational) :
    spread2Poly.eval x = spreadPolynomial 2 x := by
  rw [spreadPolynomial_two]
  unfold spread2Poly
  exact eval_logisticPoly 4 x

/-- Iterated polynomial evaluation of `spread2Poly` agrees with `S_{2^n}(x)` over `ℚ`. -/
theorem spread2Poly_iter_eq :
    ∀ (n : Nat) (x : Rational), (iterPoly spread2Poly n).eval x = spreadPolynomial (2 ^ n) x
  | 0, x => by
      rw [eval_iterPoly]
      exact iterateMap_spreadTwo_eq 0 x
  | n + 1, x => by
      rw [eval_iterPoly]
      have hstep : ∀ k (y : Rational),
          iterateMap spread2Poly.eval k y = iterateMap (spreadPolynomial 2) k y := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro y
            change iterateMap spread2Poly.eval k (spread2Poly.eval y) =
              iterateMap (spreadPolynomial 2) k (spreadPolynomial 2 y)
            rw [spread2Poly_eval_eq_spreadTwo y]
            exact ih (spreadPolynomial 2 y)
      rw [hstep (n + 1) x]
      exact iterateMap_spreadTwo_eq (n + 1) x

private theorem rationalLiteral_eq_div (n : Int) (d : Nat) (hd : 0 < d) :
    Literal.rationalLiteral n d hd = (n : Rational) / (d : Rational) := by
  have hdNe : (d : Rational) ≠ 0 := by
    intro h0
    have hpos : (0 : Rational) < (d : Rational) :=
      Cast.Order.natCast_pos_direct hd
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  apply ExplicitField.eq_of_mul_eq_mul_right hdNe
  rw [Literal.rationalLiteral_mul_denominator n d hd,
    ExplicitField.div_mul_cancel _ hdNe]

/-- Sign change of the seventh-spread heptagon cubic `7 - 56x + 112x² - 64x³` across
`[3/16, 1/5]` certified via `Spread.Roots.Seven.Rational.Bounds`. -/
theorem spread2Poly_heptagon_cubic_signChange :
    0 < Bounds.cubic (3 / 16) ∧ Bounds.cubic (1 / 5) < 0 := by
  have hc1 : Bounds.clearedCubic 3 16 = 64 := by decide
  have hc2 : Bounds.clearedCubic 1 5 = -29 := by decide
  have hpos1 : (0 : Rational) < (Bounds.clearedCubic 3 16 : Rational) := by
    rw [hc1]
    exact Cast.Order.natCast_pos_direct (by decide : 0 < 64)
  have hneg2 : (Bounds.clearedCubic 1 5 : Rational) < 0 := by
    rw [hc2]
    have h := Order.Arithmetic.neg_lt_neg_direct
      (Cast.Order.natCast_pos_direct (by decide : 0 < 29))
    have h0 : -(0 : Rational) = 0 := by ring1
    rw [h0] at h
    exact h
  have h1 := Bounds.cubic_positive 3 16 (by decide) hpos1
  have h2 := Bounds.cubic_negative 1 5 (by decide) hneg2
  rw [rationalLiteral_eq_div] at h1 h2
  exact ⟨h1, h2⟩

/-- Exact rational 3-cover for `spread2Poly` (`S₂(x) = 4x(1 - x)`) on `(1/8, 7/16, 31/32)`. -/
def spread2Poly_threeCover : RatThreeCover spread2Poly :=
  { a := 1 / 8
    b := 7 / 16
    c := 31 / 32
    hab := by decide
    hbc := by decide
    hPa := by decide
    hPb := by decide
    hPc := by decide }

/-- All-periods rational orbit brackets for `S₂(x) = 4x(1 - x)` over `ℚ` (for every `n ≥ 1`). -/
def spread2Poly_period (n : Nat) (hn : 0 < n) : RatPeriodicBracket spread2Poly n :=
  periodThree_orbit spread2Poly_threeCover n hn

/-- Strict rational Fibonacci cover for `S₂(x) = 4x(1 - x)` on `regA = [1/8, 7/16]` and
`regB = [1/2, 31/32]` with gap `1/16`. -/
def spread2Poly_strictFibCover : StrictRatFibonacciCover spread2Poly :=
  let regA : Interval.Bounds := ⟨1 / 8, 7 / 16, by decide⟩
  let regB : Interval.Bounds := ⟨1 / 2, 31 / 32, by decide⟩
  have hsAB : StrictRatCover spread2Poly .inc regA regB := ⟨by decide, by decide⟩
  have hsBA : StrictRatCover spread2Poly .dec regB regA := ⟨by decide, by decide⟩
  have hsBB : StrictRatCover spread2Poly .dec regB regB := ⟨by decide, by decide⟩
  { toFib := RatFibonacciCover.ofLeftRight regA regB (by decide) (by decide) (by decide)
      hsAB.toRatCover hsBA.toRatCover hsBB.toRatCover
    strictAB := hsAB
    strictBA := hsBA
    strictBB := hsBB }

/-- Literal-rational `(k, 1/16)`-separated family of exact size `fib (k + 2)` for `S₂`. -/
def spread2Poly_separatedFamily (k : Nat) :
    RatSeparatedFamily spread2Poly spread2Poly_strictFibCover.toFib.hull k
      spread2Poly_strictFibCover.toFib.gap :=
  fibonacciSeparatedFamily spread2Poly_strictFibCover.toFib k

/-- Purely rational cylinder-stream Li–Yorke certificate for `S₂(x) = 4x(1 - x)`. -/
def spread2Poly_chaosStream :
    RatChaosStream spread2Poly spread2Poly_strictFibCover.toFib.hull
      spread2Poly_strictFibCover.toFib.gap :=
  rationalChaosStream spread2Poly_strictFibCover

/-- Finite-horizon literal-`ℚ` Li–Yorke pair certificate for `S₂(x) = 4x(1 - x)`. -/
def spread2Poly_finiteHorizonLiYorke (eps : Rational) (hEps : 0 < eps) (kMax : Nat)
    (avoid : List (AvoidedPeriodicBracket spread2Poly)) :
    FiniteHorizonLiYorke spread2Poly spread2Poly_strictFibCover.toFib.hull
      spread2Poly_strictFibCover.toFib.gap eps kMax avoid :=
  finiteHorizonLiYorke spread2Poly_strictFibCover eps hEps kMax avoid

/-- Fourth spread polynomial `S₄(x) = S₂(S₂(x)) = 16x(1 - x)(1 - 2x)²` as `iterPoly spread2Poly 2`. -/
@[expose] def spread4Poly : CoordinatePolynomial :=
  iterPoly spread2Poly 2

/-- Disjoint strictly monotone 2-branch rational horseshoe cover for `S₄ = S₂^[2]` on
`regA = [1/4, 7/16]` and `regB = [9/16, 3/4]` with separation gap `1/8`, realizing
`2 ^ (k + 1)` separated points. -/
def spread4Poly_horseshoeCover : RatHorseshoeCover spread4Poly :=
  RatHorseshoeCover.ofLeftRight
    ⟨1 / 4, 7 / 16, by decide⟩
    ⟨9 / 16, 3 / 4, by decide⟩
    (by decide) (by decide) (by decide)
    (oAA := .dec) (oAB := .dec) (oBA := .inc) (oBB := .inc)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

/-- Full 2-shift `(k, 1/8)`-separated family of exact cardinality `2 ^ (k + 1)` for `S₄ = S₂^[2]`. -/
def spread4Poly_separatedFamily (k : Nat) :
    RatSeparatedFamily spread4Poly spread4Poly_horseshoeCover.toFib.hull k
      spread4Poly_horseshoeCover.toFib.gap :=
  horseshoeSeparatedFamily spread4Poly_horseshoeCover k

/-- Exact cardinality `(spread4Poly_separatedFamily k).points.length = 2 ^ (k + 1)`. -/
theorem spread4Poly_separatedFamily_length (k : Nat) :
    (spread4Poly_separatedFamily k).points.length = 2 ^ (k + 1) :=
  horseshoeSeparatedFamily_length spread4Poly_horseshoeCover k

end Purelib.Dynamics.Rational.Spread

end
