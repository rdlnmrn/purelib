module

public import Purelib.Data.Nat.Factorial.Basic
public import Purelib.Polynomial.Ascending.Gaussian.Basic
public import Purelib.Polynomial.Ascending.Gaussian.Derivative
public import Purelib.Polynomial.Ascending.Gaussian.Evaluation
public import Purelib.Polynomial.Ascending.Integer.Basic
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Ascending.Gaussian.Coefficient
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Integer-polynomial derivative divisibility for Hermite constructions

Provides formal ascending integer polynomial operations (`iadd`, `imul`, `ipow`,
`iscale`, `ishift`, `ideriv`, `iterDeriv`, `intHermiteSum`) together with exact
factorial divisibility laws at `0` (for `t^(p-1) * g(t)`) and modulo `h(t)`
(for `h(t)^p * q(t)`), plus coefficient-cast agreement with ascending Gaussian
polynomials.
-/

namespace Purelib.NumberTheory.Transcendence.HermiteDivisibility

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Ring
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ)
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Integer.Basic (eval)

public section

/-- Read the `k`-th coefficient of an ascending integer list, returning `0` past its length. -/
@[expose] def coeff : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: rest, k + 1 => coeff rest k

/-- Two ascending integer lists are coefficientwise equal if every zero-padded entry agrees. -/
@[expose] def CoeffEq (p q : List Int) : Prop := ∀ k : Nat, coeff p k = coeff q k

/-- Add two ascending integer polynomials. -/
@[expose] def iadd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: iadd as bs

/-- Scale every coefficient of an ascending integer polynomial by `c : Int`. -/
@[expose] def iscale (c : Int) (p : List Int) : List Int :=
  p.map (c * ·)

/-- Multiply an ascending integer polynomial by `t^n` by prepending `n` zeros. -/
@[expose] def ishift (n : Nat) (p : List Int) : List Int :=
  List.replicate n 0 ++ p

/-- Multiply two ascending integer polynomials by finite convolution. -/
@[expose] def imul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => iadd (iscale a q) (0 :: imul as q)

/-- Raise an ascending integer polynomial to a natural power. -/
@[expose] def ipow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => imul (ipow p n) p

/-- Formal derivative helper multiplying each entry by its degree starting at `offset`. -/
@[expose] def iderivFrom : Nat → List Int → List Int
  | _, [] => []
  | offset, c :: rest => ((offset : Int) * c) :: iderivFrom (offset + 1) rest

/-- Formal derivative of an ascending integer polynomial. -/
@[expose] def ideriv : List Int → List Int
  | [] => []
  | _ :: rest => iderivFrom 1 rest

/-- `k`-th formal derivative of an ascending integer polynomial. -/
@[expose] def iterDeriv : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => ideriv (iterDeriv k p)

/-- Hermite sum `∑_{k=0}^{n} f^(k)` for an ascending integer polynomial. -/
@[expose] def intHermiteSum : Nat → List Int → List Int
  | 0, p => p
  | n + 1, p => iadd (iterDeriv (n + 1) p) (intHermiteSum n p)

/-- Cast an ascending integer polynomial into an ascending Gaussian polynomial. -/
@[expose] def toGaussian (p : List Int) : Gaussian.CoefficientPolynomial :=
  ⟨p.map (fun z : Int => (z : Canonical))⟩

theorem coeff_iadd : ∀ (p q : List Int) (k : Nat),
    coeff (iadd p q) k = coeff p k + coeff q k
  | [], q, k => by change coeff q k = 0 + coeff q k; ring1
  | a :: as, [], k => by change coeff (a :: as) k = coeff (a :: as) k + 0; ring1
  | _ :: _, _ :: _, 0 => rfl
  | _ :: as, _ :: bs, k + 1 => coeff_iadd as bs k

theorem coeff_iscale (c : Int) : ∀ (p : List Int) (k : Nat),
    coeff (iscale c p) k = c * coeff p k
  | [], _ => by change (0 : Int) = c * 0; ring1
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => coeff_iscale c rest k

theorem coeff_ishift : ∀ (n : Nat) (p : List Int) (k : Nat),
    coeff (ishift n p) k = if k < n then 0 else coeff p (k - n)
  | 0, p, k => by
      have h : ¬ (k < 0) := Nat.not_lt_zero k
      rw [ite_eq_right h, Nat.sub_zero]
      rfl
  | n + 1, p, 0 => by
      rw [ite_eq_left (Nat.zero_lt_succ n)]
      rfl
  | n + 1, p, k + 1 => by
      change coeff (ishift n p) k = _
      rw [coeff_ishift n p k]
      by_cases h : k < n
      · have h' : k + 1 < n + 1 := Nat.succ_lt_succ h
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : ¬ (k + 1 < n + 1) := fun hlt => h (Nat.lt_of_succ_lt_succ hlt)
        rw [ite_eq_right h, ite_eq_right h', Nat.succ_sub_succ]

theorem coeff_iderivFrom : ∀ (offset : Nat) (p : List Int) (k : Nat),
    coeff (iderivFrom offset p) k = ((offset + k : Nat) : Int) * coeff p k
  | offset, [], k => by change (0 : Int) = ((offset + k : Nat) : Int) * 0; ring1
  | offset, c :: _, 0 => by
      change (offset : Int) * c = ((offset + 0 : Nat) : Int) * c
      rw [Nat.add_zero]
  | offset, _ :: rest, k + 1 => by
      change coeff (iderivFrom (offset + 1) rest) k = _
      rw [coeff_iderivFrom (offset + 1) rest k]
      have h : offset + 1 + k = offset + (k + 1) := by omega0
      rw [h]
      rfl

theorem coeff_ideriv (p : List Int) (k : Nat) :
    coeff (ideriv p) k = ((k + 1 : Nat) : Int) * coeff p (k + 1) := by
  cases p with
  | nil => change (0 : Int) = ((k + 1 : Nat) : Int) * 0; ring1
  | cons _ rest =>
      change coeff (iderivFrom 1 rest) k = _
      rw [coeff_iderivFrom 1 rest k, Nat.add_comm 1 k]
      rfl

/-- Exact convolution formula for `coeff (imul p q) d`. -/
theorem coeff_imul : ∀ (p q : List Int) (d : Nat),
    coeff (imul p q) d =
      Prefix.prefixSum (d + 1) (fun i => coeff p i * coeff q (d - i))
  | [], q, d => by
      change (0 : Int) = Prefix.prefixSum (d + 1) (fun i => 0 * coeff q (d - i))
      exact ((Prefix.prefixSum_congr (d + 1) _ _ (fun _ _ => Data.Int.Arithmetic.zero_mul _)).trans
        (Prefix.prefixSum_zero_values (d + 1))).symm
  | a :: as, q, d => by
      change coeff (iadd (iscale a q) (0 :: imul as q)) d = _
      rw [coeff_iadd, coeff_iscale]
      cases d with
      | zero =>
          rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero]
          rfl
      | succ d =>
          change a * coeff q (d + 1) + coeff (imul as q) d =
            a * coeff q (d + 1) + Prefix.prefixSum (d + 1) (fun i => coeff as i * coeff q (d + 1 - (i + 1)))
          rw [coeff_imul as q d]
          congr 1
          apply Prefix.prefixSum_congr
          intro i _
          rw [Nat.succ_sub_succ]

theorem imul_congr {p₁ p₂ q₁ q₂ : List Int} (hp : CoeffEq p₁ p₂) (hq : CoeffEq q₁ q₂) :
    CoeffEq (imul p₁ q₁) (imul p₂ q₂) := by
  intro d
  rw [coeff_imul, coeff_imul]
  apply Prefix.prefixSum_congr
  intro i _
  rw [hp i, hq (d - i)]

theorem imul_comm (p q : List Int) : CoeffEq (imul p q) (imul q p) := by
  intro d
  rw [coeff_imul, coeff_imul, Prefix.prefixSum_reverse]
  apply Prefix.prefixSum_congr
  intro i hi
  have h1 : d + 1 - 1 - i = d - i := by omega0
  have h2 : d - (d - i) = i := by omega0
  rw [h1, h2, Data.Int.Arithmetic.mul_comm]

theorem imul_add_right (p q r : List Int) :
    CoeffEq (imul p (iadd q r)) (iadd (imul p q) (imul p r)) := by
  intro d
  rw [coeff_iadd, coeff_imul, coeff_imul, coeff_imul, ← Prefix.prefixSum_add]
  apply Prefix.prefixSum_congr
  intro i _
  rw [coeff_iadd]
  ring1

theorem imul_iscale_left (c : Int) (p q : List Int) :
    CoeffEq (imul (iscale c p) q) (iscale c (imul p q)) := by
  intro d
  rw [coeff_iscale, coeff_imul, coeff_imul]
  have hpull : ∀ (n : Nat) (f : Nat → Int),
      Prefix.prefixSum n (fun i => c * f i) = c * Prefix.prefixSum n f := by
    intro n
    induction n with
    | zero => intro _; rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
    | succ n ih =>
        intro f
        rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, ih (fun i => f (i + 1))]
        ring1
  rw [← hpull]
  apply Prefix.prefixSum_congr
  intro i _
  rw [coeff_iscale]
  ring1

theorem imul_iscale_right (c : Int) (p q : List Int) :
    CoeffEq (imul p (iscale c q)) (iscale c (imul p q)) := by
  intro d
  exact (imul_comm p (iscale c q) d).trans
    ((imul_iscale_left c q p d).trans
      (by rw [coeff_iscale, coeff_iscale, imul_comm q p d]))

theorem imul_assoc (p q r : List Int) :
    CoeffEq (imul (imul p q) r) (imul p (imul q r)) := by
  induction p with
  | nil => intro _; rfl
  | cons a as ih =>
      intro d
      have h1 : CoeffEq (imul (a :: as) q) (iadd (iscale a q) (0 :: imul as q)) := fun _ => rfl
      have h2 : CoeffEq (imul (iadd (iscale a q) (0 :: imul as q)) r)
          (iadd (imul (iscale a q) r) (imul (0 :: imul as q) r)) := by
        intro k
        rw [imul_comm _ r k, imul_add_right r _ _ k, coeff_iadd, coeff_iadd,
          imul_comm r (iscale a q) k, imul_comm r (0 :: imul as q) k]
      have h3 : CoeffEq (imul (0 :: imul as q) r) (0 :: imul (imul as q) r) := by
        intro k
        change coeff (iadd (iscale 0 r) (0 :: imul (imul as q) r)) k = _
        rw [coeff_iadd, coeff_iscale, Data.Int.Arithmetic.zero_mul, Data.Int.Arithmetic.zero_add]
      rw [imul_congr h1 (fun _ => rfl) d, h2 d, coeff_iadd, imul_iscale_left a q r d, h3 d]
      change coeff (iscale a (imul q r)) d + coeff (0 :: imul (imul as q) r) d =
        coeff (iadd (iscale a (imul q r)) (0 :: imul as (imul q r))) d
      rw [coeff_iadd]
      congr 1
      cases d with
      | zero => rfl
      | succ d => exact ih d

/-- Falling factorial `fallingFact n k = n * (n - 1) * ... * (n - k + 1)`. -/
@[expose] def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => fallingFact n k * (n - k)

/-- The `d`-th coefficient of the `k`-th derivative is `fallingFact (d + k) k * coeff p (d + k)`. -/
theorem coeff_iterDeriv : ∀ (k : Nat) (p : List Int) (d : Nat),
    coeff (iterDeriv k p) d = (fallingFact (d + k) k : Int) * coeff p (d + k)
  | 0, p, d => by
      change coeff p d = (1 : Int) * coeff p (d + 0)
      rw [Nat.add_zero]
      ring1
  | k + 1, p, d => by
      change coeff (ideriv (iterDeriv k p)) d = _
      rw [coeff_ideriv, coeff_iterDeriv k p (d + 1)]
      have hidx : d + 1 + k = d + (k + 1) := by omega0
      rw [hidx]
      have hfall : ((d + 1 : Nat) : Int) * (fallingFact (d + (k + 1)) k : Int) =
          (fallingFact (d + (k + 1)) (k + 1) : Int) := by
        have hsub : d + (k + 1) - k = d + 1 := by omega0
        change Int.ofNat (d + 1) * Int.ofNat (fallingFact (d + (k + 1)) k) =
          Int.ofNat (fallingFact (d + (k + 1)) k * (d + (k + 1) - k))
        rw [hsub]
        change Int.ofNat ((d + 1) * fallingFact (d + (k + 1)) k) =
          Int.ofNat (fallingFact (d + (k + 1)) k * (d + 1))
        rw [Nat.mul_comm]
      rw [← Data.Int.Arithmetic.mul_assoc, hfall]

/-- Every `k`-th derivative evaluated at `0` equals `k! * coeff p k`. -/
theorem coeff_iterDeriv_zero (k : Nat) (p : List Int) :
    coeff (iterDeriv k p) 0 = (factorial k : Int) * coeff p k := by
  rw [coeff_iterDeriv k p 0, Nat.zero_add]
  congr 1
  suffices h : ∀ n : Nat, fallingFact n n = factorial n by
    exact congrArg (fun m : Nat => (m : Int)) (h k)
  intro n
  suffices hgen : ∀ m r : Nat, r ≤ m → fallingFact m r * factorial (m - r) = factorial m by
    have := hgen n n (Nat.le_refl n)
    rw [Nat.sub_self, factorial_zero, Nat.mul_one] at this
    exact this
  intro m r
  induction r with
  | zero =>
      intro _
      change 1 * factorial (m - 0) = factorial m
      rw [Nat.sub_zero, Nat.one_mul]
  | succ r ih =>
      intro hle
      have hprev := ih (by omega0)
      have hsub : m - r = (m - (r + 1)) + 1 := by omega0
      calc
        fallingFact m (r + 1) * factorial (m - (r + 1))
            = fallingFact m r * (m - r) * factorial (m - (r + 1)) := rfl
        _ = fallingFact m r * (factorial (m - (r + 1)) * (m - r)) := by
              rw [Nat.mul_assoc, Nat.mul_comm (m - r)]
        _ = fallingFact m r * factorial (m - r) := by
              rw [hsub, factorial_succ]
        _ = factorial m := hprev

/-- `factorial a` divides `factorial b` whenever `a ≤ b`. -/
theorem factorial_dvd_factorial : ∀ {a b : Nat}, a ≤ b → factorial a ∣ factorial b
  | a, b, hle => by
      induction hle with
      | refl => exact ⟨1, (Nat.mul_one _).symm⟩
      | @step m _ ih =>
          obtain ⟨q, hq⟩ := ih
          exact ⟨q * (m + 1), by rw [factorial_succ, hq, Nat.mul_assoc]⟩

/-- Constant term of `iterDeriv k (t^m * g)` vanishes for `k < m`. -/
theorem coeff_iterDeriv_ishift_zero_lt (m k : Nat) (g : List Int) (hlt : k < m) :
    coeff (iterDeriv k (ishift m g)) 0 = 0 := by
  rw [coeff_iterDeriv_zero, coeff_ishift, ite_eq_left hlt]
  ring1

/-- Constant term of `iterDeriv m (t^m * g)` equals `m! * coeff g 0`. -/
theorem coeff_iterDeriv_ishift_zero_eq (m : Nat) (g : List Int) :
    coeff (iterDeriv m (ishift m g)) 0 = (factorial m : Int) * coeff g 0 := by
  rw [coeff_iterDeriv_zero, coeff_ishift, ite_eq_right (Nat.lt_irrefl m), Nat.sub_self]

/-- Constant term of `iterDeriv k (t^m * g)` is divisible by `(m + 1)!` for `m + 1 ≤ k`. -/
theorem factorial_dvd_coeff_iterDeriv_ishift_zero_ge (m k : Nat) (g : List Int) (hge : m + 1 ≤ k) :
    (factorial (m + 1) : Int) ∣ coeff (iterDeriv k (ishift m g)) 0 := by
  rw [coeff_iterDeriv_zero]
  obtain ⟨q, hq⟩ := factorial_dvd_factorial hge
  refine ⟨(q : Int) * coeff (ishift m g) k, ?_⟩
  have hcast : (factorial k : Int) = (factorial (m + 1) : Int) * (q : Int) := by
    change Int.ofNat (factorial k) = Int.ofNat (factorial (m + 1) * q)
    rw [hq]
  rw [hcast, Data.Int.Arithmetic.mul_assoc]

/-- Evaluation at `0` reads the constant coefficient `coeff p 0`. -/
theorem eval_zero_eq_coeff {K : Type*} [CommRing K] (p : List Int) :
    eval p (0 : K) = (coeff p 0 : K) := by
  cases p with
  | nil => exact IntCast.cast_zero.symm
  | cons a rest =>
      change (a : K) + 0 * eval rest (0 : K) = (a : K)
      ring1

/-- Every coefficient of `iterDeriv k p` vanishes once `p.length ≤ k`. -/
theorem coeff_iterDeriv_eq_zero_of_length_le (p : List Int) (k d : Nat) (hlen : p.length ≤ k) :
    coeff (iterDeriv k p) d = 0 := by
  rw [coeff_iterDeriv]
  have hzero : ∀ (l : List Int) (j : Nat), l.length ≤ j → coeff l j = 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons _ rest ih =>
        intro j hj
        cases j with
        | zero =>
            change rest.length + 1 ≤ 0 at hj
            omega0
        | succ j =>
            change rest.length + 1 ≤ j + 1 at hj
            exact ih j (by omega0)
  rw [hzero p (d + k) (by omega0)]
  ring1

/-- Evaluating `iadd p q` adds the evaluations in any commutative ring. -/
theorem eval_iadd {K : Type*} [CommRing K] : ∀ (p q : List Int) (x : K),
    eval (iadd p q) x = eval p x + eval q x
  | [], q, x => by change eval q x = 0 + eval q x; ring1
  | a :: as, [], x => by change eval (a :: as) x = eval (a :: as) x + 0; ring1
  | a :: as, b :: bs, x => by
      change ((a + b : Int) : K) + x * eval (iadd as bs) x =
        ((a : K) + x * eval as x) + ((b : K) + x * eval bs x)
      rw [IntCast.add, eval_iadd as bs x]
      ring1

/-- Evaluating `iscale c p` multiplies the evaluation by `c` in any commutative ring. -/
theorem eval_iscale {K : Type*} [CommRing K] (c : Int) : ∀ (p : List Int) (x : K),
    eval (iscale c p) x = (c : K) * eval p x
  | [], x => by change (0 : K) = (c : K) * 0; ring1
  | a :: as, x => by
      change ((c * a : Int) : K) + x * eval (iscale c as) x = (c : K) * ((a : K) + x * eval as x)
      rw [IntCast.intCast_mul, eval_iscale c as x]
      ring1

/-- Evaluating `imul p q` multiplies the evaluations in any commutative ring. -/
theorem eval_imul {K : Type*} [CommRing K] : ∀ (p q : List Int) (x : K),
    eval (imul p q) x = eval p x * eval q x
  | [], q, x => by change (0 : K) = 0 * eval q x; ring1
  | a :: as, q, x => by
      change eval (iadd (iscale a q) (0 :: imul as q)) x = ((a : K) + x * eval as x) * eval q x
      rw [eval_iadd, eval_iscale]
      change (a : K) * eval q x + (((0 : Int) : K) + x * eval (imul as q) x) = _
      rw [IntCast.cast_zero, eval_imul as q x]
      ring1

/-- Evaluating `ipow p n` raises the evaluation to the `n`-th power. -/
theorem eval_ipow {K : Type*} [CommRing K] (p : List Int) : ∀ (n : Nat) (x : K),
    eval (ipow p n) x = (eval p x) ^ n
  | 0, x => by
      change ((1 : Int) : K) + x * 0 = (eval p x) ^ 0
      rw [pow_zero]
      have h1 : ((1 : Int) : K) = 1 := Int.cast_one
      rw [h1]
      ring1
  | n + 1, x => by
      change eval (imul (ipow p n) p) x = (eval p x) ^ (n + 1)
      rw [eval_imul, eval_ipow p n x, pow_succ]

/-- Evaluating `ishift n p` multiplies the evaluation by `x ^ n`. -/
theorem eval_ishift {K : Type*} [CommRing K] : ∀ (n : Nat) (p : List Int) (x : K),
    eval (ishift n p) x = x ^ n * eval p x
  | 0, p, x => by
      change eval p x = x ^ 0 * eval p x
      rw [pow_zero]; ring1
  | n + 1, p, x => by
      change ((0 : Int) : K) + x * eval (ishift n p) x = x ^ (n + 1) * eval p x
      rw [IntCast.cast_zero, eval_ishift n p x, pow_succ]
      ring1

/-- Coefficientwise equality implies equal evaluation in any commutative ring. -/
theorem eval_eq_of_coeffEq {K : Type*} [CommRing K] (p : List Int) : ∀ {q : List Int},
    CoeffEq p q → ∀ (x : K), eval p x = eval q x := by
  have hzero : ∀ (l : List Int), (∀ k, coeff l k = 0) → ∀ (x : K), eval l x = 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro hl x
        have hc : c = 0 := hl 0
        change (c : K) + x * eval cs x = 0
        rw [hc, IntCast.cast_zero, ih (fun k => hl (k + 1)) x]
        ring1
  induction p with
  | nil =>
      intro q h x
      exact (hzero q (fun k => (h k).symm) x).symm
  | cons a as ih =>
      intro q h x
      cases q with
      | nil =>
          exact hzero (a :: as) h x
      | cons b bs =>
          have hab : a = b := h 0
          change (a : K) + x * eval as x = (b : K) + x * eval bs x
          rw [hab, ih (fun k => h (k + 1)) x]

/-- Casting `toGaussian p` preserves every zero-padded coefficient. -/
theorem coeff_toGaussian : ∀ (p : List Int) (k : Nat),
    Gaussian.Coefficient.coefficient (toGaussian p) k = (coeff p k : Canonical)
  | [], k => by
      change Gaussian.Coefficient.coefficientList [] k = ((0 : Int) : Canonical)
      rw [IntCast.cast_zero]
      cases k <;> rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => coeff_toGaussian rest k

/-- Casting `toGaussian` commutes with evaluation at every Gaussian rational `x`. -/
theorem eval_toGaussian : ∀ (p : List Int) (x : Canonical),
    Gaussian.Evaluation.eval (toGaussian p) x = eval p x
  | [], _ => rfl
  | a :: rest, x => by
      change (a : Canonical) + x * Gaussian.Evaluation.eval (toGaussian rest) x =
        (a : Canonical) + x * eval rest x
      rw [eval_toGaussian rest x]

/-- Casting `toGaussian` commutes with formal differentiation coefficientwise. -/
theorem derivative_toGaussian (p : List Int) :
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Derivative.derivative (toGaussian p))
      (toGaussian (ideriv p)) := by
  intro k
  rw [Gaussian.Derivative.coefficient_derivative, coeff_toGaussian, coeff_toGaussian, coeff_ideriv,
    IntCast.intCast_mul, Int.cast_natCast]

/-- Casting `toGaussian` commutes with `iterDeriv` coefficientwise. -/
theorem iterDeriv_toGaussian (k : Nat) (p : List Int) :
    Gaussian.Coefficient.CoefficientwiseEqual
      (Nat.rec (toGaussian p) (fun _ acc => Gaussian.Derivative.derivative acc) k)
      (toGaussian (iterDeriv k p)) := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro d
      change Gaussian.Coefficient.coefficient
        (Gaussian.Derivative.derivative
          (Nat.rec (toGaussian p) (fun _ acc => Gaussian.Derivative.derivative acc) k)) d = _
      exact (Gaussian.Derivative.coefficientwise_derivative ih d).trans
        (derivative_toGaussian (iterDeriv k p) d)

/-- Product rule for formal integer polynomial differentiation (coefficientwise). -/
theorem ideriv_imul (p q : List Int) :
    CoeffEq (ideriv (imul p q)) (iadd (imul (ideriv p) q) (imul p (ideriv q))) := by
  intro d
  rw [coeff_ideriv, coeff_iadd, coeff_imul, coeff_imul, coeff_imul,
    Prefix.convolution_derivative_identity]
  apply congrArg₂ (· + ·)
  · apply Prefix.prefixSum_congr
    intro i _
    rw [coeff_ideriv]
  · apply Prefix.prefixSum_congr
    intro i _
    rw [coeff_ideriv]
    ring1

/-- Formal derivative preserves `CoeffEq`. -/
theorem ideriv_congr {p q : List Int} (h : CoeffEq p q) : CoeffEq (ideriv p) (ideriv q) := by
  intro d
  rw [coeff_ideriv, coeff_ideriv, h (d + 1)]

/-- `iadd` preserves `CoeffEq`. -/
theorem iadd_congr {p₁ p₂ q₁ q₂ : List Int} (hp : CoeffEq p₁ p₂) (hq : CoeffEq q₁ q₂) :
    CoeffEq (iadd p₁ q₁) (iadd p₂ q₂) := by
  intro d
  rw [coeff_iadd, coeff_iadd, hp d, hq d]

/-- `iscale` preserves `CoeffEq`. -/
theorem iscale_congr (c : Int) {p q : List Int} (h : CoeffEq p q) :
    CoeffEq (iscale c p) (iscale c q) := by
  intro d
  rw [coeff_iscale, coeff_iscale, h d]

/-- `ideriv` distributes over `iadd` coefficientwise. -/
theorem ideriv_iadd (p q : List Int) :
    CoeffEq (ideriv (iadd p q)) (iadd (ideriv p) (ideriv q)) := by
  intro d
  rw [coeff_ideriv, coeff_iadd, coeff_iadd, coeff_ideriv, coeff_ideriv]
  ring1

/-- `ideriv` commutes with `iscale` coefficientwise. -/
theorem ideriv_iscale (c : Int) (p : List Int) :
    CoeffEq (ideriv (iscale c p)) (iscale c (ideriv p)) := by
  intro d
  rw [coeff_ideriv, coeff_iscale, coeff_iscale, coeff_ideriv]
  ring1

/-- Power rule for integer polynomials: `(h^(n+1))' = (n+1) * h^n * h'` coefficientwise. -/
theorem ideriv_ipow (h : List Int) : ∀ n : Nat,
    CoeffEq (ideriv (ipow h (n + 1))) (iscale ((n + 1 : Nat) : Int) (imul (ipow h n) (ideriv h)))
  | 0 => by
      intro d
      have h1 : CoeffEq (ipow h 1) h := by
        intro k
        change coeff (iadd (iscale 1 h) (0 :: [])) k = coeff h k
        rw [coeff_iadd, coeff_iscale]
        cases k with
        | zero => change 1 * coeff h 0 + 0 = coeff h 0; ring1
        | succ k => change 1 * coeff h (k + 1) + 0 = coeff h (k + 1); ring1
      have h2 : CoeffEq (imul (ipow h 0) (ideriv h)) (ideriv h) := by
        intro k
        change coeff (iadd (iscale 1 (ideriv h)) (0 :: [])) k = coeff (ideriv h) k
        rw [coeff_iadd, coeff_iscale]
        cases k with
        | zero => change 1 * coeff (ideriv h) 0 + 0 = coeff (ideriv h) 0; ring1
        | succ k => change 1 * coeff (ideriv h) (k + 1) + 0 = coeff (ideriv h) (k + 1); ring1
      rw [ideriv_congr h1 d, coeff_iscale, h2 d]
      change coeff (ideriv h) d = (1 : Int) * coeff (ideriv h) d
      ring1
  | n + 1 => by
      intro d
      change coeff (ideriv (imul (ipow h (n + 1)) h)) d = _
      rw [ideriv_imul (ipow h (n + 1)) h d, coeff_iadd]
      rw [imul_congr (ideriv_ipow h n) (fun _ => rfl) d, imul_iscale_left _ _ h d, coeff_iscale]
      have hrearr : coeff (imul (imul (ipow h n) (ideriv h)) h) d =
          coeff (imul (ipow h (n + 1)) (ideriv h)) d := by
        calc
          coeff (imul (imul (ipow h n) (ideriv h)) h) d
              = coeff (imul (ipow h n) (imul (ideriv h) h)) d := imul_assoc _ _ _ d
          _ = coeff (imul (ipow h n) (imul h (ideriv h))) d :=
                imul_congr (fun _ => rfl) (imul_comm (ideriv h) h) d
          _ = coeff (imul (imul (ipow h n) h) (ideriv h)) d := (imul_assoc _ _ _ d).symm
          _ = coeff (imul (ipow h (n + 1)) (ideriv h)) d := rfl
      rw [hrearr, coeff_iscale]
      have hsucc : (((n + 2 : Nat) : Int)) = ((n + 1 : Nat) : Int) + 1 := rfl
      rw [hsucc]
      ring1

private theorem iterDeriv_succ_inside : ∀ (n : Nat) (f : List Int),
    CoeffEq (iterDeriv (n + 1) f) (iterDeriv n (ideriv f))
  | 0, _ => fun _ => rfl
  | n + 1, f => ideriv_congr (iterDeriv_succ_inside n f)

private theorem iterDeriv_congr : ∀ (n : Nat) {u v : List Int},
    CoeffEq u v → CoeffEq (iterDeriv n u) (iterDeriv n v)
  | 0, _, _, h => h
  | n + 1, _, _, h => ideriv_congr (iterDeriv_congr n h)

private theorem iterDeriv_iadd : ∀ (n : Nat) (u v : List Int),
    CoeffEq (iterDeriv n (iadd u v)) (iadd (iterDeriv n u) (iterDeriv n v))
  | 0, _, _ => fun _ => rfl
  | n + 1, u, v => fun d => (ideriv_congr (iterDeriv_iadd n u v) d).trans (ideriv_iadd _ _ d)

private theorem iterDeriv_iscale : ∀ (n : Nat) (c : Int) (u : List Int),
    CoeffEq (iterDeriv n (iscale c u)) (iscale c (iterDeriv n u))
  | 0, _, _ => fun _ => rfl
  | n + 1, c, u => fun d => (ideriv_congr (iterDeriv_iscale n c u) d).trans (ideriv_iscale c _ d)

private theorem coeff_imul_nil_right (u : List Int) (d : Nat) : coeff (imul u []) d = 0 := by
  rw [coeff_imul]
  exact (Prefix.prefixSum_congr (d + 1) _ _ (fun _ _ => by change _ * 0 = 0; ring1)).trans
    (Prefix.prefixSum_zero_values (d + 1))

private theorem natCast_mul_int (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl

/-- Key inductive divisibility structure for `iterDeriv k (ipow h m * q)`:
- If `k < m`, `iterDeriv k (ipow h m * q)` is a polynomial multiple of `h`.
- If `m ≤ k`, `iterDeriv k (ipow h m * q)` is `iscale (factorial m) w + imul h r` for explicit `w, r`. -/
theorem iterDeriv_ipow_mul_decomp (h : List Int) (k : Nat) :
    ∀ (m : Nat) (q : List Int),
      (k < m → ∃ r : List Int, CoeffEq (iterDeriv k (imul (ipow h m) q)) (imul h r)) ∧
      (m ≤ k → ∃ w r : List Int,
        CoeffEq (iterDeriv k (imul (ipow h m) q))
          (iadd (iscale (factorial m : Int) w) (imul h r))) := by
  induction k with
  | zero =>
      intro m q
      constructor
      · intro hm
        cases m with
        | zero => exact False.elim (Nat.not_lt_zero 0 hm)
        | succ m =>
            refine ⟨imul (ipow h m) q, ?_⟩
            intro d
            change coeff (imul (imul (ipow h m) h) q) d = coeff (imul h (imul (ipow h m) q)) d
            exact (imul_congr (imul_comm (ipow h m) h) (fun _ => rfl) d).trans
              (imul_assoc h (ipow h m) q d)
      · intro hm0
        have hm : m = 0 := Nat.eq_zero_of_le_zero hm0
        subst hm
        refine ⟨q, [], ?_⟩
        intro d
        change coeff (iadd (iscale 1 q) (0 :: [])) d =
          coeff (iadd (iscale 1 q) (imul h [])) d
        rw [coeff_iadd, coeff_iadd, coeff_imul_nil_right]
        cases d <;> rfl
  | succ k ih =>
      intro m q
      cases m with
      | zero =>
          constructor
          · intro hlt; exact False.elim (Nat.not_lt_zero (k + 1) hlt)
          · intro _
            refine ⟨iterDeriv (k + 1) q, [], ?_⟩
            intro d
            have hq : CoeffEq (imul (ipow h 0) q) q := by
              intro j
              change coeff (iadd (iscale 1 q) (0 :: [])) j = coeff q j
              rw [coeff_iadd, coeff_iscale]
              cases j with
              | zero => change 1 * coeff q 0 + 0 = coeff q 0; ring1
              | succ j => change 1 * coeff q (j + 1) + 0 = coeff q (j + 1); ring1
            rw [iterDeriv_congr (k + 1) hq d, coeff_iadd, coeff_iscale,
              coeff_imul_nil_right, factorial_zero]
            change coeff (iterDeriv (k + 1) q) d = (1 : Int) * coeff (iterDeriv (k + 1) q) d + 0
            ring1
      | succ m =>
          have hstep : CoeffEq (ideriv (imul (ipow h (m + 1)) q))
              (iadd (iscale ((m + 1 : Nat) : Int) (imul (ipow h m) (imul (ideriv h) q)))
                    (imul (ipow h (m + 1)) (ideriv q))) := by
            intro d
            rw [ideriv_imul (ipow h (m + 1)) q d, coeff_iadd, coeff_iadd]
            congr 1
            rw [imul_congr (ideriv_ipow h m) (fun _ => rfl) d,
              imul_iscale_left _ _ q d,
              iscale_congr _ (imul_assoc (ipow h m) (ideriv h) q) d]
          have ih1 := ih m (imul (ideriv h) q)
          have ih2 := ih (m + 1) (ideriv q)
          constructor
          · intro hlt
            obtain ⟨r1, hr1⟩ := ih1.1 (Nat.lt_of_succ_lt_succ hlt)
            obtain ⟨r2, hr2⟩ := ih2.1 (Nat.lt_trans (Nat.lt_succ_self k) hlt)
            refine ⟨iadd (iscale ((m + 1 : Nat) : Int) r1) r2, ?_⟩
            intro d
            rw [iterDeriv_succ_inside k _ d, iterDeriv_congr k hstep d, iterDeriv_iadd k _ _ d,
              coeff_iadd, iterDeriv_iscale k _ _ d, coeff_iscale, hr1 d, hr2 d,
              imul_add_right h _ _ d, coeff_iadd, imul_iscale_right _ h r1 d, coeff_iscale]
          · intro hge
            obtain ⟨w1, r1, hr1⟩ := ih1.2 (Nat.le_of_succ_le_succ hge)
            cases Nat.lt_or_ge k (m + 1) with
            | inl hlt2 =>
              obtain ⟨r2, hr2⟩ := ih2.1 hlt2
              refine ⟨w1, iadd (iscale ((m + 1 : Nat) : Int) r1) r2, ?_⟩
              intro d
              rw [iterDeriv_succ_inside k _ d, iterDeriv_congr k hstep d, iterDeriv_iadd k _ _ d,
                coeff_iadd, iterDeriv_iscale k _ _ d, coeff_iscale, hr1 d, hr2 d,
                coeff_iadd, coeff_iscale, coeff_iadd, coeff_iscale,
                imul_add_right h _ _ d, coeff_iadd, imul_iscale_right _ h r1 d, coeff_iscale,
                factorial_succ, natCast_mul_int]
              ring1
            | inr hge2 =>
              obtain ⟨w2, r2, hr2⟩ := ih2.2 hge2
              refine ⟨iadd w1 w2, iadd (iscale ((m + 1 : Nat) : Int) r1) r2, ?_⟩
              intro d
              rw [iterDeriv_succ_inside k _ d, iterDeriv_congr k hstep d, iterDeriv_iadd k _ _ d,
                coeff_iadd, iterDeriv_iscale k _ _ d, coeff_iscale, hr1 d, hr2 d,
                coeff_iadd, coeff_iscale, coeff_iadd, coeff_iscale, coeff_iadd, coeff_iscale,
                coeff_iadd, imul_add_right h _ _ d, coeff_iadd, imul_iscale_right _ h r1 d,
                coeff_iscale, factorial_succ, natCast_mul_int]
              ring1

/-- Hermite divisibility for `f(t) = h(t)^p * q(t)`: its full Hermite sum `intHermiteSum n f`
decomposes coefficientwise as `p! * W(t) + h(t) * R(t)` for explicit integer polynomials `W, R`. -/
theorem intHermiteSum_ipow_mul_decomp (h q : List Int) (p : Nat) :
    ∀ n : Nat, ∃ W R : List Int,
      CoeffEq (intHermiteSum n (imul (ipow h p) q))
        (iadd (iscale (factorial p : Int) W) (imul h R))
  | 0 => by
      cases p with
      | zero =>
          obtain ⟨w, r, hr⟩ := (iterDeriv_ipow_mul_decomp h 0 0 q).2 (Nat.le_refl 0)
          exact ⟨w, r, hr⟩
      | succ p =>
          obtain ⟨r, hr⟩ := (iterDeriv_ipow_mul_decomp h 0 (p + 1) q).1 (Nat.zero_lt_succ p)
          refine ⟨[], r, ?_⟩
          intro d
          change coeff (iterDeriv 0 (imul (ipow h (p + 1)) q)) d = _
          rw [hr d, coeff_iadd, coeff_iscale]
          change coeff (imul h r) d = (factorial (p + 1) : Int) * 0 + coeff (imul h r) d
          ring1
  | n + 1 => by
      obtain ⟨Wprev, Rprev, hprev⟩ := intHermiteSum_ipow_mul_decomp h q p n
      cases Nat.lt_or_ge (n + 1) p with
      | inl hlt =>
        obtain ⟨r, hr⟩ := (iterDeriv_ipow_mul_decomp h (n + 1) p q).1 hlt
        refine ⟨Wprev, iadd r Rprev, ?_⟩
        intro d
        change coeff (iadd (iterDeriv (n + 1) (imul (ipow h p) q))
          (intHermiteSum n (imul (ipow h p) q))) d = _
        rw [coeff_iadd, hr d, hprev d, coeff_iadd, coeff_iadd, coeff_iscale,
          imul_add_right h r Rprev d, coeff_iadd]
        ring1
      | inr hge =>
        obtain ⟨w, r, hr⟩ := (iterDeriv_ipow_mul_decomp h (n + 1) p q).2 hge
        refine ⟨iadd w Wprev, iadd r Rprev, ?_⟩
        intro d
        change coeff (iadd (iterDeriv (n + 1) (imul (ipow h p) q))
          (intHermiteSum n (imul (ipow h p) q))) d = _
        rw [coeff_iadd, hr d, hprev d, coeff_iadd, coeff_iadd, coeff_iadd,
          coeff_iscale, coeff_iscale, coeff_iscale, coeff_iadd,
          imul_add_right h r Rprev d, coeff_iadd]
        ring1

/-- Evaluation of `intHermiteSum n (t^(p-1) * g)` at `0` for `p ≥ 1` and `p - 1 ≤ n`:
equals `(p - 1)! * (coeff g 0 + p * rest)` for an explicit integer `rest`. -/
theorem intHermiteSum_ishift_zero_decomp (p : Nat) (hp : 1 ≤ p) (g : List Int) :
    ∀ n : Nat, p - 1 ≤ n →
      ∃ rest : Int,
        coeff (intHermiteSum n (ishift (p - 1) g)) 0 =
          (factorial (p - 1) : Int) * (coeff g 0 + (p : Int) * rest)
  | n, hle => by
      induction n with
      | zero =>
          have hp1 : p = 1 := by omega0
          subst hp1
          refine ⟨0, ?_⟩
          change coeff g 0 = (1 : Int) * (coeff g 0 + (1 : Int) * 0)
          ring1
      | succ n ih =>
          by_cases hEq : p - 1 = n + 1
          · refine ⟨0, ?_⟩
            change coeff (iadd (iterDeriv (n + 1) (ishift (p - 1) g))
              (intHermiteSum n (ishift (p - 1) g))) 0 = _
            rw [coeff_iadd, ← hEq, coeff_iterDeriv_ishift_zero_eq]
            have hlow : ∀ m : Nat, m < p - 1 → coeff (intHermiteSum m (ishift (p - 1) g)) 0 = 0 := by
              intro m
              induction m with
              | zero =>
                  intro hm
                  change coeff (ishift (p - 1) g) 0 = 0
                  rw [coeff_ishift, ite_eq_left hm]
              | succ m ihm =>
                  intro hm
                  change coeff (iadd (iterDeriv (m + 1) (ishift (p - 1) g))
                    (intHermiteSum m (ishift (p - 1) g))) 0 = 0
                  rw [coeff_iadd, coeff_iterDeriv_ishift_zero_lt (p - 1) (m + 1) g hm,
                    ihm (by omega0)]
                  ring1
            rw [hlow n (by omega0)]
            ring1
          · obtain ⟨rest, hrest⟩ := ih (by omega0)
            have hge : (p - 1) + 1 ≤ n + 1 := by omega0
            obtain ⟨q, hq⟩ := factorial_dvd_coeff_iterDeriv_ishift_zero_ge (p - 1) (n + 1) g hge
            refine ⟨q + rest, ?_⟩
            change coeff (iadd (iterDeriv (n + 1) (ishift (p - 1) g))
              (intHermiteSum n (ishift (p - 1) g))) 0 = _
            rw [coeff_iadd, hq, hrest, factorial_succ]
            have hpEq : p - 1 + 1 = p := by omega0
            rw [hpEq, natCast_mul_int]
            ring1

end

end Purelib.NumberTheory.Transcendence.HermiteDivisibility
