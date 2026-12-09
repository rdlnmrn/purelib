module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.Factorizer
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.RealRadical
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Data.Fin.Bijection.Transposition
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.Correspondence
import Purelib.Algebra.Galois.FactorizerLift
import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Algebra.NatCast
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Archimedean ordered simple root extensions

Constructs an executable Archimedean ordered field structure on any monogenic
extension `K[X]/(p)` where `p ∈ K[X]` is irreducible of degree `≥ 2` and changes
sign on `[l, u]` in an `ArchimedeanOrderedField K`, using purely algebraic
midpoint bisection, Horner value/Lipschitz bounds, and extended-GCD sign
stabilization (with zero analytic approximations, zero `BallValue`, and zero
`Classical.choice`).

As an immediate application, constructs an algebraic complex-conjugation
transposition in `Gal(f / ℚ)` for every irreducible depressed quintic
`f(X) = X^5 + c1 X + c0` admitting a rational sign-change pair `a < b` with
`f(a) > 0 > f(b)`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_ite_eq)
open Purelib.Data.Fin.Bijection.Transposition (swapIndices swapIndices_left swapIndices_right swapIndices_of_ne)
open Purelib.Data.List.OfFn.Basic (length_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (natCast_eq_fromInt)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_lt_add_direct mul_pos_direct)
open Purelib.Data.Rat.Fraction.Order.Basic (lt_iff_zero_lt_sub lt_iff_cross)
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.GCD (gcd extendedGCD)

/-! ## Section 1: Constructive Archimedean ordered fields -/

set_option genInjectivity false in
/-- Constructive Archimedean ordered explicit field: extends `OrderedExplicitField`
with decidable strict positivity and an explicit natural upper bound for every element. -/
structure ArchimedeanOrderedField (K : Type*) [ExplicitField K]
    extends OrderedExplicitField K where
  /-- Decidable strict positivity `0 < a`. -/
  decPos : ∀ a : K, Decidable (Pos a)
  /-- Explicit Archimedean integer upper bound `x < (n : K)`. -/
  archimedean : (x : K) → { n : Nat // Pos ((n : K) - x) }

namespace ArchimedeanOrderedField

variable {K : Type*} [ExplicitField K]

/-- Nonnegativity predicate `0 ≤ a` in an Archimedean ordered field. -/
@[expose] def Nonneg (ord : ArchimedeanOrderedField K) (a : K) : Prop :=
  a = 0 ∨ ord.Pos a

/-- Non-strict order `a ≤ b` in an Archimedean ordered field. -/
@[expose] def Le (ord : ArchimedeanOrderedField K) (a b : K) : Prop :=
  ord.Nonneg (b - a)

/-- Strict order `a < b` in an Archimedean ordered field. -/
@[expose] def Lt (ord : ArchimedeanOrderedField K) (a b : K) : Prop :=
  ord.Pos (b - a)

/-- Computable absolute value `|a|` in an Archimedean ordered field. -/
@[expose] def abs (ord : ArchimedeanOrderedField K) (a : K) : K :=
  @ite K (ord.Pos a) (ord.decPos a) a (-a)

theorem nonneg_zero (ord : ArchimedeanOrderedField K) : ord.Nonneg 0 := Or.inl rfl

theorem nonneg_of_pos (ord : ArchimedeanOrderedField K) {a : K} (ha : ord.Pos a) :
    ord.Nonneg a := Or.inr ha

theorem nonneg_add (ord : ArchimedeanOrderedField K) {a b : K}
    (ha : ord.Nonneg a) (hb : ord.Nonneg b) : ord.Nonneg (a + b) := by
  rcases ha with rfl | haP
  · rw [zero_add]; exact hb
  · rcases hb with rfl | hbP
    · rw [add_zero]; exact Or.inr haP
    · exact Or.inr (ord.pos_add haP hbP)

theorem pos_add_nonneg (ord : ArchimedeanOrderedField K) {a b : K}
    (ha : ord.Pos a) (hb : ord.Nonneg b) : ord.Pos (a + b) := by
  rcases hb with rfl | hbP
  · rw [add_zero]; exact ha
  · exact ord.pos_add ha hbP

theorem nonneg_mul (ord : ArchimedeanOrderedField K) {a b : K}
    (ha : ord.Nonneg a) (hb : ord.Nonneg b) : ord.Nonneg (a * b) := by
  rcases ha with rfl | haP
  · rw [zero_mul]; exact Or.inl rfl
  · rcases hb with rfl | hbP
    · rw [mul_zero]; exact Or.inl rfl
    · exact Or.inr (ord.pos_mul haP hbP)

theorem le_refl (ord : ArchimedeanOrderedField K) (a : K) : ord.Le a a := by
  change ord.Nonneg (a - a)
  have h : a - a = 0 := by ring1
  rw [h]; exact Or.inl rfl

theorem le_of_lt (ord : ArchimedeanOrderedField K) {a b : K} (h : ord.Lt a b) : ord.Le a b :=
  Or.inr h

theorem le_trans (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Le a b) (hbc : ord.Le b c) : ord.Le a c := by
  have hEq : c - a = (b - a) + (c - b) := by ring1
  change ord.Nonneg (c - a)
  rw [hEq]; exact ord.nonneg_add hab hbc

theorem lt_of_le_of_lt (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Le a b) (hbc : ord.Lt b c) : ord.Lt a c := by
  have hEq : c - a = (c - b) + (b - a) := by ring1
  change ord.Pos (c - a)
  rw [hEq]; exact ord.pos_add_nonneg hbc hab

theorem lt_of_lt_of_le (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Lt a b) (hbc : ord.Le b c) : ord.Lt a c := by
  have hEq : c - a = (b - a) + (c - b) := by ring1
  change ord.Pos (c - a)
  rw [hEq]; exact ord.pos_add_nonneg hab hbc

theorem lt_trans (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Lt a b) (hbc : ord.Lt b c) : ord.Lt a c :=
  ord.lt_of_le_of_lt (ord.le_of_lt hab) hbc

theorem not_lt_of_le (ord : ArchimedeanOrderedField K) {a b : K}
    (hab : ord.Le a b) (hba : ord.Lt b a) : False := by
  have hPos : ord.Pos ((a - b) + (b - a)) := ord.pos_add_nonneg hba hab
  have h0 : (a - b) + (b - a) = 0 := by ring1
  rw [h0] at hPos
  exact ord.not_pos_zero hPos

theorem add_le_add (ord : ArchimedeanOrderedField K) {a b c d : K}
    (hab : ord.Le a b) (hcd : ord.Le c d) : ord.Le (a + c) (b + d) := by
  have hEq : (b + d) - (a + c) = (b - a) + (d - c) := by ring1
  change ord.Nonneg ((b + d) - (a + c))
  rw [hEq]; exact ord.nonneg_add hab hcd

theorem mul_le_mul_of_nonneg_right (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Le a b) (hc : ord.Nonneg c) : ord.Le (a * c) (b * c) := by
  have hEq : b * c - a * c = (b - a) * c := by ring1
  change ord.Nonneg (b * c - a * c)
  rw [hEq]; exact ord.nonneg_mul hab hc

theorem mul_le_mul_of_nonneg_left (ord : ArchimedeanOrderedField K) {a b c : K}
    (hc : ord.Nonneg c) (hab : ord.Le a b) : ord.Le (c * a) (c * b) := by
  have hEq : c * b - c * a = c * (b - a) := by ring1
  change ord.Nonneg (c * b - c * a)
  rw [hEq]; exact ord.nonneg_mul hc hab

theorem abs_of_pos (ord : ArchimedeanOrderedField K) {a : K} (ha : ord.Pos a) :
    ord.abs a = a := by
  unfold abs
  cases h : ord.decPos a with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn ha)

theorem abs_of_not_pos (ord : ArchimedeanOrderedField K) {a : K} (ha : ¬ ord.Pos a) :
    ord.abs a = -a := by
  unfold abs
  cases h : ord.decPos a with
  | isTrue hp => exact False.elim (ha hp)
  | isFalse _ => rfl

theorem abs_zero (ord : ArchimedeanOrderedField K) : ord.abs 0 = 0 := by
  rw [ord.abs_of_not_pos ord.not_pos_zero]; ring1

theorem abs_neg (ord : ArchimedeanOrderedField K) (a : K) : ord.abs (-a) = ord.abs a := by
  rcases ord.trichotomy a with rfl | hP | hN
  · have h0 : -(0 : K) = 0 := by ring1
    rw [h0]
  · rw [ord.abs_of_pos hP, ord.abs_of_not_pos (ord.not_pos_neg_of_pos hP)]; ring1
  · rw [ord.abs_of_pos hN, ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hN)]

theorem abs_nonneg (ord : ArchimedeanOrderedField K) (a : K) : ord.Nonneg (ord.abs a) := by
  rcases ord.trichotomy a with rfl | hP | hN
  · rw [ord.abs_zero]; exact Or.inl rfl
  · rw [ord.abs_of_pos hP]; exact Or.inr hP
  · rw [ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hN)]; exact Or.inr hN

theorem le_abs (ord : ArchimedeanOrderedField K) (a : K) : ord.Le a (ord.abs a) := by
  rcases ord.trichotomy a with rfl | hP | hN
  · rw [ord.abs_zero]; exact ord.le_refl 0
  · rw [ord.abs_of_pos hP]; exact ord.le_refl a
  · rw [ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hN)]
    change ord.Nonneg (-a - a)
    have hEq : -a - a = (-a) + (-a) := by ring1
    rw [hEq]; exact Or.inr (ord.pos_add hN hN)

theorem neg_le_abs (ord : ArchimedeanOrderedField K) (a : K) : ord.Le (-a) (ord.abs a) := by
  rw [← ord.abs_neg a]; exact ord.le_abs (-a)

theorem abs_le_of_bounds (ord : ArchimedeanOrderedField K) {a b : K}
    (h1 : ord.Le a b) (h2 : ord.Le (-a) b) : ord.Le (ord.abs a) b := by
  rcases ord.trichotomy a with rfl | hP | hN
  · rw [ord.abs_zero]; exact h1
  · rw [ord.abs_of_pos hP]; exact h1
  · rw [ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hN)]; exact h2

theorem abs_add_le (ord : ArchimedeanOrderedField K) (a b : K) :
    ord.Le (ord.abs (a + b)) (ord.abs a + ord.abs b) := by
  apply ord.abs_le_of_bounds
  · exact ord.add_le_add (ord.le_abs a) (ord.le_abs b)
  · have hEq : -(a + b) = (-a) + (-b) := by ring1
    rw [hEq]; exact ord.add_le_add (ord.neg_le_abs a) (ord.neg_le_abs b)

theorem abs_mul (ord : ArchimedeanOrderedField K) (a b : K) :
    ord.abs (a * b) = ord.abs a * ord.abs b := by
  rcases ord.trichotomy a with rfl | haP | haN
  · rw [zero_mul, ord.abs_zero, zero_mul]
  · rcases ord.trichotomy b with rfl | hbP | hbN
    · rw [mul_zero, ord.abs_zero, mul_zero]
    · rw [ord.abs_of_pos haP, ord.abs_of_pos hbP, ord.abs_of_pos (ord.pos_mul haP hbP)]
    · have hN : ord.Pos (-(a * b)) := by
        have hEq : -(a * b) = a * (-b) := by ring1
        rw [hEq]; exact ord.pos_mul haP hbN
      rw [ord.abs_of_pos haP,
        ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hbN),
        ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hN)]
      ring1
  · rcases ord.trichotomy b with rfl | hbP | hbN
    · rw [mul_zero, ord.abs_zero, mul_zero]
    · have hN : ord.Pos (-(a * b)) := by
        have hEq : -(a * b) = (-a) * b := by ring1
        rw [hEq]; exact ord.pos_mul haN hbP
      rw [ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP haN),
        ord.abs_of_pos hbP,
        ord.abs_of_not_pos (fun hP => ord.not_pos_neg_of_pos hP hN)]
      ring1
    · have hP : ord.Pos (a * b) := by
        have hEq : a * b = (-a) * (-b) := by ring1
        rw [hEq]; exact ord.pos_mul haN hbN
      rw [ord.abs_of_not_pos (fun h => ord.not_pos_neg_of_pos h haN),
        ord.abs_of_not_pos (fun h => ord.not_pos_neg_of_pos h hbN),
        ord.abs_of_pos hP]
      ring1

theorem abs_sub_comm (ord : ArchimedeanOrderedField K) (a b : K) :
    ord.abs (a - b) = ord.abs (b - a) := by
  have hEq : a - b = -(b - a) := by ring1
  rw [hEq, ord.abs_neg]

/-- Negation reverses weak order. -/
theorem neg_le_neg (ord : ArchimedeanOrderedField K) {a b : K} (hab : ord.Le a b) :
    ord.Le (-b) (-a) := by
  change ord.Nonneg ((-a) - (-b))
  rw [show (-a) - (-b) = b - a by ring1]
  exact hab

/-- A nonzero scalar has strictly positive absolute value. -/
theorem abs_pos (ord : ArchimedeanOrderedField K) {a : K} (ha : a ≠ 0) : ord.Pos (ord.abs a) := by
  rcases ord.trichotomy a with zero | pos | neg
  · exact (ha zero).elim
  · rw [ord.abs_of_pos pos]; exact pos
  · rw [ord.abs_of_not_pos (fun pos => ord.not_pos_neg_of_pos pos neg)]; exact neg

/-- Left multiplication by a positive scalar preserves strict order. -/
theorem mul_lt_left (ord : ArchimedeanOrderedField K) {a b s : K}
    (hab : ord.Lt a b) (hs : ord.Pos s) : ord.Lt (s * a) (s * b) := by
  change ord.Pos (s * b - s * a)
  rw [show s * b - s * a = s * (b - a) by ring1]
  exact ord.pos_mul hs hab

/-- Left multiplication by a positive scalar reflects strict order. -/
theorem lt_of_mul_lt_left (ord : ArchimedeanOrderedField K) {a b s : K}
    (hab : ord.Lt (s * a) (s * b)) (hs : ord.Pos s) : ord.Lt a b := by
  change ord.Pos (s * b - s * a) at hab
  rw [show s * b - s * a = s * (b - a) by ring1] at hab
  exact ord.pos_of_pos_mul_left hs hab

/-- An error smaller than the absolute value of its reference preserves its sign. -/
theorem same_sign_of_error (ord : ArchimedeanOrderedField K) {actual reference : K}
    (small : ord.Lt (ord.abs (actual - reference)) (ord.abs reference)) :
    ord.Pos (actual * reference) := by
  rcases ord.trichotomy reference with zero | pos | neg
  · rw [zero, ord.abs_zero] at small
    have bound : ord.Le 0 (ord.abs (actual - (0 : K))) := by
      change ord.Nonneg (ord.abs (actual - 0) - 0)
      rw [show ord.abs (actual - (0 : K)) - 0 = ord.abs (actual - 0) by ring1]
      exact ord.abs_nonneg _
    exact (ord.not_lt_of_le bound small).elim
  · rw [ord.abs_of_pos pos] at small
    have actualPos := ord.lt_of_le_of_lt (ord.neg_le_abs (actual - reference)) small
    change ord.Pos (reference - -(actual - reference)) at actualPos
    rw [show reference - -(actual - reference) = actual by ring1] at actualPos
    exact ord.pos_mul actualPos pos
  · rw [ord.abs_of_not_pos (fun pos => ord.not_pos_neg_of_pos pos neg)] at small
    have actualNeg := ord.lt_of_le_of_lt (ord.le_abs (actual - reference)) small
    change ord.Pos (-reference - (actual - reference)) at actualNeg
    rw [show -reference - (actual - reference) = -actual by ring1] at actualNeg
    have both := ord.pos_mul actualNeg neg
    rw [show (-actual) * (-reference) = actual * reference by ring1] at both
    exact both

theorem le_natCast_of_le (ord : ArchimedeanOrderedField K) {m n : Nat} (h : m ≤ n) :
    ord.Le (m : K) (n : K) := by
  have hSum : m + (n - m) = n := by omega0
  have hCast : ((n : Nat) : K) - ((m : Nat) : K) = ((n - m : Nat) : K) := by
    have hA : ((m : Nat) : K) + ((n - m : Nat) : K) = ((n : Nat) : K) := by
      rw [← Purelib.Algebra.NatCast.add, hSum]
    calc ((n : Nat) : K) - ((m : Nat) : K)
        = (((m : Nat) : K) + ((n - m : Nat) : K)) - ((m : Nat) : K) := by rw [hA]
      _ = ((n - m : Nat) : K) := by ring1
  change ord.Nonneg (((n : Nat) : K) - ((m : Nat) : K))
  rw [hCast]
  cases hD : n - m with
  | zero => exact Or.inl Nat.cast_zero
  | succ k => exact Or.inr (ord.pos_natCast_succ k)

theorem nat_two_pow_pos : (n : Nat) → 1 ≤ 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have ih := nat_two_pow_pos n
      change 1 ≤ 2 ^ n * 2
      have h2 : 1 * 2 ≤ 2 ^ n * 2 := Nat.mul_le_mul_right 2 ih
      exact Nat.le_trans (Nat.le_succ 1) h2

private theorem nat_le_two_pow : (n : Nat) → n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hPos := nat_two_pow_pos n
      change n + 1 ≤ 2 ^ n * 2
      have hEq : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by
        rw [Nat.mul_succ, Nat.mul_one]
      rw [hEq]
      exact Nat.add_le_add ih hPos

private theorem natCast_two_pow (n : Nat) : (((2 ^ n : Nat) : K)) = (2 : K) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, pow_zero]; exact Nat.cast_one
  | succ k ih =>
      rw [Nat.pow_succ, pow_succ, Purelib.Algebra.NatCast.mul, ih]
      have h2 : ((2 : Nat) : K) = (2 : K) := by
        have h11 : ((1 + 1 : Nat) : K) = ((1 : Nat) : K) + ((1 : Nat) : K) :=
          Purelib.Algebra.NatCast.add 1 1
        rw [Nat.cast_one] at h11
        have hEq : (1 : K) + 1 = (2 : K) := by ring1
        exact h11.trans hEq
      rw [h2]

/-- Computable natural exponent `n` such that `x < 2 ^ n` in an `ArchimedeanOrderedField`. -/
def powTwoGt (ord : ArchimedeanOrderedField K) (x : K) :
    { n : Nat // ord.Pos ((2 : K) ^ n - x) } :=
  let res := ord.archimedean x
  ⟨res.val, by
    have hLe : ord.Le (res.val : K) ((2 : K) ^ res.val) := by
      rw [← natCast_two_pow (K := K) res.val]
      exact ord.le_natCast_of_le (nat_le_two_pow res.val)
    exact ord.lt_of_lt_of_le res.property hLe⟩

/-- `Rational` as an executable `ArchimedeanOrderedField`. -/
def rationalArchimedeanOrderedField : ArchimedeanOrderedField Rational where
  Pos q := (0 : Rational) < q
  pos_one := by decide +kernel
  pos_add {a b} ha hb := by
    have h1 := add_lt_add_direct ha hb
    have h0 : (0 : Rational) + 0 = 0 := by ring1
    rwa [h0] at h1
  pos_mul {a b} ha hb := mul_pos_direct ha hb
  not_pos_zero h0 := lt_irrefl (0 : Rational) h0
  trichotomy a := by
    by_cases h0 : a = 0
    · exact Or.inl h0
    · cases Purelib.Data.Rat.Fraction.Order.Basic.le_total 0 a with
      | inl hLe => exact Or.inr (Or.inl (lt_of_le_of_ne hLe (Ne.symm h0)))
      | inr hLe =>
          right; right
          have hLt : a < 0 := lt_of_le_of_ne hLe h0
          have hSub := (lt_iff_zero_lt_sub a 0).mp hLt
          have hEq : (0 : Rational) - a = -a := by ring1
          rwa [hEq] at hSub
  decPos q := inferInstanceAs (Decidable ((0 : Rational) < q))
  archimedean q :=
    let n : Nat := q.num.natAbs + 1
    ⟨n, by
      apply (lt_iff_zero_lt_sub q (n : Rational)).mp
      apply (lt_iff_cross q (n : Rational)).mpr
      have hNumEq : ((n : Rational).num) = (n : Int) := by
        rw [natCast_eq_fromInt]; rfl
      have hDenEq : ((n : Rational).den) = 1 := by
        rw [natCast_eq_fromInt]; rfl
      rw [hNumEq, hDenEq]
      cases hD : q.den with
      | zero =>
          have hP := q.den_pos; rw [hD] at hP; exact False.elim (Nat.not_lt_zero 0 hP)
      | succ d =>
          cases hQ : q.num with
          | ofNat m =>
              change Int.NonNeg (Int.ofNat (q.num.natAbs + 1) * Int.ofNat (d + 1) - (Int.ofNat m * Int.ofNat 1 + 1))
              have hAbs : q.num.natAbs = m := by rw [hQ]; rfl
              rw [hAbs]
              have hEq : Int.ofNat (m + 1) * Int.ofNat (d + 1) - (Int.ofNat m * Int.ofNat 1 + 1) =
                  Int.ofNat ((m + 1) * d) := by
                change ((m : Int) + 1) * ((d : Int) + 1) - ((m : Int) * 1 + 1) = ((m : Int) + 1) * (d : Int)
                ring1
              rw [hEq]; exact Int.NonNeg.mk ((m + 1) * d)
          | negSucc m =>
              change Int.NonNeg (Int.ofNat (q.num.natAbs + 1) * Int.ofNat (d + 1) - (Int.negSucc m * Int.ofNat 1 + 1))
              have hAbs : q.num.natAbs = m + 1 := by rw [hQ]; rfl
              rw [hAbs]
              have hNeg : Int.negSucc m = -((m : Int) + 1) := rfl
              have hEq : Int.ofNat (m + 1 + 1) * Int.ofNat (d + 1) - (Int.negSucc m * Int.ofNat 1 + 1) =
                  Int.ofNat ((m + 2) * (d + 1) + m) := by
                rw [hNeg]
                change (((m : Int) + 2) * ((d : Int) + 1)) - (-((m : Int) + 1) * 1 + 1) =
                  (((m : Int) + 2) * ((d : Int) + 1)) + (m : Int)
                ring1
              rw [hEq]; exact Int.NonNeg.mk ((m + 2) * (d + 1) + m)⟩

/-- Positivity in `rationalArchimedeanOrderedField` is the standard rational strict order `0 < q`. -/
theorem rationalArchimedeanOrderedField_pos_iff (q : Rational) :
    rationalArchimedeanOrderedField.Pos q ↔ (0 : Rational) < q :=
  Iff.rfl

/-- Strict comparison in `rationalArchimedeanOrderedField` is the standard rational strict order. -/
theorem rationalArchimedeanOrderedField_lt_iff (x y : Rational) :
    rationalArchimedeanOrderedField.Lt x y ↔ x < y :=
  Purelib.Data.Rat.Fraction.Order.Basic.lt_iff_zero_lt_sub x y |>.symm

/-- Nonnegativity in `rationalArchimedeanOrderedField` is the standard rational `0 ≤ q`. -/
theorem rationalArchimedeanOrderedField_nonneg_iff (q : Rational) :
    rationalArchimedeanOrderedField.Nonneg q ↔ (0 : Rational) ≤ q := by
  constructor
  · intro h
    rcases h with rfl | pos
    · exact le_rfl
    · exact pos.le
  · intro h
    rcases lt_trichotomy (0 : Rational) q with pos | zero | neg
    · exact .inr pos
    · exact .inl zero.symm
    · exact (not_lt_of_ge h neg).elim

/-- Weak comparison in `rationalArchimedeanOrderedField` is the standard rational `x ≤ y`. -/
theorem rationalArchimedeanOrderedField_le_iff (x y : Rational) :
    rationalArchimedeanOrderedField.Le x y ↔ x ≤ y := by
  constructor
  · intro h
    rcases h with zero | pos
    · have same : x = y := by
        calc x = y - (y - x) := by ring1
             _ = y - 0 := by rw [zero]
             _ = y := by ring1
      rw [same]
    · exact ((rationalArchimedeanOrderedField_lt_iff x y).mp pos).le
  · intro h
    rcases lt_trichotomy x y with less | same | greater
    · exact .inr ((rationalArchimedeanOrderedField_lt_iff x y).mpr less)
    · exact .inl (by rw [same]; ring1)
    · exact (not_lt_of_ge h greater).elim

/-- Negated positivity in `rationalArchimedeanOrderedField` is the standard rational `q < 0`. -/
theorem rationalArchimedeanOrderedField_neg_pos_iff (q : Rational) :
    rationalArchimedeanOrderedField.Pos (-q) ↔ q < 0 :=
  have eqSub : (0 : Rational) - q = -q := by ring1
  ⟨fun h => (Purelib.Data.Rat.Fraction.Order.Basic.lt_iff_zero_lt_sub q 0).mpr (eqSub.symm ▸ h),
   fun h => eqSub ▸ (Purelib.Data.Rat.Fraction.Order.Basic.lt_iff_zero_lt_sub q 0).mp h⟩

/-! ## Section 2: Horner value and Lipschitz bounds over any `ArchimedeanOrderedField` -/

/-- Joint Horner value bound `B` and Lipschitz constant `L` for a coefficient list on `|x| ≤ R`. -/
private def hornerBoundsAux (ord : ArchimedeanOrderedField K) (R : K) :
    List K → K × K → K × K
  | [], bl => bl
  | c :: rest, (B, L) => hornerBoundsAux ord R rest (B * R + ord.abs c, L * R + B)

/-- Joint value bound `(polyBounds ord p R).1` and Lipschitz constant `(polyBounds ord p R).2`
for `p` on `{ x | |x| ≤ R }`. -/
def polyBounds (ord : ArchimedeanOrderedField K) (p : DensePolynomial K) (R : K) : K × K :=
  hornerBoundsAux ord R p.coeffs (0, 0)

private theorem hornerBoundsAux_nonneg (ord : ArchimedeanOrderedField K) {R : K} (hR : ord.Nonneg R) :
    (cs : List K) → {B L : K} → ord.Nonneg B → ord.Nonneg L →
      ord.Nonneg (hornerBoundsAux ord R cs (B, L)).1 ∧
      ord.Nonneg (hornerBoundsAux ord R cs (B, L)).2
  | [], _, _, hB, hL => ⟨hB, hL⟩
  | c :: rest, _, _, hB, hL =>
      hornerBoundsAux_nonneg ord hR rest
        (ord.nonneg_add (ord.nonneg_mul hB hR) (ord.abs_nonneg c))
        (ord.nonneg_add (ord.nonneg_mul hL hR) hB)

private theorem hornerBoundsAux_spec (ord : ArchimedeanOrderedField K) {R x y : K}
    (hR : ord.Nonneg R) (hx : ord.Le (ord.abs x) R) (hy : ord.Le (ord.abs y) R) :
    (cs : List K) → {acc1 acc2 B L : K} →
      ord.Nonneg B → ord.Nonneg L →
      ord.Le (ord.abs acc1) B →
      ord.Le (ord.abs (acc1 - acc2)) (L * ord.abs (x - y)) →
      ord.Le (ord.abs (cs.foldl (fun a c => a * x + c) acc1)) (hornerBoundsAux ord R cs (B, L)).1 ∧
      ord.Le (ord.abs (cs.foldl (fun a c => a * x + c) acc1 - cs.foldl (fun a c => a * y + c) acc2))
        ((hornerBoundsAux ord R cs (B, L)).2 * ord.abs (x - y))
  | [], _, _, _, _, _, _, hVal, hLip => ⟨hVal, hLip⟩
  | c :: rest, acc1, acc2, B, L, hB, hL, hVal, hLip => by
      have hB' : ord.Nonneg (B * R + ord.abs c) :=
        ord.nonneg_add (ord.nonneg_mul hB hR) (ord.abs_nonneg c)
      have hL' : ord.Nonneg (L * R + B) :=
        ord.nonneg_add (ord.nonneg_mul hL hR) hB
      have hVal' : ord.Le (ord.abs (acc1 * x + c)) (B * R + ord.abs c) := by
        apply ord.le_trans (ord.abs_add_le (acc1 * x) c)
        apply ord.add_le_add _ (ord.le_refl _)
        rw [ord.abs_mul]
        exact ord.le_trans (ord.mul_le_mul_of_nonneg_right hVal (ord.abs_nonneg x))
          (ord.mul_le_mul_of_nonneg_left hB hx)
      have hLip' : ord.Le (ord.abs ((acc1 * x + c) - (acc2 * y + c)))
          ((L * R + B) * ord.abs (x - y)) := by
        have hSub : (acc1 * x + c) - (acc2 * y + c) = acc1 * (x - y) + (acc1 - acc2) * y := by ring1
        rw [hSub]
        apply ord.le_trans (ord.abs_add_le _ _)
        rw [ord.abs_mul, ord.abs_mul]
        have hT1 : ord.Le (ord.abs acc1 * ord.abs (x - y)) (B * ord.abs (x - y)) :=
          ord.mul_le_mul_of_nonneg_right hVal (ord.abs_nonneg (x - y))
        have hT2 : ord.Le (ord.abs (acc1 - acc2) * ord.abs y) (L * R * ord.abs (x - y)) := by
          have h1 := ord.mul_le_mul_of_nonneg_right hLip (ord.abs_nonneg y)
          have h2 := ord.mul_le_mul_of_nonneg_left
            (ord.nonneg_mul hL (ord.abs_nonneg (x - y))) hy
          have hEq : L * ord.abs (x - y) * R = L * R * ord.abs (x - y) := by ring1
          rw [← hEq]; exact ord.le_trans h1 h2
        have hSum := ord.add_le_add hT1 hT2
        have hRhs : B * ord.abs (x - y) + L * R * ord.abs (x - y) =
            (L * R + B) * ord.abs (x - y) := by ring1
        rwa [hRhs] at hSum
      exact hornerBoundsAux_spec ord hR hx hy rest hB' hL' hVal' hLip'

theorem polyBounds_nonneg (ord : ArchimedeanOrderedField K) (p : DensePolynomial K)
    {R : K} (hR : ord.Nonneg R) :
    ord.Nonneg (ord.polyBounds p R).1 ∧ ord.Nonneg (ord.polyBounds p R).2 := by
  unfold polyBounds
  exact hornerBoundsAux_nonneg ord hR p.coeffs ord.nonneg_zero ord.nonneg_zero

theorem polyBounds_eval (ord : ArchimedeanOrderedField K) (p : DensePolynomial K)
    {R x : K} (hx : ord.Le (ord.abs x) R) :
    ord.Le (ord.abs (p.eval x)) (ord.polyBounds p R).1 := by
  have hR : ord.Nonneg R := by
    have h0 : ord.Le 0 (ord.abs x) := by
      change ord.Nonneg (ord.abs x - 0)
      rw [show ord.abs x - 0 = ord.abs x by ring1]
      exact ord.abs_nonneg x
    have h := ord.le_trans h0 hx
    change ord.Nonneg (R - 0) at h
    rwa [show R - 0 = R by ring1] at h
  unfold polyBounds
  exact (hornerBoundsAux_spec ord hR hx hx p.coeffs (acc1 := 0) (acc2 := 0) ord.nonneg_zero ord.nonneg_zero
    (by rw [ord.abs_zero]; exact ord.le_refl 0)
    (by
      have h0 : (0 : K) - 0 = 0 := by ring1
      rw [h0, ord.abs_zero, zero_mul]; exact ord.le_refl 0)).1

theorem polyBounds_lipschitz (ord : ArchimedeanOrderedField K) (p : DensePolynomial K)
    {R x y : K} (hx : ord.Le (ord.abs x) R) (hy : ord.Le (ord.abs y) R) :
    ord.Le (ord.abs (p.eval x - p.eval y)) ((ord.polyBounds p R).2 * ord.abs (x - y)) := by
  have hR : ord.Nonneg R := by
    have h0 : ord.Le 0 (ord.abs x) := by
      change ord.Nonneg (ord.abs x - 0)
      rw [show ord.abs x - 0 = ord.abs x by ring1]
      exact ord.abs_nonneg x
    have h := ord.le_trans h0 hx
    change ord.Nonneg (R - 0) at h
    rwa [show R - 0 = R by ring1] at h
  unfold polyBounds
  exact (hornerBoundsAux_spec ord hR hx hy p.coeffs (acc1 := 0) (acc2 := 0) ord.nonneg_zero ord.nonneg_zero
    (by rw [ord.abs_zero]; exact ord.le_refl 0)
    (by
      have h0 : (0 : K) - 0 = 0 := by ring1
      rw [h0, ord.abs_zero, zero_mul]; exact ord.le_refl 0)).2

end ArchimedeanOrderedField

/-! ## Section 3: Deterministic bisection and ordered monogenic extension `K[X]/(p)` -/

section MonogenicOrder

variable {K : Type*} [ExplicitField K]

private theorem two_pos_of_ord (ord : ArchimedeanOrderedField K) : ord.Pos (2 : K) := by
  have h2 : (2 : K) = 1 + 1 := by ring1
  rw [h2]; exact ord.pos_add ord.pos_one ord.pos_one

private theorem two_ne_zero_of_ord (ord : ArchimedeanOrderedField K) : (2 : K) ≠ 0 :=
  ord.pos_ne_zero (two_pos_of_ord ord)

private theorem eval_eq_const_of_deg0 [DecidableEq K]
    {q : DensePolynomial K} (hqNz : q.isZero = false) (hqDeg : q.natDegree = 0) :
    ∀ x : K, q.eval x = q.leadingCoeff := fun x => by
  have hLen : q.normalize.coeffs.length = 1 := by
    have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hqNz
    rw [hqDeg] at hC; exact hC.symm
  cases hCs : q.normalize.coeffs with
  | nil => rw [hCs] at hLen; cases hLen
  | cons hd tl =>
      cases tl with
      | cons _ _ => rw [hCs] at hLen; cases hLen
      | nil =>
          have hLc : q.leadingCoeff = hd := by
            unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
          rw [hLc, ← DensePolynomial.eval_normalize q]
          change q.normalize.coeffs.foldl (fun a b => a * x + b) 0 = hd
          rw [hCs]; change 0 * x + hd = hd; ring1

private theorem irred_no_root_of_deg_ge_two [DecidableEq K] (hK : CharZeroField K)
    {p : DensePolynomial K} (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p) (x : K) :
    p.eval x ≠ 0 := by
  intro hx0
  let lin : DensePolynomial K := ⟨[1, -x]⟩
  have h10 : decide ((1 : K) = 0) = false := by
    cases h : decide ((1 : K) = 0) with
    | false => rfl
    | true => exact False.elim (one_ne_zero_of_charZero hK (of_decide_eq_true h))
  have hLinNorm : lin.normalize = lin := by
    unfold DensePolynomial.normalize lin; dsimp only
    change (⟨match decide ((1 : K) = 0) with
      | true => List.dropWhile (fun y => decide (y = 0)) [-x]
      | false => [1, -x]⟩ : DensePolynomial K) = _
    rw [h10]
  have hLinNz : lin.isZero = false := by
    unfold DensePolynomial.isZero; rw [hLinNorm]; rfl
  have hLinDeg : lin.natDegree = 1 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hLinNorm]; rfl
  have hLinEval : ∀ t : K, lin.eval t = t - x := fun t => by
    change (0 * t + 1) * t + (-x) = t - x; ring1
  let dm := DensePolynomial.divMod p lin
  have hRemCnt : dm.remainder.degreeCount < lin.degreeCount :=
    DensePolynomial.divMod_remainder_degreeCount_lt p lin hLinNz
  have hLinCnt : lin.degreeCount = 2 := by
    rw [← DensePolynomial.natDegree_add_one_eq_degreeCount hLinNz, hLinDeg]
  have hRemEval : ∀ t : K, dm.remainder.eval t = 0 := by
    have hRemConst : ∀ t : K, dm.remainder.eval t = dm.remainder.eval x := by
      cases hRemZ : dm.remainder.isZero with
      | true =>
          intro t
          rw [DensePolynomial.eval_eq_zero_of_isZero hRemZ t,
            DensePolynomial.eval_eq_zero_of_isZero hRemZ x]
      | false =>
          have hDeg0 : dm.remainder.natDegree = 0 := by
            have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hRemZ
            omega0
          intro t
          rw [eval_eq_const_of_deg0 hRemZ hDeg0 t, eval_eq_const_of_deg0 hRemZ hDeg0 x]
    have hAtX : dm.remainder.eval x = 0 := by
      have hEq := DensePolynomial.divMod_eval_equation p lin x
      rw [hx0, hLinEval x, sub_self, zero_mul, add_zero] at hEq
      exact hEq
    intro t; rw [hRemConst t, hAtX]
  have hDivEq : ∀ t : K, p.eval t = lin.eval t * dm.quotient.eval t := fun t => by
    have hEq := DensePolynomial.divMod_eval_equation p lin t
    rw [hRemEval t, zero_add] at hEq
    exact hEq.symm
  have hQuotNz : dm.quotient.isZero = false := by
    cases hQ : dm.quotient.isZero with
    | false => rfl
    | true =>
        exfalso
        have hEv0 : ∀ t : K, p.eval t = (0 : DensePolynomial K).eval t := fun t => by
          rw [hDivEq t, DensePolynomial.eval_eq_zero_of_isZero hQ t, mul_zero, DensePolynomial.eval_zero]
        have hN := charZero_normalize_eq_of_eval_eq hK hEv0
        unfold DensePolynomial.isZero at hpNz; rw [hN] at hpNz; exact Bool.noConfusion hpNz
  cases hpIrred lin dm.quotient hLinNz hQuotNz hDivEq with
  | inl h0 => omega0
  | inr hq0 =>
      have hNormP := charZero_normalize_eq_of_eval_eq hK (p := p) (q := lin * dm.quotient) fun t =>
        (hDivEq t).trans (DensePolynomial.eval_mul _ _ t).symm
      have hSum : lin.natDegree + dm.quotient.natDegree = p.natDegree := by
        rw [← charZero_natDegree_mul hLinNz hQuotNz,
          ← DensePolynomial.natDegree_normalize (lin * dm.quotient),
          ← hNormP, DensePolynomial.natDegree_normalize]
      omega0

/-- One step of deterministic midpoint bisection for `p` on `[a, b]`. -/
private def bisectStep (ord : ArchimedeanOrderedField K) (p : DensePolynomial K)
    (ab : K × K) : K × K :=
  let m := (ab.1 + ab.2) * (2 : K)⁻¹
  @ite (K × K) (ord.Pos (p.eval ab.1 * p.eval m)) (ord.decPos _) (m, ab.2) (ab.1, m)

/-- `n`-th bisection bracket `(a_n, b_n)` starting from `(l, u)`. -/
private def bisect (ord : ArchimedeanOrderedField K) (p : DensePolynomial K)
    (l u : K) : Nat → K × K
  | 0 => (l, u)
  | n + 1 => bisectStep ord p (bisect ord p l u n)

private theorem bisectStep_invariants [DecidableEq K] (ord : ArchimedeanOrderedField K)
    {p : DensePolynomial K} (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    {a b : K} (hab : ord.Pos (b - a))
    (hSign : ord.Pos (-(p.eval a * p.eval b))) :
    let ab' := bisectStep ord p (a, b)
    ord.Le a ab'.1 ∧ ord.Le ab'.2 b ∧
    ab'.2 - ab'.1 = (b - a) * (2 : K)⁻¹ ∧
    ord.Pos (ab'.2 - ab'.1) ∧
    ord.Pos (-(p.eval ab'.1 * p.eval ab'.2)) := by
  have h2Pos : ord.Pos (2 : K) := two_pos_of_ord ord
  have h2InvPos : ord.Pos (2 : K)⁻¹ := ord.pos_inv h2Pos
  have h2Cancel : (2 : K) * (2 : K)⁻¹ = 1 := ExplicitField.mul_inv_cancel 2 (two_ne_zero_of_ord ord)
  let m := (a + b) * (2 : K)⁻¹
  have hmSubA : m - a = (b - a) * (2 : K)⁻¹ := by
    calc m - a = (a + b) * (2 : K)⁻¹ - a * ((2 : K) * (2 : K)⁻¹) := by rw [h2Cancel, mul_one]
      _ = (b - a) * (2 : K)⁻¹ := by ring1
  have hbSubM : b - m = (b - a) * (2 : K)⁻¹ := by
    calc b - m = b * ((2 : K) * (2 : K)⁻¹) - (a + b) * (2 : K)⁻¹ := by rw [h2Cancel, mul_one]
      _ = (b - a) * (2 : K)⁻¹ := by ring1
  have hHalfPos : ord.Pos ((b - a) * (2 : K)⁻¹) := ord.pos_mul hab h2InvPos
  have hPmNz : p.eval m ≠ 0 := irred_no_root_of_deg_ge_two ord.charZero hpNz hpDeg hpIrred m
  have hPaNz : p.eval a ≠ 0 := irred_no_root_of_deg_ge_two ord.charZero hpNz hpDeg hpIrred a
  unfold bisectStep
  dsimp only
  cases hDec : ord.decPos (p.eval a * p.eval m) with
  | isTrue hSame =>
      change ord.Le a m ∧ ord.Le b b ∧ b - m = (b - a) * (2 : K)⁻¹ ∧
        ord.Pos (b - m) ∧ ord.Pos (-(p.eval m * p.eval b))
      refine ⟨ord.le_of_lt (by change ord.Pos (m - a); rw [hmSubA]; exact hHalfPos),
        ord.le_refl b, hbSubM, by rw [hbSubM]; exact hHalfPos, ?_⟩
      -- `-(p(m) * p(b)) = (p(a) * p(m)) * (-(p(a) * p(b))) * ((p(a) * p(a))⁻¹)`!
      have hSqPos : ord.Pos (p.eval a * p.eval a) := ord.pos_sq hPaNz
      have hSqInvPos : ord.Pos (p.eval a * p.eval a)⁻¹ := ord.pos_inv hSqPos
      have hSqCancel : (p.eval a * p.eval a) * (p.eval a * p.eval a)⁻¹ = 1 :=
        ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hSqPos)
      have hProd : ord.Pos ((p.eval a * p.eval m) * (-(p.eval a * p.eval b)) * (p.eval a * p.eval a)⁻¹) :=
        ord.pos_mul (ord.pos_mul hSame hSign) hSqInvPos
      have hEq : (p.eval a * p.eval m) * (-(p.eval a * p.eval b)) * (p.eval a * p.eval a)⁻¹ =
          -(p.eval m * p.eval b) := by
        calc (p.eval a * p.eval m) * (-(p.eval a * p.eval b)) * (p.eval a * p.eval a)⁻¹
            = -(p.eval m * p.eval b) * ((p.eval a * p.eval a) * (p.eval a * p.eval a)⁻¹) := by ring1
          _ = -(p.eval m * p.eval b) * 1 := by rw [hSqCancel]
          _ = -(p.eval m * p.eval b) := by ring1
      rwa [hEq] at hProd
  | isFalse hNotSame =>
      change ord.Le a a ∧ ord.Le m b ∧ m - a = (b - a) * (2 : K)⁻¹ ∧
        ord.Pos (m - a) ∧ ord.Pos (-(p.eval a * p.eval m))
      refine ⟨ord.le_refl a,
        ord.le_of_lt (by change ord.Pos (b - m); rw [hbSubM]; exact hHalfPos),
        hmSubA, by rw [hmSubA]; exact hHalfPos, ?_⟩
      rcases ord.trichotomy (p.eval a * p.eval m) with h0 | hPos | hNeg
      · exfalso
        have hEq0 : p.eval m = 0 := by
          have hInv := ExplicitField.mul_inv_cancel (p.eval a) hPaNz
          calc p.eval m = ((p.eval a) * (p.eval a)⁻¹) * p.eval m := by rw [hInv, one_mul]
            _ = (p.eval a)⁻¹ * (p.eval a * p.eval m) := by ring1
            _ = (p.eval a)⁻¹ * 0 := by rw [h0]
            _ = 0 := mul_zero _
        exact hPmNz hEq0
      · exact False.elim (hNotSame hPos)
      · exact hNeg

private theorem bisect_invariants [DecidableEq K] (ord : ArchimedeanOrderedField K)
    {p : DensePolynomial K} (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    {l u : K} (hlu : ord.Pos (u - l))
    (hSign : ord.Pos (-(p.eval l * p.eval u))) :
    (n : Nat) →
      ord.Le l (bisect ord p l u n).1 ∧
      ord.Le (bisect ord p l u n).2 u ∧
      (bisect ord p l u n).2 - (bisect ord p l u n).1 = (u - l) * ((2 : K) ^ n)⁻¹ ∧
      ord.Pos ((bisect ord p l u n).2 - (bisect ord p l u n).1) ∧
      ord.Pos (-(p.eval (bisect ord p l u n).1 * p.eval (bisect ord p l u n).2))
  | 0 => by
      have h1 : ((2 : K) ^ 0)⁻¹ = 1 := by
        rw [pow_zero]
        have hInv := ExplicitField.mul_inv_cancel (1 : K) (ord.pos_ne_zero ord.pos_one)
        rwa [one_mul] at hInv
      exact ⟨ord.le_refl l, ord.le_refl u, by change u - l = (u - l) * ((2 : K) ^ 0)⁻¹; rw [h1, mul_one], hlu, hSign⟩
  | n + 1 => by
      obtain ⟨hL, hU, hW, hPos, hS⟩ := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign n
      obtain ⟨hL1, hU1, hW1, hPos1, hS1⟩ := bisectStep_invariants ord hpNz hpDeg hpIrred hPos hS
      refine ⟨ord.le_trans hL hL1, ord.le_trans hU1 hU, ?_, hPos1, hS1⟩
      change (bisectStep ord p (bisect ord p l u n)).2 - (bisectStep ord p (bisect ord p l u n)).1 =
        (u - l) * ((2 : K) ^ (n + 1))⁻¹
      rw [hW1, hW]
      have h2nPos : ord.Pos ((2 : K) ^ n) := ord.pos_pow (two_pos_of_ord ord) n
      have h2n1Pos : ord.Pos ((2 : K) ^ (n + 1)) := ord.pos_pow (two_pos_of_ord ord) (n + 1)
      have hInvMul : ((2 : K) ^ n)⁻¹ * (2 : K)⁻¹ = ((2 : K) ^ (n + 1))⁻¹ := by
        have hCancel1 : (2 : K) ^ n * ((2 : K) ^ n)⁻¹ = 1 :=
          ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero h2nPos)
        have hCancel2 : (2 : K) * (2 : K)⁻¹ = 1 :=
          ExplicitField.mul_inv_cancel _ (two_ne_zero_of_ord ord)
        have hCancel12 : (2 : K) ^ (n + 1) * ((2 : K) ^ (n + 1))⁻¹ = 1 :=
          ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero h2n1Pos)
        calc ((2 : K) ^ n)⁻¹ * (2 : K)⁻¹
            = ((2 : K) ^ (n + 1) * ((2 : K) ^ (n + 1))⁻¹) * (((2 : K) ^ n)⁻¹ * (2 : K)⁻¹) := by
                rw [hCancel12, one_mul]
          _ = (((2 : K) ^ n * ((2 : K) ^ n)⁻¹) * ((2 : K) * (2 : K)⁻¹)) * ((2 : K) ^ (n + 1))⁻¹ := by
                rw [pow_succ]; ring1
          _ = ((2 : K) ^ (n + 1))⁻¹ := by rw [hCancel1, hCancel2]; ring1
      rw [mul_assoc, hInvMul]

private theorem bisect_nested [DecidableEq K] (ord : ArchimedeanOrderedField K)
    {p : DensePolynomial K} (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    {l u : K} (hlu : ord.Pos (u - l))
    (hSign : ord.Pos (-(p.eval l * p.eval u)))
    {n m : Nat} (hnm : n ≤ m) :
    ord.Le (bisect ord p l u n).1 (bisect ord p l u m).1 ∧
    ord.Le (bisect ord p l u m).2 (bisect ord p l u n).2 := by
  have hGo : ∀ k : Nat,
      ord.Le (bisect ord p l u n).1 (bisect ord p l u (n + k)).1 ∧
      ord.Le (bisect ord p l u (n + k)).2 (bisect ord p l u n).2 := by
    intro k
    induction k with
    | zero => exact ⟨ord.le_refl _, ord.le_refl _⟩
    | succ k ih =>
        have hInv := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign (n + k)
        have hSt := bisectStep_invariants ord hpNz hpDeg hpIrred hInv.2.2.2.1 hInv.2.2.2.2
        exact ⟨ord.le_trans ih.1 hSt.1, ord.le_trans hSt.2.1 ih.2⟩
  have hEq : n + (m - n) = m := by omega0
  have hRes := hGo (m - n)
  rwa [hEq] at hRes

private theorem abs_le_abs_sub_of_neg_mul (ord : ArchimedeanOrderedField K) {x y : K}
    (h : ord.Pos (-(x * y))) : ord.Le (ord.abs x) (ord.abs (x - y)) := by
  rcases ord.trichotomy x with rfl | hxP | hxN
  · rw [zero_mul] at h
    have h0 : -(0 : K) = 0 := by ring1
    rw [h0] at h; exact False.elim (ord.not_pos_zero h)
  · rcases ord.trichotomy y with rfl | hyP | hyN
    · rw [mul_zero] at h
      have h0 : -(0 : K) = 0 := by ring1
      rw [h0] at h; exact False.elim (ord.not_pos_zero h)
    · exact False.elim (ord.not_pos_neg_of_pos (ord.pos_mul hxP hyP) h)
    · have hDiffPos : ord.Pos (x - y) := by
        have hEq : x - y = x + (-y) := by ring1
        rw [hEq]; exact ord.pos_add hxP hyN
      rw [ord.abs_of_pos hxP, ord.abs_of_pos hDiffPos]
      change ord.Nonneg ((x - y) - x)
      have hEq : (x - y) - x = -y := by ring1
      rw [hEq]; exact Or.inr hyN
  · rcases ord.trichotomy y with rfl | hyP | hyN
    · rw [mul_zero] at h
      have h0 : -(0 : K) = 0 := by ring1
      rw [h0] at h; exact False.elim (ord.not_pos_zero h)
    · have hDiffNeg : ord.Pos (-(x - y)) := by
        have hEq : -(x - y) = (-x) + y := by ring1
        rw [hEq]; exact ord.pos_add hxN hyP
      rw [ord.abs_of_not_pos (fun hp => ord.not_pos_neg_of_pos hp hxN),
        ord.abs_of_not_pos (fun hp => ord.not_pos_neg_of_pos hp hDiffNeg)]
      change ord.Nonneg (-(x - y) - (-x))
      have hEq : -(x - y) - (-x) = y := by ring1
      rw [hEq]; exact Or.inr hyP
    · have hPos : ord.Pos (x * y) := by
        have hEq : x * y = (-x) * (-y) := by ring1
        rw [hEq]; exact ord.pos_mul hxN hyN
      exact False.elim (ord.not_pos_neg_of_pos hPos h)

/-- Radius `R = 1 + |l| + |u|` bounding `|x| ≤ R` for every `x ∈ [l, u]`. -/
def bracketRadius (ord : ArchimedeanOrderedField K) (l u : K) : K :=
  1 + ord.abs l + ord.abs u

/-- The radius enclosing an ordered interval is nonnegative. -/
theorem bracketRadius_nonneg (ord : ArchimedeanOrderedField K) (l u : K) :
    ord.Nonneg (bracketRadius ord l u) :=
  ord.nonneg_add (ord.nonneg_add (Or.inr ord.pos_one) (ord.abs_nonneg l)) (ord.abs_nonneg u)

/-- The absolute value of every point in the interval is bounded by its bracket radius. -/
theorem abs_le_bracketRadius (ord : ArchimedeanOrderedField K) {l u x : K}
    (hl : ord.Le l x) (hu : ord.Le x u) :
    ord.Le (ord.abs x) (bracketRadius ord l u) := by
  have h1 : ord.Le x (bracketRadius ord l u) := by
    have hU : ord.Le u (ord.abs u) := ord.le_abs u
    have hExtra : ord.Le (ord.abs u) (1 + ord.abs l + ord.abs u) := by
      change ord.Nonneg ((1 + ord.abs l + ord.abs u) - ord.abs u)
      have hEq : (1 + ord.abs l + ord.abs u) - ord.abs u = 1 + ord.abs l := by ring1
      rw [hEq]; exact ord.nonneg_add (Or.inr ord.pos_one) (ord.abs_nonneg l)
    exact ord.le_trans hu (ord.le_trans hU hExtra)
  have h2 : ord.Le (-x) (bracketRadius ord l u) := by
    have hNegLe : ord.Le (-x) (-l) := ord.neg_le_neg hl
    have hL : ord.Le (-l) (ord.abs l) := ord.neg_le_abs l
    have hExtra : ord.Le (ord.abs l) (1 + ord.abs l + ord.abs u) := by
      change ord.Nonneg ((1 + ord.abs l + ord.abs u) - ord.abs l)
      have hEq : (1 + ord.abs l + ord.abs u) - ord.abs l = 1 + ord.abs u := by ring1
      rw [hEq]; exact ord.nonneg_add (Or.inr ord.pos_one) (ord.abs_nonneg u)
    exact ord.le_trans hNegLe (ord.le_trans hL hExtra)
  exact ord.abs_le_of_bounds h1 h2

/-- Normalized Bézout witnesses `s * p + t * g = 1` for nonzero `g` with `deg g < deg p`. -/
private def coprimeWitness [DecidableEq K] (hK : CharZeroField K)
    {p g : DensePolynomial K} (hpNz : p.isZero = false) (hpIrred : PolyIrreducible p)
    (hgNz : g.isZero = false) (hgLt : g.natDegree < p.natDegree) :
    { st : DensePolynomial K × DensePolynomial K //
        ∀ x : K, st.1.eval x * p.eval x + st.2.eval x * g.eval x = 1 } :=
  let bz := extendedGCD p g
  have hGcdNz : bz.gcd.isZero = false := bz.nonzero (Or.inl hpNz)
  have hGcdDeg0 : bz.gcd.natDegree = 0 := by
    have hPFNz : bz.pFactor.isZero = false := by
      cases h : bz.pFactor.isZero with
      | false => rfl
      | true =>
          exfalso
          have hEv0 : ∀ t : K, p.eval t = (0 : DensePolynomial K).eval t := fun t => by
            rw [bz.pIdentity t, DensePolynomial.eval_eq_zero_of_isZero h t, mul_zero,
              DensePolynomial.eval_zero]
          have hN := charZero_normalize_eq_of_eval_eq hK hEv0
          unfold DensePolynomial.isZero at hpNz; rw [hN] at hpNz; exact Bool.noConfusion hpNz
    cases hpIrred bz.gcd bz.pFactor hGcdNz hPFNz bz.pIdentity with
    | inl h0 => exact h0
    | inr hPF0 =>
        exfalso
        have hNormP := charZero_normalize_eq_of_eval_eq hK (p := p) (q := bz.gcd * bz.pFactor) fun t =>
          (bz.pIdentity t).trans (DensePolynomial.eval_mul _ _ t).symm
        have hSum : bz.gcd.natDegree + bz.pFactor.natDegree = p.natDegree := by
          rw [← charZero_natDegree_mul hGcdNz hPFNz,
            ← DensePolynomial.natDegree_normalize (bz.gcd * bz.pFactor),
            ← hNormP, DensePolynomial.natDegree_normalize]
        have hLeG := bz.degreeLeRight hgNz
        omega0
  let c : K := bz.gcd.leadingCoeff
  have hcNz : c ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hGcdNz
  have hGcdEv : ∀ x : K, bz.gcd.eval x = c := eval_eq_const_of_deg0 hGcdNz hGcdDeg0
  ⟨(DensePolynomial.scale c⁻¹ bz.left, DensePolynomial.scale c⁻¹ bz.right), fun x => by
    rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale]
    have hId := bz.identity x
    rw [hGcdEv x] at hId
    have hCancel : c⁻¹ * c = 1 := (mul_comm c⁻¹ c).trans (ExplicitField.mul_inv_cancel c hcNz)
    calc c⁻¹ * bz.left.eval x * p.eval x + c⁻¹ * bz.right.eval x * g.eval x
        = c⁻¹ * (bz.left.eval x * p.eval x + bz.right.eval x * g.eval x) := by ring1
      _ = c⁻¹ * c := by rw [← hId]
      _ = 1 := hCancel⟩

/-- Computable stabilization index `N` for a nonzero polynomial `g` (`deg g < deg p`):
for all `n ≥ N`, `g(a_n)` has a strict lower bound `> 1 / (2 * Bt1)` and constant strict sign
matching `g(a_N)`. -/
private def stableStep [DecidableEq K] (ord : ArchimedeanOrderedField K)
    {p : DensePolynomial K} (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    {l u : K} (hlu : ord.Pos (u - l))
    (hSign : ord.Pos (-(p.eval l * p.eval u)))
    (g : DensePolynomial K) (hgNz : g.isZero = false) (hgLt : g.natDegree < p.natDegree) :
    { N : Nat //
      (∀ n : Nat, N ≤ n →
        ord.Pos (ord.abs (g.eval (bisect ord p l u n).1) -
          (2 * ((ord.polyBounds (coprimeWitness ord.charZero hpNz hpIrred hgNz hgLt).val.2
            (bracketRadius ord l u)).1 + 1))⁻¹)) ∧
      (∀ n : Nat, N ≤ n →
        (ord.Pos (g.eval (bisect ord p l u N).1) → ord.Pos (g.eval (bisect ord p l u n).1)) ∧
        (ord.Pos (-(g.eval (bisect ord p l u N).1)) → ord.Pos (-(g.eval (bisect ord p l u n).1)))) } :=
  let R := bracketRadius ord l u
  let hR := bracketRadius_nonneg ord l u
  let cw := coprimeWitness ord.charZero hpNz hpIrred hgNz hgLt
  let s := cw.val.1
  let t := cw.val.2
  let Bs := (ord.polyBounds s R).1
  let Bt := (ord.polyBounds t R).1
  let Lp := (ord.polyBounds p R).2
  let Lg := (ord.polyBounds g R).2
  let Bt1 := Bt + 1
  let M : K := (u - l) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1)
  let Nres := ord.powTwoGt M
  let N := Nres.val
  have hBs : ord.Nonneg Bs := (ord.polyBounds_nonneg s hR).1
  have hBt : ord.Nonneg Bt := (ord.polyBounds_nonneg t hR).1
  have hLp : ord.Nonneg Lp := (ord.polyBounds_nonneg p hR).2
  have hLg : ord.Nonneg Lg := (ord.polyBounds_nonneg g hR).2
  have hBt1Pos : ord.Pos Bt1 := by
    have hEq : Bt1 = 1 + Bt := by dsimp only [Bt1]; ring1
    rw [hEq]; exact ord.pos_add_nonneg ord.pos_one hBt
  have h2Pos : ord.Pos (2 : K) := two_pos_of_ord ord
  have h2Bt1Pos : ord.Pos (2 * Bt1) := ord.pos_mul h2Pos hBt1Pos
  have hStepBound : ∀ n : Nat, N ≤ n →
      let an := (bisect ord p l u n).1
      let bn := (bisect ord p l u n).2
      ord.Pos ((2 * Bt1)⁻¹ - Lg * (bn - an)) ∧
      ord.Pos (ord.abs (g.eval an) - (2 * Bt1)⁻¹) := fun n hn => by
    have hInv := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign n
    let an := (bisect ord p l u n).1
    let bn := (bisect ord p l u n).2
    have hAnLeBn : ord.Le an bn := ord.le_of_lt hInv.2.2.2.1
    have hAnR : ord.Le (ord.abs an) R :=
      abs_le_bracketRadius ord hInv.1 (ord.le_trans hAnLeBn hInv.2.1)
    have hBnR : ord.Le (ord.abs bn) R :=
      abs_le_bracketRadius ord (ord.le_trans hInv.1 hAnLeBn) hInv.2.1
    -- `2 ^ N ≤ 2 ^ n` so `M < 2 ^ n`, hence `(bn - an) * (2*Bs*Lp + 2*Bt1*Lg + 1) < 1`:
    have h2NLe : ord.Le ((2 : K) ^ N) ((2 : K) ^ n) := by
      have hPowLe : 2 ^ N ≤ 2 ^ n := by
        have hSub : N + (n - N) = n := by omega0
        rw [← hSub, Nat.pow_add]
        have hP : 1 ≤ 2 ^ (n - N) := ArchimedeanOrderedField.nat_two_pow_pos (n - N)
        calc 2 ^ N = 2 ^ N * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ N * 2 ^ (n - N) := Nat.mul_le_mul_left (2 ^ N) hP
      have hCast := ord.le_natCast_of_le hPowLe
      rwa [ArchimedeanOrderedField.natCast_two_pow, ArchimedeanOrderedField.natCast_two_pow] at hCast
    have hMGt : ord.Pos ((2 : K) ^ n - M) := ord.lt_of_lt_of_le Nres.property h2NLe
    have h2nPos : ord.Pos ((2 : K) ^ n) := ord.pos_pow h2Pos n
    have h2nInvPos : ord.Pos ((2 : K) ^ n)⁻¹ := ord.pos_inv h2nPos
    have h2nCancel : (2 : K) ^ n * ((2 : K) ^ n)⁻¹ = 1 :=
      ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero h2nPos)
    have hSmall : ord.Pos (1 - (bn - an) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1)) := by
      have hP := ord.pos_mul hMGt h2nInvPos
      have hEq : ((2 : K) ^ n - M) * ((2 : K) ^ n)⁻¹ =
          1 - (bn - an) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1) := by
        rw [hInv.2.2.1]; dsimp only [M]
        calc ((2 : K) ^ n - (u - l) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1)) * ((2 : K) ^ n)⁻¹
            = (2 : K) ^ n * ((2 : K) ^ n)⁻¹ -
                ((u - l) * ((2 : K) ^ n)⁻¹) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1) := by ring1
          _ = 1 - ((u - l) * ((2 : K) ^ n)⁻¹) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1) := by rw [h2nCancel]
      rwa [hEq] at hP
    have hWPos : ord.Pos (bn - an) := hInv.2.2.2.1
    have hWNonneg : ord.Nonneg (bn - an) := Or.inr hWPos
    -- Bound 1: `2 * Bt1 * Lg * (bn - an) < 1`, hence `Lg * (bn - an) < (2 * Bt1)⁻¹`:
    have h2Bt1LgLt1 : ord.Pos (1 - 2 * Bt1 * Lg * (bn - an)) := by
      have hExtra : ord.Nonneg ((bn - an) * (2 * Bs * Lp + 1)) :=
        ord.nonneg_mul hWNonneg (ord.nonneg_add (ord.nonneg_mul (ord.nonneg_mul (Or.inr h2Pos) hBs) hLp)
          (Or.inr ord.pos_one))
      have hEq : 1 - 2 * Bt1 * Lg * (bn - an) =
          (1 - (bn - an) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1)) + (bn - an) * (2 * Bs * Lp + 1) := by ring1
      rw [hEq]; exact ord.pos_add_nonneg hSmall hExtra
    have hLipSmall : ord.Pos ((2 * Bt1)⁻¹ - Lg * (bn - an)) := by
      have hP := ord.pos_mul h2Bt1LgLt1 (ord.pos_inv h2Bt1Pos)
      have hCancel : (2 * Bt1) * (2 * Bt1)⁻¹ = 1 :=
        ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero h2Bt1Pos)
      have hEq : (1 - 2 * Bt1 * Lg * (bn - an)) * (2 * Bt1)⁻¹ = (2 * Bt1)⁻¹ - Lg * (bn - an) := by
        calc (1 - 2 * Bt1 * Lg * (bn - an)) * (2 * Bt1)⁻¹
            = (2 * Bt1)⁻¹ - ((2 * Bt1) * (2 * Bt1)⁻¹) * (Lg * (bn - an)) := by ring1
          _ = (2 * Bt1)⁻¹ - 1 * (Lg * (bn - an)) := by rw [hCancel]
          _ = (2 * Bt1)⁻¹ - Lg * (bn - an) := by ring1
      rwa [hEq] at hP
    -- Bound 2: `2 * Bs * Lp * (bn - an) < 1`, hence `|s(an)*p(an)| < 1/2`, hence `|g(an)| > (2*Bt1)⁻¹`:
    have h2BsLpLt1 : ord.Pos (1 - 2 * Bs * Lp * (bn - an)) := by
      have hExtra : ord.Nonneg ((bn - an) * (2 * Bt1 * Lg + 1)) :=
        ord.nonneg_mul hWNonneg (ord.nonneg_add (ord.nonneg_mul (Or.inr h2Bt1Pos) hLg) (Or.inr ord.pos_one))
      have hEq : 1 - 2 * Bs * Lp * (bn - an) =
          (1 - (bn - an) * (2 * Bs * Lp + 2 * Bt1 * Lg + 1)) + (bn - an) * (2 * Bt1 * Lg + 1) := by ring1
      rw [hEq]; exact ord.pos_add_nonneg hSmall hExtra
    have hPaLe : ord.Le (ord.abs (p.eval an)) (Lp * (bn - an)) := by
      have h1 := abs_le_abs_sub_of_neg_mul ord hInv.2.2.2.2
      have h2 := ord.polyBounds_lipschitz p hAnR hBnR
      have hAbsW : ord.abs (an - bn) = bn - an := by
        rw [ord.abs_sub_comm, ord.abs_of_pos hWPos]
      rw [hAbsW] at h2
      exact ord.le_trans h1 h2
    have hSaPaLe : ord.Le (ord.abs (s.eval an * p.eval an)) (Bs * Lp * (bn - an)) := by
      rw [ord.abs_mul]
      have hSLe := ord.polyBounds_eval s hAnR
      have hM := ord.le_trans (ord.mul_le_mul_of_nonneg_right hSLe (ord.abs_nonneg _))
        (ord.mul_le_mul_of_nonneg_left hBs hPaLe)
      have hEq : Bs * (Lp * (bn - an)) = Bs * Lp * (bn - an) := by ring1
      rwa [hEq] at hM
    -- `1 = |s(an)*p(an) + t(an)*g(an)| ≤ |s(an)*p(an)| + |t(an)|*|g(an)| ≤ Bs*Lp*(bn-an) + Bt1*|g(an)|`:
    have hOneLe : ord.Le 1 (Bs * Lp * (bn - an) + Bt1 * ord.abs (g.eval an)) := by
      have hId : (1 : K) = s.eval an * p.eval an + t.eval an * g.eval an := (cw.property an).symm
      have hAbs1 : ord.abs (1 : K) = 1 := ord.abs_of_pos ord.pos_one
      have hTri : ord.Le 1 (ord.abs (s.eval an * p.eval an) + ord.abs (t.eval an * g.eval an)) := by
        rw [← hAbs1, hId]; exact ord.abs_add_le _ _
      have hTLe : ord.Le (ord.abs (t.eval an)) Bt1 := by
        apply ord.le_trans (ord.polyBounds_eval t hAnR)
        change ord.Nonneg ((Bt + 1) - Bt)
        have hEq : (Bt + 1) - Bt = 1 := by ring1
        rw [hEq]; exact Or.inr ord.pos_one
      have hTgLe : ord.Le (ord.abs (t.eval an * g.eval an)) (Bt1 * ord.abs (g.eval an)) := by
        rw [ord.abs_mul]
        exact ord.mul_le_mul_of_nonneg_right hTLe (ord.abs_nonneg _)
      exact ord.le_trans hTri (ord.add_le_add hSaPaLe hTgLe)
    -- Double `hOneLe` and combine with `h2BsLpLt1`: `2 * Bt1 * |g(an)| > 1`:
    have h2TgGt1 : ord.Pos (2 * Bt1 * ord.abs (g.eval an) - 1) := by
      have hDbl := ord.mul_le_mul_of_nonneg_left (Or.inr h2Pos) hOneLe
      -- `2 ≤ 2*Bs*Lp*(bn-an) + 2*Bt1*|g(an)|`, and `1 - 2*Bs*Lp*(bn-an) > 0`:
      have hEq : 2 * Bt1 * ord.abs (g.eval an) - 1 =
          (1 - 2 * Bs * Lp * (bn - an)) +
            (2 * (Bs * Lp * (bn - an) + Bt1 * ord.abs (g.eval an)) - 2 * 1) := by ring1
      rw [hEq]
      exact ord.pos_add_nonneg h2BsLpLt1 hDbl
    have hGLower : ord.Pos (ord.abs (g.eval an) - (2 * Bt1)⁻¹) := by
      have hP := ord.pos_mul h2TgGt1 (ord.pos_inv h2Bt1Pos)
      have hCancel : (2 * Bt1) * (2 * Bt1)⁻¹ = 1 :=
        ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero h2Bt1Pos)
      have hEq : (2 * Bt1 * ord.abs (g.eval an) - 1) * (2 * Bt1)⁻¹ =
          ord.abs (g.eval an) - (2 * Bt1)⁻¹ := by
        calc (2 * Bt1 * ord.abs (g.eval an) - 1) * (2 * Bt1)⁻¹
            = ((2 * Bt1) * (2 * Bt1)⁻¹) * ord.abs (g.eval an) - (2 * Bt1)⁻¹ := by ring1
          _ = 1 * ord.abs (g.eval an) - (2 * Bt1)⁻¹ := by rw [hCancel]
          _ = ord.abs (g.eval an) - (2 * Bt1)⁻¹ := by ring1
      rwa [hEq] at hP
    exact ⟨hLipSmall, hGLower⟩
  ⟨N, fun n hn => (hStepBound n hn).2, fun n hn => by
    have hInvN := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign N
    have hInvM := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign n
    have hNest := bisect_nested ord hpNz hpDeg hpIrred hlu hSign hn
    let aN := (bisect ord p l u N).1
    let bN := (bisect ord p l u N).2
    let an := (bisect ord p l u n).1
    have hANR : ord.Le (ord.abs aN) R :=
      abs_le_bracketRadius ord hInvN.1 (ord.le_trans (ord.le_of_lt hInvN.2.2.2.1) hInvN.2.1)
    have hAnR : ord.Le (ord.abs an) R :=
      abs_le_bracketRadius ord hInvM.1 (ord.le_trans (ord.le_of_lt hInvM.2.2.2.1) hInvM.2.1)
    -- `aN ≤ an ≤ bn ≤ bN`, so `|an - aN| = an - aN ≤ bN - aN`:
    have hAnLeBN : ord.Le an bN :=
      ord.le_trans (ord.le_of_lt hInvM.2.2.2.1) hNest.2
    have hDistLe : ord.Le (ord.abs (an - aN)) (bN - aN) := by
      have hNonneg : ord.Nonneg (an - aN) := hNest.1
      have hAbsEq : ord.abs (an - aN) = an - aN := by
        rcases hNonneg with h0 | hP
        · rw [h0, ord.abs_zero]
        · exact ord.abs_of_pos hP
      rw [hAbsEq]
      change ord.Nonneg ((bN - aN) - (an - aN))
      have hEq : (bN - aN) - (an - aN) = bN - an := by ring1
      rw [hEq]; exact hAnLeBN
    have hDiffLe : ord.Le (ord.abs (g.eval an - g.eval aN)) (Lg * (bN - aN)) :=
      ord.le_trans (ord.polyBounds_lipschitz g hAnR hANR)
        (ord.mul_le_mul_of_nonneg_left hLg hDistLe)
    have hNBd := hStepBound N (Nat.le_refl N)
    -- `|g(an) - g(aN)| ≤ Lg*(bN - aN) < (2*Bt1)⁻¹ < |g(aN)|`:
    have hDiffLt : ord.Lt (ord.abs (g.eval an - g.eval aN)) (ord.abs (g.eval aN)) :=
      ord.lt_of_le_of_lt hDiffLe (ord.lt_trans hNBd.1 hNBd.2)
    constructor
    · intro hPosN
      have hEq : g.eval an = g.eval aN - (g.eval aN - g.eval an) := by ring1
      rw [hEq]
      have hSubLe : ord.Le (g.eval aN - g.eval an) (ord.abs (g.eval an - g.eval aN)) := by
        rw [ord.abs_sub_comm]; exact ord.le_abs _
      have hAbsN : ord.abs (g.eval aN) = g.eval aN := ord.abs_of_pos hPosN
      rw [hAbsN] at hDiffLt
      exact ord.lt_of_le_of_lt hSubLe hDiffLt
    · intro hNegN
      have hEq : -(g.eval an) = -(g.eval aN) - (g.eval an - g.eval aN) := by ring1
      rw [hEq]
      have hSubLe : ord.Le (g.eval an - g.eval aN) (ord.abs (g.eval an - g.eval aN)) := ord.le_abs _
      have hAbsN : ord.abs (g.eval aN) = -(g.eval aN) :=
        ord.abs_of_not_pos (fun hp => ord.not_pos_neg_of_pos hp hNegN)
      rw [hAbsN] at hDiffLt
      exact ord.lt_of_le_of_lt hSubLe hDiffLt⟩

private theorem list_dropWhile_length_le {α : Type*} (pred : α → Bool) :
    (l : List α) → (l.dropWhile pred).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: as => by
      unfold List.dropWhile
      cases pred a with
      | true => exact Nat.le_trans (list_dropWhile_length_le pred as) (Nat.le_succ _)
      | false => exact Nat.le_refl _

/-- Nonzero elements of `K[X]/(p)` have nonzero representing polynomial `polyOfVec x.val`
with `natDegree < p.natDegree`. -/
private theorem monogenic_rep_props [DecidableEq K] (hK : CharZeroField K)
    {p : DensePolynomial K} (hpNz : p.isZero = false)
    (hpDeg : 1 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    {x : AlgElem (monogenicFieldExt hK p hpNz hpDeg hpIrred).toFinAlgebra} (hx : x ≠ 0) :
    (polyOfVec x.val).isZero = false ∧ (polyOfVec x.val).natDegree < p.natDegree := by
  have hNz : (polyOfVec x.val).isZero = false := by
    cases h : (polyOfVec x.val).isZero with
    | false => rfl
    | true =>
        exfalso; apply hx
        have hEq := monogenic_eq_evalPolyAlg hK p hpNz hpDeg hpIrred x
        rw [← hEq, ← evalPolyAlg_normalize]
        have hNil : (polyOfVec x.val).normalize.coeffs = [] := by
          unfold DensePolynomial.isZero at h
          cases hCs : (polyOfVec x.val).normalize.coeffs with
          | nil => rfl
          | cons _ _ => rw [hCs] at h; exact Bool.noConfusion h
        have hN : (polyOfVec x.val).normalize = 0 := DensePolynomial.ext hNil
        rw [hN]; exact evalPolyAlg_zero _
  have hDegLt : (polyOfVec x.val).natDegree < p.natDegree := by
    have hCnt : (polyOfVec x.val).degreeCount ≤ p.natDegree := by
      unfold polyOfVec DensePolynomial.degreeCount DensePolynomial.normalize
      exact Nat.le_trans (list_dropWhile_length_le _ _)
        (by
          change (List.ofFn (fun i : Fin p.natDegree =>
            x.val ⟨p.natDegree - 1 - i.val, by omega0⟩)).length ≤ p.natDegree
          rw [length_ofFn])
    have hEq := DensePolynomial.natDegree_add_one_eq_degreeCount hNz
    omega0
  exact ⟨hNz, hDegLt⟩

/-- **Archimedean Ordered Monogenic Extension**:
Given an `ArchimedeanOrderedField K`, an irreducible `p ∈ K[X]` of degree `≥ 2`, and a strict
sign-change bracket `l < u` (`p(l) * p(u) < 0`), constructs an executable `ArchimedeanOrderedField`
on `K[X]/(p)` in which the canonical generator `α = X mod p` satisfies `l < α < u`. -/
def archimedeanOrderedMonogenic [DecidableEq K] (ord : ArchimedeanOrderedField K)
    (p : DensePolynomial K) (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    (l u : K) (hlu : ord.Pos (u - l)) (hSign : ord.Pos (-(p.eval l * p.eval u))) :
    ArchimedeanOrderedField
      (AlgElem (monogenicFieldExt ord.charZero p hpNz (Nat.le_trans (by decide) hpDeg) hpIrred).toFinAlgebra) :=
  let hpDeg1 : 1 ≤ p.natDegree := Nat.le_trans (by decide) hpDeg
  let E := monogenicFieldExt ord.charZero p hpNz hpDeg1 hpIrred
  let R := bracketRadius ord l u
  let hR := bracketRadius_nonneg ord l u
  let PosE (x : AlgElem E.toFinAlgebra) : Prop :=
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ord.Pos ((polyOfVec x.val).eval (bisect ord p l u n).1)
  have hEvalAdd : ∀ (x y : AlgElem E.toFinAlgebra) (t : K),
      (polyOfVec (x + y).val).eval t = (polyOfVec x.val).eval t + (polyOfVec y.val).eval t := fun x y t => by
    unfold polyOfVec
    rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← Purelib.Algebra.FiniteSum.Fin.sumFin_add]
    apply sumFin_congr; intro i
    rw [AlgElem.add_val, vecAdd_apply]; ring1
  have hEvalZero : ∀ t : K, (polyOfVec (0 : AlgElem E.toFinAlgebra).val).eval t = 0 := fun t => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have hZ : ∀ i : Fin p.natDegree, (0 : AlgElem E.toFinAlgebra).val i * t ^ i.val = 0 := fun i => by
      rw [AlgElem.zero_val, vecZero_apply, zero_mul]
    rw [sumFin_congr hZ]
    have hSum0 : ∀ m : Nat, sumFin (fun _ : Fin m => (0 : K)) = 0 := by
      intro m; induction m with | zero => rfl | succ k ih => rw [sumFin_succ, ih, add_zero]
    exact hSum0 p.natDegree
  have hEvalNeg : ∀ (x : AlgElem E.toFinAlgebra) (t : K),
      (polyOfVec (-x).val).eval t = -((polyOfVec x.val).eval t) := fun x t => by
    have h0 : (polyOfVec (x + (-x)).val).eval t = 0 := by rw [add_neg_cancel, hEvalZero]
    rw [hEvalAdd] at h0
    calc (polyOfVec (-x).val).eval t
        = ((polyOfVec x.val).eval t + (polyOfVec (-x).val).eval t) - (polyOfVec x.val).eval t := by ring1
      _ = 0 - (polyOfVec x.val).eval t := by rw [h0]
      _ = -((polyOfVec x.val).eval t) := by ring1
  have hEvalScalar : ∀ (c t : K),
      (polyOfVec (AlgElem.scalar (A := E.toFinAlgebra) c).val).eval t = c := fun c t => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have hTerm : ∀ i : Fin p.natDegree,
        (AlgElem.scalar (A := E.toFinAlgebra) c).val i * t ^ i.val =
          if i = ⟨0, hpDeg1⟩ then c else 0 := fun i => by
      have hScVal : (AlgElem.scalar (A := E.toFinAlgebra) c).val = vecSmul c (unitVec ⟨0, hpDeg1⟩) := by
        change vecSmul c E.one = _; rw [monogenicFieldExt_one]
      rw [hScVal, vecSmul_apply, unitVec_apply]
      by_cases hi : i = ⟨0, hpDeg1⟩
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; change c * 1 * t ^ 0 = c; rw [pow_zero]; ring1
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
    rw [sumFin_congr hTerm, sumFin_ite_eq ⟨0, hpDeg1⟩ (fun _ => c)]
  have hEvalOne : ∀ t : K, (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval t = 1 := fun t => by
    rw [← AlgElem.scalar_one]; exact hEvalScalar 1 t
  have hEvalNatCast : ∀ (n : Nat) (t : K),
      (polyOfVec ((n : Nat) : AlgElem E.toFinAlgebra).val).eval t = (n : K) := fun n t => by
    induction n with
    | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact hEvalZero t
    | succ k ih =>
        rw [Nat.cast_succ, Nat.cast_succ, hEvalAdd, ih, hEvalOne]
  -- Core decision & trichotomy from `stableStep`:
  have hSignOfNz : ∀ (x : AlgElem E.toFinAlgebra) (hx : x ≠ 0),
      let rep := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred hx
      let st := stableStep ord hpNz hpDeg hpIrred hlu hSign (polyOfVec x.val) rep.1 rep.2
      (ord.Pos ((polyOfVec x.val).eval (bisect ord p l u st.val).1) → PosE x) ∧
      (¬ ord.Pos ((polyOfVec x.val).eval (bisect ord p l u st.val).1) → PosE (-x)) := fun x hx => by
    let rep := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred hx
    let st := stableStep ord hpNz hpDeg hpIrred hlu hSign (polyOfVec x.val) rep.1 rep.2
    let aN := (bisect ord p l u st.val).1
    constructor
    · intro hPos
      exact ⟨st.val, fun n hn => (st.property.2 n hn).1 hPos⟩
    · intro hNotPos
      have hNeg : ord.Pos (-((polyOfVec x.val).eval aN)) := by
        rcases ord.trichotomy ((polyOfVec x.val).eval aN) with h0 | hP | hN
        · exfalso
          have hLow := st.property.1 st.val (Nat.le_refl _)
          rw [h0, ord.abs_zero] at hLow
          have h2Pos := two_pos_of_ord ord
          let tPoly := (coprimeWitness ord.charZero hpNz hpIrred rep.1 rep.2).val.2
          have hBt := (ord.polyBounds_nonneg tPoly hR).1
          have hBt1Pos : ord.Pos ((ord.polyBounds tPoly R).1 + 1) := by
            have hEq : (ord.polyBounds tPoly R).1 + 1 = 1 + (ord.polyBounds tPoly R).1 := by ring1
            rw [hEq]; exact ord.pos_add_nonneg ord.pos_one hBt
          have hInvPos := ord.pos_inv (ord.pos_mul h2Pos hBt1Pos)
          have hEq : 0 - (2 * ((ord.polyBounds tPoly R).1 + 1))⁻¹ =
              -((2 * ((ord.polyBounds tPoly R).1 + 1))⁻¹) := by ring1
          rw [hEq] at hLow
          exact ord.not_pos_neg_of_pos hInvPos hLow
        · exact False.elim (hNotPos hP)
        · exact hN
      exact ⟨st.val, fun n hn => by rw [hEvalNeg]; exact (st.property.2 n hn).2 hNeg⟩
  have hNotBoth : ∀ (x : AlgElem E.toFinAlgebra), PosE x → PosE (-x) → False := fun x hx hnx => by
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hnx
    let m := N1 + N2
    have hm1 : N1 ≤ m := Nat.le_add_right N1 N2
    have hm2 : N2 ≤ m := Nat.le_add_left N2 N1
    have hP := h1 m hm1
    have hN := h2 m hm2
    rw [hEvalNeg] at hN
    exact ord.not_pos_neg_of_pos hP hN
  { Pos := PosE
    pos_one := ⟨0, fun n _ => by rw [hEvalOne]; exact ord.pos_one⟩
    pos_add := fun {a b} ha hb => by
      obtain ⟨N1, h1⟩ := ha
      obtain ⟨N2, h2⟩ := hb
      exact ⟨N1 + N2, fun n hn => by
        rw [hEvalAdd]
        exact ord.pos_add (h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn))
          (h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn))⟩
    pos_mul := fun {a b} ha hb => by
      have haNz : a ≠ 0 := fun h0 => by
        subst h0; obtain ⟨N, hN⟩ := ha
        have h := hN N (Nat.le_refl N); rw [hEvalZero] at h; exact ord.not_pos_zero h
      have hbNz : b ≠ 0 := fun h0 => by
        subst h0; obtain ⟨N, hN⟩ := hb
        have h := hN N (Nat.le_refl N); rw [hEvalZero] at h; exact ord.not_pos_zero h
      have habNz : a * b ≠ 0 := fun h0 => by
        have hInv := ExplicitField.mul_inv_cancel a haNz
        have hb0 : b = 0 := by
          calc b = (a * a⁻¹) * b := by rw [hInv, one_mul]
            _ = a⁻¹ * (a * b) := by ring1
            _ = a⁻¹ * 0 := by rw [h0]
            _ = 0 := mul_zero _
        exact hbNz hb0
      -- Show `PosE (a * b)` by ruling out `PosE (-(a * b))` via the remainder identity!
      let repAB := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred habNz
      let stAB := stableStep ord hpNz hpDeg hpIrred hlu hSign (polyOfVec (a * b).val) repAB.1 repAB.2
      cases hDec : ord.decPos ((polyOfVec (a * b).val).eval (bisect ord p l u stAB.val).1) with
      | isTrue hPos => exact (hSignOfNz (a * b) habNz).1 hPos
      | isFalse hNotPos =>
          exfalso
          have hNegAB : PosE (-(a * b)) := (hSignOfNz (a * b) habNz).2 hNotPos
          -- Write `g_a * g_b = g_{ab} + p * q` pointwise:
          let ga := polyOfVec a.val
          let gb := polyOfVec b.val
          let gab := polyOfVec (a * b).val
          let dm := DensePolynomial.divMod (ga * gb) p
          have hRemDeg : dm.remainder.degreeCount ≤ p.natDegree := by
            dsimp only [dm]
            have hLt := DensePolynomial.divMod_remainder_degreeCount_lt (ga * gb) p hpNz
            have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz
            omega0
          have hGabEq : ∀ t : K, gab.eval t = dm.remainder.eval t := fun t => by
            dsimp only [gab]; rw [AlgElem.mul_val, monogenicFieldExt_mul]
            exact eval_polyOfVec_vecOfPoly p.natDegree dm.remainder hRemDeg t
          have hMulId : ∀ t : K, gab.eval t = ga.eval t * gb.eval t - p.eval t * dm.quotient.eval t := fun t => by
            have hEq := DensePolynomial.divMod_eval_equation (ga * gb) p t
            rw [DensePolynomial.eval_mul, ← hGabEq t] at hEq
            calc gab.eval t = (gab.eval t + p.eval t * dm.quotient.eval t) - p.eval t * dm.quotient.eval t := by ring1
              _ = ga.eval t * gb.eval t - p.eval t * dm.quotient.eval t := by rw [hEq]
          -- Lower bounds on `ga(a_n)` and `gb(a_n)` from `stableStep`:
          let repA := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred haNz
          let repB := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred hbNz
          let stA := stableStep ord hpNz hpDeg hpIrred hlu hSign ga repA.1 repA.2
          let stB := stableStep ord hpNz hpDeg hpIrred hlu hSign gb repB.1 repB.2
          let tA := (coprimeWitness ord.charZero hpNz hpIrred repA.1 repA.2).val.2
          let tB := (coprimeWitness ord.charZero hpNz hpIrred repB.1 repB.2).val.2
          let cA : K := (2 * ((ord.polyBounds tA R).1 + 1))⁻¹
          let cB : K := (2 * ((ord.polyBounds tB R).1 + 1))⁻¹
          have h2Pos := two_pos_of_ord ord
          have hcAPos : ord.Pos cA := by
            have hBt := (ord.polyBounds_nonneg tA hR).1
            have h1 : ord.Pos ((ord.polyBounds tA R).1 + 1) := by
              have hEq : (ord.polyBounds tA R).1 + 1 = 1 + (ord.polyBounds tA R).1 := by ring1
              rw [hEq]; exact ord.pos_add_nonneg ord.pos_one hBt
            exact ord.pos_inv (ord.pos_mul h2Pos h1)
          have hcBPos : ord.Pos cB := by
            have hBt := (ord.polyBounds_nonneg tB hR).1
            have h1 : ord.Pos ((ord.polyBounds tB R).1 + 1) := by
              have hEq : (ord.polyBounds tB R).1 + 1 = 1 + (ord.polyBounds tB R).1 := by ring1
              rw [hEq]; exact ord.pos_add_nonneg ord.pos_one hBt
            exact ord.pos_inv (ord.pos_mul h2Pos h1)
          have hcABPos : ord.Pos (cA * cB) := ord.pos_mul hcAPos hcBPos
          let Lp := (ord.polyBounds p R).2
          let Bq := (ord.polyBounds dm.quotient R).1
          have hLp := (ord.polyBounds_nonneg p hR).2
          have hBq := (ord.polyBounds_nonneg dm.quotient hR).1
          obtain ⟨Na, hNa⟩ := ha
          obtain ⟨Nb, hNb⟩ := hb
          obtain ⟨Nab, hNab⟩ := hNegAB
          let Nbig := (ord.powTwoGt ((u - l) * Lp * Bq * (cA * cB)⁻¹)).val
          let m := Na + Nb + stA.val + stB.val + Nab + Nbig
          have hmNa : Na ≤ m := by omega0
          have hmNb : Nb ≤ m := by omega0
          have hmStA : stA.val ≤ m := by omega0
          have hmStB : stB.val ≤ m := by omega0
          have hmNab : Nab ≤ m := by omega0
          have hmBig : Nbig ≤ m := by omega0
          let am := (bisect ord p l u m).1
          let bm := (bisect ord p l u m).2
          have hGaPos : ord.Pos (ga.eval am) := hNa m hmNa
          have hGbPos : ord.Pos (gb.eval am) := hNb m hmNb
          have hGaGt : ord.Pos (ga.eval am - cA) := by
            have h := stA.property.1 m hmStA; rwa [ord.abs_of_pos hGaPos] at h
          have hGbGt : ord.Pos (gb.eval am - cB) := by
            have h := stB.property.1 m hmStB; rwa [ord.abs_of_pos hGbPos] at h
          have hProdGt : ord.Pos (ga.eval am * gb.eval am - cA * cB) := by
            have hEq : ga.eval am * gb.eval am - cA * cB =
                (ga.eval am - cA) * gb.eval am + cA * (gb.eval am - cB) := by ring1
            rw [hEq]; exact ord.pos_add (ord.pos_mul hGaGt hGbPos) (ord.pos_mul hcAPos hGbGt)
          -- Show `p(am) * q(am) < cA * cB`:
          have hInvM := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign m
          have hAmR : ord.Le (ord.abs am) R :=
            abs_le_bracketRadius ord hInvM.1 (ord.le_trans (ord.le_of_lt hInvM.2.2.2.1) hInvM.2.1)
          have hBmR : ord.Le (ord.abs bm) R :=
            abs_le_bracketRadius ord (ord.le_trans hInvM.1 (ord.le_of_lt hInvM.2.2.2.1)) hInvM.2.1
          have hPqLe : ord.Le (p.eval am * dm.quotient.eval am) (Lp * Bq * (bm - am)) := by
            have hPaLe : ord.Le (ord.abs (p.eval am)) (Lp * (bm - am)) := by
              have h1 := abs_le_abs_sub_of_neg_mul ord hInvM.2.2.2.2
              have h2 := ord.polyBounds_lipschitz p hAmR hBmR
              have hAbsW : ord.abs (am - bm) = bm - am := by
                rw [ord.abs_sub_comm, ord.abs_of_pos hInvM.2.2.2.1]
              rw [hAbsW] at h2; exact ord.le_trans h1 h2
            have hQLe := ord.polyBounds_eval dm.quotient hAmR
            have hAbsM : ord.Le (ord.abs (p.eval am * dm.quotient.eval am)) (Lp * Bq * (bm - am)) := by
              rw [ord.abs_mul]
              have h1 := ord.le_trans (ord.mul_le_mul_of_nonneg_right hPaLe (ord.abs_nonneg _))
                (ord.mul_le_mul_of_nonneg_left (ord.nonneg_mul hLp (Or.inr hInvM.2.2.2.1)) hQLe)
              have hEq : Lp * (bm - am) * Bq = Lp * Bq * (bm - am) := by ring1
              rwa [hEq] at h1
            exact ord.le_trans (ord.le_abs _) hAbsM
          have hPqLt : ord.Pos (cA * cB - Lp * Bq * (bm - am)) := by
            have h2Le : ord.Le ((2 : K) ^ Nbig) ((2 : K) ^ m) := by
              have hPowLe : 2 ^ Nbig ≤ 2 ^ m := by
                have hSub : Nbig + (m - Nbig) = m := by omega0
                rw [← hSub, Nat.pow_add]
                have hP : 1 ≤ 2 ^ (m - Nbig) := ArchimedeanOrderedField.nat_two_pow_pos (m - Nbig)
                calc 2 ^ Nbig = 2 ^ Nbig * 1 := (Nat.mul_one _).symm
                  _ ≤ 2 ^ Nbig * 2 ^ (m - Nbig) := Nat.mul_le_mul_left _ hP
              have hC := ord.le_natCast_of_le hPowLe
              rwa [ArchimedeanOrderedField.natCast_two_pow, ArchimedeanOrderedField.natCast_two_pow] at hC
            have hBigGt : ord.Pos ((2 : K) ^ m - (u - l) * Lp * Bq * (cA * cB)⁻¹) :=
              ord.lt_of_lt_of_le (ord.powTwoGt _).property h2Le
            have h2mPos : ord.Pos ((2 : K) ^ m) := ord.pos_pow h2Pos m
            have h2mCancel : (2 : K) ^ m * ((2 : K) ^ m)⁻¹ = 1 :=
              ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero h2mPos)
            have hcCancel : (cA * cB) * (cA * cB)⁻¹ = 1 :=
              ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hcABPos)
            have hP := ord.pos_mul (ord.pos_mul hBigGt (ord.pos_inv h2mPos)) hcABPos
            have hEq : ((2 : K) ^ m - (u - l) * Lp * Bq * (cA * cB)⁻¹) * ((2 : K) ^ m)⁻¹ * (cA * cB) =
                cA * cB - Lp * Bq * (bm - am) := by
              rw [hInvM.2.2.1]
              calc ((2 : K) ^ m - (u - l) * Lp * Bq * (cA * cB)⁻¹) * ((2 : K) ^ m)⁻¹ * (cA * cB)
                  = ((2 : K) ^ m * ((2 : K) ^ m)⁻¹) * (cA * cB) -
                      Lp * Bq * ((u - l) * ((2 : K) ^ m)⁻¹) * ((cA * cB) * (cA * cB)⁻¹) := by ring1
                _ = 1 * (cA * cB) - Lp * Bq * ((u - l) * ((2 : K) ^ m)⁻¹) * 1 := by rw [h2mCancel, hcCancel]
                _ = cA * cB - Lp * Bq * ((u - l) * ((2 : K) ^ m)⁻¹) := by ring1
            rwa [hEq] at hP
          have hGabPos : ord.Pos (gab.eval am) := by
            rw [hMulId am]
            have hStep : ord.Pos (cA * cB - p.eval am * dm.quotient.eval am) :=
              ord.lt_of_le_of_lt hPqLe hPqLt
            have hEq : ga.eval am * gb.eval am - p.eval am * dm.quotient.eval am =
                (ga.eval am * gb.eval am - cA * cB) + (cA * cB - p.eval am * dm.quotient.eval am) := by ring1
            rw [hEq]; exact ord.pos_add hProdGt hStep
          have hGabNeg : ord.Pos (-(gab.eval am)) := by
            have h := hNab m hmNab; rwa [hEvalNeg] at h
          exact ord.not_pos_neg_of_pos hGabPos hGabNeg
    not_pos_zero := fun h0 => by
      obtain ⟨N, hN⟩ := h0
      have h := hN N (Nat.le_refl N); rw [hEvalZero] at h; exact ord.not_pos_zero h
    trichotomy := fun x => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · let rep := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred hx
        let st := stableStep ord hpNz hpDeg hpIrred hlu hSign (polyOfVec x.val) rep.1 rep.2
        cases hDec : ord.decPos ((polyOfVec x.val).eval (bisect ord p l u st.val).1) with
        | isTrue hPos => exact Or.inr (Or.inl ((hSignOfNz x hx).1 hPos))
        | isFalse hNotPos => exact Or.inr (Or.inr ((hSignOfNz x hx).2 hNotPos))
    decPos := fun x =>
      if hx : x = 0 then
        isFalse (fun h0 => by
          subst hx; obtain ⟨N, hN⟩ := h0
          have h := hN N (Nat.le_refl N); rw [hEvalZero] at h; exact ord.not_pos_zero h)
      else
        let rep := monogenic_rep_props ord.charZero hpNz hpDeg1 hpIrred hx
        let st := stableStep ord hpNz hpDeg hpIrred hlu hSign (polyOfVec x.val) rep.1 rep.2
        match ord.decPos ((polyOfVec x.val).eval (bisect ord p l u st.val).1) with
        | isTrue hPos => isTrue ((hSignOfNz x hx).1 hPos)
        | isFalse hNotPos => isFalse (fun hP => hNotBoth x hP ((hSignOfNz x hx).2 hNotPos))
    archimedean := fun x =>
      let B := (ord.polyBounds (polyOfVec x.val) R).1
      let res := ord.archimedean B
      ⟨res.val, ⟨0, fun n _ => by
        have hSub : ((res.val : Nat) : AlgElem E.toFinAlgebra) - x =
            ((res.val : Nat) : AlgElem E.toFinAlgebra) + (-x) := by ring1
        rw [hSub, hEvalAdd, hEvalNatCast, hEvalNeg]
        have hInv := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign n
        have hAnR : ord.Le (ord.abs (bisect ord p l u n).1) R :=
          abs_le_bracketRadius ord hInv.1 (ord.le_trans (ord.le_of_lt hInv.2.2.2.1) hInv.2.1)
        have hLeB : ord.Le ((polyOfVec x.val).eval (bisect ord p l u n).1) B :=
          ord.le_trans (ord.le_abs _) (ord.polyBounds_eval (polyOfVec x.val) hAnR)
        have hEq : (res.val : K) + -(polyOfVec x.val).eval (bisect ord p l u n).1 =
            (res.val : K) - (polyOfVec x.val).eval (bisect ord p l u n).1 := by ring1
        rw [hEq]
        exact ord.lt_of_le_of_lt hLeB res.property⟩⟩ }

/-- Characterization of strict positivity in `archimedeanOrderedMonogenic`. -/
private theorem archimedeanOrderedMonogenic_pos_iff [DecidableEq K] (ord : ArchimedeanOrderedField K)
    (p : DensePolynomial K) (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    (l u : K) (hlu : ord.Pos (u - l)) (hSign : ord.Pos (-(p.eval l * p.eval u)))
    (x : AlgElem (monogenicFieldExt ord.charZero p hpNz (Nat.le_trans (by decide) hpDeg) hpIrred).toFinAlgebra) :
    (archimedeanOrderedMonogenic ord p hpNz hpDeg hpIrred l u hlu hSign).Pos x ↔
      ∃ N : Nat, ∀ n : Nat, N ≤ n → ord.Pos ((polyOfVec x.val).eval (bisect ord p l u n).1) :=
  Iff.rfl

/-- Scalar inclusion into `archimedeanOrderedMonogenic` preserves strict positivity. -/
theorem archimedeanOrderedMonogenic_pos_scalar [DecidableEq K] (ord : ArchimedeanOrderedField K)
    (p : DensePolynomial K) (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    (l u : K) (hlu : ord.Pos (u - l)) (hSign : ord.Pos (-(p.eval l * p.eval u)))
    {c : K} (hc : ord.Pos c) :
    (archimedeanOrderedMonogenic ord p hpNz hpDeg hpIrred l u hlu hSign).Pos
      (AlgElem.scalar c) := by
  have hpDeg1 : 1 ≤ p.natDegree := Nat.le_trans (by decide) hpDeg
  let E := monogenicFieldExt ord.charZero p hpNz hpDeg1 hpIrred
  apply (archimedeanOrderedMonogenic_pos_iff ord p hpNz hpDeg hpIrred l u hlu hSign _).mpr
  refine ⟨0, fun n _ => ?_⟩
  have hEvalScalar : (polyOfVec (AlgElem.scalar (A := E.toFinAlgebra) c).val).eval (bisect ord p l u n).1 = c := by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have hTerm : ∀ i : Fin p.natDegree,
        (AlgElem.scalar (A := E.toFinAlgebra) c).val i * (bisect ord p l u n).1 ^ i.val =
          if i = ⟨0, hpDeg1⟩ then c else 0 := fun i => by
      have hScVal : (AlgElem.scalar (A := E.toFinAlgebra) c).val = vecSmul c (unitVec ⟨0, hpDeg1⟩) := by
        change vecSmul c E.one = _; rw [monogenicFieldExt_one]
      rw [hScVal, vecSmul_apply, unitVec_apply]
      by_cases hi : i = ⟨0, hpDeg1⟩
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; change c * 1 * _ ^ 0 = c; rw [pow_zero]; ring1
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
    rw [sumFin_congr hTerm, sumFin_ite_eq ⟨0, hpDeg1⟩ (fun _ => c)]
  rw [hEvalScalar]; exact hc

/-- The canonical generator `α = monogenicGen p` lies strictly in `(l, u)`. -/
theorem archimedeanOrderedMonogenic_gen_bounds [DecidableEq K] (ord : ArchimedeanOrderedField K)
    (p : DensePolynomial K) (hpNz : p.isZero = false)
    (hpDeg : 2 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    (l u : K) (hlu : ord.Pos (u - l)) (hSign : ord.Pos (-(p.eval l * p.eval u))) :
    let hpDeg1 : 1 ≤ p.natDegree := Nat.le_trans (by decide) hpDeg
    let ordE := archimedeanOrderedMonogenic ord p hpNz hpDeg hpIrred l u hlu hSign
    let α := monogenicGen ord.charZero p hpNz hpDeg1 hpIrred
    ordE.Pos (α - AlgElem.scalar l) ∧ ordE.Pos (AlgElem.scalar u - α) := by
  have hpDeg1 : 1 ≤ p.natDegree := Nat.le_trans (by decide) hpDeg
  let E := monogenicFieldExt ord.charZero p hpNz hpDeg1 hpIrred
  let ordE := archimedeanOrderedMonogenic ord p hpNz hpDeg hpIrred l u hlu hSign
  let α : AlgElem E.toFinAlgebra := monogenicGen ord.charZero p hpNz hpDeg1 hpIrred
  -- Compute `(polyOfVec α.val).eval t = t` because `evalPolyAlg (polyOfVec α.val - X) α = 0` and `deg < deg p`:
  have hEvalX : ∀ t : K, (polyOfVec α.val).eval t = t := by
    let pX : DensePolynomial K := ⟨[1, 0]⟩
    have hPXEval : ∀ t : K, pX.eval t = t := fun t => by
      change (0 * t + 1) * t + 0 = t; ring1
    have hDiffEval0 : evalPolyAlg (polyOfVec α.val - pX) α = 0 := by
      rw [evalPolyAlg_sub, monogenic_eq_evalPolyAlg ord.charZero p hpNz hpDeg1 hpIrred α]
      have hEvalPX : evalPolyAlg pX α = α := by
        change (0 * α + AlgElem.scalar (1 : K)) * α + AlgElem.scalar (0 : K) = α
        rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
      rw [hEvalPX]; ring1
    have hDiffZ : (polyOfVec α.val - pX).isZero = true := by
      cases hZ : (polyOfVec α.val - pX).isZero with
      | true => rfl
      | false =>
          exfalso
          have hCnt1 : (polyOfVec α.val).degreeCount ≤ p.natDegree := by
            unfold polyOfVec DensePolynomial.degreeCount DensePolynomial.normalize
            exact Nat.le_trans (list_dropWhile_length_le _ _)
              (by
                change (List.ofFn (fun i : Fin p.natDegree => α.val ⟨p.natDegree - 1 - i.val, by omega0⟩)).length ≤
                  p.natDegree
                rw [length_ofFn])
          have hCnt2 : pX.degreeCount ≤ 2 := by
            unfold pX DensePolynomial.degreeCount DensePolynomial.normalize
            exact list_dropWhile_length_le (fun x : K => decide (x = 0)) [1, 0]
          have hDiffCnt : (polyOfVec α.val - pX).degreeCount ≤ p.natDegree := by
            have hNorm1 := DensePolynomial.normalize_normalize (polyOfVec α.val)
            have hSub := DensePolynomial.degreeCount_sub_le_of_normalized
              (p := (polyOfVec α.val).normalize) (q := pX) hNorm1
            have hEqEval : ∀ t : K, ((polyOfVec α.val).normalize - pX).eval t = (polyOfVec α.val - pX).eval t :=
              fun t => by rw [DensePolynomial.eval_sub, DensePolynomial.eval_sub, DensePolynomial.eval_normalize]
            have hNormEq := charZero_normalize_eq_of_eval_eq ord.charZero hEqEval
            have hDC : (polyOfVec α.val - pX).degreeCount = ((polyOfVec α.val).normalize - pX).degreeCount := by
              unfold DensePolynomial.degreeCount; rw [hNormEq]
            rw [hDC]
            have hN1 : (polyOfVec α.val).normalize.degreeCount = (polyOfVec α.val).degreeCount := by
              unfold DensePolynomial.degreeCount; rw [DensePolynomial.normalize_normalize]
            rw [hN1] at hSub
            have hMax : Nat.max (polyOfVec α.val).degreeCount pX.degreeCount ≤ p.natDegree := by
              change (if (polyOfVec α.val).degreeCount ≤ pX.degreeCount then pX.degreeCount
                else (polyOfVec α.val).degreeCount) ≤ p.natDegree
              split <;> omega0
            exact Nat.le_trans hSub hMax
          have hDiffDegLt : (polyOfVec α.val - pX).natDegree < p.natDegree := by
            have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hZ
            omega0
          let cw := coprimeWitness ord.charZero hpNz hpIrred hZ hDiffDegLt
          have hComb : ∀ t : K, (cw.val.1 * p + cw.val.2 * (polyOfVec α.val - pX)).eval t =
              (DensePolynomial.constant (1 : K)).eval t := fun t => by
            rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
              DensePolynomial.eval_constant]
            exact cw.property t
          have hNorm1 := charZero_normalize_eq_of_eval_eq ord.charZero hComb
          have hEval1 : evalPolyAlg (cw.val.1 * p + cw.val.2 * (polyOfVec α.val - pX)) α =
              evalPolyAlg (DensePolynomial.constant (1 : K)) α := by
            rw [← evalPolyAlg_normalize, hNorm1, evalPolyAlg_normalize]
          have hPRoot : evalPolyAlg p α = 0 :=
            evalPolyAlg_monogenicGen ord.charZero p hpNz hpDeg1 hpIrred
          rw [evalPolyAlg_add, evalPolyAlg_mul, evalPolyAlg_mul, hPRoot, hDiffEval0,
            mul_zero, mul_zero, add_zero, evalPolyAlg_constant, AlgElem.scalar_one] at hEval1
          exact E.one_ne_zero (congrArg AlgElem.val hEval1.symm)
    intro t
    have h0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZ t
    rw [DensePolynomial.eval_sub, hPXEval t] at h0
    calc (polyOfVec α.val).eval t = ((polyOfVec α.val).eval t - t) + t := by ring1
      _ = 0 + t := by rw [h0]
      _ = t := zero_add _
  have hEvalScalar : ∀ (c t : K),
      (polyOfVec (AlgElem.scalar (A := E.toFinAlgebra) c).val).eval t = c := fun c t => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have hTerm : ∀ i : Fin p.natDegree,
        (AlgElem.scalar (A := E.toFinAlgebra) c).val i * t ^ i.val =
          if i = ⟨0, hpDeg1⟩ then c else 0 := fun i => by
      have hScVal : (AlgElem.scalar (A := E.toFinAlgebra) c).val = vecSmul c (unitVec ⟨0, hpDeg1⟩) := by
        change vecSmul c E.one = _; rw [monogenicFieldExt_one]
      rw [hScVal, vecSmul_apply, unitVec_apply]
      by_cases hi : i = ⟨0, hpDeg1⟩
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; change c * 1 * t ^ 0 = c; rw [pow_zero]; ring1
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
    rw [sumFin_congr hTerm, sumFin_ite_eq ⟨0, hpDeg1⟩ (fun _ => c)]
  have hEvalAdd : ∀ (x y : AlgElem E.toFinAlgebra) (t : K),
      (polyOfVec (x + y).val).eval t = (polyOfVec x.val).eval t + (polyOfVec y.val).eval t := fun x y t => by
    unfold polyOfVec
    rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← Purelib.Algebra.FiniteSum.Fin.sumFin_add]
    apply sumFin_congr; intro i
    rw [AlgElem.add_val, vecAdd_apply]; ring1
  have hEvalZero : ∀ t : K, (polyOfVec (0 : AlgElem E.toFinAlgebra).val).eval t = 0 := fun t => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have hZ : ∀ i : Fin p.natDegree, (0 : AlgElem E.toFinAlgebra).val i * t ^ i.val = 0 := fun i => by
      rw [AlgElem.zero_val, vecZero_apply, zero_mul]
    rw [sumFin_congr hZ]
    have hSum0 : ∀ m : Nat, sumFin (fun _ : Fin m => (0 : K)) = 0 := by
      intro m; induction m with | zero => rfl | succ k ih => rw [sumFin_succ, ih, add_zero]
    exact hSum0 p.natDegree
  have hEvalNeg : ∀ (x : AlgElem E.toFinAlgebra) (t : K),
      (polyOfVec (-x).val).eval t = -((polyOfVec x.val).eval t) := fun x t => by
    have h0 : (polyOfVec (x + (-x)).val).eval t = 0 := by rw [add_neg_cancel, hEvalZero]
    rw [hEvalAdd] at h0
    calc (polyOfVec (-x).val).eval t
        = ((polyOfVec x.val).eval t + (polyOfVec (-x).val).eval t) - (polyOfVec x.val).eval t := by ring1
      _ = 0 - (polyOfVec x.val).eval t := by rw [h0]
      _ = -((polyOfVec x.val).eval t) := by ring1
  have hEvalSub : ∀ (x y : AlgElem E.toFinAlgebra) (t : K),
      (polyOfVec (x - y).val).eval t = (polyOfVec x.val).eval t - (polyOfVec y.val).eval t := fun x y t => by
    have hEq : x - y = x + (-y) := by ring1
    rw [hEq, hEvalAdd, hEvalNeg]; ring1
  -- Since `l ≤ a_n < b_n ≤ u` for all `n`, neither `α - l ≤ 0` nor `u - α ≤ 0` can hold!
  have hAlphaNeScalar : ∀ c : K, α ≠ AlgElem.scalar c := fun c hEq => by
    have hAt0 := congrArg (fun z : AlgElem E.toFinAlgebra => (polyOfVec z.val).eval 0) hEq
    have hAt1 := congrArg (fun z : AlgElem E.toFinAlgebra => (polyOfVec z.val).eval 1) hEq
    rw [hEvalX 0, hEvalScalar c 0] at hAt0
    rw [hEvalX 1, hEvalScalar c 1] at hAt1
    exact one_ne_zero_of_charZero ord.charZero (hAt1.trans hAt0.symm)
  constructor
  · rcases ordE.trichotomy (α - AlgElem.scalar l) with h0 | hPos | hNeg
    · exfalso; apply hAlphaNeScalar l
      calc α = (α - AlgElem.scalar l) + AlgElem.scalar l := by ring1
        _ = 0 + AlgElem.scalar l := by rw [h0]
        _ = AlgElem.scalar l := zero_add _
    · exact hPos
    · exfalso
      obtain ⟨N, hN⟩ := (archimedeanOrderedMonogenic_pos_iff ord p hpNz hpDeg hpIrred l u hlu hSign _).mp hNeg
      have hAtN := hN N (Nat.le_refl N)
      rw [hEvalNeg, hEvalSub, hEvalX, hEvalScalar] at hAtN
      have hInv := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign N
      have hEq : -((bisect ord p l u N).1 - l) = l - (bisect ord p l u N).1 := by ring1
      rw [hEq] at hAtN
      exact ord.not_lt_of_le hInv.1 hAtN
  · rcases ordE.trichotomy (AlgElem.scalar u - α) with h0 | hPos | hNeg
    · exfalso; apply hAlphaNeScalar u
      calc α = AlgElem.scalar u - (AlgElem.scalar u - α) := by ring1
        _ = AlgElem.scalar u - 0 := by rw [h0]
        _ = AlgElem.scalar u := by ring1
    · exact hPos
    · exfalso
      obtain ⟨N, hN⟩ := (archimedeanOrderedMonogenic_pos_iff ord p hpNz hpDeg hpIrred l u hlu hSign _).mp hNeg
      have hAtN := hN N (Nat.le_refl N)
      rw [hEvalNeg, hEvalSub, hEvalX, hEvalScalar] at hAtN
      have hInv := bisect_invariants ord hpNz hpDeg hpIrred hlu hSign N
      have hAnLeU : ord.Le (bisect ord p l u N).1 u :=
        ord.le_trans (ord.le_of_lt hInv.2.2.2.1) hInv.2.1
      have hEq : -(u - (bisect ord p l u N).1) = (bisect ord p l u N).1 - u := by ring1
      rw [hEq] at hAtN
      exact ord.not_lt_of_le hAnLeU hAtN

end MonogenicOrder

/-! ## Section 4: Tower transport, ordered-root adjunction, and linear deflation -/

section TowerAndRoots

private theorem toTowerElem_neg {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (u : AlgElem E.toFinAlgebra) :
    toTowerElem (-u) = -(toTowerElem u) := by
  have h0 : toTowerElem (-u) + toTowerElem u = 0 := by
    rw [← toTowerElem_add, neg_add_cancel, toTowerElem_zero]
  calc toTowerElem (-u) = (toTowerElem (-u) + toTowerElem u) - toTowerElem u := by ring1
    _ = 0 - toTowerElem u := by rw [h0]
    _ = -(toTowerElem u) := by ring1

private theorem fromTowerElem_zero {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    fromTowerElem (0 : AlgElem (towerFieldExt F E).toFinAlgebra) = (0 : AlgElem E.toFinAlgebra) := by
  rw [← toTowerElem_zero, fromTowerElem_toTowerElem]

private theorem fromTowerElem_one {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    fromTowerElem (1 : AlgElem (towerFieldExt F E).toFinAlgebra) = (1 : AlgElem E.toFinAlgebra) := by
  rw [← toTowerElem_one, fromTowerElem_toTowerElem]

private theorem fromTowerElem_add {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (x y : AlgElem (towerFieldExt F E).toFinAlgebra) :
    fromTowerElem (x + y) = fromTowerElem x + fromTowerElem y := by
  rw [← toTowerElem_fromTowerElem x, ← toTowerElem_fromTowerElem y, ← toTowerElem_add,
    fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]

private theorem fromTowerElem_neg {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (x : AlgElem (towerFieldExt F E).toFinAlgebra) :
    fromTowerElem (-x) = -(fromTowerElem x) := by
  rw [← toTowerElem_fromTowerElem x, ← toTowerElem_neg, fromTowerElem_toTowerElem,
    fromTowerElem_toTowerElem]

private theorem fromTowerElem_mul {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (x y : AlgElem (towerFieldExt F E).toFinAlgebra) :
    fromTowerElem (x * y) = fromTowerElem x * fromTowerElem y := by
  rw [← toTowerElem_fromTowerElem x, ← toTowerElem_fromTowerElem y, ← toTowerElem_mul,
    fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]

private theorem fromTowerElem_natCast {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    (n : Nat) →
      fromTowerElem ((n : Nat) : AlgElem (towerFieldExt F E).toFinAlgebra) =
        ((n : Nat) : AlgElem E.toFinAlgebra)
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero]; exact fromTowerElem_zero
  | n + 1 => by
      rw [Nat.cast_succ, Nat.cast_succ, fromTowerElem_add, fromTowerElem_natCast n, fromTowerElem_one]

/-- Transport an `ArchimedeanOrderedField` across `towerFieldExt F E`. -/
def archimedeanOrderedTower {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    (F : FinFieldExt K dF) (E : FinFieldExt (AlgElem F.toFinAlgebra) dE)
    (ordE : ArchimedeanOrderedField (AlgElem E.toFinAlgebra)) :
    ArchimedeanOrderedField (AlgElem (towerFieldExt F E).toFinAlgebra) where
  Pos x := ordE.Pos (fromTowerElem x)
  pos_one := by rw [fromTowerElem_one]; exact ordE.pos_one
  pos_add {a b} ha hb := by rw [fromTowerElem_add]; exact ordE.pos_add ha hb
  pos_mul {a b} ha hb := by rw [fromTowerElem_mul]; exact ordE.pos_mul ha hb
  not_pos_zero h0 := by rw [fromTowerElem_zero] at h0; exact ordE.not_pos_zero h0
  trichotomy x := by
    rcases ordE.trichotomy (fromTowerElem x) with h0 | hP | hN
    · left
      rw [← toTowerElem_fromTowerElem x, h0, toTowerElem_zero]
    · exact Or.inr (Or.inl hP)
    · right; right; rw [fromTowerElem_neg]; exact hN
  decPos x := ordE.decPos (fromTowerElem x)
  archimedean x :=
    let res := ordE.archimedean (fromTowerElem x)
    ⟨res.val, by
      have hSub : ((res.val : Nat) : AlgElem (towerFieldExt F E).toFinAlgebra) - x =
          ((res.val : Nat) : AlgElem (towerFieldExt F E).toFinAlgebra) + (-x) := by ring1
      rw [hSub, fromTowerElem_add, fromTowerElem_natCast, fromTowerElem_neg]
      have hEq : ((res.val : Nat) : AlgElem E.toFinAlgebra) + -(fromTowerElem x) =
          ((res.val : Nat) : AlgElem E.toFinAlgebra) - fromTowerElem x := by ring1
      rw [hEq]; exact res.property⟩

/-- Positivity characterization in `archimedeanOrderedTower`. -/
theorem archimedeanOrderedTower_pos_iff {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    (F : FinFieldExt K dF) (E : FinFieldExt (AlgElem F.toFinAlgebra) dE)
    (ordE : ArchimedeanOrderedField (AlgElem E.toFinAlgebra))
    (x : AlgElem (towerFieldExt F E).toFinAlgebra) :
    (archimedeanOrderedTower F E ordE).Pos x ↔ ordE.Pos (fromTowerElem x) :=
  Iff.rfl

/-- Archimedean order on the trivial degree-`1` extension `baseFieldExt Rational`. -/
def baseRationalArchimedeanField :
    ArchimedeanOrderedField (AlgElem (baseFieldExt Rational (by decide +kernel)).toFinAlgebra) :=
  let F0 := baseFieldExt Rational (by decide +kernel)
  let ordQ := ArchimedeanOrderedField.rationalArchimedeanOrderedField
  have hValZero : (0 : AlgElem F0.toFinAlgebra).val 0 = 0 := rfl
  have hValOne : (1 : AlgElem F0.toFinAlgebra).val 0 = 1 := rfl
  have hValAdd : ∀ a b : AlgElem F0.toFinAlgebra, (a + b).val 0 = a.val 0 + b.val 0 := fun a b => by
    rw [AlgElem.add_val, vecAdd_apply]
  have hValMul : ∀ a b : AlgElem F0.toFinAlgebra, (a * b).val 0 = a.val 0 * b.val 0 := fun a b => by
    rw [AlgElem.mul_val]
    change (vectorOfFn fun _ : Fin 1 => a.val 0 * b.val 0) 0 = a.val 0 * b.val 0
    exact vectorOfFn_apply _ (0 : Fin 1)
  have hValNeg : ∀ a : AlgElem F0.toFinAlgebra, (-a).val 0 = -(a.val 0) := fun a => by
    have h0 : (a + (-a)).val 0 = 0 := by rw [add_neg_cancel]; exact hValZero
    rw [hValAdd] at h0
    calc (-a).val 0 = (a.val 0 + (-a).val 0) - a.val 0 := by ring1
      _ = 0 - a.val 0 := by rw [h0]
      _ = -(a.val 0) := by ring1
  have hValNat : ∀ n : Nat, ((n : Nat) : AlgElem F0.toFinAlgebra).val 0 = (n : Rational) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact hValZero
    | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, hValAdd, ih, hValOne]
  { Pos := fun x => ordQ.Pos (x.val 0)
    pos_one := by rw [hValOne]; exact ordQ.pos_one
    pos_add := fun {a b} ha hb => by rw [hValAdd]; exact ordQ.pos_add ha hb
    pos_mul := fun {a b} ha hb => by rw [hValMul]; exact ordQ.pos_mul ha hb
    not_pos_zero := fun h0 => by rw [hValZero] at h0; exact ordQ.not_pos_zero h0
    trichotomy := fun a => by
      rcases ordQ.trichotomy (a.val 0) with h0 | hP | hN
      · left; apply AlgElem.ext_val; apply vector_ext; intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega0)
        subst hi; exact h0
      · exact Or.inr (Or.inl hP)
      · right; right; rw [hValNeg]; exact hN
    decPos := fun a => ordQ.decPos (a.val 0)
    archimedean := fun a =>
      let res := ordQ.archimedean (a.val 0)
      ⟨res.val, by
        have hSub : ((res.val : Nat) : AlgElem F0.toFinAlgebra) - a =
            ((res.val : Nat) : AlgElem F0.toFinAlgebra) + (-a) := by ring1
        rw [hSub, hValAdd, hValNat, hValNeg]
        have hEq : (res.val : Rational) + -(a.val 0) = (res.val : Rational) - a.val 0 := by ring1
        rw [hEq]; exact res.property⟩ }

/-- The trivial rational extension preserves strict positivity of its scalars. -/
theorem baseRationalArchimedeanField_scalar_pos {q : Rational}
    (positive : ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos q) :
    baseRationalArchimedeanField.Pos (AlgElem.scalar q) := by
  have value : (AlgElem.scalar q : AlgElem (baseFieldExt Rational (by decide +kernel)).toFinAlgebra).val 0 = q := by
    change (vecSmul q (vectorOfFn fun _ => (1 : Rational))) 0 = q
    rw [vecSmul_apply, vectorOfFn_apply, mul_one]
  change ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos ((AlgElem.scalar q).val 0)
  rw [value]
  exact positive

/-- Extract a single irreducible factor with a strict sign change on `[l, u]` from a list of factors. -/
private def findSignChangeFactor {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : ArchimedeanOrderedField F) (l u : F) :
    (fs : List (DensePolynomial F)) →
      ord.Pos (-((factorListProd fs).eval l * (factorListProd fs).eval u)) →
      { p : DensePolynomial F // p ∈ fs ∧ ord.Pos (-(p.eval l * p.eval u)) }
  | [], hSign =>
      False.elim (by
        have h1 : (factorListProd ([] : List (DensePolynomial F))).eval l = 1 :=
          DensePolynomial.eval_constant 1 l
        have h2 : (factorListProd ([] : List (DensePolynomial F))).eval u = 1 :=
          DensePolynomial.eval_constant 1 u
        rw [h1, h2, mul_one] at hSign
        exact ord.not_pos_neg_of_pos ord.pos_one hSign)
  | p :: ps, hSign =>
      let hProd : (factorListProd (p :: ps)).eval l * (factorListProd (p :: ps)).eval u =
          (p.eval l * p.eval u) * ((factorListProd ps).eval l * (factorListProd ps).eval u) := by
        change (p * factorListProd ps).eval l * (p * factorListProd ps).eval u = _
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]; ring1
      match ord.decPos (-(p.eval l * p.eval u)) with
      | isTrue hp => ⟨p, List.mem_cons_self, hp⟩
      | isFalse hNotP =>
          have hRest : ord.Pos (-((factorListProd ps).eval l * (factorListProd ps).eval u)) := by
            rw [hProd] at hSign
            rcases ord.trichotomy (p.eval l * p.eval u) with h0 | hPos | hNeg
            · rw [h0, zero_mul] at hSign
              have hz : -(0 : F) = 0 := by ring1
              rw [hz] at hSign; exact False.elim (ord.not_pos_zero hSign)
            · have hInv := ord.pos_inv hPos
              have hCancel : (p.eval l * p.eval u) * (p.eval l * p.eval u)⁻¹ = 1 :=
                ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hPos)
              have hM := ord.pos_mul hSign hInv
              have hEq : -((p.eval l * p.eval u) * ((factorListProd ps).eval l * (factorListProd ps).eval u)) *
                  (p.eval l * p.eval u)⁻¹ =
                  -((factorListProd ps).eval l * (factorListProd ps).eval u) := by
                calc _ = -((factorListProd ps).eval l * (factorListProd ps).eval u) *
                      ((p.eval l * p.eval u) * (p.eval l * p.eval u)⁻¹) := by ring1
                  _ = -((factorListProd ps).eval l * (factorListProd ps).eval u) * 1 := by rw [hCancel]
                  _ = _ := by ring1
              rwa [hEq] at hM
            · exact False.elim (hNotP hNeg)
          let recRes := findSignChangeFactor ord l u ps hRest
          ⟨recRes.val, List.mem_cons_of_mem p recRes.property.1, recRes.property.2⟩

/-- Degree-1 root extraction on a sign-change interval `(l, u)`. -/
private theorem linear_root_in_interval {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : ArchimedeanOrderedField F)
    {p : DensePolynomial F} (hpNz : p.isZero = false) (hpDeg : p.natDegree = 1)
    {l u : F} (hlu : ord.Pos (u - l)) (hSign : ord.Pos (-(p.eval l * p.eval u))) :
    ∃ r : F, p.eval r = 0 ∧ ord.Pos (r - l) ∧ ord.Pos (u - r) := by
  have hLen : p.normalize.coeffs.length = 2 := by
    have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz
    rw [hpDeg] at hC; exact hC.symm
  cases hCs : p.normalize.coeffs with
  | nil => rw [hCs] at hLen; cases hLen
  | cons a tl =>
      cases tl with
      | nil => rw [hCs] at hLen; cases hLen
      | cons b tl2 =>
          cases tl2 with
          | cons _ _ => rw [hCs] at hLen; cases hLen
          | nil =>
              have haNz : a ≠ 0 := by
                have hLc := DensePolynomial.leadingCoeff_ne_zero hpNz
                unfold DensePolynomial.leadingCoeff at hLc; rw [hCs] at hLc; exact hLc
              have hEval : ∀ t : F, p.eval t = a * t + b := fun t => by
                rw [← DensePolynomial.eval_normalize p]
                change p.normalize.coeffs.foldl (fun acc c => acc * t + c) 0 = a * t + b
                rw [hCs]; change (0 * t + a) * t + b = a * t + b; ring1
              let r : F := -b * a⁻¹
              have hCancel : a * a⁻¹ = 1 := ExplicitField.mul_inv_cancel a haNz
              have hr0 : p.eval r = 0 := by
                rw [hEval r]; dsimp only [r]
                calc a * (-b * a⁻¹) + b = -b * (a * a⁻¹) + b := by ring1
                  _ = -b * 1 + b := by rw [hCancel]
                  _ = 0 := by ring1
              have hFactor : ∀ t : F, p.eval t = a * (t - r) := fun t => by
                rw [hEval t]; dsimp only [r]
                calc a * t + b = a * t + b * 1 := by ring1
                  _ = a * t + b * (a * a⁻¹) := by rw [hCancel]
                  _ = a * (t - (-b * a⁻¹)) := by ring1
              rw [hFactor l, hFactor u] at hSign
              have hProdPos : ord.Pos ((r - l) * (u - r)) := by
                have ha2Pos : ord.Pos (a * a) := ord.pos_sq haNz
                have ha2Inv := ord.pos_inv ha2Pos
                have ha2Cancel : (a * a) * (a * a)⁻¹ = 1 :=
                  ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero ha2Pos)
                have hM := ord.pos_mul hSign ha2Inv
                have hEq : -(a * (l - r) * (a * (u - r))) * (a * a)⁻¹ = (r - l) * (u - r) := by
                  calc _ = ((r - l) * (u - r)) * ((a * a) * (a * a)⁻¹) := by ring1
                    _ = ((r - l) * (u - r)) * 1 := by rw [ha2Cancel]
                    _ = _ := by ring1
                rwa [hEq] at hM
              -- Since `(r - l) + (u - r) = u - l > 0` and `(r - l) * (u - r) > 0`, both are positive!
              have hSumPos : ord.Pos ((r - l) + (u - r)) := by
                have hEq : (r - l) + (u - r) = u - l := by ring1
                rwa [hEq]
              rcases ord.trichotomy (r - l) with h0 | hRL | hRLNeg
              · rw [h0, zero_mul] at hProdPos; exact False.elim (ord.not_pos_zero hProdPos)
              · rcases ord.trichotomy (u - r) with h0 | hUR | hURNeg
                · rw [h0, mul_zero] at hProdPos; exact False.elim (ord.not_pos_zero hProdPos)
                · exact ⟨r, hr0, hRL, hUR⟩
                · have hNeg : ord.Pos (-((r - l) * (u - r))) := by
                    have hEq : -((r - l) * (u - r)) = (r - l) * (-(u - r)) := by ring1
                    rw [hEq]; exact ord.pos_mul hRL hURNeg
                  exact False.elim (ord.not_pos_neg_of_pos hProdPos hNeg)
              · rcases ord.trichotomy (u - r) with h0 | hUR | hURNeg
                · rw [h0, mul_zero] at hProdPos; exact False.elim (ord.not_pos_zero hProdPos)
                · have hNeg : ord.Pos (-((r - l) * (u - r))) := by
                    have hEq : -((r - l) * (u - r)) = (-(r - l)) * (u - r) := by ring1
                    rw [hEq]; exact ord.pos_mul hRLNeg hUR
                  exact False.elim (ord.not_pos_neg_of_pos hProdPos hNeg)
                · have hNegSum : ord.Pos (-((r - l) + (u - r))) := by
                    have hEq : -((r - l) + (u - r)) = (-(r - l)) + (-(u - r)) := by ring1
                    rw [hEq]; exact ord.pos_add hRLNeg hURNeg
                  exact False.elim (ord.not_pos_neg_of_pos hSumPos hNegSum)

set_option genInjectivity false in
/-- Packaged result of adjoining an ordered root of a polynomial `g ∈ F[X]` on `(l, u)` over `ℚ`. -/
structure OrderedRootExt {dF : Nat} (F : FinFieldExt Rational dF)
    (ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (g : DensePolynomial (AlgElem F.toFinAlgebra)) (l u : AlgElem F.toFinAlgebra) where
  /-- Degree of the extended field over `ℚ`. -/
  dim : Nat
  /-- Extended finite-dimensional field over `ℚ`. -/
  field : FinFieldExt Rational dim
  /-- Computable Archimedean order on `field`. -/
  ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  /-- Order-preserving `ℚ`-algebra inclusion `F ↪ field`. -/
  incl : AlgHom F.toFinAlgebra field.toFinAlgebra
  /-- Positivity preservation of `incl`. -/
  incl_pos : ∀ {x : AlgElem F.toFinAlgebra}, ordF.Pos x → ord.Pos (incl.toFun x)
  /-- Adjoined root of `g` inside `field`. -/
  root : AlgElem field.toFinAlgebra
  /-- Proof that `root` is an exact root of `g`. -/
  is_root : evalPolyRing incl.ringMap g root = 0
  /-- Strict lower bound `incl(l) < root`. -/
  gt_lower : ord.Pos (root - incl.toFun l)
  /-- Strict upper bound `root < incl(u)`. -/
  lt_upper : ord.Pos (incl.toFun u - root)

/-- Adjoin an ordered root of any nonzero `g ∈ F[X]` with `g(l) * g(u) < 0` (`l < u`)
inside an Archimedean ordered extension `L / F / ℚ`. -/
def adjoinOrderedRoot {dF : Nat} (F : FinFieldExt Rational dF)
    (ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (g : DensePolynomial (AlgElem F.toFinAlgebra)) (hgNz : g.isZero = false)
    (l u : AlgElem F.toFinAlgebra) (hlu : ordF.Pos (u - l))
    (hSign : ordF.Pos (-(g.eval l * g.eval u))) :
    OrderedRootExt F ordF g l u :=
  let facF := rationalFactorizer.liftFinFieldExt charZero_rational F
  let res := facF.factor g hgNz
  have hProdSign : ordF.Pos (-((factorListProd res.factors).eval l * (factorListProd res.factors).eval u)) := by
    have hL := res.eval_eq l
    have hU := res.eval_eq u
    rw [hL, hU] at hSign
    have hSc2Pos : ordF.Pos (res.scalar * res.scalar) := ordF.pos_sq res.scalar_ne_zero
    have hSc2Inv := ordF.pos_inv hSc2Pos
    have hSc2Cancel : (res.scalar * res.scalar) * (res.scalar * res.scalar)⁻¹ = 1 :=
      ExplicitField.mul_inv_cancel _ (ordF.pos_ne_zero hSc2Pos)
    have hM := ordF.pos_mul hSign hSc2Inv
    have hEq : -(res.scalar * (factorListProd res.factors).eval l *
          (res.scalar * (factorListProd res.factors).eval u)) * (res.scalar * res.scalar)⁻¹ =
        -((factorListProd res.factors).eval l * (factorListProd res.factors).eval u) := by
      calc _ = -((factorListProd res.factors).eval l * (factorListProd res.factors).eval u) *
            ((res.scalar * res.scalar) * (res.scalar * res.scalar)⁻¹) := by ring1
        _ = -((factorListProd res.factors).eval l * (factorListProd res.factors).eval u) * 1 := by rw [hSc2Cancel]
        _ = _ := by ring1
    rwa [hEq] at hM
  let fRes := findSignChangeFactor ordF l u res.factors hProdSign
  let p := fRes.val
  have hpMem : p ∈ res.factors := fRes.property.1
  have hpSign : ordF.Pos (-(p.eval l * p.eval u)) := fRes.property.2
  have hpNz : p.isZero = false := res.factors_nonzero p hpMem
  have hpDeg1 : 1 ≤ p.natDegree := res.factors_pos_deg p hpMem
  have hpIrred : PolyIrreducible p := res.factors_irred p hpMem
  have hDivides : ∀ {L : Type} [CommRing L] (φ : RingMap (AlgElem F.toFinAlgebra) L) (x : L),
      evalPolyRing φ p x = 0 → evalPolyRing φ g x = 0 := fun φ x hpx => by
    have hListMul : ∀ (fs : List (DensePolynomial (AlgElem F.toFinAlgebra))), p ∈ fs →
        evalPolyRing φ (factorListProd fs) x = 0 := by
      intro fs hmem
      induction fs with
      | nil => exact False.elim (List.not_mem_nil hmem)
      | cons hd tl ih =>
          change evalPolyRing φ (hd * factorListProd tl) x = 0
          rw [evalPolyRing_mul ordF.charZero]
          cases hmem with
          | head => rw [hpx, zero_mul]
          | tail _ h' => rw [ih h', mul_zero]
    have hEvalEq : ∀ t : AlgElem F.toFinAlgebra,
        g.eval t = (DensePolynomial.scale res.scalar (factorListProd res.factors)).eval t := fun t => by
      rw [DensePolynomial.eval_scale]; exact res.eval_eq t
    rw [evalPolyRing_eval_congr ordF.charZero φ x hEvalEq,
      evalPolyRing_scale ordF.charZero, hListMul res.factors hpMem, mul_zero]
  if hDeg1 : p.natDegree = 1 then
    -- Root already lies in `F`!
    let hEx := linear_root_in_interval ordF hpNz hDeg1 hlu hpSign
    -- Construct the root explicitly from `p.eval 0` and `p.eval 1`:
    let slope := p.eval 1 - p.eval 0
    have hSlopeNz : slope ≠ 0 := fun h0 => by
      obtain ⟨r, hr0, hrl, hru⟩ := hEx
      have hLen : p.normalize.coeffs.length = 2 := by
        have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz
        rw [hDeg1] at hC; exact hC.symm
      cases hCs : p.normalize.coeffs with
      | nil => rw [hCs] at hLen; cases hLen
      | cons a tl =>
          cases tl with
          | nil => rw [hCs] at hLen; cases hLen
          | cons b tl2 =>
              cases tl2 with
              | cons _ _ => rw [hCs] at hLen; cases hLen
              | nil =>
                  have haNz : a ≠ 0 := by
                    have hLc := DensePolynomial.leadingCoeff_ne_zero hpNz
                    unfold DensePolynomial.leadingCoeff at hLc; rw [hCs] at hLc; exact hLc
                  have hEval : ∀ t : AlgElem F.toFinAlgebra, p.eval t = a * t + b := fun t => by
                    rw [← DensePolynomial.eval_normalize p]
                    change p.normalize.coeffs.foldl (fun acc c => acc * t + c) 0 = a * t + b
                    rw [hCs]; change (0 * t + a) * t + b = a * t + b; ring1
                  have hSl : slope = a := by dsimp only [slope]; rw [hEval 1, hEval 0]; ring1
                  exact haNz (hSl ▸ h0)
    let r : AlgElem F.toFinAlgebra := -(p.eval 0) * slope⁻¹
    have hrSpec : p.eval r = 0 ∧ ordF.Pos (r - l) ∧ ordF.Pos (u - r) := by
      obtain ⟨r', hr'0, hr'l, hr'u⟩ := hEx
      have hLen : p.normalize.coeffs.length = 2 := by
        have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz
        rw [hDeg1] at hC; exact hC.symm
      cases hCs : p.normalize.coeffs with
      | nil => rw [hCs] at hLen; cases hLen
      | cons a tl =>
          cases tl with
          | nil => rw [hCs] at hLen; cases hLen
          | cons b tl2 =>
              cases tl2 with
              | cons _ _ => rw [hCs] at hLen; cases hLen
              | nil =>
                  have haNz : a ≠ 0 := by
                    have hLc := DensePolynomial.leadingCoeff_ne_zero hpNz
                    unfold DensePolynomial.leadingCoeff at hLc; rw [hCs] at hLc; exact hLc
                  have hEval : ∀ t : AlgElem F.toFinAlgebra, p.eval t = a * t + b := fun t => by
                    rw [← DensePolynomial.eval_normalize p]
                    change p.normalize.coeffs.foldl (fun acc c => acc * t + c) 0 = a * t + b
                    rw [hCs]; change (0 * t + a) * t + b = a * t + b; ring1
                  have hSl : slope = a := by dsimp only [slope]; rw [hEval 1, hEval 0]; ring1
                  have hP0 : p.eval 0 = b := by rw [hEval 0]; ring1
                  have hReq : r = r' := by
                    rw [hEval r'] at hr'0
                    have hCancel : a * a⁻¹ = 1 := ExplicitField.mul_inv_cancel a haNz
                    dsimp only [r]; rw [hSl, hP0]
                    calc -b * a⁻¹ = (a * r' - (a * r' + b)) * a⁻¹ := by ring1
                      _ = (a * r' - 0) * a⁻¹ := by rw [hr'0]
                      _ = r' * (a * a⁻¹) := by ring1
                      _ = r' * 1 := by rw [hCancel]
                      _ = r' := by ring1
                  rw [hReq]; exact ⟨hr'0, hr'l, hr'u⟩
    { dim := dF
      field := F
      ord := ordF
      incl := AlgHom.id F.toFinAlgebra
      incl_pos := fun h => h
      root := r
      is_root := hDivides (L := AlgElem F.toFinAlgebra) (AlgHom.id F.toFinAlgebra).ringMap r
        ((evalPolyRing_id p r).trans hrSpec.1)
      gt_lower := hrSpec.2.1
      lt_upper := hrSpec.2.2 }
  else
    have hpDeg2 : 2 ≤ p.natDegree := by omega0
    let E := monogenicFieldExt ordF.charZero p hpNz (Nat.le_trans (by decide) hpDeg2) hpIrred
    let ordE := archimedeanOrderedMonogenic ordF p hpNz hpDeg2 hpIrred l u hlu hpSign
    let L := towerFieldExt F E
    let ordL := archimedeanOrderedTower F E ordE
    let αE : AlgElem E.toFinAlgebra := monogenicGen ordF.charZero p hpNz (Nat.le_trans (by decide) hpDeg2) hpIrred
    let αL : AlgElem L.toFinAlgebra := toTowerElem αE
    let ι : AlgHom F.toFinAlgebra L.toFinAlgebra := towerIncl F E
    have hPRootE : evalPolyAlg p αE = 0 :=
      evalPolyAlg_monogenicGen ordF.charZero p hpNz (Nat.le_trans (by decide) hpDeg2) hpIrred
    have hPRootL : evalPolyRing ι.ringMap p αL = 0 := by
      have hGo : ∀ (cs : List (AlgElem F.toFinAlgebra)) (acc : AlgElem E.toFinAlgebra),
          (cs.map ι.ringMap.toFun).foldl (fun a c => a * αL + c) (toTowerElem acc) =
            toTowerElem (cs.foldl (fun a c => a * αE + AlgElem.scalar c) acc) := by
        intro cs
        induction cs with
        | nil => intro _; rfl
        | cons c rest ih =>
            intro acc
            rw [List.map_cons]
            change (rest.map ι.ringMap.toFun).foldl (fun a c => a * αL + c)
              (toTowerElem acc * αL + ι.toFun c) =
              toTowerElem (rest.foldl (fun a c => a * αE + AlgElem.scalar c) (acc * αE + AlgElem.scalar c))
            dsimp only [ι, αL]
            rw [towerIncl_apply, ← toTowerElem_mul, ← toTowerElem_add]
            exact ih _
      change (p.coeffs.map ι.ringMap.toFun).foldl (fun a c => a * αL + c) 0 = 0
      rw [← toTowerElem_zero, hGo p.coeffs 0]
      change toTowerElem (evalPolyAlg p αE) = toTowerElem 0
      rw [hPRootE]
    have hBounds := archimedeanOrderedMonogenic_gen_bounds ordF p hpNz hpDeg2 hpIrred l u hlu hpSign
    { dim := p.natDegree * dF
      field := L
      ord := ordL
      incl := ι
      incl_pos := fun {x} hx => by
        apply (archimedeanOrderedTower_pos_iff F E ordE _).mpr
        dsimp only [ι]; rw [towerIncl_apply, fromTowerElem_toTowerElem]
        exact archimedeanOrderedMonogenic_pos_scalar ordF p hpNz hpDeg2 hpIrred l u hlu hpSign hx
      root := αL
      is_root := hDivides (L := AlgElem L.toFinAlgebra) ι.ringMap αL hPRootL
      gt_lower := by
        apply (archimedeanOrderedTower_pos_iff F E ordE _).mpr
        have hSub : αL - ι.toFun l = toTowerElem (αE - AlgElem.scalar l) := by
          have h1 : αE - AlgElem.scalar l = αE + -(AlgElem.scalar l) := by ring1
          rw [h1, toTowerElem_add, toTowerElem_neg]; dsimp only [ι, αL]; rw [towerIncl_apply]; ring1
        rw [hSub, fromTowerElem_toTowerElem]; exact hBounds.1
      lt_upper := by
        apply (archimedeanOrderedTower_pos_iff F E ordE _).mpr
        have hSub : ι.toFun u - αL = toTowerElem (AlgElem.scalar u - αE) := by
          have h1 : AlgElem.scalar u - αE = AlgElem.scalar u + -αE := by ring1
          rw [h1, toTowerElem_add, toTowerElem_neg]; dsimp only [ι, αL]; rw [towerIncl_apply]; ring1
        rw [hSub, fromTowerElem_toTowerElem]; exact hBounds.2 }

/-- Deflate a polynomial `g ∈ F[X]` at a root `r ∈ F` via division by `X - r`. -/
private def deflateAtRoot {F : Type*} [ExplicitField F] [DecidableEq F]
    (hF : CharZeroField F) (g : DensePolynomial F) (hgNz : g.isZero = false)
    (r : F) (hr : g.eval r = 0) :
    { q : DensePolynomial F //
        q.isZero = false ∧
        q.natDegree + 1 = g.natDegree ∧
        ∀ x : F, g.eval x = (x - r) * q.eval x } :=
  let lin : DensePolynomial F := ⟨[1, -r]⟩
  have h10 : decide ((1 : F) = 0) = false := by
    cases h : decide ((1 : F) = 0) with
    | false => rfl
    | true => exact False.elim (one_ne_zero_of_charZero hF (of_decide_eq_true h))
  have hLinNorm : lin.normalize = lin := by
    unfold DensePolynomial.normalize lin; dsimp only
    change (⟨match decide ((1 : F) = 0) with
      | true => List.dropWhile (fun y => decide (y = 0)) [-r]
      | false => [1, -r]⟩ : DensePolynomial F) = _
    rw [h10]
  have hLinNz : lin.isZero = false := by unfold DensePolynomial.isZero; rw [hLinNorm]; rfl
  have hLinDeg : lin.natDegree = 1 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hLinNorm]; rfl
  have hLinEval : ∀ t : F, lin.eval t = t - r := fun t => by
    change (0 * t + 1) * t + (-r) = t - r; ring1
  let dm := DensePolynomial.divMod g lin
  have hRemEval : ∀ t : F, dm.remainder.eval t = 0 := by
    have hRemCnt := DensePolynomial.divMod_remainder_degreeCount_lt g lin hLinNz
    have hLinCnt : lin.degreeCount = 2 := by
      rw [← DensePolynomial.natDegree_add_one_eq_degreeCount hLinNz, hLinDeg]
    have hRemConst : ∀ t : F, dm.remainder.eval t = dm.remainder.eval r := by
      cases hRemZ : dm.remainder.isZero with
      | true =>
          intro t
          rw [DensePolynomial.eval_eq_zero_of_isZero hRemZ t, DensePolynomial.eval_eq_zero_of_isZero hRemZ r]
      | false =>
          have hDeg0 : dm.remainder.natDegree = 0 := by
            have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hRemZ
            have hLt' : dm.remainder.degreeCount < 2 := hLinCnt ▸ hRemCnt
            omega0
          intro t
          rw [eval_eq_const_of_deg0 hRemZ hDeg0 t, eval_eq_const_of_deg0 hRemZ hDeg0 r]
    have hAtR : dm.remainder.eval r = 0 := by
      have hEq := DensePolynomial.divMod_eval_equation g lin r
      rw [hr, hLinEval r, sub_self, zero_mul, add_zero] at hEq
      exact hEq
    intro t; rw [hRemConst t, hAtR]
  have hEq : ∀ x : F, g.eval x = (x - r) * dm.quotient.eval x := fun x => by
    have hD := DensePolynomial.divMod_eval_equation g lin x
    rw [hRemEval x, zero_add, hLinEval x] at hD
    exact hD.symm
  have hQuotNz : dm.quotient.isZero = false := by
    cases hQ : dm.quotient.isZero with
    | false => rfl
    | true =>
        exfalso
        have hEv0 : ∀ t : F, g.eval t = (0 : DensePolynomial F).eval t := fun t => by
          rw [hEq t, DensePolynomial.eval_eq_zero_of_isZero hQ t, mul_zero, DensePolynomial.eval_zero]
        have hN := charZero_normalize_eq_of_eval_eq hF hEv0
        unfold DensePolynomial.isZero at hgNz; rw [hN] at hgNz; exact Bool.noConfusion hgNz
  have hDegEq : dm.quotient.natDegree + 1 = g.natDegree := by
    have hNormEq := charZero_normalize_eq_of_eval_eq hF (p := g) (q := lin * dm.quotient) fun t => by
      rw [DensePolynomial.eval_mul, hLinEval t]; exact hEq t
    have hSum : lin.natDegree + dm.quotient.natDegree = g.natDegree := by
      rw [← charZero_natDegree_mul hLinNz hQuotNz,
        ← DensePolynomial.natDegree_normalize (lin * dm.quotient),
        ← hNormEq, DensePolynomial.natDegree_normalize]
    omega0
  ⟨dm.quotient, hQuotNz, hDegEq, hEq⟩

end TowerAndRoots

/-! ## Section 5: Pullback of automorphisms and algebraic depressed-quintic transposition -/

section QuinticTransposition

private def findFinOptRE : {m : Nat} → (p : Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, p =>
      if p 0 then some 0
      else match findFinOptRE (fun j : Fin m => p j.succ) with
        | some j => some j.succ
        | none => none

private theorem findFinOptRE_some : {m : Nat} → (p : Fin m → Bool) → {i : Fin m} →
    findFinOptRE p = some i → p i = true
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, p, i, hSome => by
      unfold findFinOptRE at hSome
      cases h0 : p 0 with
      | true =>
          rw [h0] at hSome
          injection hSome with hi; rw [← hi]; exact h0
      | false =>
          rw [h0] at hSome
          cases hRec : findFinOptRE (fun j : Fin m => p j.succ) with
          | none => rw [hRec] at hSome; cases hSome
          | some j =>
              rw [hRec] at hSome
              injection hSome with hi; rw [← hi]
              exact findFinOptRE_some (fun j : Fin m => p j.succ) hRec

private theorem findFinOptRE_none : {m : Nat} → (p : Fin m → Bool) →
    findFinOptRE p = none → ∀ i : Fin m, p i = false
  | 0, _, _, i => Fin.elim0 i
  | m + 1, p, hNone, i => by
      unfold findFinOptRE at hNone
      cases h0 : p 0 with
      | true => rw [h0] at hNone; cases hNone
      | false =>
          rw [h0] at hNone
          cases hRec : findFinOptRE (fun j : Fin m => p j.succ) with
          | some r => rw [hRec] at hNone; cases hNone
          | none =>
              cases i using Fin.cases with
              | zero => exact h0
              | succ j => exact findFinOptRE_none (fun j : Fin m => p j.succ) hRec j

private theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n)
    (hInj : ∀ a b : Fin n, f a = f b → a = b) : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  -- Simple constructive pigeonhole by induction on `n`:
  induction n with
  | zero => intro y; exact Fin.elim0 y
  | succ k ih =>
      intro y
      match hHit : findFinOptRE (fun x : Fin (k + 1) => decide (f x = y)) with
      | some x =>
          exact ⟨x, of_decide_eq_true (findFinOptRE_some (fun x : Fin (k + 1) => decide (f x = y)) hHit)⟩
      | none =>
        have hy : ¬ ∃ x : Fin (k + 1), f x = y := fun ⟨x, hx⟩ => by
          have hF := findFinOptRE_none (fun x : Fin (k + 1) => decide (f x = y)) hHit x
          rw [decide_eq_true hx] at hF; cases hF
        exfalso
        -- Since `y` is missed, `f` maps `Fin (k + 1)` injectively into `Fin k` (by skipping `y`), impossible!
        let skip (z : Fin (k + 1)) (hz : z ≠ y) : Fin k :=
          if hLt : z.val < y.val then ⟨z.val, by have := y.isLt; omega0⟩
          else ⟨z.val - 1, by
            have hNe : z.val ≠ y.val := fun h => hz (Fin.ext h)
            have := z.isLt; omega0⟩
        have hSkipInj : ∀ (z1 z2 : Fin (k + 1)) (h1 : z1 ≠ y) (h2 : z2 ≠ y),
            skip z1 h1 = skip z2 h2 → z1 = z2 := fun z1 z2 h1 h2 hEq => by
          dsimp only [skip] at hEq
          by_cases hLt1 : z1.val < y.val
          · rw [dite_eq_left hLt1] at hEq
            by_cases hLt2 : z2.val < y.val
            · rw [dite_eq_left hLt2] at hEq
              have hVal : z1.val = z2.val := congrArg (Fin.val (n := k)) hEq
              exact Fin.ext hVal
            · exfalso
              rw [dite_eq_right hLt2] at hEq
              have hV : z1.val = z2.val - 1 := congrArg (Fin.val (n := k)) hEq
              have hNe2 : z2.val ≠ y.val := fun h => h2 (Fin.ext h)
              omega0
          · rw [dite_eq_right hLt1] at hEq
            by_cases hLt2 : z2.val < y.val
            · exfalso
              rw [dite_eq_left hLt2] at hEq
              have hV : z1.val - 1 = z2.val := congrArg (Fin.val (n := k)) hEq
              have hNe1 : z1.val ≠ y.val := fun h => h1 (Fin.ext h)
              omega0
            · rw [dite_eq_right hLt2] at hEq
              have hV : z1.val - 1 = z2.val - 1 := congrArg (Fin.val (n := k)) hEq
              have hNe1 : z1.val ≠ y.val := fun h => h1 (Fin.ext h)
              have hNe2 : z2.val ≠ y.val := fun h => h2 (Fin.ext h)
              exact Fin.ext (by omega0)
        let g : Fin k → Fin k := fun i => skip (f i.castSucc) (fun h => hy ⟨i.castSucc, h⟩)
        have hgInj : ∀ a b : Fin k, g a = g b → a = b := fun a b hab => by
          have hfEq := hSkipInj (f a.castSucc) (f b.castSucc)
            (fun h => hy ⟨a.castSucc, h⟩) (fun h => hy ⟨b.castSucc, h⟩) hab
          have hCast := hInj a.castSucc b.castSucc hfEq
          have hVal : a.val = b.val := congrArg (Fin.val (n := k + 1)) hCast
          exact Fin.ext hVal
        let lastImg : Fin k := skip (f ⟨k, Nat.lt_succ_self k⟩) (fun h => hy ⟨⟨k, Nat.lt_succ_self k⟩, h⟩)
        obtain ⟨a, ha⟩ := ih g hgInj lastImg
        have hfEq := hSkipInj (f a.castSucc) (f ⟨k, Nat.lt_succ_self k⟩)
          (fun h => hy ⟨a.castSucc, h⟩) (fun h => hy ⟨⟨k, Nat.lt_succ_self k⟩, h⟩) ha
        have hIdxEq := hInj a.castSucc ⟨k, Nat.lt_succ_self k⟩ hfEq
        have hVal := congrArg Fin.val hIdxEq
        have haLt := a.isLt
        change a.val = k at hVal
        omega0

private theorem algHom_injective_of_field {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A1 : FinFieldExt K d1} {A2 : FinFieldExt K d2}
    (φ : AlgHom A1.toFinAlgebra A2.toFinAlgebra) :
    ∀ {x y : AlgElem A1.toFinAlgebra}, φ.toFun x = φ.toFun y → x = y := by
  intro x y hxy
  by_cases h : x = y
  · exact h
  · exfalso
    have hSubNz : x - y ≠ 0 := fun h0 => h (by
      calc x = (x - y) + y := by ring1
        _ = 0 + y := by rw [h0]
        _ = y := zero_add _)
    have hNeg : φ.toFun (-y) = -φ.toFun y := by
      have hz : φ.toFun (-y) + φ.toFun y = 0 := by rw [← φ.map_add, neg_add_cancel, φ.map_zero]
      calc φ.toFun (-y) = (φ.toFun (-y) + φ.toFun y) - φ.toFun y := by ring1
        _ = 0 - φ.toFun y := by rw [hz]
        _ = -φ.toFun y := by ring1
    have hSub0 : φ.toFun (x - y) = 0 := by
      have hSubEq : x - y = x + (-y) := by ring1
      rw [hSubEq, φ.map_add, hNeg, hxy, add_neg_cancel]
    have hInv := ExplicitField.mul_inv_cancel (x - y) hSubNz
    have h10 : (1 : AlgElem A2.toFinAlgebra) = 0 := by
      calc (1 : AlgElem A2.toFinAlgebra) = φ.toFun 1 := φ.map_one.symm
        _ = φ.toFun ((x - y) * (x - y)⁻¹) := by rw [hInv]
        _ = φ.toFun (x - y) * φ.toFun (x - y)⁻¹ := φ.map_mul _ _
        _ = 0 * φ.toFun (x - y)⁻¹ := by rw [hSub0]
        _ = 0 := zero_mul _
    exact A2.one_ne_zero (congrArg AlgElem.val h10)

private def findFinMatchRE : {n : Nat} → (P : Fin n → Prop) → [DecidablePred P] →
    (∃ i : Fin n, P i) → { i : Fin n // P i }
  | 0, _, _, h => False.elim (let ⟨i, _⟩ := h; Fin.elim0 i)
  | k + 1, P, inst, h =>
      if h0 : P 0 then ⟨0, h0⟩
      else
        let recRes := @findFinMatchRE k (fun j => P j.succ) (fun j => inst j.succ) (by
          obtain ⟨i, hi⟩ := h
          cases i using Fin.cases with
          | zero => exact False.elim (h0 hi)
          | succ j => exact ⟨j, hi⟩)
        ⟨recRes.val.succ, recRes.property⟩

private theorem ringProdFin_zero_of_exists_re {R : Type*} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (i : Fin n) → f i = 0 → ringProdFin f = 0
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, hi => by
      cases i using Fin.cases with
      | zero => change f 0 * ringProdFin (fun j => f j.succ) = 0; rw [hi, zero_mul]
      | succ j =>
          change f 0 * ringProdFin (fun k => f k.succ) = 0
          rw [ringProdFin_zero_of_exists_re (fun k => f k.succ) j hi, mul_zero]

private theorem ringProdFin_eq_zero_re {F : Type*} [ExplicitField F] [DecidableEq F]
    (h10 : (1 : F) ≠ 0) :
    {n : Nat} → (f : Fin n → F) → ringProdFin f = 0 → ∃ i : Fin n, f i = 0
  | 0, _, h => False.elim (h10 h)
  | _ + 1, f, h => by
      change f 0 * ringProdFin (fun j => f j.succ) = 0 at h
      by_cases h0 : f 0 = 0
      · exact ⟨0, h0⟩
      · have hTail : ringProdFin (fun j => f j.succ) = 0 := by
          have hInv := ExplicitField.mul_inv_cancel (f 0) h0
          calc ringProdFin (fun j => f j.succ)
              = (f 0 * (f 0)⁻¹) * ringProdFin (fun j => f j.succ) := by rw [hInv, one_mul]
            _ = (f 0)⁻¹ * (f 0 * ringProdFin (fun j => f j.succ)) := by ring1
            _ = (f 0)⁻¹ * 0 := by rw [h]
            _ = 0 := mul_zero _
        obtain ⟨j, hj⟩ := ringProdFin_eq_zero_re h10 (fun j => f j.succ) hTail
        exact ⟨j.succ, hj⟩

/-- **Pullback of Automorphisms to Any Splitting Field**:
Given a squarefree nonzero `f ∈ K[X]`, any splitting field `S : SplittingFieldData f`, any
extension `L : FinFieldExt K dL` in which `f` splits into pairwise distinct roots `rL`, and any
`K`-algebra endomorphism `conj : AlgHom L L`, there exist an injective `φ : AlgHom S.field L`
and a Galois automorphism `σ : Fin S.autGroup.order` satisfying `φ (σ x) = conj (φ x)` for all `x`. -/
theorem splittingField_pullback_aut {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {f : DensePolynomial K} (hfNz : f.isZero = false)
    (hfSq : (gcd f (derivative f)).natDegree = 0)
    (S : SplittingFieldData f)
    {dL : Nat} (L : FinFieldExt K dL)
    (rL : Fin f.natDegree → AlgElem L.toFinAlgebra)
    (hSplitsL : ∀ x : AlgElem L.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - rL i)
    (hDistL : ∀ i j : Fin f.natDegree, i ≠ j → rL i ≠ rL j)
    (conj : AlgHom L.toFinAlgebra L.toFinAlgebra) :
    ∃ (φ : AlgHom S.field.toFinAlgebra L.toFinAlgebra) (σ : Fin S.autGroup.order),
      (∀ x y : AlgElem S.field.toFinAlgebra, φ.toFun x = φ.toFun y → x = y) ∧
      (∀ x : AlgElem S.field.toFinAlgebra, φ.toFun ((S.autGroup.aut σ).toFun x) = conj.toFun (φ.toFun x)) := by
  let S0 := splittingFieldOfSquarefree hK facK f hfNz hfSq
  have hNodupS : ∀ i j : Fin f.natDegree, i ≠ j → S.roots i ≠ S.roots j :=
    roots_nodup_of_squarefree hK hfNz hfSq S.roots S.splits
  have hNodup0 : ∀ i j : Fin f.natDegree, i ≠ j → S0.roots i ≠ S0.roots j :=
    roots_nodup_of_squarefree hK hfNz hfSq S0.roots S0.splits
  let allS := splittingFieldOfSquarefree_allHoms hK facK f hfNz hfSq S.field S.roots S.splits hNodupS
  let allL := splittingFieldOfSquarefree_allHoms hK facK f hfNz hfSq L rL hSplitsL hDistL
  let φS : AlgHom S0.field.toFinAlgebra S.field.toFinAlgebra := allS.val ⟨0, S0.dim_pos⟩
  let φL : AlgHom S0.field.toFinAlgebra L.toFinAlgebra := allL.val ⟨0, S0.dim_pos⟩
  have hφSInj : ∀ {x y}, φS.toFun x = φS.toFun y → x = y := algHom_injective_of_field φS
  have hφLInj : ∀ {x y}, φL.toFun x = φL.toFun y → x = y := algHom_injective_of_field φL
  let embS : AlgEmbedding S0.field.toFinAlgebra S.field.toFinAlgebra :=
    { toAlgHom := φS, injective := hφSInj }
  -- Step 1: Every root `S.roots i` is in the image of `φS` (injective map `Fin n → Fin n` is surjective):
  have hLcNz : f.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hfNz
  have hLcS : AlgElem.scalar (A := S.field.toFinAlgebra) f.leadingCoeff ≠ 0 := fun h0 =>
    hLcNz (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
  have hRootImg : ∀ j : Fin f.natDegree, ∃ i : Fin f.natDegree, φS.toFun (S0.roots j) = S.roots i := fun j => by
    have hR0 : evalPolyAlg f (S0.roots j) = 0 := by
      rw [S0.splits (S0.roots j),
        ringProdFin_zero_of_exists_re (fun u => S0.roots j - S0.roots u) j (sub_self _), mul_zero]
    have hImg0 : evalPolyAlg f (φS.toFun (S0.roots j)) = 0 := by
      rw [← evalPolyAlg_hom φS f (S0.roots j), hR0, φS.map_zero]
    rw [S.splits] at hImg0
    have hProd0 : ringProdFin (fun i : Fin f.natDegree => φS.toFun (S0.roots j) - S.roots i) = 0 := by
      have hInv := ExplicitField.mul_inv_cancel (AlgElem.scalar (A := S.field.toFinAlgebra) f.leadingCoeff) hLcS
      let prod := ringProdFin (fun i : Fin f.natDegree => φS.toFun (S0.roots j) - S.roots i)
      calc prod
          = (AlgElem.scalar f.leadingCoeff * (AlgElem.scalar f.leadingCoeff)⁻¹) * prod := by rw [hInv, one_mul]
        _ = (AlgElem.scalar f.leadingCoeff)⁻¹ * (AlgElem.scalar f.leadingCoeff * prod) := by ring1
        _ = (AlgElem.scalar f.leadingCoeff)⁻¹ * 0 := by rw [hImg0]
        _ = 0 := mul_zero _
    obtain ⟨i, hi0⟩ := ringProdFin_eq_zero_re
      (fun h1 => S.field.one_ne_zero (congrArg AlgElem.val h1)) _ hProd0
    exact ⟨i, by calc φS.toFun (S0.roots j) = (φS.toFun (S0.roots j) - S.roots i) + S.roots i := by ring1
      _ = 0 + S.roots i := by rw [hi0]
      _ = S.roots i := zero_add _⟩
  let rootMap : Fin f.natDegree → Fin f.natDegree := fun j =>
    (findFinMatchRE (fun i : Fin f.natDegree => φS.toFun (S0.roots j) = S.roots i) (hRootImg j)).val
  have hRootMapSpec : ∀ j, φS.toFun (S0.roots j) = S.roots (rootMap j) := fun j =>
    (findFinMatchRE (fun i : Fin f.natDegree => φS.toFun (S0.roots j) = S.roots i) (hRootImg j)).property
  have hRootMapInj : ∀ j1 j2, rootMap j1 = rootMap j2 → j1 = j2 := fun j1 j2 hEq => by
    by_cases h : j1 = j2
    · exact h
    · exfalso
      have hR : φS.toFun (S0.roots j1) = φS.toFun (S0.roots j2) := by
        rw [hRootMapSpec j1, hRootMapSpec j2, hEq]
      exact hNodup0 j1 j2 h (hφSInj hR)
  -- Step 2: `S.autGroup.stabilizer embS` is trivial (`{id}`), so `S0.dim = S.dim`!
  let stab := S.autGroup.stabilizer embS
  have hStabEqId : ∀ g : Fin S.autGroup.order, stab.mem g = true → g = S.autGroup.id := fun g hg => by
    apply S.autGroup.faithful
    apply S.gen_unique S.field (S.autGroup.aut g) (S.autGroup.aut S.autGroup.id)
    intro i
    obtain ⟨j, hj⟩ := fin_surj_of_inj rootMap hRootMapInj i
    rw [← hj, ← hRootMapSpec j, S.autGroup.aut_id]
    exact (S.autGroup.mem_stabilizer_iff embS g).mp hg (S0.roots j)
  have hStabCard : stab.card = 1 := by
    have hMemIff : ∀ g : Fin S.autGroup.order, stab.mem g = decide (g = S.autGroup.id) := fun g => by
      cases h : stab.mem g with
      | true =>
          have hEq := hStabEqId g h
          subst hEq; symm; exact decide_eq_true rfl
      | false =>
          cases hD : decide (g = S.autGroup.id) with
          | false => rfl
          | true =>
              exfalso
              have hEq : g = S.autGroup.id := of_decide_eq_true hD
              rw [hEq, stab.mem_id] at h; exact Bool.noConfusion h
    have hCountOne : ∀ (m : Nat) (id0 : Fin m) (p : Fin m → Bool),
        (∀ x : Fin m, p x = decide (x = id0)) → countFin p = 1 := by
      intro m
      induction m with
      | zero => intro id0; exact Fin.elim0 id0
      | succ k ih =>
          intro id0 p hp
          unfold countFin
          cases id0 using Fin.cases with
          | zero =>
              have h0 : p ⟨0, Nat.zero_lt_succ k⟩ = true := by
                rw [hp ⟨0, Nat.zero_lt_succ k⟩]; exact decide_eq_true rfl
              rw [h0]; dsimp only [boolToNat]
              have hRest0 : ∀ (q : Nat) (f : Fin q → Bool), (∀ x, f x = false) → countFin f = 0 := by
                intro q
                induction q with
                | zero => intro _ _; rfl
                | succ t iht =>
                    intro f hf
                    unfold countFin
                    rw [hf ⟨0, Nat.zero_lt_succ t⟩]; dsimp only [boolToNat]
                    rw [iht (fun j => f j.succ) (fun j => hf j.succ)]
              rw [hRest0 k (fun j => p j.succ) (fun j => by
                rw [hp j.succ]
                cases hD : decide (j.succ = 0) with
                | false => rfl
                | true => exfalso; cases congrArg Fin.val (of_decide_eq_true hD))]
          | succ id' =>
              have h0 : p ⟨0, Nat.zero_lt_succ k⟩ = false := by
                rw [hp ⟨0, Nat.zero_lt_succ k⟩]
                cases hD : decide ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = id'.succ) with
                | false => rfl
                | true => exfalso; cases congrArg Fin.val (of_decide_eq_true hD)
              rw [h0]; dsimp only [boolToNat]
              rw [Nat.zero_add]
              exact ih id' (fun j => p j.succ) (fun j => by
                rw [hp j.succ]
                by_cases hj : j = id'
                · subst hj; rw [decide_eq_true rfl, decide_eq_true rfl]
                · have hNe : j.succ ≠ id'.succ := fun h => hj (Fin.succ_inj.mp h)
                  have hF1 : decide (j.succ = id'.succ) = false := by
                    cases hd : decide (j.succ = id'.succ) with
                    | false => rfl | true => exact False.elim (hNe (of_decide_eq_true hd))
                  have hF2 : decide (j = id') = false := by
                    cases hd : decide (j = id') with
                    | false => rfl | true => exact False.elim (hj (of_decide_eq_true hd))
                  rw [hF1, hF2])
    exact hCountOne S.autGroup.order S.autGroup.id stab.mem hMemIff
  have hDimEq : S0.dim = S.dim := by
    have h1 := S.autGroup.dim_eq_fixedDim_stabilizer hK S.isGalois embS
    have h2 := S.autGroup.artin_card_mul_fixedDim hK stab
    rw [hStabCard, one_mul] at h2
    exact h1.trans h2
  -- Step 3: Invert `φS` to get `iso : AlgIso S0.field S.field`, and define `φ := φL ∘ iso.invHom`!
  let iso : AlgIso S0.field.toFinAlgebra S.field.toFinAlgebra :=
    algIso_of_injective_eq_dim S0.field S.field φS hφSInj hDimEq
  let φ : AlgHom S.field.toFinAlgebra L.toFinAlgebra := φL.comp iso.invHom
  -- Step 4: Pigeonhole on `allL` gives `g0 ∈ S0.autGroup` with `conj ∘ φL = φL ∘ S0.autGroup.aut g0`!
  let mapL : Fin S0.dim → Fin S0.dim := fun a =>
    let g0 : Fin S0.autGroup.order := ⟨a.val, S0.order_eq.symm ▸ a.isLt⟩
    (findFinMatchRE (fun b : Fin S0.dim =>
        ∀ i : Fin S0.dim, (allL.val b).toFun (AlgElem.basisVec i) =
          (φL.comp (S0.autGroup.aut g0)).toFun (AlgElem.basisVec i))
      (let ⟨b, hb⟩ := allL.property.2 (φL.comp (S0.autGroup.aut g0)); ⟨b, fun i => hb _⟩)).val
  have hMapLSpec : ∀ (a : Fin S0.dim) (x : AlgElem S0.field.toFinAlgebra),
      (allL.val (mapL a)).toFun x = φL.toFun ((S0.autGroup.aut ⟨a.val, S0.order_eq.symm ▸ a.isLt⟩).toFun x) := by
    intro a x
    have hBasis : ∀ i : Fin S0.dim, (allL.val (mapL a)).toFun (AlgElem.basisVec i) =
        (φL.comp (S0.autGroup.aut ⟨a.val, S0.order_eq.symm ▸ a.isLt⟩)).toFun (AlgElem.basisVec i) :=
      (findFinMatchRE (fun b : Fin S0.dim =>
          ∀ i : Fin S0.dim, (allL.val b).toFun (AlgElem.basisVec i) =
            (φL.comp (S0.autGroup.aut ⟨a.val, S0.order_eq.symm ▸ a.isLt⟩)).toFun (AlgElem.basisVec i))
        _).property
    have hX := AlgElem.eq_sumFin_basisVec x
    let rhsHom := φL.comp (S0.autGroup.aut ⟨a.val, S0.order_eq.symm ▸ a.isLt⟩)
    change (allL.val (mapL a)).toFun x = rhsHom.toFun x
    rw [hX, (allL.val (mapL a)).map_sumFin, rhsHom.map_sumFin]
    apply sumFin_congr; intro i
    rw [(allL.val (mapL a)).map_smul, rhsHom.map_smul, hBasis i]
  have hMapLInj : ∀ a1 a2 : Fin S0.dim, mapL a1 = mapL a2 → a1 = a2 := fun a1 a2 hEq => by
    have hAutEq : (⟨a1.val, S0.order_eq.symm ▸ a1.isLt⟩ : Fin S0.autGroup.order) =
        ⟨a2.val, S0.order_eq.symm ▸ a2.isLt⟩ := by
      apply S0.autGroup.faithful; intro x
      apply hφLInj
      rw [← hMapLSpec a1 x, ← hMapLSpec a2 x, hEq]
    have hVal : a1.val = a2.val := congrArg (fun u : Fin S0.autGroup.order => u.val) hAutEq
    exact Fin.ext hVal
  obtain ⟨bConj, hbConj⟩ := allL.property.2 (conj.comp φL)
  obtain ⟨aConj, haConj⟩ := fin_surj_of_inj mapL hMapLInj bConj
  let g0 : Fin S0.autGroup.order := ⟨aConj.val, S0.order_eq.symm ▸ aConj.isLt⟩
  have hg0Spec : ∀ x : AlgElem S0.field.toFinAlgebra,
      φL.toFun ((S0.autGroup.aut g0).toFun x) = conj.toFun (φL.toFun x) := fun x => by
    rw [← hMapLSpec aConj x, haConj]; exact hbConj x
  -- Step 5: Pigeonhole on `allS` gives `σ ∈ S.autGroup` intertwining `iso.toHom` and `S0.autGroup.aut g0`!
  let mapS : Fin S0.dim → Fin S0.dim := fun a =>
    let gS : Fin S.autGroup.order := ⟨a.val, (S.order_eq.trans hDimEq.symm).symm ▸ a.isLt⟩
    (findFinMatchRE (fun b : Fin S0.dim =>
        ∀ i : Fin S0.dim, (allS.val b).toFun (AlgElem.basisVec i) =
          ((S.autGroup.aut gS).comp iso.toHom).toFun (AlgElem.basisVec i))
      (let ⟨b, hb⟩ := allS.property.2 ((S.autGroup.aut gS).comp iso.toHom); ⟨b, fun i => hb _⟩)).val
  have hMapSSpec : ∀ (a : Fin S0.dim) (x : AlgElem S0.field.toFinAlgebra),
      (allS.val (mapS a)).toFun x =
        (S.autGroup.aut ⟨a.val, (S.order_eq.trans hDimEq.symm).symm ▸ a.isLt⟩).toFun (iso.toHom.toFun x) := by
    intro a x
    let gS : Fin S.autGroup.order := ⟨a.val, (S.order_eq.trans hDimEq.symm).symm ▸ a.isLt⟩
    have hBasis : ∀ i : Fin S0.dim, (allS.val (mapS a)).toFun (AlgElem.basisVec i) =
        ((S.autGroup.aut gS).comp iso.toHom).toFun (AlgElem.basisVec i) :=
      (findFinMatchRE (fun b : Fin S0.dim =>
          ∀ i : Fin S0.dim, (allS.val b).toFun (AlgElem.basisVec i) =
            ((S.autGroup.aut gS).comp iso.toHom).toFun (AlgElem.basisVec i))
        _).property
    have hX := AlgElem.eq_sumFin_basisVec x
    let rhsHom := (S.autGroup.aut gS).comp iso.toHom
    change (allS.val (mapS a)).toFun x = rhsHom.toFun x
    rw [hX, (allS.val (mapS a)).map_sumFin, rhsHom.map_sumFin]
    apply sumFin_congr; intro i
    rw [(allS.val (mapS a)).map_smul, rhsHom.map_smul, hBasis i]
  have hMapSInj : ∀ a1 a2 : Fin S0.dim, mapS a1 = mapS a2 → a1 = a2 := fun a1 a2 hEq => by
    have hAutEq : (⟨a1.val, (S.order_eq.trans hDimEq.symm).symm ▸ a1.isLt⟩ : Fin S.autGroup.order) =
        ⟨a2.val, (S.order_eq.trans hDimEq.symm).symm ▸ a2.isLt⟩ := by
      apply S.autGroup.faithful; intro y
      rw [← iso.right_inv y]
      have h1 := hMapSSpec a1 (iso.invHom.toFun y)
      have h2 := hMapSSpec a2 (iso.invHom.toFun y)
      rw [← h1, ← h2, hEq]
    have hVal : a1.val = a2.val := congrArg (fun u : Fin S.autGroup.order => u.val) hAutEq
    exact Fin.ext hVal
  obtain ⟨bSig, hbSig⟩ := allS.property.2 (iso.toHom.comp (S0.autGroup.aut g0))
  obtain ⟨aSig, haSig⟩ := fin_surj_of_inj mapS hMapSInj bSig
  let σ : Fin S.autGroup.order := ⟨aSig.val, (S.order_eq.trans hDimEq.symm).symm ▸ aSig.isLt⟩
  refine ⟨φ, σ, fun x y hxy => algHom_injective_of_field φ hxy, fun y => ?_⟩
  have hSigOn : (S.autGroup.aut σ).toFun y = iso.toHom.toFun ((S0.autGroup.aut g0).toFun (iso.invHom.toFun y)) := by
    have h1 := hMapSSpec aSig (iso.invHom.toFun y)
    have h2 := hbSig (iso.invHom.toFun y)
    rw [iso.right_inv y] at h1
    rw [haSig] at h1
    exact h1.symm.trans h2
  change φL.toFun (iso.invHom.toFun ((S.autGroup.aut σ).toFun y)) = conj.toFun (φL.toFun (iso.invHom.toFun y))
  rw [hSigOn, iso.left_inv, hg0Spec]

private theorem quad_irred_of_neg_disc {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : ArchimedeanOrderedField F) (B C : F)
    (hDiscNeg : ord.Pos (4 * C - B * B)) :
    let q : DensePolynomial F := ⟨[1, B, C]⟩
    q.isZero = false ∧ q.natDegree = 2 ∧ PolyIrreducible q := by
  let q : DensePolynomial F := ⟨[1, B, C]⟩
  have h10 : decide ((1 : F) = 0) = false := by
    cases h : decide ((1 : F) = 0) with
    | false => rfl
    | true => exact False.elim (one_ne_zero_of_charZero ord.charZero (of_decide_eq_true h))
  have hQNorm : q.normalize = q := by
    unfold DensePolynomial.normalize q; dsimp only
    change (⟨match decide ((1 : F) = 0) with
      | true => List.dropWhile (fun y => decide (y = 0)) [B, C]
      | false => [1, B, C]⟩ : DensePolynomial F) = _
    rw [h10]
  have hQNz : q.isZero = false := by unfold DensePolynomial.isZero; rw [hQNorm]; rfl
  have hQDeg : q.natDegree = 2 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hQNorm]; rfl
  have hQEval : ∀ x : F, q.eval x = x * x + B * x + C := fun x => by
    change ((0 * x + 1) * x + B) * x + C = x * x + B * x + C; ring1
  have hNoRoot : ∀ x : F, q.eval x ≠ 0 := fun x hx0 => by
    have h4 : (4 : F) * q.eval x = (2 * x + B) * (2 * x + B) + (4 * C - B * B) := by
      rw [hQEval x]; ring1
    rw [hx0, mul_zero] at h4
    have hSqNonneg : ord.Nonneg ((2 * x + B) * (2 * x + B)) := by
      by_cases hz : 2 * x + B = 0
      · rw [hz, zero_mul]; exact Or.inl rfl
      · exact Or.inr (ord.pos_sq hz)
    have hSumPos : ord.Pos ((2 * x + B) * (2 * x + B) + (4 * C - B * B)) := by
      have hComm : (2 * x + B) * (2 * x + B) + (4 * C - B * B) =
          (4 * C - B * B) + (2 * x + B) * (2 * x + B) := by ring1
      rw [hComm]; exact ord.pos_add_nonneg hDiscNeg hSqNonneg
    rw [← h4] at hSumPos
    exact ord.not_pos_zero hSumPos
  refine ⟨hQNz, hQDeg, fun a b haNz hbNz hEq => ?_⟩
  have hNormEq := charZero_normalize_eq_of_eval_eq ord.charZero (p := q) (q := a * b) fun t =>
    (hEq t).trans (DensePolynomial.eval_mul _ _ t).symm
  have hSum : a.natDegree + b.natDegree = 2 := by
    rw [← charZero_natDegree_mul haNz hbNz,
      ← DensePolynomial.natDegree_normalize (a * b), ← hNormEq, DensePolynomial.natDegree_normalize, hQDeg]
  by_cases ha0 : a.natDegree = 0
  · exact Or.inl ha0
  · by_cases hb0 : b.natDegree = 0
    · exact Or.inr hb0
    · exfalso
      have ha1 : a.natDegree = 1 := by omega0
      have hLen : a.normalize.coeffs.length = 2 := by
        have hC := DensePolynomial.natDegree_add_one_eq_degreeCount haNz
        rw [ha1] at hC; exact hC.symm
      cases hCs : a.normalize.coeffs with
      | nil => rw [hCs] at hLen; cases hLen
      | cons u tl =>
          cases tl with
          | nil => rw [hCs] at hLen; cases hLen
          | cons v tl2 =>
              cases tl2 with
              | cons _ _ => rw [hCs] at hLen; cases hLen
              | nil =>
                  have huNz : u ≠ 0 := by
                    have hLc := DensePolynomial.leadingCoeff_ne_zero haNz
                    unfold DensePolynomial.leadingCoeff at hLc; rw [hCs] at hLc; exact hLc
                  have hAEval : ∀ t : F, a.eval t = u * t + v := fun t => by
                    rw [← DensePolynomial.eval_normalize a]
                    change a.normalize.coeffs.foldl (fun acc c => acc * t + c) 0 = u * t + v
                    rw [hCs]; change (0 * t + u) * t + v = u * t + v; ring1
                  let r : F := -v * u⁻¹
                  have hAR : a.eval r = 0 := by
                    rw [hAEval r]; dsimp only [r]
                    have hCancel := ExplicitField.mul_inv_cancel u huNz
                    calc u * (-v * u⁻¹) + v = -v * (u * u⁻¹) + v := by ring1
                      _ = -v * 1 + v := by rw [hCancel]
                      _ = 0 := by ring1
                  exact hNoRoot r (by rw [hEq r, hAR, zero_mul])

set_option genInjectivity false in
/-- Packaged three ordered roots and negative-discriminant quadratic cofactor for `X^5 + c1 X + c0`. -/
private structure QuinticThreeRoots (c1 c0 : Rational) where
  dim : Nat
  field : FinFieldExt Rational dim
  ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  r1 : AlgElem field.toFinAlgebra
  r2 : AlgElem field.toFinAlgebra
  r3 : AlgElem field.toFinAlgebra
  bQ : AlgElem field.toFinAlgebra
  cQ : AlgElem field.toFinAlgebra
  disc_neg : ord.Pos (4 * cQ - bQ * bQ)
  factor_eq : ∀ x : AlgElem field.toFinAlgebra,
    evalPolyAlg (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) x =
      (x - r1) * ((x - r2) * ((x - r3) * (x * x + bQ * x + cQ)))

set_option genInjectivity false in
/-- Packaged algebraic splitting extension and conjugation automorphism for `X^5 + c1 X + c0`. -/
private structure QuinticConjModel (c1 c0 : Rational) where
  dim : Nat
  field : FinFieldExt Rational dim
  roots : Fin 5 → AlgElem field.toFinAlgebra
  splits : ∀ x : AlgElem field.toFinAlgebra,
    evalPolyAlg (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) x =
      ringProdFin fun i : Fin 5 => x - roots i
  conj : AlgHom field.toFinAlgebra field.toFinAlgebra
  conj_on_roots : ∀ j : Fin 5,
    conj.toFun (roots j) = roots (swapIndices ⟨3, by decide⟩ ⟨4, by decide⟩ j)

/-- Rational outer bound `1 + |a| + |b| + |c1| + |c0|` for a depressed quintic `X^5 + c1 X + c0`. -/
private def quinticOuterBound (c1 c0 a b : Rational) : Rational :=
  let ordQ := ArchimedeanOrderedField.rationalArchimedeanOrderedField
  1 + ordQ.abs a + ordQ.abs b + ordQ.abs c1 + ordQ.abs c0

/-- Core sign proof for `X^5 + c1 X + c0` at `±M` given abstract `M ≥ 1` and `M > |c1| + |c0|`. -/
private theorem depressed_quintic_outer_signs (c1 c0 M : Rational)
    (hMGe1 : ArchimedeanOrderedField.rationalArchimedeanOrderedField.Le 1 M)
    (hMSubC1 : ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos
      (M - ArchimedeanOrderedField.rationalArchimedeanOrderedField.abs c1 -
        ArchimedeanOrderedField.rationalArchimedeanOrderedField.abs c0)) :
    ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos
      ((⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational).eval M) ∧
    ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos
      (-((⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational).eval (-M))) := by
  let f : DensePolynomial Rational := ⟨[1, 0, 0, 0, c1, c0]⟩
  have hfEval : ∀ x : Rational, f.eval x = x ^ 5 + c1 * x + c0 := fun x => by
    change (((((0 * x + 1) * x + 0) * x + 0) * x + 0) * x + c1) * x + c0 = _; ring1
  let ordQ := ArchimedeanOrderedField.rationalArchimedeanOrderedField
  have hPosOfLe : ∀ {x y : Rational}, ordQ.Pos x → ordQ.Le x y → ordQ.Pos y := fun {x y} hx hxy => by
    have hSum := ordQ.pos_add_nonneg hx hxy
    have hEq : x + (y - x) = y := by ring1
    rwa [hEq] at hSum
  have hMPos : ordQ.Pos M := hPosOfLe ordQ.pos_one hMGe1
  have hM4GeM : ordQ.Le M (M ^ 4) := by
    have hM2 : ordQ.Le 1 (M * M) := by
      have h1 := ordQ.mul_le_mul_of_nonneg_right hMGe1 (Or.inr ordQ.pos_one)
      have h2 := ordQ.mul_le_mul_of_nonneg_left (Or.inr hMPos) hMGe1
      rw [one_mul] at h1; exact ordQ.le_trans h1 h2
    have hM3 : ordQ.Le 1 (M * M * M) := by
      have h1 := ordQ.mul_le_mul_of_nonneg_right hM2 (Or.inr hMPos)
      rw [one_mul] at h1; exact ordQ.le_trans hMGe1 h1
    have h := ordQ.mul_le_mul_of_nonneg_left (Or.inr hMPos) hM3
    have hL : M * 1 = M := by ring1
    have hR : M * (M * M * M) = M ^ 4 := by ring1
    rwa [hL, hR] at h
  have hTailPos : ordQ.Pos (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0) := by
    have h1 : ordQ.Le (M * (M - ordQ.abs c1)) (M * (M ^ 4 - ordQ.abs c1)) :=
      ordQ.mul_le_mul_of_nonneg_left (Or.inr hMPos) (by
        change ordQ.Nonneg ((M ^ 4 - ordQ.abs c1) - (M - ordQ.abs c1))
        have hEq : (M ^ 4 - ordQ.abs c1) - (M - ordQ.abs c1) = M ^ 4 - M := by ring1
        rw [hEq]; exact hM4GeM)
    have h2 : ordQ.Le (M - ordQ.abs c1) (M * (M - ordQ.abs c1)) := by
      have hPosMC1 : ordQ.Pos (M - ordQ.abs c1) := by
        have hEq : M - ordQ.abs c1 = (M - ordQ.abs c1 - ordQ.abs c0) + ordQ.abs c0 := by ring1
        rw [hEq]; exact ordQ.pos_add_nonneg hMSubC1 (ordQ.abs_nonneg c0)
      have h := ordQ.mul_le_mul_of_nonneg_right hMGe1 (Or.inr hPosMC1)
      rwa [one_mul] at h
    have h3 := ordQ.le_trans h2 h1
    have h4 : ordQ.Pos (M * (M ^ 4 - ordQ.abs c1) - ordQ.abs c0) :=
      hPosOfLe hMSubC1 (by
        change ordQ.Nonneg ((M * (M ^ 4 - ordQ.abs c1) - ordQ.abs c0) - (M - ordQ.abs c1 - ordQ.abs c0))
        have hEq : (M * (M ^ 4 - ordQ.abs c1) - ordQ.abs c0) - (M - ordQ.abs c1 - ordQ.abs c0) =
            M * (M ^ 4 - ordQ.abs c1) - (M - ordQ.abs c1) := by ring1
        rw [hEq]; exact h3)
    have hEq : M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0 = M * (M ^ 4 - ordQ.abs c1) - ordQ.abs c0 := by ring1
    rwa [hEq]
  have hfMPos : ordQ.Pos (f.eval M) := by
    rw [hfEval M]
    have hLe : ordQ.Le (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0) (M ^ 5 + c1 * M + c0) := by
      change ordQ.Nonneg ((M ^ 5 + c1 * M + c0) - (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0))
      have hEq : (M ^ 5 + c1 * M + c0) - (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0) =
          (ordQ.abs c1 - (-c1)) * M + (ordQ.abs c0 - (-c0)) := by ring1
      rw [hEq]
      exact ordQ.nonneg_add (ordQ.nonneg_mul (ordQ.neg_le_abs c1) (Or.inr hMPos)) (ordQ.neg_le_abs c0)
    exact hPosOfLe hTailPos hLe
  have hfNegMNeg : ordQ.Pos (-(f.eval (-M))) := by
    rw [hfEval (-M)]
    have hLe : ordQ.Le (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0) (-((-M) ^ 5 + c1 * (-M) + c0)) := by
      change ordQ.Nonneg ((-((-M) ^ 5 + c1 * (-M) + c0)) - (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0))
      have hEq : (-((-M) ^ 5 + c1 * (-M) + c0)) - (M ^ 5 - ordQ.abs c1 * M - ordQ.abs c0) =
          (ordQ.abs c1 + c1) * M + (ordQ.abs c0 - c0) := by ring1
      rw [hEq]
      have hC1 : ordQ.Nonneg (ordQ.abs c1 + c1) := by
        have h : ordQ.Nonneg (ordQ.abs c1 - (-c1)) := ordQ.neg_le_abs c1
        have hE : ordQ.abs c1 - (-c1) = ordQ.abs c1 + c1 := by ring1
        rwa [hE] at h
      exact ordQ.nonneg_add (ordQ.nonneg_mul hC1 (Or.inr hMPos)) (ordQ.le_abs c0)
    exact hPosOfLe hTailPos hLe
  exact ⟨hfMPos, hfNegMNeg⟩

/-- Compute a rational outer bound `M` with `-M < a`, `b < M`, `f(-M) < 0`, `f(M) > 0`. -/
private theorem depressed_quintic_outer_bounds (c1 c0 a b : Rational) :
    let f : DensePolynomial Rational := ⟨[1, 0, 0, 0, c1, c0]⟩
    let ordQ := ArchimedeanOrderedField.rationalArchimedeanOrderedField
    let M := quinticOuterBound c1 c0 a b
    ordQ.Pos (a - (-M)) ∧ ordQ.Pos (M - b) ∧ ordQ.Pos (f.eval M) ∧ ordQ.Pos (-(f.eval (-M))) := by
  let ordQ := ArchimedeanOrderedField.rationalArchimedeanOrderedField
  let M := quinticOuterBound c1 c0 a b
  have hMDef : M = 1 + ordQ.abs a + ordQ.abs b + ordQ.abs c1 + ordQ.abs c0 := rfl
  have hMGe1 : ordQ.Le 1 M := by
    change ordQ.Nonneg (M - 1)
    have hEq : M - 1 = ordQ.abs a + ordQ.abs b + ordQ.abs c1 + ordQ.abs c0 := by rw [hMDef]; ring1
    rw [hEq]
    exact ordQ.nonneg_add (ordQ.nonneg_add (ordQ.nonneg_add (ordQ.abs_nonneg a) (ordQ.abs_nonneg b))
      (ordQ.abs_nonneg c1)) (ordQ.abs_nonneg c0)
  have hNegMLtA : ordQ.Pos (a - (-M)) := by
    have h1 : ordQ.Le (-a) (ordQ.abs a) := ordQ.neg_le_abs a
    have h2 : ordQ.Pos (M - ordQ.abs a) := by
      have hEq : M - ordQ.abs a = 1 + (ordQ.abs b + ordQ.abs c1 + ordQ.abs c0) := by rw [hMDef]; ring1
      rw [hEq]
      exact ordQ.pos_add_nonneg ordQ.pos_one
        (ordQ.nonneg_add (ordQ.nonneg_add (ordQ.abs_nonneg b) (ordQ.abs_nonneg c1)) (ordQ.abs_nonneg c0))
    have h3 : ordQ.Pos (M - (-a)) := ordQ.lt_of_le_of_lt h1 h2
    have hEq : a - (-M) = M - (-a) := by ring1
    rwa [hEq]
  have hBLtM : ordQ.Pos (M - b) := by
    have h1 : ordQ.Le b (ordQ.abs b) := ordQ.le_abs b
    have h2 : ordQ.Pos (M - ordQ.abs b) := by
      have hEq : M - ordQ.abs b = 1 + (ordQ.abs a + ordQ.abs c1 + ordQ.abs c0) := by rw [hMDef]; ring1
      rw [hEq]
      exact ordQ.pos_add_nonneg ordQ.pos_one
        (ordQ.nonneg_add (ordQ.nonneg_add (ordQ.abs_nonneg a) (ordQ.abs_nonneg c1)) (ordQ.abs_nonneg c0))
    exact ordQ.lt_of_le_of_lt h1 h2
  have hMSubC1 : ordQ.Pos (M - ordQ.abs c1 - ordQ.abs c0) := by
    have hEq : M - ordQ.abs c1 - ordQ.abs c0 = 1 + (ordQ.abs a + ordQ.abs b) := by rw [hMDef]; ring1
    rw [hEq]
    exact ordQ.pos_add_nonneg ordQ.pos_one (ordQ.nonneg_add (ordQ.abs_nonneg a) (ordQ.abs_nonneg b))
  obtain ⟨hfMPos, hfNegMNeg⟩ := depressed_quintic_outer_signs c1 c0 M hMGe1 hMSubC1
  exact ⟨hNegMLtA, hBLtM, hfMPos, hfNegMNeg⟩

/-- Extract the monic quadratic cofactor `x^2 + bQ x + cQ` and its negative discriminant in `K3`. -/
private def quintic_extract_quad_cofactor {d3 : Nat} (K3 : FinFieldExt Rational d3)
    (ord3 : ArchimedeanOrderedField (AlgElem K3.toFinAlgebra))
    (c1 c0 : Rational) (r1 r2 r3 : AlgElem K3.toFinAlgebra)
    (hr1LtR2 : ord3.Pos (r2 - r1))
    (qRaw : DensePolynomial (AlgElem K3.toFinAlgebra)) (hqRawNz : qRaw.isZero = false)
    (hFactor : ∀ x : AlgElem K3.toFinAlgebra,
      evalPolyAlg (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) x =
        (x - r1) * ((x - r2) * ((x - r3) * qRaw.eval x))) :
    QuinticThreeRoots c1 c0 := by
  let f3 : DensePolynomial (AlgElem K3.toFinAlgebra) :=
    ⟨[1, 0, 0, 0, AlgElem.scalar c1, AlgElem.scalar c0]⟩
  have h10 : decide ((1 : AlgElem K3.toFinAlgebra) = 0) = false := by
    cases h : decide ((1 : AlgElem K3.toFinAlgebra) = 0) with
    | false => rfl
    | true => exact False.elim (K3.one_ne_zero (congrArg AlgElem.val (of_decide_eq_true h)))
  have hF3Norm : f3.normalize = f3 := by
    unfold f3 DensePolynomial.normalize; dsimp only
    change (⟨match decide ((1 : AlgElem K3.toFinAlgebra) = 0) with
      | true => List.dropWhile (fun y => decide (y = 0)) [0, 0, 0, AlgElem.scalar c1, AlgElem.scalar c0]
      | false => [1, 0, 0, 0, AlgElem.scalar c1, AlgElem.scalar c0]⟩ : DensePolynomial _) = _
    rw [h10]
  have hf3Eval : ∀ x : AlgElem K3.toFinAlgebra,
      f3.eval x = evalPolyAlg (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) x := fun x => by
    have h1 : f3.eval x = x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
      change (((((0 * x + 1) * x + 0) * x + 0) * x + 0) * x + AlgElem.scalar c1) * x + AlgElem.scalar c0 = _; ring1
    have h2 : evalPolyAlg (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) x =
        x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
      change (((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar 0) * x +
        AlgElem.scalar 0) * x + AlgElem.scalar c1) * x + AlgElem.scalar c0 = _
      rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
    exact h1.trans h2.symm
  have hF3Q : ∀ x : AlgElem K3.toFinAlgebra,
      f3.eval x = (x - r1) * ((x - r2) * ((x - r3) * qRaw.eval x)) := fun x =>
    (hf3Eval x).trans (hFactor x)
  let s1 : AlgElem K3.toFinAlgebra := r1 + r2 + r3
  let s2 : AlgElem K3.toFinAlgebra := r1 * r2 + r1 * r3 + r2 * r3
  let s3 : AlgElem K3.toFinAlgebra := r1 * r2 * r3
  have hQRawDeg : qRaw.natDegree = 2 := by
    have hf3Deg : f3.natDegree = 5 := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hF3Norm]; rfl
    let cub : DensePolynomial (AlgElem K3.toFinAlgebra) := ⟨[1, -s1, s2, -s3]⟩
    have hCubNorm : cub.normalize = cub := by
      unfold cub DensePolynomial.normalize; dsimp only
      change (⟨match decide ((1 : AlgElem K3.toFinAlgebra) = 0) with
        | true => List.dropWhile (fun y => decide (y = 0)) [-s1, s2, -s3]
        | false => [1, -s1, s2, -s3]⟩ : DensePolynomial _) = _
      rw [h10]
    have hCubNz : cub.isZero = false := by unfold DensePolynomial.isZero; rw [hCubNorm]; rfl
    have hCubDeg : cub.natDegree = 3 := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hCubNorm]; rfl
    have hNormEq := charZero_normalize_eq_of_eval_eq ord3.charZero (p := f3) (q := cub * qRaw) fun t => by
      rw [DensePolynomial.eval_mul, hF3Q t]
      have hC : cub.eval t = (t - r1) * (t - r2) * (t - r3) := by
        change (((0 * t + 1) * t + (-s1)) * t + s2) * t + (-s3) = _
        dsimp only [s1, s2, s3]; ring1
      rw [hC]; ring1
    have hSum : cub.natDegree + qRaw.natDegree = f3.natDegree := by
      rw [← charZero_natDegree_mul hCubNz hqRawNz,
        ← DensePolynomial.natDegree_normalize (cub * qRaw), ← hNormEq, DensePolynomial.natDegree_normalize]
    omega0
  have hQRawLen : qRaw.normalize.coeffs.length = 3 := by
    have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hqRawNz
    rw [hQRawDeg] at hC; exact hC.symm
  cases hQCs : qRaw.normalize.coeffs with
  | nil => rw [hQCs] at hQRawLen; cases hQRawLen
  | cons aQ tl1 =>
      cases tl1 with
      | nil => rw [hQCs] at hQRawLen; cases hQRawLen
      | cons bQ tl2 =>
          cases tl2 with
          | nil => rw [hQCs] at hQRawLen; cases hQRawLen
          | cons cQ tl3 =>
              cases tl3 with
              | cons _ _ => rw [hQCs] at hQRawLen; cases hQRawLen
              | nil =>
                  have hQRawEval : ∀ x : AlgElem K3.toFinAlgebra,
                      qRaw.eval x = aQ * (x * x) + bQ * x + cQ := fun x => by
                    rw [← DensePolynomial.eval_normalize qRaw]
                    change qRaw.normalize.coeffs.foldl (fun acc c => acc * x + c) 0 = _
                    rw [hQCs]; change ((0 * x + aQ) * x + bQ) * x + cQ = _; ring1
                  let prod5 : DensePolynomial (AlgElem K3.toFinAlgebra) :=
                    ⟨[aQ, bQ - aQ * s1, cQ - bQ * s1 + aQ * s2,
                      -(cQ * s1) + bQ * s2 - aQ * s3, cQ * s2 - bQ * s3, -(cQ * s3)]⟩
                  have hEv5 : ∀ x : AlgElem K3.toFinAlgebra, f3.eval x = prod5.eval x := fun x => by
                    rw [hF3Q x, hQRawEval x]
                    change (x - r1) * ((x - r2) * ((x - r3) * (aQ * (x * x) + bQ * x + cQ))) =
                      (((((0 * x + aQ) * x + (bQ - aQ * s1)) * x + (cQ - bQ * s1 + aQ * s2)) * x +
                        (-(cQ * s1) + bQ * s2 - aQ * s3)) * x + (cQ * s2 - bQ * s3)) * x + (-(cQ * s3))
                    dsimp only [s1, s2, s3]; ring1
                  have hNorm5 := charZero_normalize_eq_of_eval_eq ord3.charZero hEv5
                  have haQNz : aQ ≠ 0 := by
                    have hLc := DensePolynomial.leadingCoeff_ne_zero hqRawNz
                    unfold DensePolynomial.leadingCoeff at hLc; rw [hQCs] at hLc; exact hLc
                  have haQDec : decide (aQ = 0) = false := by
                    cases h : decide (aQ = 0) with
                    | false => rfl
                    | true => exact False.elim (haQNz (of_decide_eq_true h))
                  have hProd5Norm : prod5.normalize = prod5 := by
                    unfold prod5 DensePolynomial.normalize List.dropWhile
                    rw [haQDec]
                  rw [hF3Norm, hProd5Norm] at hNorm5
                  have hCsEq := congrArg DensePolynomial.coeffs hNorm5
                  have haQ1 : (1 : AlgElem K3.toFinAlgebra) = aQ := by injection hCsEq
                  have hC4 : (0 : AlgElem K3.toFinAlgebra) = bQ - aQ * s1 := by
                    injection hCsEq with _ h1; injection h1
                  have hC3 : (0 : AlgElem K3.toFinAlgebra) = cQ - bQ * s1 + aQ * s2 := by
                    injection hCsEq with _ h1; injection h1 with _ h2; injection h2
                  have hbQEq : bQ = s1 := by
                    rw [← haQ1, one_mul] at hC4
                    calc bQ = (bQ - s1) + s1 := by ring1
                      _ = 0 + s1 := by rw [← hC4]
                      _ = s1 := zero_add _
                  have hcQEq : cQ = s1 * s1 - s2 := by
                    rw [← haQ1, hbQEq, one_mul] at hC3
                    calc cQ = (cQ - s1 * s1 + s2) + (s1 * s1 - s2) := by ring1
                      _ = 0 + (s1 * s1 - s2) := by rw [← hC3]
                      _ = s1 * s1 - s2 := zero_add _
                  have hDiscEq : 4 * cQ - bQ * bQ =
                      bQ * bQ + 2 * (r1 * r1 + r2 * r2 + r3 * r3) := by
                    rw [hcQEq, hbQEq]; dsimp only [s1, s2]; ring1
                  have hDiscPos : ord3.Pos (4 * cQ - bQ * bQ) := by
                    rw [hDiscEq]
                    have hR12Pos : ord3.Pos (r1 * r1 + r2 * r2) := by
                      by_cases hr10 : r1 = 0
                      · have hr2Nz : r2 ≠ 0 := fun hr20 => by
                          rw [hr10, hr20] at hr1LtR2
                          have h0 : (0 : AlgElem K3.toFinAlgebra) - 0 = 0 := by ring1
                          rw [h0] at hr1LtR2; exact ord3.not_pos_zero hr1LtR2
                        rw [hr10, zero_mul, zero_add]; exact ord3.pos_sq hr2Nz
                      · have hr2Nonneg : ord3.Nonneg (r2 * r2) :=
                          if hr20 : r2 = 0 then by rw [hr20, zero_mul]; exact Or.inl rfl
                          else Or.inr (ord3.pos_sq hr20)
                        exact ord3.pos_add_nonneg (ord3.pos_sq hr10) hr2Nonneg
                    have hr3Nonneg : ord3.Nonneg (r3 * r3) :=
                      if hr30 : r3 = 0 then by rw [hr30, zero_mul]; exact Or.inl rfl
                      else Or.inr (ord3.pos_sq hr30)
                    have hBqNonneg : ord3.Nonneg (bQ * bQ) :=
                      if hb0 : bQ = 0 then by rw [hb0, zero_mul]; exact Or.inl rfl
                      else Or.inr (ord3.pos_sq hb0)
                    have h2Pos : ord3.Pos (2 : AlgElem K3.toFinAlgebra) := two_pos_of_ord ord3
                    have hSumPos : ord3.Pos (2 * (r1 * r1 + r2 * r2 + r3 * r3)) :=
                      ord3.pos_mul h2Pos (ord3.pos_add_nonneg hR12Pos hr3Nonneg)
                    have hComm : bQ * bQ + 2 * (r1 * r1 + r2 * r2 + r3 * r3) =
                        2 * (r1 * r1 + r2 * r2 + r3 * r3) + bQ * bQ := by ring1
                    rw [hComm]; exact ord3.pos_add_nonneg hSumPos hBqNonneg
                  exact
                    { dim := d3
                      field := K3
                      ord := ord3
                      r1 := r1
                      r2 := r2
                      r3 := r3
                      bQ := bQ
                      cQ := cQ
                      disc_neg := hDiscPos
                      factor_eq := fun x => by
                        rw [hFactor x, hQRawEval x, ← haQ1, one_mul] }

/-- Algebra homomorphisms preserve negation. -/
private theorem algHom_neg {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (x : AlgElem A) : φ.toFun (-x) = -(φ.toFun x) := by
  have hz : φ.toFun (-x) + φ.toFun x = 0 := by
    rw [← φ.map_add, neg_add_cancel, φ.map_zero]
  calc φ.toFun (-x) = (φ.toFun (-x) + φ.toFun x) - φ.toFun x := by ring1
    _ = 0 - φ.toFun x := by rw [hz]
    _ = -(φ.toFun x) := by ring1

/-- Algebra homomorphisms preserve subtraction. -/
private theorem algHom_sub {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (x y : AlgElem A) : φ.toFun x - φ.toFun y = φ.toFun (x - y) := by
  have hS : x - y = x + (-y) := by ring1
  rw [hS, φ.map_add, algHom_neg]; ring1

/-- Algebra homomorphisms fix embedded scalars. -/
private theorem algHom_scalar {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (c : K) : φ.toFun (AlgElem.scalar c) = AlgElem.scalar c := by
  change φ.toFun (AlgElem.smul c 1) = AlgElem.smul c 1
  rw [φ.map_smul, φ.map_one]

set_option genInjectivity false in
/-- Positivity, interval-bracket and deflation-factorization laws for an ordered deflated step. -/
private structure OrderedDeflatedStepLaws {dF : Nat} (F : FinFieldExt Rational dF)
    (ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (g : DensePolynomial (AlgElem F.toFinAlgebra)) (l u : AlgElem F.toFinAlgebra)
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (incl : AlgHom F.toFinAlgebra field.toFinAlgebra)
    (root : AlgElem field.toFinAlgebra)
    (cofactor : DensePolynomial (AlgElem field.toFinAlgebra)) : Prop where
  /-- The inclusion preserves positivity. -/
  incl_pos : ∀ {x : AlgElem F.toFinAlgebra}, ordF.Pos x → ord.Pos (incl.toFun x)
  /-- The adjoined root exceeds the embedded lower endpoint. -/
  gt_lower : ord.Pos (root - incl.toFun l)
  /-- The adjoined root lies below the embedded upper endpoint. -/
  lt_upper : ord.Pos (incl.toFun u - root)
  /-- The deflated cofactor is nonzero. -/
  cofactor_nz : cofactor.isZero = false
  /-- Exact linear-factor deflation identity. -/
  factor_eq : ∀ x : AlgElem field.toFinAlgebra,
    evalPolyRing incl.ringMap g x = (x - root) * cofactor.eval x

set_option genInjectivity false in
/-- Packaged result of adjoining an ordered root of `g ∈ F[X]` on `(l, u)` and deflating `g`. -/
private structure OrderedDeflatedStep {dF : Nat} (F : FinFieldExt Rational dF)
    (ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (g : DensePolynomial (AlgElem F.toFinAlgebra)) (l u : AlgElem F.toFinAlgebra) where
  /-- Extension degree over `ℚ`. -/
  dim : Nat
  /-- Extended finite field over `ℚ`. -/
  field : FinFieldExt Rational dim
  /-- Archimedean order on the extended field. -/
  ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  /-- Field inclusion from `F` into `field`. -/
  incl : AlgHom F.toFinAlgebra field.toFinAlgebra
  /-- The adjoined ordered root of `g`. -/
  root : AlgElem field.toFinAlgebra
  /-- The deflated cofactor polynomial. -/
  cofactor : DensePolynomial (AlgElem field.toFinAlgebra)
  /-- Positivity, bracket and factorization laws for the deflated step. -/
  laws : OrderedDeflatedStepLaws F ordF g l u field ord incl root cofactor

namespace OrderedDeflatedStep

/-- The inclusion preserves positivity. -/
private theorem incl_pos {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) :
    ∀ {x : AlgElem F.toFinAlgebra}, ordF.Pos x → st.ord.Pos (st.incl.toFun x) :=
  st.laws.incl_pos

/-- The adjoined root exceeds the embedded lower endpoint. -/
private theorem gt_lower {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) :
    st.ord.Pos (st.root - st.incl.toFun l) :=
  st.laws.gt_lower

/-- The adjoined root lies below the embedded upper endpoint. -/
private theorem lt_upper {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) :
    st.ord.Pos (st.incl.toFun u - st.root) :=
  st.laws.lt_upper

/-- The deflated cofactor is nonzero. -/
private theorem cofactor_nz {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) :
    st.cofactor.isZero = false :=
  st.laws.cofactor_nz

/-- Exact linear-factor deflation identity. -/
private theorem factor_eq {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) :
    ∀ x : AlgElem st.field.toFinAlgebra,
      evalPolyRing st.incl.ringMap g x = (x - st.root) * st.cofactor.eval x :=
  st.laws.factor_eq

end OrderedDeflatedStep

/-- Adjoin an ordered root of `g ∈ F[X]` on `(l, u)` and deflate by `(X - root)`. -/
private def adjoinAndDeflateOrderedRoot {dF : Nat} (F : FinFieldExt Rational dF)
    (ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (g : DensePolynomial (AlgElem F.toFinAlgebra)) (hgNz : g.isZero = false)
    (l u : AlgElem F.toFinAlgebra) (hlu : ordF.Pos (u - l))
    (hSign : ordF.Pos (-(g.eval l * g.eval u))) :
    OrderedDeflatedStep F ordF g l u := by
  let ext := adjoinOrderedRoot F ordF g hgNz l u hlu hSign
  let gExt : DensePolynomial (AlgElem ext.field.toFinAlgebra) := mapDensePoly ext.incl.toFun g
  have hgExtEval : ∀ x : AlgElem ext.field.toFinAlgebra,
      gExt.eval x = evalPolyRing ext.incl.ringMap g x := fun x => by
    have h1 := evalPolyRing_mapDensePoly ext.incl.ringMap (RingMap.id _) g x
    rw [evalPolyRing_id] at h1; exact h1.symm
  have hgExtNz : gExt.isZero = false := by
    have hInj : ∀ x : AlgElem F.toFinAlgebra, ext.incl.toFun x = 0 → x = 0 := fun x hx =>
      algHom_injective_of_field ext.incl (hx.trans ext.incl.map_zero.symm)
    cases h : gExt.isZero with
    | false => rfl
    | true =>
        exfalso
        have hEv0 : ∀ t : AlgElem F.toFinAlgebra, g.eval t = 0 := fun t => by
          apply hInj
          have hC := evalPolyRing_comp ext.incl.ringMap (RingMap.id _) g t
          rw [evalPolyRing_id] at hC
          have hZ := DensePolynomial.eval_eq_zero_of_isZero h (ext.incl.toFun t)
          rw [hgExtEval] at hZ
          exact hC.trans hZ
        have hN := charZero_normalize_eq_of_eval_eq ordF.charZero (p := g) (q := 0) fun t =>
          (hEv0 t).trans (DensePolynomial.eval_zero t).symm
        unfold DensePolynomial.isZero at hgNz; rw [hN] at hgNz; exact Bool.noConfusion hgNz
  have hgExtRoot : gExt.eval ext.root = 0 := by rw [hgExtEval]; exact ext.is_root
  let defl := deflateAtRoot ext.ord.charZero gExt hgExtNz ext.root hgExtRoot
  exact
    { dim := ext.dim
      field := ext.field
      ord := ext.ord
      incl := ext.incl
      root := ext.root
      cofactor := defl.val
      laws :=
        { incl_pos := ext.incl_pos
          gt_lower := ext.gt_lower
          lt_upper := ext.lt_upper
          cofactor_nz := defl.property.1
          factor_eq := fun x => by rw [← hgExtEval x]; exact defl.property.2.2 x } }

/-- Evaluate a deflated step at an image point `st.incl.toFun t`. -/
private theorem deflated_eval_at_incl {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) (t : AlgElem F.toFinAlgebra) :
    st.incl.toFun (g.eval t) = (st.incl.toFun t - st.root) * st.cofactor.eval (st.incl.toFun t) := by
  have hC := evalPolyRing_comp st.incl.ringMap (RingMap.id _) g t
  rw [evalPolyRing_id] at hC
  exact hC.trans (st.factor_eq (st.incl.toFun t))

/-- Preserve positivity of a polynomial value after deflating at a root strictly below `t`. -/
private theorem deflated_pos_of_gt {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) {t : AlgElem F.toFinAlgebra}
    (ht : st.ord.Pos (st.incl.toFun t - st.root)) (hPos : ordF.Pos (g.eval t)) :
    st.ord.Pos (st.cofactor.eval (st.incl.toFun t)) :=
  st.ord.pos_of_pos_mul_left ht (by rw [← deflated_eval_at_incl st t]; exact st.incl_pos hPos)

/-- Preserve negativity of a polynomial value after deflating at a root strictly below `t`. -/
private theorem deflated_neg_of_gt {dF : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) {t : AlgElem F.toFinAlgebra}
    (ht : st.ord.Pos (st.incl.toFun t - st.root)) (hNeg : ordF.Pos (-(g.eval t))) :
    st.ord.Pos (-(st.cofactor.eval (st.incl.toFun t))) :=
  st.ord.pos_of_pos_mul_left ht (by
    have hEq : (st.incl.toFun t - st.root) * (-(st.cofactor.eval (st.incl.toFun t))) =
        st.incl.toFun (-(g.eval t)) := by
      rw [algHom_neg, deflated_eval_at_incl st t]; ring1
    rw [hEq]; exact st.incl_pos hNeg)

/-- Push a deflated step's factorization forward along a subsequent algebra homomorphism `ψ`. -/
private theorem deflated_factor_push {dF d2 : Nat} {F : FinFieldExt Rational dF}
    {ordF : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {g : DensePolynomial (AlgElem F.toFinAlgebra)} {l u : AlgElem F.toFinAlgebra}
    (st : OrderedDeflatedStep F ordF g l u) {F2 : FinFieldExt Rational d2}
    (ψ : AlgHom st.field.toFinAlgebra F2.toFinAlgebra) (x : AlgElem F2.toFinAlgebra) :
    evalPolyRing (ψ.comp st.incl).ringMap g x =
      (x - ψ.toFun st.root) * evalPolyRing ψ.ringMap st.cofactor x := by
  let gExt : DensePolynomial (AlgElem st.field.toFinAlgebra) := mapDensePoly st.incl.toFun g
  have hMap : evalPolyRing (ψ.comp st.incl).ringMap g x = evalPolyRing ψ.ringMap gExt x :=
    (evalPolyRing_mapDensePoly st.incl.ringMap ψ.ringMap g x).symm
  rw [hMap]
  have hCon := evalPolyRing_eval_congr st.ord.charZero ψ.ringMap x (p := gExt)
    (q := (⟨[1, -st.root]⟩ : DensePolynomial _) * st.cofactor) fun t => by
    have hEv : gExt.eval t = evalPolyRing st.incl.ringMap g t := by
      have h1 := evalPolyRing_mapDensePoly st.incl.ringMap (RingMap.id _) g t
      rw [evalPolyRing_id] at h1; exact h1.symm
    rw [hEv, st.factor_eq t, DensePolynomial.eval_mul]
    change _ = ((0 * t + 1) * t + (-st.root)) * st.cofactor.eval t; ring1
  rw [hCon, evalPolyRing_mul st.ord.charZero]
  congr 1
  change (0 * x + ψ.toFun 1) * x + ψ.toFun (-st.root) = x - ψ.toFun st.root
  rw [ψ.map_one, algHom_neg]; ring1

/-- Construct an ordered extension `K3 / ℚ` containing three ordered roots and a
negative-discriminant quadratic cofactor for `X^5 + c1 X + c0`. -/
private def depressed_quintic_three_roots (c1 c0 a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational).eval a)
    (hb : (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational).eval b < (0 : Rational)) :
    QuinticThreeRoots c1 c0 := by
  let f : DensePolynomial Rational := ⟨[1, 0, 0, 0, c1, c0]⟩
  have hfEval : ∀ x : Rational, f.eval x = x ^ 5 + c1 * x + c0 := fun x => by
    change (((((0 * x + 1) * x + 0) * x + 0) * x + 0) * x + c1) * x + c0 = _; ring1
  let ordQ := ArchimedeanOrderedField.rationalArchimedeanOrderedField
  let M : Rational := quinticOuterBound c1 c0 a b
  obtain ⟨hNegMLtA, hBLtM, hfMPos, hfNegMNeg⟩ := depressed_quintic_outer_bounds c1 c0 a b
  have hAPos : ordQ.Pos (f.eval a) := ha
  have hBNeg : ordQ.Pos (-(f.eval b)) := by
    have h := (lt_iff_zero_lt_sub (f.eval b) 0).mp hb
    have hEq : (0 : Rational) - f.eval b = -(f.eval b) := by ring1
    rwa [hEq] at h
  have hABPos : ordQ.Pos (b - a) := (lt_iff_zero_lt_sub a b).mp hab
  let F0 := baseFieldExt Rational (by decide +kernel)
  let ord0 := baseRationalArchimedeanField
  let sc0 (q : Rational) : AlgElem F0.toFinAlgebra := AlgElem.scalar q
  have hSc0Pos : ∀ {q : Rational}, ordQ.Pos q → ord0.Pos (sc0 q) :=
    fun positive => baseRationalArchimedeanField_scalar_pos positive
  have hSc0Sub : ∀ p q : Rational, sc0 p - sc0 q = sc0 (p - q) := fun p q => by
    have h1 : p - q = p + (-q) := by ring1
    dsimp only [sc0]; rw [h1, AlgElem.scalar_add, AlgElem.scalar_neg]; ring1
  let f0 : DensePolynomial (AlgElem F0.toFinAlgebra) := mapDensePoly sc0 f
  have hSc0Eval : ∀ q : Rational, f0.eval (sc0 q) = sc0 (f.eval q) := fun q => by
    have hF0 : ∀ x : AlgElem F0.toFinAlgebra, f0.eval x = x ^ 5 + sc0 c1 * x + sc0 c0 := fun x => by
      change (((((0 * x + sc0 1) * x + sc0 0) * x + sc0 0) * x + sc0 0) * x + sc0 c1) * x + sc0 c0 = _
      dsimp only [sc0]; rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
    rw [hF0 (sc0 q), hfEval q]
    dsimp only [sc0]
    rw [← AlgElem.scalar_pow q 5, ← AlgElem.scalar_mul, ← AlgElem.scalar_add, ← AlgElem.scalar_add]
  have hf0Nz : f0.isZero = false := by
    have h10 : decide ((1 : AlgElem F0.toFinAlgebra) = 0) = false := by
      cases h : decide ((1 : AlgElem F0.toFinAlgebra) = 0) with
      | false => rfl
      | true => exact False.elim (F0.one_ne_zero (congrArg AlgElem.val (of_decide_eq_true h)))
    have hN : f0.normalize = ⟨[1, 0, 0, 0, sc0 c1, sc0 c0]⟩ := by
      change (⟨[sc0 1, sc0 0, sc0 0, sc0 0, sc0 c1, sc0 c0]⟩ : DensePolynomial _).normalize = _
      have hS1 : sc0 1 = 1 := AlgElem.scalar_one
      have hS0 : sc0 0 = 0 := AlgElem.scalar_zero
      rw [hS1, hS0]; unfold DensePolynomial.normalize List.dropWhile; rw [h10]
    unfold DensePolynomial.isZero; rw [hN]; rfl
  have hSign1 : ord0.Pos (-(f0.eval (sc0 (-M)) * f0.eval (sc0 a))) := by
    rw [hSc0Eval (-M), hSc0Eval a]
    have hEq : -(sc0 (f.eval (-M)) * sc0 (f.eval a)) = sc0 (-(f.eval (-M)) * f.eval a) := by
      dsimp only [sc0]; rw [AlgElem.scalar_mul, AlgElem.scalar_neg]; ring1
    rw [hEq]; exact hSc0Pos (ordQ.pos_mul hfNegMNeg hAPos)
  let st1 := adjoinAndDeflateOrderedRoot F0 ord0 f0 hf0Nz (sc0 (-M)) (sc0 a)
    (by rw [hSc0Sub]; exact hSc0Pos hNegMLtA) hSign1
  have hA1GtR1 : st1.ord.Pos (st1.incl.toFun (sc0 a) - st1.root) := st1.lt_upper
  have hB1GtA1 : st1.ord.Pos (st1.incl.toFun (sc0 b) - st1.incl.toFun (sc0 a)) := by
    rw [algHom_sub, hSc0Sub]; exact st1.incl_pos (hSc0Pos hABPos)
  have hM1GtB1 : st1.ord.Pos (st1.incl.toFun (sc0 M) - st1.incl.toFun (sc0 b)) := by
    rw [algHom_sub, hSc0Sub]; exact st1.incl_pos (hSc0Pos hBLtM)
  have hB1GtR1 : st1.ord.Pos (st1.incl.toFun (sc0 b) - st1.root) := st1.ord.lt_trans hA1GtR1 hB1GtA1
  have hM1GtR1 : st1.ord.Pos (st1.incl.toFun (sc0 M) - st1.root) := st1.ord.lt_trans hB1GtR1 hM1GtB1
  have hg1A : st1.ord.Pos (st1.cofactor.eval (st1.incl.toFun (sc0 a))) :=
    deflated_pos_of_gt st1 hA1GtR1 (by rw [hSc0Eval a]; exact hSc0Pos hAPos)
  have hg1B : st1.ord.Pos (-(st1.cofactor.eval (st1.incl.toFun (sc0 b)))) :=
    deflated_neg_of_gt st1 hB1GtR1 (by
      rw [hSc0Eval b]; dsimp only [sc0]; rw [← AlgElem.scalar_neg]; exact hSc0Pos hBNeg)
  have hg1M : st1.ord.Pos (st1.cofactor.eval (st1.incl.toFun (sc0 M))) :=
    deflated_pos_of_gt st1 hM1GtR1 (by rw [hSc0Eval M]; exact hSc0Pos hfMPos)
  have hSign2 : st1.ord.Pos (-(st1.cofactor.eval (st1.incl.toFun (sc0 a)) *
      st1.cofactor.eval (st1.incl.toFun (sc0 b)))) := by
    have hEq : -(st1.cofactor.eval (st1.incl.toFun (sc0 a)) * st1.cofactor.eval (st1.incl.toFun (sc0 b))) =
        st1.cofactor.eval (st1.incl.toFun (sc0 a)) * (-(st1.cofactor.eval (st1.incl.toFun (sc0 b)))) := by ring1
    rw [hEq]; exact st1.ord.pos_mul hg1A hg1B
  let st2 := adjoinAndDeflateOrderedRoot st1.field st1.ord st1.cofactor st1.cofactor_nz
    (st1.incl.toFun (sc0 a)) (st1.incl.toFun (sc0 b)) hB1GtA1 hSign2
  have hB2GtR2 : st2.ord.Pos (st2.incl.toFun (st1.incl.toFun (sc0 b)) - st2.root) := st2.lt_upper
  have hM2GtB2 : st2.ord.Pos (st2.incl.toFun (st1.incl.toFun (sc0 M)) -
      st2.incl.toFun (st1.incl.toFun (sc0 b))) := by
    rw [algHom_sub]; exact st2.incl_pos hM1GtB1
  have hM2GtR2 : st2.ord.Pos (st2.incl.toFun (st1.incl.toFun (sc0 M)) - st2.root) :=
    st2.ord.lt_trans hB2GtR2 hM2GtB2
  have hg2B : st2.ord.Pos (-(st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 b))))) :=
    deflated_neg_of_gt st2 hB2GtR2 hg1B
  have hg2M : st2.ord.Pos (st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 M)))) :=
    deflated_pos_of_gt st2 hM2GtR2 hg1M
  have hSign3 : st2.ord.Pos (-(st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 b))) *
      st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 M))))) := by
    have hEq : -(st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 b))) *
          st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 M)))) =
        (-(st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 b))))) *
          st2.cofactor.eval (st2.incl.toFun (st1.incl.toFun (sc0 M))) := by ring1
    rw [hEq]; exact st2.ord.pos_mul hg2B hg2M
  let st3 := adjoinAndDeflateOrderedRoot st2.field st2.ord st2.cofactor st2.cofactor_nz
    (st2.incl.toFun (st1.incl.toFun (sc0 b))) (st2.incl.toFun (st1.incl.toFun (sc0 M))) hM2GtB2 hSign3
  let r1 : AlgElem st3.field.toFinAlgebra := st3.incl.toFun (st2.incl.toFun st1.root)
  let r2 : AlgElem st3.field.toFinAlgebra := st3.incl.toFun st2.root
  let r3 : AlgElem st3.field.toFinAlgebra := st3.root
  have hr1LtR2 : st3.ord.Pos (r2 - r1) := by
    have h2 : st2.ord.Pos (st2.root - st2.incl.toFun st1.root) :=
      st2.ord.lt_trans (by change st2.ord.Pos _; rw [algHom_sub]; exact st2.incl_pos hA1GtR1) st2.gt_lower
    change st3.ord.Pos (st3.incl.toFun st2.root - st3.incl.toFun (st2.incl.toFun st1.root))
    rw [algHom_sub]; exact st3.incl_pos h2
  have hFactor : ∀ x : AlgElem st3.field.toFinAlgebra,
      evalPolyAlg f x = (x - r1) * ((x - r2) * ((x - r3) * st3.cofactor.eval x)) := fun x => by
    let ι23 : AlgHom st1.field.toFinAlgebra st3.field.toFinAlgebra := st3.incl.comp st2.incl
    let ι123 : AlgHom F0.toFinAlgebra st3.field.toFinAlgebra := ι23.comp st1.incl
    have hF3Eq : evalPolyAlg f x = evalPolyRing ι123.ringMap f0 x := by
      have hL : evalPolyAlg f x = x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
        change (((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar 0) * x +
          AlgElem.scalar 0) * x + AlgElem.scalar c1) * x + AlgElem.scalar c0 = _
        rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
      have hR : evalPolyRing ι123.ringMap f0 x = x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
        change (((((0 * x + ι123.toFun (sc0 1)) * x + ι123.toFun (sc0 0)) * x +
          ι123.toFun (sc0 0)) * x + ι123.toFun (sc0 0)) * x +
          ι123.toFun (sc0 c1)) * x + ι123.toFun (sc0 c0) = _
        dsimp only [sc0]
        rw [algHom_scalar ι123 1, algHom_scalar ι123 0, algHom_scalar ι123 c1, algHom_scalar ι123 c0,
          AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
      exact hL.trans hR.symm
    rw [hF3Eq, deflated_factor_push st1 ι23 x, deflated_factor_push st2 st3.incl x, st3.factor_eq x]; rfl
  exact quintic_extract_quad_cofactor st3.field st3.ord c1 c0 r1 r2 r3 hr1LtR2
    st3.cofactor st3.cofactor_nz hFactor

/-- Adjoin the irreducible quadratic cofactor over `K3` to build a splitting extension with
algebraic conjugation swapping the non-ordered pair and fixing the three ordered roots. -/
private def depressed_quintic_quad_split (c1 c0 : Rational) (tr : QuinticThreeRoots c1 c0) :
    QuinticConjModel c1 c0 := by
  let f : DensePolynomial Rational := ⟨[1, 0, 0, 0, c1, c0]⟩
  let K3 := tr.field
  let ord3 := tr.ord
  let q : DensePolynomial (AlgElem K3.toFinAlgebra) := ⟨[1, tr.bQ, tr.cQ]⟩
  obtain ⟨hqNz, hqDeg, hqIrred⟩ := quad_irred_of_neg_disc ord3 tr.bQ tr.cQ tr.disc_neg
  have hqDeg1 : 1 ≤ q.natDegree := by dsimp only [q]; omega0
  let Eq := monogenicFieldExt ord3.charZero q hqNz hqDeg1 hqIrred
  let L := towerFieldExt K3 Eq
  let ιL : AlgHom K3.toFinAlgebra L.toFinAlgebra := towerIncl K3 Eq
  let wE : AlgElem Eq.toFinAlgebra := monogenicGen ord3.charZero q hqNz hqDeg1 hqIrred
  let w2E : AlgElem Eq.toFinAlgebra := -(AlgElem.scalar tr.bQ) - wE
  have hwRoot : evalPolyAlg q wE = 0 :=
    evalPolyAlg_monogenicGen ord3.charZero q hqNz hqDeg1 hqIrred
  have hwEq : wE * wE + AlgElem.scalar tr.bQ * wE + AlgElem.scalar tr.cQ = 0 := by
    have hEv : evalPolyAlg q wE = wE * wE + AlgElem.scalar tr.bQ * wE + AlgElem.scalar tr.cQ := by
      change ((0 * wE + AlgElem.scalar 1) * wE + AlgElem.scalar tr.bQ) * wE + AlgElem.scalar tr.cQ = _
      rw [AlgElem.scalar_one]; ring1
    rwa [hEv] at hwRoot
  have hw2Root : evalPolyAlg q w2E = 0 := by
    have hEv : evalPolyAlg q w2E = w2E * w2E + AlgElem.scalar tr.bQ * w2E + AlgElem.scalar tr.cQ := by
      change ((0 * w2E + AlgElem.scalar 1) * w2E + AlgElem.scalar tr.bQ) * w2E + AlgElem.scalar tr.cQ = _
      rw [AlgElem.scalar_one]; ring1
    rw [hEv]; dsimp only [w2E]
    have hId : (-(AlgElem.scalar tr.bQ) - wE) * (-(AlgElem.scalar tr.bQ) - wE) +
        AlgElem.scalar tr.bQ * (-(AlgElem.scalar tr.bQ) - wE) + AlgElem.scalar tr.cQ =
        wE * wE + AlgElem.scalar tr.bQ * wE + AlgElem.scalar tr.cQ := by ring1
    rw [hId]; exact hwEq
  let conjE : AlgHom Eq.toFinAlgebra Eq.toFinAlgebra :=
    monogenicHom ord3.charZero q hqNz hqDeg1 hqIrred w2E hw2Root
  have hConjEGen : conjE.toFun wE = w2E :=
    monogenicHom_gen ord3.charZero q hqNz hqDeg1 hqIrred w2E hw2Root
  have hConjEScalar : ∀ c : AlgElem K3.toFinAlgebra,
      conjE.toFun (AlgElem.scalar c) = AlgElem.scalar c := algHom_scalar conjE
  have hConjEW2 : conjE.toFun w2E = wE := by
    dsimp only [w2E]
    have hSub : -(AlgElem.scalar tr.bQ) - wE = -(AlgElem.scalar tr.bQ) + (-wE) := by ring1
    rw [hSub, conjE.map_add, algHom_neg, algHom_neg, hConjEScalar tr.bQ, hConjEGen]
    dsimp only [w2E]; ring1
  let conjL : AlgHom L.toFinAlgebra L.toFinAlgebra :=
    { toFun := fun x => toTowerElem (conjE.toFun (fromTowerElem x))
      map_one := by rw [fromTowerElem_one, conjE.map_one, toTowerElem_one]
      map_add := fun x y => by rw [fromTowerElem_add, conjE.map_add, toTowerElem_add]
      map_mul := fun x y => by rw [fromTowerElem_mul, conjE.map_mul, toTowerElem_mul]
      map_smul := fun c x => by
        have hFromSmul : fromTowerElem (AlgElem.smul c x) =
            AlgElem.smul (AlgElem.scalar c) (fromTowerElem x) := by
          rw [← AlgElem.scalar_mul_eq_smul, fromTowerElem_mul]
          have hSc : fromTowerElem (AlgElem.scalar (A := L.toFinAlgebra) c) =
              AlgElem.scalar (A := Eq.toFinAlgebra) (AlgElem.scalar c) := by
            have h1 : (AlgElem.scalar (A := L.toFinAlgebra) c) = ιL.toFun (AlgElem.scalar c) :=
              (algHom_scalar ιL c).symm
            rw [h1]; dsimp only [ιL]; rw [towerIncl_apply, fromTowerElem_toTowerElem]
          rw [hSc, AlgElem.scalar_mul_eq_smul]
        have hToSmul : ∀ (u : AlgElem Eq.toFinAlgebra),
            toTowerElem (AlgElem.smul (AlgElem.scalar c) u) = AlgElem.smul c (toTowerElem u) := fun u => by
          rw [← AlgElem.scalar_mul_eq_smul, toTowerElem_mul]
          have hSc : toTowerElem (AlgElem.scalar (A := Eq.toFinAlgebra) (AlgElem.scalar c)) =
              AlgElem.scalar (A := L.toFinAlgebra) c := by
            rw [← towerIncl_apply K3 Eq (AlgElem.scalar c), algHom_scalar (towerIncl K3 Eq) c]
          rw [hSc, AlgElem.scalar_mul_eq_smul]
        rw [hFromSmul, conjE.map_smul, hToSmul] }
  let rL5 : Fin 5 → AlgElem L.toFinAlgebra
    | ⟨0, _⟩ => ιL.toFun tr.r1
    | ⟨1, _⟩ => ιL.toFun tr.r2
    | ⟨2, _⟩ => ιL.toFun tr.r3
    | ⟨3, _⟩ => toTowerElem wE
    | ⟨4, _⟩ => toTowerElem w2E
  have hSplits5 : ∀ x : AlgElem L.toFinAlgebra,
      evalPolyAlg f x = ringProdFin fun i : Fin 5 => x - rL5 i := fun x => by
    have hProd5 : ringProdFin (fun i : Fin 5 => x - rL5 i) =
        (x - ιL.toFun tr.r1) * ((x - ιL.toFun tr.r2) * ((x - ιL.toFun tr.r3) *
          ((x - toTowerElem wE) * (x - toTowerElem w2E)))) := by
      change (x - rL5 0) * ((x - rL5 1) * ((x - rL5 2) * ((x - rL5 3) * ((x - rL5 4) * 1)))) = _
      dsimp only [rL5]; ring1
    rw [hProd5]
    have hQuadFac : (x - toTowerElem wE) * (x - toTowerElem w2E) =
        x * x + ιL.toFun tr.bQ * x + ιL.toFun tr.cQ := by
      have hSumW : toTowerElem wE + toTowerElem w2E = -(ιL.toFun tr.bQ) := by
        rw [← toTowerElem_add]; dsimp only [w2E, ιL]
        have h1 : wE + (-(AlgElem.scalar tr.bQ) - wE) = -(AlgElem.scalar tr.bQ) := by ring1
        rw [h1, toTowerElem_neg, towerIncl_apply]
      have hProdW : toTowerElem wE * toTowerElem w2E = ιL.toFun tr.cQ := by
        rw [← toTowerElem_mul]; dsimp only [w2E, ιL]
        have h1 : wE * (-(AlgElem.scalar tr.bQ) - wE) = AlgElem.scalar tr.cQ := by
          calc wE * (-(AlgElem.scalar tr.bQ) - wE)
              = AlgElem.scalar tr.cQ - (wE * wE + AlgElem.scalar tr.bQ * wE + AlgElem.scalar tr.cQ) := by ring1
            _ = AlgElem.scalar tr.cQ - 0 := by rw [hwEq]
            _ = AlgElem.scalar tr.cQ := by ring1
        rw [h1, towerIncl_apply]
      calc (x - toTowerElem wE) * (x - toTowerElem w2E)
          = x * x - (toTowerElem wE + toTowerElem w2E) * x + (toTowerElem wE * toTowerElem w2E) := by ring1
        _ = x * x - (-(ιL.toFun tr.bQ)) * x + ιL.toFun tr.cQ := by rw [hSumW, hProdW]
        _ = x * x + ιL.toFun tr.bQ * x + ιL.toFun tr.cQ := by ring1
    rw [hQuadFac]
    let f3 : DensePolynomial (AlgElem K3.toFinAlgebra) :=
      ⟨[1, 0, 0, 0, AlgElem.scalar c1, AlgElem.scalar c0]⟩
    have hEvEq : ∀ t : AlgElem K3.toFinAlgebra,
        f3.eval t = ((⟨[1, -tr.r1]⟩ : DensePolynomial _) *
          ((⟨[1, -tr.r2]⟩ : DensePolynomial _) *
            ((⟨[1, -tr.r3]⟩ : DensePolynomial _) * q))).eval t := fun t => by
      have hF3 : f3.eval t = evalPolyAlg f t := by
        have h1 : f3.eval t = t ^ 5 + AlgElem.scalar c1 * t + AlgElem.scalar c0 := by
          change (((((0 * t + 1) * t + 0) * t + 0) * t + 0) * t + AlgElem.scalar c1) * t + AlgElem.scalar c0 = _; ring1
        have h2 : evalPolyAlg f t = t ^ 5 + AlgElem.scalar c1 * t + AlgElem.scalar c0 := by
          change (((((0 * t + AlgElem.scalar 1) * t + AlgElem.scalar 0) * t + AlgElem.scalar 0) * t +
            AlgElem.scalar 0) * t + AlgElem.scalar c1) * t + AlgElem.scalar c0 = _
          rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
        exact h1.trans h2.symm
      rw [hF3, tr.factor_eq t, DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
      change _ = ((0 * t + 1) * t + (-tr.r1)) * (((0 * t + 1) * t + (-tr.r2)) *
        (((0 * t + 1) * t + (-tr.r3)) * (((0 * t + 1) * t + tr.bQ) * t + tr.cQ)))
      ring1
    have hLifted := evalPolyRing_eval_congr ord3.charZero ιL.ringMap x hEvEq
    rw [evalPolyRing_mul ord3.charZero, evalPolyRing_mul ord3.charZero,
      evalPolyRing_mul ord3.charZero] at hLifted
    have hLHS : evalPolyAlg f x = evalPolyRing ιL.ringMap f3 x := by
      have hSc : ∀ c : Rational, ιL.toFun (AlgElem.scalar c) = AlgElem.scalar c := algHom_scalar ιL
      have h1 : evalPolyAlg f x = x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
        change (((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar 0) * x +
          AlgElem.scalar 0) * x + AlgElem.scalar c1) * x + AlgElem.scalar c0 = _
        rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
      have h2 : evalPolyRing ιL.ringMap f3 x = x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
        change (((((0 * x + ιL.toFun 1) * x + ιL.toFun 0) * x + ιL.toFun 0) * x +
          ιL.toFun 0) * x + ιL.toFun (AlgElem.scalar c1)) * x + ιL.toFun (AlgElem.scalar c0) = _
        rw [ιL.map_one, ιL.map_zero, hSc c1, hSc c0]; ring1
      exact h1.trans h2.symm
    have hLinMap : ∀ r : AlgElem K3.toFinAlgebra,
        evalPolyRing ιL.ringMap (⟨[1, -r]⟩ : DensePolynomial _) x = x - ιL.toFun r := fun r => by
      change (0 * x + ιL.toFun 1) * x + ιL.toFun (-r) = x - ιL.toFun r
      rw [ιL.map_one, algHom_neg]; ring1
    have hQMap : evalPolyRing ιL.ringMap q x = x * x + ιL.toFun tr.bQ * x + ιL.toFun tr.cQ := by
      change ((0 * x + ιL.ringMap.toFun 1) * x + ιL.ringMap.toFun tr.bQ) * x + ιL.ringMap.toFun tr.cQ = _
      rw [ιL.ringMap.map_one]; change ((0 * x + 1) * x + ιL.toFun tr.bQ) * x + ιL.toFun tr.cQ = _; ring1
    rw [hLHS, hLifted, hLinMap tr.r1, hLinMap tr.r2, hLinMap tr.r3, hQMap]
  exact
    { dim := q.natDegree * tr.dim
      field := L
      roots := rL5
      splits := hSplits5
      conj := conjL
      conj_on_roots := fun j => by
        have hFixK3 : ∀ c : AlgElem K3.toFinAlgebra, conjL.toFun (ιL.toFun c) = ιL.toFun c := fun c => by
          dsimp only [conjL, ιL]
          rw [towerIncl_apply, fromTowerElem_toTowerElem, hConjEScalar c]
        match j with
        | ⟨0, _⟩ => exact hFixK3 tr.r1
        | ⟨1, _⟩ => exact hFixK3 tr.r2
        | ⟨2, _⟩ => exact hFixK3 tr.r3
        | ⟨3, _⟩ =>
            have hSw : swapIndices (⟨3, by decide⟩ : Fin 5) ⟨4, by decide⟩ ⟨3, by decide⟩ = ⟨4, by decide⟩ := by decide
            rw [hSw]; dsimp only [conjL, rL5]
            rw [fromTowerElem_toTowerElem, hConjEGen]
        | ⟨4, _⟩ =>
            have hSw : swapIndices (⟨3, by decide⟩ : Fin 5) ⟨4, by decide⟩ ⟨4, by decide⟩ = ⟨3, by decide⟩ := by decide
            rw [hSw]; dsimp only [conjL, rL5]
            rw [fromTowerElem_toTowerElem, hConjEW2] }

/-- **Purely Algebraic Depressed-Quintic Transposition Theorem**:
For any squarefree depressed quintic `f(X) = X^5 + c1 X + c0 ∈ ℚ[X]` admitting a rational
sign-change pair `a < b` with `f(a) > 0 > f(b)`, and any splitting field
`S : SplittingFieldData f`, there exist a Galois automorphism `σ ∈ S.autGroup` and distinct
root indices `u ≠ v : Fin 5` such that `σ` swaps `r u ↔ r v` and fixes the other three roots.

Constructed purely algebraically via three Archimedean ordered root extensions `K_3 / ℚ`,
negativity of the quadratic cofactor discriminant in `K_3`, quadratic conjugation on `K_3[X]/(q)`,
and splitting-field pullback (zero `BallValue`, zero `ComplexConjugation`, zero `Approximation.*`). -/
theorem depressed_quintic_algebraic_transposition (c1 c0 : Rational)
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational).eval a)
    (hb : (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational).eval b < (0 : Rational))
    (hfSq : (gcd (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational)
      (derivative ⟨[1, 0, 0, 0, c1, c0]⟩)).natDegree = 0)
    (S : SplittingFieldData (⟨[1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational)) :
    let f : DensePolynomial Rational := ⟨[1, 0, 0, 0, c1, c0]⟩
    have hfDeg : f.natDegree = 5 := by
      unfold f DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize; dsimp only
      have h10 : decide ((1 : Rational) = 0) = false := by decide +kernel
      change (match decide ((1 : Rational) = 0) with
        | true => List.dropWhile (fun x => decide (x = 0)) [0, 0, 0, c1, c0]
        | false => [1, 0, 0, 0, c1, c0]).length - 1 = 5
      rw [h10]; rfl
    ∃ (σ : Fin S.autGroup.order) (u v : Fin 5), u ≠ v ∧
      ∀ i : Fin 5,
        (S.autGroup.aut σ).toFun (S.roots (i.cast hfDeg.symm)) =
          S.roots ((swapIndices u v i).cast hfDeg.symm) := by
  let f : DensePolynomial Rational := ⟨[1, 0, 0, 0, c1, c0]⟩
  have h10Q : decide ((1 : Rational) = 0) = false := by decide +kernel
  have hfNorm : f.normalize = f := by
    unfold f DensePolynomial.normalize; dsimp only
    change (⟨match decide ((1 : Rational) = 0) with
      | true => List.dropWhile (fun x => decide (x = 0)) [0, 0, 0, c1, c0]
      | false => [1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) = _
    rw [h10Q]
  have hfNz : f.isZero = false := by unfold DensePolynomial.isZero; rw [hfNorm]; rfl
  have hfDeg : f.natDegree = 5 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hfNorm]; rfl
  have hfLc : f.leadingCoeff = 1 := by unfold DensePolynomial.leadingCoeff; rw [hfNorm]; rfl
  let tr := depressed_quintic_three_roots c1 c0 a b hab ha hb
  let model := depressed_quintic_quad_split c1 c0 tr
  let rL : Fin f.natDegree → AlgElem model.field.toFinAlgebra := fun i => model.roots (i.cast hfDeg)
  have hSplitsL : ∀ x : AlgElem model.field.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - rL i := fun x => by
    rw [hfLc, AlgElem.scalar_one, one_mul, model.splits x]
    have hCast : ∀ {m n : Nat} (h : m = n) (g : Fin n → AlgElem model.field.toFinAlgebra),
        ringProdFin g = ringProdFin (fun i : Fin m => g (i.cast h)) := by
      intro m n h; subst h; intro _; rfl
    exact hCast hfDeg (fun i => x - model.roots i)
  have hDistL : ∀ i j : Fin f.natDegree, i ≠ j → rL i ≠ rL j :=
    roots_nodup_of_squarefree charZero_rational hfNz hfSq rL hSplitsL
  obtain ⟨φ, σ, hφInj, hφConj⟩ :=
    splittingField_pullback_aut charZero_rational rationalFactorizer hfNz hfSq S model.field
      rL hSplitsL hDistL model.conj
  let rS : Fin 5 → AlgElem S.field.toFinAlgebra := fun i => S.roots (i.cast hfDeg.symm)
  have hrSInj : ∀ i j : Fin 5, rS i = rS j → i = j := fun i j hEq => by
    by_cases hij : i = j
    · exact hij
    · exfalso
      have hNd := roots_nodup_of_squarefree charZero_rational hfNz hfSq S.roots S.splits
      exact hNd _ _ (fun h => hij (Fin.ext (congrArg Fin.val h))) hEq
  have hLcL : AlgElem.scalar (A := model.field.toFinAlgebra) f.leadingCoeff ≠ 0 := fun h0 =>
    (DensePolynomial.leadingCoeff_ne_zero hfNz)
      (model.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
  have hMapRoot : ∀ i : Fin 5, ∃ j : Fin 5, φ.toFun (rS i) = model.roots j := fun i => by
    have hR0 : evalPolyAlg f (rS i) = 0 := by
      rw [S.splits (rS i),
        ringProdFin_zero_of_exists_re (fun u => rS i - S.roots u) (i.cast hfDeg.symm) (sub_self _), mul_zero]
    have hImg0 : evalPolyAlg f (φ.toFun (rS i)) = 0 := by
      rw [← evalPolyAlg_hom φ f (rS i), hR0, φ.map_zero]
    rw [hSplitsL] at hImg0
    have hProd0 : ringProdFin (fun j : Fin f.natDegree => φ.toFun (rS i) - rL j) = 0 := by
      have hInv := ExplicitField.mul_inv_cancel (AlgElem.scalar (A := model.field.toFinAlgebra) f.leadingCoeff) hLcL
      let prod := ringProdFin (fun j : Fin f.natDegree => φ.toFun (rS i) - rL j)
      calc prod
          = (AlgElem.scalar f.leadingCoeff * (AlgElem.scalar f.leadingCoeff)⁻¹) * prod := by rw [hInv, one_mul]
        _ = (AlgElem.scalar f.leadingCoeff)⁻¹ * (AlgElem.scalar f.leadingCoeff * prod) := by ring1
        _ = (AlgElem.scalar f.leadingCoeff)⁻¹ * 0 := by rw [hImg0]
        _ = 0 := mul_zero _
    obtain ⟨j, hj0⟩ := ringProdFin_eq_zero_re
      (fun h1 => model.field.one_ne_zero (congrArg AlgElem.val h1)) _ hProd0
    exact ⟨j.cast hfDeg, by
      calc φ.toFun (rS i) = (φ.toFun (rS i) - rL j) + rL j := by ring1
        _ = 0 + rL j := by rw [hj0]
        _ = model.roots (j.cast hfDeg) := zero_add _⟩
  let idxOf : Fin 5 → Fin 5 := fun i =>
    (findFinMatchRE (fun j : Fin 5 => φ.toFun (rS i) = model.roots j) (hMapRoot i)).val
  have hIdxSpec : ∀ i : Fin 5, φ.toFun (rS i) = model.roots (idxOf i) := fun i =>
    (findFinMatchRE (fun j : Fin 5 => φ.toFun (rS i) = model.roots j) (hMapRoot i)).property
  have hIdxInj : ∀ i1 i2 : Fin 5, idxOf i1 = idxOf i2 → i1 = i2 := fun i1 i2 hEq =>
    hrSInj i1 i2 (hφInj _ _ (by rw [hIdxSpec i1, hIdxSpec i2, hEq]))
  obtain ⟨u, hu⟩ := fin_surj_of_inj idxOf hIdxInj ⟨3, by decide⟩
  obtain ⟨v, hv⟩ := fin_surj_of_inj idxOf hIdxInj ⟨4, by decide⟩
  have huv : u ≠ v := fun hEq => by
    rw [hEq] at hu
    have h34 := hu.symm.trans hv
    cases congrArg Fin.val h34
  refine ⟨σ, u, v, huv, fun i => ?_⟩
  apply hφInj
  rw [hφConj (rS i), hIdxSpec i, model.conj_on_roots (idxOf i)]
  by_cases hiu : i = u
  · subst hiu; rw [swapIndices_left, hu, swapIndices_left, hIdxSpec v, hv]
  · by_cases hiv : i = v
    · subst hiv; rw [swapIndices_right, hv, swapIndices_right, hIdxSpec u, hu]
    · rw [swapIndices_of_ne hiu hiv, hIdxSpec i]
      have hNe3 : idxOf i ≠ ⟨3, by decide⟩ := fun h => hiu (hIdxInj i u (h.trans hu.symm))
      have hNe4 : idxOf i ≠ ⟨4, by decide⟩ := fun h => hiv (hIdxInj i v (h.trans hv.symm))
      rw [swapIndices_of_ne hNe3 hNe4]

end QuinticTransposition

end Purelib.Algebra.Galois
