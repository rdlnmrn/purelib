module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.Correspondence
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Ordered real radical towers and Wantzel–Hölder *casus irreducibilis*

Constructs explicit ordered fields (`OrderedExplicitField`), multiplicative field
norms via `scalarDeterminant`, ordered quadratic extensions `F(√δ)` (`δ > 0`),
and ordered real radical towers `RealRadicalTower` over `ℚ`. Proves constructively
(with zero complex numbers and zero `Classical.choice`) the Wantzel–Hölder
*casus irreducibilis* theorem: no irreducible cubic polynomial over `ℚ` with
strictly positive discriminant (in particular `X^3 - 3X + 1` and
`X^3 + X^2 - 2X - 1`) has a root in any ordered real radical tower over `ℚ`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.Data.Rat.Fraction (Rational eq_of_equivalent mul_plain neg_plain)
open Purelib.Data.Rat.Fraction.Order.Basic (zero_lt_iff_num_pos numerator_pos_iff_of_equivalent)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_lt_add_right_direct)
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
  (scalarDeterminant column_scale scalarDeterminant_identity scalarDeterminant_mul)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul mul_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ## Section 1: Explicit ordered fields and ordered quadratic extensions -/

set_option genInjectivity false in
/-- Explicit strict positivity cone defining a total field order on `[ExplicitField K]`. -/
structure OrderedExplicitField (K : Type*) [ExplicitField K] where
  /-- Strict positivity predicate `0 < x`. -/
  Pos : K → Prop
  /-- Unit is strictly positive. -/
  pos_one : Pos 1
  /-- Positivity is closed under addition. -/
  pos_add : ∀ {a b : K}, Pos a → Pos b → Pos (a + b)
  /-- Positivity is closed under multiplication. -/
  pos_mul : ∀ {a b : K}, Pos a → Pos b → Pos (a * b)
  /-- Zero is not strictly positive. -/
  not_pos_zero : ¬ Pos 0
  /-- Constructive trichotomy: every element is zero, positive, or has positive negation. -/
  trichotomy : ∀ a : K, a = 0 ∨ Pos a ∨ Pos (-a)

namespace OrderedExplicitField

variable {K : Type*} [ExplicitField K]

theorem pos_ne_zero (ord : OrderedExplicitField K) {a : K} (ha : ord.Pos a) : a ≠ 0 :=
  fun h0 => ord.not_pos_zero (h0 ▸ ha)

theorem not_pos_neg_of_pos (ord : OrderedExplicitField K) {a : K} (ha : ord.Pos a) : ¬ ord.Pos (-a) :=
  fun hna => ord.not_pos_zero (by
    have h := ord.pos_add ha hna
    have h0 : a + -a = 0 := by ring1
    rwa [h0] at h)

theorem pos_sq (ord : OrderedExplicitField K) {a : K} (ha : a ≠ 0) : ord.Pos (a * a) := by
  rcases ord.trichotomy a with h0 | hPos | hNeg
  · exact False.elim (ha h0)
  · exact ord.pos_mul hPos hPos
  · have hEq : (-a) * (-a) = a * a := by ring1
    rw [← hEq]; exact ord.pos_mul hNeg hNeg

theorem pos_pow (ord : OrderedExplicitField K) {a : K} (ha : ord.Pos a) : (k : Nat) → ord.Pos (a ^ k)
  | 0 => by rw [pow_zero]; exact ord.pos_one
  | k + 1 => by rw [pow_succ]; exact ord.pos_mul (ord.pos_pow ha k) ha

theorem pos_natCast_succ (ord : OrderedExplicitField K) : (n : Nat) → ord.Pos ((n + 1 : Nat) : K)
  | 0 => by
      have h1 : ((1 : Nat) : K) = 1 := Nat.cast_one
      rw [h1]; exact ord.pos_one
  | n + 1 => by
      have hS : ((n + 2 : Nat) : K) = ((n + 1 : Nat) : K) + 1 := Nat.cast_succ (n + 1)
      rw [hS]; exact ord.pos_add (ord.pos_natCast_succ n) ord.pos_one

/-- Every positive natural number embeds as a positive field element. -/
theorem pos_natCast (ord : OrderedExplicitField K) {n : Nat} (hn : 0 < n) : ord.Pos (n : K) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ m => exact ord.pos_natCast_succ m

theorem charZero (ord : OrderedExplicitField K) : CharZeroField K := fun n hn => by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m => exact ord.pos_ne_zero (ord.pos_natCast_succ m)

theorem pos_inv (ord : OrderedExplicitField K) {a : K} (ha : ord.Pos a) : ord.Pos a⁻¹ := by
  have haNz : a ≠ 0 := ord.pos_ne_zero ha
  have h1 : a * a⁻¹ = 1 := ExplicitField.mul_inv_cancel a haNz
  rcases ord.trichotomy a⁻¹ with h0 | hP | hN
  · rw [h0, mul_zero] at h1
    exact False.elim (ord.pos_ne_zero ord.pos_one h1.symm)
  · exact hP
  · exfalso
    have hNeg1 : ord.Pos (-1) := by
      have hM := ord.pos_mul ha hN
      have hEq : a * -a⁻¹ = -(a * a⁻¹) := by ring1
      rw [hEq, h1] at hM; exact hM
    exact ord.not_pos_neg_of_pos ord.pos_one hNeg1

/-- Cancelling a positive right factor from a positive product leaves a positive factor. -/
theorem pos_of_pos_mul_right (ord : OrderedExplicitField K) {a b : K}
    (positive : ord.Pos b) (product : ord.Pos (a * b)) : ord.Pos a := by
  have cancel := ExplicitField.mul_inv_cancel b (ord.pos_ne_zero positive)
  have scaled := ord.pos_mul product (ord.pos_inv positive)
  have identity : (a * b) * b⁻¹ = a := by
    calc (a * b) * b⁻¹ = a * (b * b⁻¹) := by ring1
      _ = a * 1 := by rw [cancel]
      _ = a := by ring1
  rwa [identity] at scaled

/-- Cancelling a positive left factor from a positive product leaves a positive factor. -/
theorem pos_of_pos_mul_left (ord : OrderedExplicitField K) {a b : K}
    (positive : ord.Pos a) (product : ord.Pos (a * b)) : ord.Pos b :=
  ord.pos_of_pos_mul_right positive (by rwa [mul_comm])

/-- A positive product with a negative right factor has a negative left factor. -/
theorem neg_of_pos_mul_right (ord : OrderedExplicitField K) {a b : K}
    (negative : ord.Pos (-b)) (product : ord.Pos (a * b)) : ord.Pos (-a) :=
  ord.pos_of_pos_mul_right negative (by rw [show (-a) * (-b) = a * b by ring1]; exact product)

/-- In any ordered field, `x^2 + α * x + α^2` is strictly positive whenever `α ≠ 0`. -/
theorem no_primitive_cube_root (ord : OrderedExplicitField K) {α : K} (hα : α ≠ 0) (x : K) :
    ord.Pos (x ^ 2 + α * x + α ^ 2) := by
  have h4 : (4 : K) * (x ^ 2 + α * x + α ^ 2) = (2 * x + α) * (2 * x + α) + 3 * (α * α) := by ring1
  have h3a : ord.Pos (3 * (α * α)) := by
    have h3 : ord.Pos (3 : K) := ord.pos_natCast_succ 2
    exact ord.pos_mul h3 (ord.pos_sq hα)
  have hSumPos : ord.Pos ((2 * x + α) * (2 * x + α) + 3 * (α * α)) := by
    rcases ord.trichotomy (2 * x + α) with hz | hp | hn
    · rw [hz, zero_mul, zero_add]; exact h3a
    · exact ord.pos_add (ord.pos_mul hp hp) h3a
    · have hEq : (- (2 * x + α)) * (- (2 * x + α)) = (2 * x + α) * (2 * x + α) := by ring1
      rw [← hEq]; exact ord.pos_add (ord.pos_mul hn hn) h3a
  exact ord.pos_of_pos_mul_left (ord.pos_natCast_succ 3) (h4 ▸ hSumPos)

/-- Strict monotonicity of `x ↦ x^(2k+1)` on positive differences in an ordered field. -/
private theorem odd_pow_strict_mono (ord : OrderedExplicitField K) (k : Nat) {a b : K}
    (hLt : ord.Pos (b - a)) : ord.Pos (b ^ (2 * k + 1) - a ^ (2 * k + 1)) := by
  have hNonneg : ∀ (m : Nat) {u v : K}, (u = 0 ∨ ord.Pos u) → ord.Pos (v - u) →
      ord.Pos (v ^ (m + 1) - u ^ (m + 1)) := by
    intro m
    induction m with
    | zero =>
        intro u v _ huv
        rw [pow_one, pow_one]; exact huv
    | succ m ih =>
        intro u v hu huv
        have hvPos : ord.Pos v := by
          rcases hu with rfl | huP
          · have hEq : v - 0 = v := by ring1
            rwa [hEq] at huv
          · have hEq : u + (v - u) = v := by ring1
            rw [← hEq]; exact ord.pos_add huP huv
        have hStep := ih hu huv
        have hEq : v ^ (m + 2) - u ^ (m + 2) =
            v * (v ^ (m + 1) - u ^ (m + 1)) + u ^ (m + 1) * (v - u) := by
          rw [pow_succ, pow_succ]; ring1
        rw [hEq]
        rcases hu with rfl | huP
        · have h0 : (0 : K) ^ (m + 1) = 0 := by rw [pow_succ, mul_zero]
          rw [h0, zero_mul, add_zero]
          rw [h0] at hStep
          exact ord.pos_mul hvPos hStep
        · exact ord.pos_add (ord.pos_mul hvPos hStep) (ord.pos_mul (ord.pos_pow huP (m + 1)) huv)
  have hNegPow : ∀ (m : Nat) (x : K), (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
    intro m x
    induction m with
    | zero => rw [Nat.mul_zero, Nat.zero_add, pow_one, pow_one]
    | succ m ih =>
        have hE : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega0
        rw [hE, pow_add (-x) (2 * m + 1) 2, pow_add x (2 * m + 1) 2, ih]; ring1
  rcases ord.trichotomy a with rfl | haPos | haNeg
  · exact hNonneg (2 * k) (Or.inl rfl) hLt
  · exact hNonneg (2 * k) (Or.inr haPos) hLt
  · rcases ord.trichotomy b with rfl | hbPos | hbNeg
    · have h0 : (0 : K) ^ (2 * k + 1) = 0 := by rw [pow_succ, mul_zero]
      rw [h0, zero_sub, ← hNegPow]
      exact ord.pos_pow haNeg (2 * k + 1)
    · have hEq : b ^ (2 * k + 1) - a ^ (2 * k + 1) = b ^ (2 * k + 1) + (-a) ^ (2 * k + 1) := by
        rw [hNegPow]; ring1
      rw [hEq]
      exact ord.pos_add (ord.pos_pow hbPos (2 * k + 1)) (ord.pos_pow haNeg (2 * k + 1))
    · have hNegLt : ord.Pos ((-a) - (-b)) := by
        have hEq : (-a) - (-b) = b - a := by ring1
        rw [hEq]; exact hLt
      have hM := hNonneg (2 * k) (Or.inr hbNeg) hNegLt
      have hEq : (-a) ^ (2 * k + 1) - (-b) ^ (2 * k + 1) = b ^ (2 * k + 1) - a ^ (2 * k + 1) := by
        rw [hNegPow, hNegPow]; ring1
      rwa [hEq] at hM

/-- In any ordered field, odd powers are injective: `x ^ (2 * k + 1) = y ^ (2 * k + 1) → x = y`. -/
theorem odd_pow_injective (ord : OrderedExplicitField K) (k : Nat) {x y : K}
    (hEq : x ^ (2 * k + 1) = y ^ (2 * k + 1)) : x = y := by
  rcases ord.trichotomy (y - x) with h0 | hPos | hNeg
  · calc x = y - (y - x) := by ring1
      _ = y := by rw [h0]; ring1
  · exfalso
    have hP := ord.odd_pow_strict_mono k hPos
    rw [hEq] at hP
    have hZ : y ^ (2 * k + 1) - y ^ (2 * k + 1) = 0 := by ring1
    rw [hZ] at hP
    exact ord.not_pos_zero hP
  · exfalso
    have hSwap : -(y - x) = x - y := by ring1
    rw [hSwap] at hNeg
    have hP := ord.odd_pow_strict_mono k hNeg
    rw [hEq] at hP
    have hZ : y ^ (2 * k + 1) - y ^ (2 * k + 1) = 0 := by ring1
    rw [hZ] at hP
    exact ord.not_pos_zero hP

end OrderedExplicitField

private theorem int_pos_of_succ (k : Nat) : (0 : Int) < Int.ofNat (k + 1) :=
  Int.le.intro k (by change Int.ofNat (1 + k) = Int.ofNat (k + 1); rw [Nat.add_comm])

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m =>
      cases m with
      | zero => cases ha
      | succ m =>
          cases b with
          | ofNat n =>
              cases n with
              | zero => cases hb
              | succ n =>
                  change (0 : Int) < Int.ofNat ((m + 1) * (n + 1))
                  rw [Nat.mul_succ, Nat.add_succ]
                  exact int_pos_of_succ ((m + 1) * n + m)
          | negSucc n => cases hb
  | negSucc m => cases ha

private theorem int_lt_trans_pos {a b : Int} (ha : 0 < a) (hab : a < b) : 0 < b := by
  cases a with
  | ofNat m =>
      cases m with
      | zero => cases ha
      | succ m =>
          cases b with
          | ofNat n =>
              cases n with
              | zero => cases hab
              | succ n => exact int_pos_of_succ n
          | negSucc n => cases hab
  | negSucc m => cases ha

private theorem int_pos_of_nat_pos {n : Nat} (hn : 0 < n) : (0 : Int) < (n : Int) := by
  cases n with
  | zero => cases hn
  | succ k => exact int_pos_of_succ k

/-- Standard strict order on `Rational`. -/
def rationalOrderedField : OrderedExplicitField Rational where
  Pos q := 0 < q
  pos_one := (zero_lt_iff_num_pos 1).mpr (int_pos_of_succ 0)
  pos_add {a b} ha hb := by
    have h1 := add_lt_add_right_direct ha b
    rw [zero_add] at h1
    have hbN := (zero_lt_iff_num_pos b).mp hb
    have hAB := (Purelib.Data.Rat.Fraction.Order.Basic.lt_iff_cross b (a + b)).mp h1
    apply (zero_lt_iff_num_pos (a + b)).mpr
    have hbdPos : (0 : Int) < ((a + b).den : Int) := int_pos_of_nat_pos (a + b).den_pos
    have hMul : 0 < (a + b).num * (b.den : Int) := int_lt_trans_pos (int_mul_pos hbN hbdPos) hAB
    cases hNum : (a + b).num with
    | ofNat m =>
        cases m with
        | zero =>
            rw [hNum] at hMul
            change (0 : Int) < Int.ofNat (0 * b.den) at hMul
            rw [Nat.zero_mul] at hMul; cases hMul
        | succ k => exact int_pos_of_succ k
    | negSucc k =>
        exfalso
        rw [hNum] at hMul
        cases hbD : b.den with
        | zero => exact Nat.ne_of_gt b.den_pos hbD
        | succ d' =>
            rw [hbD] at hMul
            change (0 : Int) < Int.negSucc ((k + 1) * (d' + 1) - 1) at hMul
            cases hMul
  pos_mul {a b} ha hb := by
    have haN := (zero_lt_iff_num_pos a).mp ha
    have hbN := (zero_lt_iff_num_pos b).mp hb
    apply (zero_lt_iff_num_pos (a * b)).mpr
    have hEq := numerator_pos_iff_of_equivalent (mul_plain a b)
    exact hEq.mpr (int_mul_pos haN hbN)
  not_pos_zero h0 := by
    have h := (zero_lt_iff_num_pos 0).mp h0
    have hZ : (0 : Rational).num = 0 := rfl
    rw [hZ] at h
    cases h
  trichotomy a := by
    cases hNum : a.num with
    | ofNat m =>
        cases m with
        | zero =>
            left
            apply eq_of_equivalent
            change a.num * (1 : Nat) = 0 * a.den
            rw [hNum]
            change Int.ofNat (0 * 1) = Int.ofNat (0 * a.den)
            rw [Nat.zero_mul, Nat.zero_mul]
        | succ k =>
            right; left
            apply (zero_lt_iff_num_pos a).mpr
            rw [hNum]; exact int_pos_of_succ k
    | negSucc k =>
        right; right
        apply (zero_lt_iff_num_pos (-a)).mpr
        have hEq := numerator_pos_iff_of_equivalent (neg_plain a)
        apply hEq.mpr
        change 0 < -a.num
        rw [hNum]
        exact int_pos_of_succ k

private def fin2Pair {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Explicit quadratic field extension `F(√δ)` on `Vec F 2` when `δ > 0` is not a square in `F`. -/
def quadSqrtExt {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : OrderedExplicitField F) (δ : F) (hNotSq : ∀ t : F, t * t ≠ δ) :
    FinFieldExt F 2 where
  one := vectorOfFn (fin2Pair 1 0)
  mul x y := vectorOfFn (fin2Pair (x 0 * y 0 + δ * (x 1 * y 1)) (x 0 * y 1 + x 1 * y 0))
  mul_assoc x y z := by
    apply vector_ext; intro i
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply,
          vectorOfFn_apply, vectorOfFn_apply]
        change (x 0 * y 0 + δ * (x 1 * y 1)) * z 0 + δ * ((x 0 * y 1 + x 1 * y 0) * z 1) =
          x 0 * (y 0 * z 0 + δ * (y 1 * z 1)) + δ * (x 1 * (y 0 * z 1 + y 1 * z 0))
        ring1
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply,
          vectorOfFn_apply, vectorOfFn_apply]
        change (x 0 * y 0 + δ * (x 1 * y 1)) * z 1 + (x 0 * y 1 + x 1 * y 0) * z 0 =
          x 0 * (y 0 * z 1 + y 1 * z 0) + x 1 * (y 0 * z 0 + δ * (y 1 * z 1))
        ring1
  mul_comm x y := by
    apply vector_ext; intro i
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply]
        change x 0 * y 0 + δ * (x 1 * y 1) = y 0 * x 0 + δ * (y 1 * x 1); ring1
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply]
        change x 0 * y 1 + x 1 * y 0 = y 0 * x 1 + y 1 * x 0; ring1
  one_mul x := by
    apply vector_ext; intro i
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
        change 1 * x 0 + δ * (0 * x 1) = x 0; ring1
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
        change 1 * x 1 + 0 * x 0 = x 1; ring1
  mul_add_left x y z := by
    apply vector_ext; intro i
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, vecAdd_apply, vecAdd_apply, vecAdd_apply,
          vectorOfFn_apply, vectorOfFn_apply]
        change x 0 * (y 0 + z 0) + δ * (x 1 * (y 1 + z 1)) =
          (x 0 * y 0 + δ * (x 1 * y 1)) + (x 0 * z 0 + δ * (x 1 * z 1)); ring1
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, vecAdd_apply, vecAdd_apply, vecAdd_apply,
          vectorOfFn_apply, vectorOfFn_apply]
        change x 0 * (y 1 + z 1) + x 1 * (y 0 + z 0) =
          (x 0 * y 1 + x 1 * y 0) + (x 0 * z 1 + x 1 * z 0); ring1
  mul_smul_left c x y := by
    apply vector_ext; intro i
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, vecSmul_apply, vecSmul_apply, vecSmul_apply, vectorOfFn_apply]
        change (c * x 0) * y 0 + δ * ((c * x 1) * y 1) = c * (x 0 * y 0 + δ * (x 1 * y 1)); ring1
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, vecSmul_apply, vecSmul_apply, vecSmul_apply, vectorOfFn_apply]
        change (c * x 0) * y 1 + (c * x 1) * y 0 = c * (x 0 * y 1 + x 1 * y 0); ring1
  inv x :=
    let d := x 0 * x 0 - δ * (x 1 * x 1)
    if d = 0 then vecZero 2
    else vectorOfFn (fin2Pair (x 0 * d⁻¹) ((-x 1) * d⁻¹))
  inv_zero := by
    have h0 : vecZero (K := F) 2 0 * vecZero 2 0 - δ * (vecZero 2 1 * vecZero 2 1) = 0 := by
      rw [vecZero_apply, vecZero_apply]; ring1
    change (if vecZero (K := F) 2 0 * vecZero 2 0 - δ * (vecZero 2 1 * vecZero 2 1) = 0 then _ else _) = _
    rw [ite_eq_left h0]
  mul_inv_cancel x hx := by
    have hdNz : x 0 * x 0 - δ * (x 1 * x 1) ≠ 0 := by
      intro h0
      have hEq : x 0 * x 0 = δ * (x 1 * x 1) := by
        calc x 0 * x 0 = (x 0 * x 0 - δ * (x 1 * x 1)) + δ * (x 1 * x 1) := by ring1
          _ = δ * (x 1 * x 1) := by rw [h0, zero_add]
      by_cases h1 : x 1 = 0
      · rw [h1] at hEq
        have hSq : x 0 * x 0 = 0 := by rw [hEq]; ring1
        have h0x : x 0 = 0 := by
          by_cases h0' : x 0 = 0
          · exact h0'
          · exact False.elim (ord.pos_ne_zero (ord.pos_sq h0') hSq)
        apply hx; apply vector_ext; intro i
        rcases i with ⟨v, hv⟩
        cases v with
        | zero => rw [vecZero_apply]; exact h0x
        | succ k =>
            cases k with
            | zero => rw [vecZero_apply]; exact h1
            | succ _ => omega0
      · apply hNotSq (x 0 * (x 1)⁻¹)
        have hInv := ExplicitField.mul_inv_cancel (x 1) h1
        calc (x 0 * (x 1)⁻¹) * (x 0 * (x 1)⁻¹)
            = (x 0 * x 0) * ((x 1)⁻¹ * (x 1)⁻¹) := by ring1
          _ = δ * ((x 1 * (x 1)⁻¹) * (x 1 * (x 1)⁻¹)) := by rw [hEq]; ring1
          _ = δ := by rw [hInv]; ring1
    have hInv := ExplicitField.mul_inv_cancel _ hdNz
    apply vector_ext; intro i
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, ite_eq_right hdNz, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
        calc x 0 * (x 0 * (x 0 * x 0 - δ * (x 1 * x 1))⁻¹) +
              δ * (x 1 * (-x 1 * (x 0 * x 0 - δ * (x 1 * x 1))⁻¹))
            = (x 0 * x 0 - δ * (x 1 * x 1)) * (x 0 * x 0 - δ * (x 1 * x 1))⁻¹ := by ring1
          _ = 1 := hInv
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, ite_eq_right hdNz, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
        change x 0 * (-x 1 * (x 0 * x 0 - δ * (x 1 * x 1))⁻¹) +
          x 1 * (x 0 * (x 0 * x 0 - δ * (x 1 * x 1))⁻¹) = 0
        ring1
  one_ne_zero h0 := ord.pos_ne_zero ord.pos_one (by
    have h := congrArg (fun v : Vec F 2 => v 0) h0
    rw [vectorOfFn_apply, vecZero_apply] at h; exact h)

/-- Extended strict field order on `F(√δ)` (`√δ > 0`) when `δ > 0` is not a square in `F`. -/
def quadSqrtOrderedField {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : OrderedExplicitField F) (δ : F) (hδ : ord.Pos δ) (hNotSq : ∀ t : F, t * t ≠ δ) :
    OrderedExplicitField (AlgElem (quadSqrtExt ord δ hNotSq).toFinAlgebra) := by
  let E := quadSqrtExt ord δ hNotSq
  -- Positivity `a + b √δ > 0` (with `√δ > 0`)
  let isPos (x : AlgElem E.toFinAlgebra) : Prop :=
    let a := x.val 0
    let b := x.val 1
    (b = 0 ∧ ord.Pos a) ∨
    (ord.Pos b ∧ (a = 0 ∨ ord.Pos a ∨ (ord.Pos (-a) ∧ ord.Pos (δ * (b * b) - a * a)))) ∨
    (ord.Pos (-b) ∧ ord.Pos a ∧ ord.Pos (a * a - δ * (b * b)))
  have hNormNz : ∀ a b : F, b ≠ 0 → a * a - δ * (b * b) ≠ 0 := by
    intro a b hb h0
    apply hNotSq (a * b⁻¹)
    have hEq : a * a = δ * (b * b) := by
      calc a * a = (a * a - δ * (b * b)) + δ * (b * b) := by ring1
        _ = δ * (b * b) := by rw [h0, zero_add]
    have hInv := ExplicitField.mul_inv_cancel b hb
    calc (a * b⁻¹) * (a * b⁻¹) = (a * a) * (b⁻¹ * b⁻¹) := by ring1
      _ = δ * ((b * b⁻¹) * (b * b⁻¹)) := by rw [hEq]; ring1
      _ = δ := by rw [hInv]; ring1
  -- Auxiliary positivity characterization: `a + b √δ > 0` iff either both ≥ 0 (not both 0), or
  -- signs oppose and the positive term has larger square!
  -- Prove `pos_add` and `pos_mul` cleanly by checking the sign of `a` and `b`!
  have hDiffPos : ∀ {u v : F}, ord.Pos u → ord.Pos v → ord.Pos (u - v) → ord.Pos (u * u - v * v) := by
    intro u v hu hv hDiff
    have hEq : u * u - v * v = (u + v) * (u - v) := by ring1
    rw [hEq]; exact ord.pos_mul (ord.pos_add hu hv) hDiff
  have hSqLt : ∀ {u v : F}, ord.Pos u → ord.Pos v → ord.Pos (u * u - v * v) → ord.Pos (u - v) := by
    intro u v hu hv hSq
    rcases ord.trichotomy (u - v) with h0 | hP | hN
    · have hZ : u * u - v * v = (u + v) * (u - v) := by ring1
      rw [hZ, h0, mul_zero] at hSq; exact False.elim (ord.not_pos_zero hSq)
    · exact hP
    · exfalso
      have hSwap : -(u - v) = v - u := by ring1
      rw [hSwap] at hN
      have hNeg := hDiffPos hv hu hN
      have hNegEq : v * v - u * u = -(u * u - v * v) := by ring1
      rw [hNegEq] at hNeg
      exact ord.not_pos_neg_of_pos hSq hNeg
  have hSqAdd : ∀ {a1 b1 a2 b2 : F},
      ord.Pos a1 → ord.Pos b1 → ord.Pos (a1 * a1 - δ * (b1 * b1)) →
      ord.Pos a2 → ord.Pos b2 → ord.Pos (a2 * a2 - δ * (b2 * b2)) →
      ord.Pos ((a1 + a2) * (a1 + a2) - δ * ((b1 + b2) * (b1 + b2))) := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2
    -- `(a1 + a2)^2 - δ (b1 + b2)^2 = (a1^2 - δ b1^2) + (a2^2 - δ b2^2) + 2(a1 a2 - δ b1 b2)`
    -- and `(a1 a2)^2 - (δ b1 b2)^2 = a1^2 (a2^2 - δ b2^2) + δ b2^2 (a1^2 - δ b1^2) > 0`!
    have hCrossSq : ord.Pos ((a1 * a2) * (a1 * a2) - (δ * (b1 * b2)) * (δ * (b1 * b2))) := by
      have hEq : (a1 * a2) * (a1 * a2) - (δ * (b1 * b2)) * (δ * (b1 * b2)) =
          (a1 * a1) * (a2 * a2 - δ * (b2 * b2)) + (δ * (b2 * b2)) * (a1 * a1 - δ * (b1 * b1)) := by ring1
      rw [hEq]
      exact ord.pos_add (ord.pos_mul (ord.pos_mul ha1 ha1) h2)
        (ord.pos_mul (ord.pos_mul hδ (ord.pos_mul hb2 hb2)) h1)
    have hCross : ord.Pos (a1 * a2 - δ * (b1 * b2)) :=
      hSqLt (ord.pos_mul ha1 ha2) (ord.pos_mul hδ (ord.pos_mul hb1 hb2)) hCrossSq
    have hEq : (a1 + a2) * (a1 + a2) - δ * ((b1 + b2) * (b1 + b2)) =
        (a1 * a1 - δ * (b1 * b1)) + (a2 * a2 - δ * (b2 * b2)) +
          ((a1 * a2 - δ * (b1 * b2)) + (a1 * a2 - δ * (b1 * b2))) := by ring1
    rw [hEq]
    exact ord.pos_add (ord.pos_add h1 h2) (ord.pos_add hCross hCross)
  -- Symmetric helper for `δ b^2 > a^2`
  have hSqAddRev : ∀ {a1 b1 a2 b2 : F},
      ord.Pos a1 → ord.Pos b1 → ord.Pos (δ * (b1 * b1) - a1 * a1) →
      ord.Pos a2 → ord.Pos b2 → ord.Pos (δ * (b2 * b2) - a2 * a2) →
      ord.Pos (δ * ((b1 + b2) * (b1 + b2)) - (a1 + a2) * (a1 + a2)) := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2
    have hCrossSq : ord.Pos ((δ * (b1 * b2)) * (δ * (b1 * b2)) - (a1 * a2) * (a1 * a2)) := by
      have hEq : (δ * (b1 * b2)) * (δ * (b1 * b2)) - (a1 * a2) * (a1 * a2) =
          (δ * (b1 * b1)) * (δ * (b2 * b2) - a2 * a2) + (a2 * a2) * (δ * (b1 * b1) - a1 * a1) := by ring1
      rw [hEq]
      exact ord.pos_add (ord.pos_mul (ord.pos_mul hδ (ord.pos_mul hb1 hb1)) h2)
        (ord.pos_mul (ord.pos_mul ha2 ha2) h1)
    have hCross : ord.Pos (δ * (b1 * b2) - a1 * a2) :=
      hSqLt (ord.pos_mul hδ (ord.pos_mul hb1 hb2)) (ord.pos_mul ha1 ha2) hCrossSq
    have hEq : δ * ((b1 + b2) * (b1 + b2)) - (a1 + a2) * (a1 + a2) =
        (δ * (b1 * b1) - a1 * a1) + (δ * (b2 * b2) - a2 * a2) +
          ((δ * (b1 * b2) - a1 * a2) + (δ * (b1 * b2) - a1 * a2)) := by ring1
    rw [hEq]
    exact ord.pos_add (ord.pos_add h1 h2) (ord.pos_add hCross hCross)
  -- Helper: `isPos x` is equivalent to `¬ isPos (-x) ∧ x ≠ 0` — wait, prove `trichotomy`, `not_pos_zero`,
  -- `pos_add`, `pos_mul` directly!
  have hTri : ∀ x : AlgElem E.toFinAlgebra, x = 0 ∨ isPos x ∨ isPos (-x) := by
    intro x
    let a := x.val 0
    let b := x.val 1
    have hNeg0 : (-x).val 0 = -a := by
      change (vecNeg x.val) 0 = -a; rw [vecNeg_apply]
    have hNeg1 : (-x).val 1 = -b := by
      change (vecNeg x.val) 1 = -b; rw [vecNeg_apply]
    rcases ord.trichotomy b with hb0 | hbP | hbN
    · rcases ord.trichotomy a with ha0 | haP | haN
      · left; apply AlgElem.ext; intro i
        rcases i with ⟨v, hv⟩
        cases v with
        | zero => rw [AlgElem.zero_val, vecZero_apply]; exact ha0
        | succ k =>
            cases k with
            | zero => rw [AlgElem.zero_val, vecZero_apply]; exact hb0
            | succ _ => omega0
      · exact Or.inr (Or.inl (Or.inl ⟨hb0, haP⟩))
      · right; right; left
        rw [hNeg0, hNeg1, hb0]
        exact ⟨by ring1, haN⟩
    · rcases ord.trichotomy a with ha0 | haP | haN
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hbP, Or.inl ha0⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hbP, Or.inr (Or.inl haP)⟩)))
      · rcases ord.trichotomy (δ * (b * b) - a * a) with hN0 | hNP | hNN
        · exfalso
          have hSwap : a * a - δ * (b * b) = -(δ * (b * b) - a * a) := by ring1
          exact hNormNz a b (ord.pos_ne_zero hbP) (by rw [hSwap, hN0]; ring1)
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hbP, Or.inr (Or.inr ⟨haN, hNP⟩)⟩)))
        · right; right; right; right
          rw [hNeg0, hNeg1]
          have hB : -(-b) = b := by ring1
          have hSq : (-a) * (-a) - δ * ((-b) * (-b)) = -(δ * (b * b) - a * a) := by ring1
          rw [hB, hSq]; exact ⟨hbP, haN, hNN⟩
    · rcases ord.trichotomy a with ha0 | haP | haN
      · right; right; right; left
        rw [hNeg0, hNeg1, ha0]
        exact ⟨hbN, Or.inl (by ring1)⟩
      · rcases ord.trichotomy (a * a - δ * (b * b)) with hN0 | hNP | hNN
        · exfalso
          have hbNz : b ≠ 0 := fun hz => by
            rw [hz] at hbN
            have h0 : -(0 : F) = 0 := by ring1
            rw [h0] at hbN
            exact ord.not_pos_zero hbN
          exact hNormNz a b hbNz hN0
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hbN, haP, hNP⟩)))
        · right; right; right; left
          rw [hNeg0, hNeg1]
          have hA : -(-a) = a := by ring1
          have hSq : δ * ((-b) * (-b)) - (-a) * (-a) = -(a * a - δ * (b * b)) := by ring1
          rw [hA, hSq]; exact ⟨hbN, Or.inr (Or.inr ⟨haP, hNN⟩)⟩
      · right; right; right; left
        rw [hNeg0, hNeg1]
        exact ⟨hbN, Or.inr (Or.inl haN)⟩
  -- Clean norm-based proof of `pos_add` and `pos_mul` using `isPos`!
  -- First, note `isPos x → isPos (-x) → False`:
  have hNotBoth : ∀ x : AlgElem E.toFinAlgebra, isPos x → isPos (-x) → False := by
    intro x hP hN
    let a := x.val 0
    let b := x.val 1
    have hNeg0 : (-x).val 0 = -a := by change (vecNeg x.val) 0 = -a; rw [vecNeg_apply]
    have hNeg1 : (-x).val 1 = -b := by change (vecNeg x.val) 1 = -b; rw [vecNeg_apply]
    dsimp only [isPos] at hP hN
    rw [hNeg0, hNeg1] at hN
    rcases hP with ⟨hb0, haP⟩ | ⟨hbP, haC⟩ | ⟨hbN, haP, hSq⟩
    · rcases hN with ⟨_, haN⟩ | ⟨hbN, _⟩ | ⟨hbNN, _, _⟩
      · exact ord.not_pos_neg_of_pos haP haN
      · dsimp only [b] at hbN; rw [hb0] at hbN; have hZ : -(0 : F) = 0 := by ring1
        rw [hZ] at hbN; exact ord.not_pos_zero hbN
      · dsimp only [b] at hbNN; rw [hb0] at hbNN; have hZ : -(-(0 : F)) = 0 := by ring1
        rw [hZ] at hbNN; exact ord.not_pos_zero hbNN
    · rcases hN with ⟨hbN0, _⟩ | ⟨hbN, _⟩ | ⟨_, haN, hSqN⟩
      · have : b = 0 := by calc b = -(-b) := by ring1
          _ = 0 := by rw [hbN0]; ring1
        exact ord.pos_ne_zero hbP this
      · exact ord.not_pos_neg_of_pos hbP hbN
      · rcases haC with ha0 | haP | ⟨_, hSqP⟩
        · dsimp only [a] at haN; rw [ha0] at haN; have hZ : -(0 : F) = 0 := by ring1
          rw [hZ] at haN; exact ord.not_pos_zero haN
        · exact ord.not_pos_neg_of_pos haP haN
        · have hEq : (-a) * (-a) - δ * ((-b) * (-b)) = -(δ * (b * b) - a * a) := by ring1
          rw [hEq] at hSqN; exact ord.not_pos_neg_of_pos hSqP hSqN
    · rcases hN with ⟨hbN0, _⟩ | ⟨_, haNC⟩ | ⟨hbNN, _, _⟩
      · exact ord.pos_ne_zero hbN hbN0
      · rcases haNC with ha0 | haN | ⟨_, hSqN⟩
        · have : a = 0 := by calc a = -(-a) := by ring1
            _ = 0 := by rw [ha0]; ring1
          exact ord.pos_ne_zero haP this
        · exact ord.not_pos_neg_of_pos haP haN
        · have hEq : δ * ((-b) * (-b)) - (-a) * (-a) = -(a * a - δ * (b * b)) := by ring1
          rw [hEq] at hSqN; exact ord.not_pos_neg_of_pos hSq hSqN
      · have hB : -(-b) = b := by ring1
        rw [hB] at hbNN; exact ord.not_pos_neg_of_pos hbNN hbN
  -- Notice: if we prove `isPos_add` and `isPos_mul` by characterizing `isPos (a, b)`:
  -- Every `x` with `isPos x` has a cleaner algebraic sign! Wait: let's prove a 1-lemma criterion:
  -- `isPos_of_quad_pos`: if `x = (a, b)` satisfies `isPos x` and `y = (c, d)` satisfies `isPos y`,
  -- then `isPos (x + y)` and `isPos (x * y)`!
  -- Actually, proving `isPos (x + y)` by cases on `hTri (x + y)` is EVEN EASIER?!
  -- Direct case analysis on `(b1, b2)` using `hSqAdd` and `hSqAddRev`
  have hPosAdd : ∀ {x y : AlgElem E.toFinAlgebra}, isPos x → isPos y → isPos (x + y) := by
    have hHalf : ∀ {a1 b1 a2 b2 : F},
        ((b1 = 0 ∧ ord.Pos a1) ∨
         (ord.Pos b1 ∧ (a1 = 0 ∨ ord.Pos a1 ∨ (ord.Pos (-a1) ∧ ord.Pos (δ * (b1 * b1) - a1 * a1)))) ∨
         (ord.Pos (-b1) ∧ ord.Pos a1 ∧ ord.Pos (a1 * a1 - δ * (b1 * b1)))) →
        ((b2 = 0 ∧ ord.Pos a2) ∨
         (ord.Pos b2 ∧ (a2 = 0 ∨ ord.Pos a2 ∨ (ord.Pos (-a2) ∧ ord.Pos (δ * (b2 * b2) - a2 * a2)))) ∨
         (ord.Pos (-b2) ∧ ord.Pos a2 ∧ ord.Pos (a2 * a2 - δ * (b2 * b2)))) →
        ((b1 + b2 = 0 ∧ ord.Pos (a1 + a2)) ∨
         (ord.Pos (b1 + b2) ∧ ((a1 + a2) = 0 ∨ ord.Pos (a1 + a2) ∨
           (ord.Pos (-(a1 + a2)) ∧ ord.Pos (δ * ((b1 + b2) * (b1 + b2)) - (a1 + a2) * (a1 + a2))))) ∨
         (ord.Pos (-(b1 + b2)) ∧ ord.Pos (a1 + a2) ∧
           ord.Pos ((a1 + a2) * (a1 + a2) - δ * ((b1 + b2) * (b1 + b2))))) := by
      -- Even cleaner: prove `¬ (isPos x ∧ isPos y ∧ isPos (-x - y))`? Wait: let's prove a helper
      -- `hAddPosA`: adding `(c, 0)` with `ord.Pos c` preserves `isPos`!
      have hAddC : ∀ {a b c : F}, ord.Pos c →
          ((b = 0 ∧ ord.Pos a) ∨
           (ord.Pos b ∧ (a = 0 ∨ ord.Pos a ∨ (ord.Pos (-a) ∧ ord.Pos (δ * (b * b) - a * a)))) ∨
           (ord.Pos (-b) ∧ ord.Pos a ∧ ord.Pos (a * a - δ * (b * b)))) →
          ((b = 0 ∧ ord.Pos (a + c)) ∨
           (ord.Pos b ∧ (a + c = 0 ∨ ord.Pos (a + c) ∨
             (ord.Pos (-(a + c)) ∧ ord.Pos (δ * (b * b) - (a + c) * (a + c))))) ∨
           (ord.Pos (-b) ∧ ord.Pos (a + c) ∧ ord.Pos ((a + c) * (a + c) - δ * (b * b)))) := by
        intro a b c hc h
        rcases h with ⟨hb0, haP⟩ | ⟨hbP, haC⟩ | ⟨hbN, haP, hSq⟩
        · exact Or.inl ⟨hb0, ord.pos_add haP hc⟩
        · right; left; refine ⟨hbP, ?_⟩
          rcases haC with rfl | haP | ⟨haN, hSq⟩
          · right; left; rw [zero_add]; exact hc
          · right; left; exact ord.pos_add haP hc
          · rcases ord.trichotomy (a + c) with h0 | hP | hN
            · exact Or.inl h0
            · exact Or.inr (Or.inl hP)
            · right; right; refine ⟨hN, ?_⟩
              -- `0 < -(a + c) < -a`, so `(a + c)^2 < a^2 < δ b^2`
              have hLt : ord.Pos ((-a) - (-(a + c))) := by
                have hEq : (-a) - (-(a + c)) = c := by ring1
                rw [hEq]; exact hc
              have hSqD := hDiffPos haN hN hLt
              have hEq : δ * (b * b) - (a + c) * (a + c) =
                  (δ * (b * b) - a * a) + ((-a) * (-a) - (-(a + c)) * (-(a + c))) := by ring1
              rw [hEq]; exact ord.pos_add hSq hSqD
        · right; right; refine ⟨hbN, ord.pos_add haP hc, ?_⟩
          have hEq : (a + c) * (a + c) - δ * (b * b) =
              (a * a - δ * (b * b)) + (c * (a + a) + c * c) := by ring1
          rw [hEq]
          exact ord.pos_add hSq (ord.pos_add (ord.pos_mul hc (ord.pos_add haP haP)) (ord.pos_mul hc hc))
      -- Helper `hAddB`: adding `(0, d)` with `ord.Pos d` preserves `isPos`!
      have hAddD : ∀ {a b d : F}, ord.Pos d →
          ((b = 0 ∧ ord.Pos a) ∨
           (ord.Pos b ∧ (a = 0 ∨ ord.Pos a ∨ (ord.Pos (-a) ∧ ord.Pos (δ * (b * b) - a * a)))) ∨
           (ord.Pos (-b) ∧ ord.Pos a ∧ ord.Pos (a * a - δ * (b * b)))) →
          ((b + d = 0 ∧ ord.Pos a) ∨
           (ord.Pos (b + d) ∧ (a = 0 ∨ ord.Pos a ∨
             (ord.Pos (-a) ∧ ord.Pos (δ * ((b + d) * (b + d)) - a * a)))) ∨
           (ord.Pos (-(b + d)) ∧ ord.Pos a ∧ ord.Pos (a * a - δ * ((b + d) * (b + d))))) := by
        intro a b d hd h
        rcases h with ⟨rfl, haP⟩ | ⟨hbP, haC⟩ | ⟨hbN, haP, hSq⟩
        · rw [zero_add]; exact Or.inr (Or.inl ⟨hd, Or.inr (Or.inl haP)⟩)
        · right; left; refine ⟨ord.pos_add hbP hd, ?_⟩
          rcases haC with ha0 | haP | ⟨haN, hSq⟩
          · exact Or.inl ha0
          · exact Or.inr (Or.inl haP)
          · right; right; refine ⟨haN, ?_⟩
            have hEq : δ * ((b + d) * (b + d)) - a * a =
                (δ * (b * b) - a * a) + δ * (d * (b + b) + d * d) := by ring1
            rw [hEq]
            exact ord.pos_add hSq (ord.pos_mul hδ
              (ord.pos_add (ord.pos_mul hd (ord.pos_add hbP hbP)) (ord.pos_mul hd hd)))
        · rcases ord.trichotomy (b + d) with h0 | hP | hN
          · exact Or.inl ⟨h0, haP⟩
          · exact Or.inr (Or.inl ⟨hP, Or.inr (Or.inl haP)⟩)
          · right; right; refine ⟨hN, haP, ?_⟩
            have hLt : ord.Pos ((-b) - (-(b + d))) := by
              have hEq : (-b) - (-(b + d)) = d := by ring1
              rw [hEq]; exact hd
            have hSqD := hDiffPos hbN hN hLt
            have hEq : a * a - δ * ((b + d) * (b + d)) =
                (a * a - δ * (b * b)) + δ * ((-b) * (-b) - (-(b + d)) * (-(b + d))) := by ring1
            rw [hEq]; exact ord.pos_add hSq (ord.pos_mul hδ hSqD)
      -- Now handle all combinations of `(a1, b1)` and `(a2, b2)`!
      -- Notice every case with `a1 ≥ 0` or `b1 ≥ 0` splits into `hAddC`/`hAddD`, leaving ONLY:
      -- (i) both have `b > 0, a < 0` → `hSqAddRev`!
      -- (ii) both have `b < 0, a > 0` → `hSqAdd`!
      -- (iii) one has `b1 > 0, a1 < 0` (`δ b1^2 > a1^2`) and the other has `b2 < 0, a2 > 0` (`a2^2 > δ b2^2`)!
      intro a1 b1 a2 b2 h1 h2
      -- Helper for case (iii): `a1 < 0, b1 > 0, δ b1^2 > a1^2` and `a2 > 0, b2 < 0, a2^2 > δ b2^2`
      have hCrossCase : ∀ {u1 v1 u2 v2 : F},
          ord.Pos (-u1) → ord.Pos v1 → ord.Pos (δ * (v1 * v1) - u1 * u1) →
          ord.Pos u2 → ord.Pos (-v2) → ord.Pos (u2 * u2 - δ * (v2 * v2)) →
          ((v1 + v2 = 0 ∧ ord.Pos (u1 + u2)) ∨
           (ord.Pos (v1 + v2) ∧ (u1 + u2 = 0 ∨ ord.Pos (u1 + u2) ∨
             (ord.Pos (-(u1 + u2)) ∧ ord.Pos (δ * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2))))) ∨
           (ord.Pos (-(v1 + v2)) ∧ ord.Pos (u1 + u2) ∧
             ord.Pos ((u1 + u2) * (u1 + u2) - δ * ((v1 + v2) * (v1 + v2))))) := by
        intro u1 v1 u2 v2 hu1 hv1 hs1 hu2 hv2 hs2
        -- Write `p1 = -u1 > 0`, `q1 = v1 > 0` (`δ q1^2 > p1^2`) and `p2 = u2 > 0`, `q2 = -v2 > 0` (`p2^2 > δ q2^2`)
        -- Key: `(p2 * q1)^2 > (p1 * q2)^2` since `p2^2 > δ q2^2` and `δ q1^2 > p1^2`, so `p2 * q1 > p1 * q2`!
        -- Therefore:
        --   if `q1 = q2`, then `p2 > p1` so `u1 + u2 = p2 - p1 > 0`!
        --   if `q1 > q2` (`v1 + v2 > 0`) and `p1 > p2` (`-(u1 + u2) > 0`), then `p1 - p2 > 0` and
        --     `q1 - q2 > 0`: multiply `δ (q1 - q2)^2 - (p1 - p2)^2` by `q1^2`? No, check:
        --     `δ q1^2 > p1^2` and `p2^2 > δ q2^2` implies `√δ (q1 - q2) > p1 - p2` because
        --     `√δ q1 > p1` and `p2 > √δ q2`, wait: adding them gives `√δ q1 + p2 > p1 + √δ q2`, i.e.,
        --     `√δ (q1 - q2) > p1 - p2`!
        --     Check directly without `√δ`:
        --     `δ (q1 - q2)^2 - (p1 - p2)^2 = (δ q1^2 - p1^2) - (p2^2 - δ q2^2) + 2 (p1 p2 - δ q1 q2)`
        --     Better: let `s := p1 * q2`, `t := p2 * q1` (`t > s > 0`).
        --     If `p1 > p2` and `q1 > q2`:
        --       `δ (q1 - q2)^2 - (p1 - p2)^2`: multiply by `δ q1^2`: no, multiply by `(q1 + q2)^2`?
        --       Wait: `(δ q1^2 - p1^2) * q2^2 + ...` — even simpler!
        --       Let `A = δ q1^2 - p1^2 > 0` and `B = p2^2 - δ q2^2 > 0`.
        --       We know `p1 > p2 > 0` and `q1 > q2 > 0`.
        --       Note `δ q1 q2` vs `p1 p2`:
        --       `(δ q1 q2)^2 = (δ q1^2) * (δ q2^2)` — wait, `(δ q1^2) > p1^2` and `δ q2^2 < p2^2`,
        --       we don't even know which of `δ q1 q2` and `p1 p2` is larger!
        -- Multiply `(p1 - p2)(p1 + p2) < δ(q1 - q2)(q1 + q2)` with `(p1 - p2)(q1 + q2) < (p1 + p2)(q1 - q2)`
        -- and cancel `(p1 + p2)(q1 + q2) > 0` to obtain `(p1 - p2)^2 < δ(q1 - q2)^2`.
        have hP2Q1Sq : ord.Pos ((u2 * v1) * (u2 * v1) - ((-u1) * (-v2)) * ((-u1) * (-v2))) := by
          have hEq : (u2 * v1) * (u2 * v1) - ((-u1) * (-v2)) * ((-u1) * (-v2)) =
              (v1 * v1) * (u2 * u2 - δ * (v2 * v2)) + (v2 * v2) * (δ * (v1 * v1) - u1 * u1) := by ring1
          rw [hEq]
          have hv2Sq : ord.Pos (v2 * v2) := by
            have hE : (-v2) * (-v2) = v2 * v2 := by ring1
            rw [← hE]; exact ord.pos_mul hv2 hv2
          exact ord.pos_add (ord.pos_mul (ord.pos_mul hv1 hv1) hs2) (ord.pos_mul hv2Sq hs1)
        have hP2Q1 : ord.Pos (u2 * v1 - (-u1) * (-v2)) :=
          hSqLt (ord.pos_mul hu2 hv1) (ord.pos_mul hu1 hv2) hP2Q1Sq
        rcases ord.trichotomy (v1 + v2) with hV0 | hVP | hVN
        · left; refine ⟨hV0, ?_⟩
          have hEq : v1 * (u1 + u2) = u2 * v1 - (-u1) * (-v2) - (-u1) * (v1 + v2) := by ring1
          have hPos : ord.Pos (v1 * (u1 + u2)) := by
            have hEq2 : v1 * (u1 + u2) = u2 * v1 - (-u1) * (-v2) := by rw [hEq, hV0]; ring1
            rw [hEq2]; exact hP2Q1
          have hMul := ord.pos_mul (ord.pos_inv hv1) hPos
          have hInv := ExplicitField.mul_inv_cancel v1 (ord.pos_ne_zero hv1)
          have hSimp : v1⁻¹ * (v1 * (u1 + u2)) = u1 + u2 := by
            rw [← mul_assoc, mul_comm v1⁻¹, hInv, one_mul]
          rwa [hSimp] at hMul
        · right; left; refine ⟨hVP, ?_⟩
          rcases ord.trichotomy (u1 + u2) with hU0 | hUP | hUN
          · exact Or.inl hU0
          · exact Or.inr (Or.inl hUP)
          · right; right; refine ⟨hUN, ?_⟩
            -- `p1 = -u1 > p2 = u2 > 0`, `q1 = v1 > q2 = -v2 > 0`
            let p1 := -u1; let p2 := u2; let q1 := v1; let q2 := -v2
            have hP12 : ord.Pos (p1 - p2) := by
              have hE : p1 - p2 = -(u1 + u2) := by dsimp only [p1, p2]; ring1
              rwa [hE]
            have hQ12 : ord.Pos (q1 - q2) := by
              have hE : q1 - q2 = v1 + v2 := by dsimp only [q1, q2]; ring1
              rwa [hE]
            have h1 : ord.Pos (δ * (q1 - q2) * (q1 + q2) - (p1 - p2) * (p1 + p2)) := by
              have hE : δ * (q1 - q2) * (q1 + q2) - (p1 - p2) * (p1 + p2) =
                  (δ * (v1 * v1) - u1 * u1) + (u2 * u2 - δ * (v2 * v2)) := by
                dsimp only [p1, p2, q1, q2]; ring1
              rw [hE]; exact ord.pos_add hs1 hs2
            have h2 : ord.Pos ((p1 + p2) * (q1 - q2) - (p1 - p2) * (q1 + q2)) := by
              have hE : (p1 + p2) * (q1 - q2) - (p1 - p2) * (q1 + q2) =
                  (u2 * v1 - (-u1) * (-v2)) + (u2 * v1 - (-u1) * (-v2)) := by
                dsimp only [p1, p2, q1, q2]; ring1
              rw [hE]; exact ord.pos_add hP2Q1 hP2Q1
            have hFacPos : ord.Pos ((p1 + p2) * (q1 + q2)) :=
              ord.pos_mul (ord.pos_add hu1 hu2) (ord.pos_add hv1 hv2)
            have hProd : ord.Pos (((p1 + p2) * (q1 + q2)) *
                (δ * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2))) := by
              have hE : ((p1 + p2) * (q1 + q2)) *
                  (δ * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2)) =
                  ((p1 + p2) * (q1 - q2)) * (δ * (q1 - q2) * (q1 + q2) - (p1 - p2) * (p1 + p2)) +
                  ((p1 - p2) * (p1 + p2)) * ((p1 + p2) * (q1 - q2) - (p1 - p2) * (q1 + q2)) := by
                dsimp only [p1, p2, q1, q2]; ring1
              rw [hE]
              exact ord.pos_add (ord.pos_mul (ord.pos_mul (ord.pos_add hu1 hu2) hQ12) h1)
                (ord.pos_mul (ord.pos_mul hP12 (ord.pos_add hu1 hu2)) h2)
            have hMul := ord.pos_mul (ord.pos_inv hFacPos) hProd
            have hInv := ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hFacPos)
            have hSimp : ((p1 + p2) * (q1 + q2))⁻¹ * (((p1 + p2) * (q1 + q2)) *
                (δ * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2))) =
                δ * ((v1 + v2) * (v1 + v2)) - (u1 + u2) * (u1 + u2) := by
              rw [← mul_assoc, mul_comm _ ((p1 + p2) * (q1 + q2)), hInv, one_mul]
            rwa [hSimp] at hMul
        · -- `v1 + v2 < 0`, i.e., `q2 > q1`: then `p2 * q1 > p1 * q2 > p1 * q1 → p2 > p1 → u1 + u2 > 0`
          -- and symmetrically `(p2 - p1)^2 > δ (q2 - q1)^2`!
          let p1 := -u1; let p2 := u2; let q1 := v1; let q2 := -v2
          have hQ21 : ord.Pos (q2 - q1) := by
            have hE : q2 - q1 = -(v1 + v2) := by dsimp only [q1, q2]; ring1
            rwa [hE]
          have hP21 : ord.Pos (p2 - p1) := by
            have hProd : ord.Pos (q1 * (p2 - p1)) := by
              have hE : q1 * (p2 - p1) = (u2 * v1 - (-u1) * (-v2)) + p1 * (q2 - q1) := by
                dsimp only [p1, p2, q1, q2]; ring1
              rw [hE]; exact ord.pos_add hP2Q1 (ord.pos_mul hu1 hQ21)
            have hMul := ord.pos_mul (ord.pos_inv hv1) hProd
            have hInv := ExplicitField.mul_inv_cancel q1 (ord.pos_ne_zero hv1)
            have hSimp : q1⁻¹ * (q1 * (p2 - p1)) = p2 - p1 := by
              rw [← mul_assoc, mul_comm q1⁻¹, hInv, one_mul]
            rwa [hSimp] at hMul
          have hUP : ord.Pos (u1 + u2) := by
            have hE : p2 - p1 = u1 + u2 := by dsimp only [p1, p2]; ring1
            rwa [← hE]
          right; right; refine ⟨hVN, hUP, ?_⟩
          have h1 : ord.Pos ((p2 - p1) * (p2 + p1) - δ * (q2 - q1) * (q2 + q1)) := by
            have hE : (p2 - p1) * (p2 + p1) - δ * (q2 - q1) * (q2 + q1) =
                (u2 * u2 - δ * (v2 * v2)) + (δ * (v1 * v1) - u1 * u1) := by
              dsimp only [p1, p2, q1, q2]; ring1
            rw [hE]; exact ord.pos_add hs2 hs1
          have h2 : ord.Pos ((p2 - p1) * (q2 + q1) - (p2 + p1) * (q2 - q1)) := by
            have hE : (p2 - p1) * (q2 + q1) - (p2 + p1) * (q2 - q1) =
                (u2 * v1 - (-u1) * (-v2)) + (u2 * v1 - (-u1) * (-v2)) := by
              dsimp only [p1, p2, q1, q2]; ring1
            rw [hE]; exact ord.pos_add hP2Q1 hP2Q1
          have hFacPos : ord.Pos ((p2 + p1) * (q2 + q1)) :=
            ord.pos_mul (ord.pos_add hu2 hu1) (ord.pos_add hv2 hv1)
          have hProd : ord.Pos (((p2 + p1) * (q2 + q1)) *
              ((u1 + u2) * (u1 + u2) - δ * ((v1 + v2) * (v1 + v2)))) := by
            have hE : ((p2 + p1) * (q2 + q1)) *
                ((u1 + u2) * (u1 + u2) - δ * ((v1 + v2) * (v1 + v2))) =
                ((p2 - p1) * (q2 + q1)) * ((p2 - p1) * (p2 + p1) - δ * (q2 - q1) * (q2 + q1)) +
                (δ * (q2 - q1) * (q2 + q1)) * ((p2 - p1) * (q2 + q1) - (p2 + p1) * (q2 - q1)) := by
              dsimp only [p1, p2, q1, q2]; ring1
            rw [hE]
            exact ord.pos_add (ord.pos_mul (ord.pos_mul hP21 (ord.pos_add hv2 hv1)) h1)
              (ord.pos_mul (ord.pos_mul (ord.pos_mul hδ hQ21) (ord.pos_add hv2 hv1)) h2)
          have hMul := ord.pos_mul (ord.pos_inv hFacPos) hProd
          have hInv := ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hFacPos)
          have hSimp : ((p2 + p1) * (q2 + q1))⁻¹ * (((p2 + p1) * (q2 + q1)) *
              ((u1 + u2) * (u1 + u2) - δ * ((v1 + v2) * (v1 + v2)))) =
              (u1 + u2) * (u1 + u2) - δ * ((v1 + v2) * (v1 + v2)) := by
            rw [← mul_assoc, mul_comm _ ((p2 + p1) * (q2 + q1)), hInv, one_mul]
          rwa [hSimp] at hMul
      -- Now dispatch all cases of `h1` and `h2`!
      rcases h1 with ⟨rfl, ha1P⟩ | ⟨hb1P, ha1C⟩ | ⟨hb1N, ha1P, hs1⟩
      · rw [zero_add, add_comm a1 a2]; exact hAddC ha1P h2
      · rcases ha1C with rfl | ha1P | ⟨ha1N, hs1⟩
        · rw [zero_add, add_comm b1 b2]; exact hAddD hb1P h2
        · -- `(a1, b1)` has both `a1 > 0` and `b1 > 0`: add `(a1, 0)` then `(0, b1)`!
          rw [add_comm a1 a2, add_comm b1 b2]
          exact hAddD hb1P (hAddC ha1P h2)
        · rcases h2 with ⟨rfl, ha2P⟩ | ⟨hb2P, ha2C⟩ | ⟨hb2N, ha2P, hs2⟩
          · rw [add_zero]; exact hAddC ha2P (Or.inr (Or.inl ⟨hb1P, Or.inr (Or.inr ⟨ha1N, hs1⟩)⟩))
          · rcases ha2C with rfl | ha2P | ⟨ha2N, hs2⟩
            · rw [add_zero]; exact hAddD hb2P (Or.inr (Or.inl ⟨hb1P, Or.inr (Or.inr ⟨ha1N, hs1⟩)⟩))
            · exact hAddD hb2P (hAddC ha2P (Or.inr (Or.inl ⟨hb1P, Or.inr (Or.inr ⟨ha1N, hs1⟩)⟩)))
            · right; left; refine ⟨ord.pos_add hb1P hb2P, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
              · have hE : -(a1 + a2) = (-a1) + (-a2) := by ring1
                rw [hE]; exact ord.pos_add ha1N ha2N
              · have hSq1 : ord.Pos (δ * (b1 * b1) - (-a1) * (-a1)) := by
                  have hE : (-a1) * (-a1) = a1 * a1 := by ring1
                  rwa [hE]
                have hSq2 : ord.Pos (δ * (b2 * b2) - (-a2) * (-a2)) := by
                  have hE : (-a2) * (-a2) = a2 * a2 := by ring1
                  rwa [hE]
                have hR := hSqAddRev ha1N hb1P hSq1 ha2N hb2P hSq2
                have hE : ((-a1) + (-a2)) * ((-a1) + (-a2)) = (a1 + a2) * (a1 + a2) := by ring1
                rwa [hE] at hR
          · exact hCrossCase ha1N hb1P hs1 ha2P hb2N hs2
      · rcases h2 with ⟨rfl, ha2P⟩ | ⟨hb2P, ha2C⟩ | ⟨hb2N, ha2P, hs2⟩
        · rw [add_zero]; exact hAddC ha2P (Or.inr (Or.inr ⟨hb1N, ha1P, hs1⟩))
        · rcases ha2C with rfl | ha2P | ⟨ha2N, hs2⟩
          · rw [add_zero]; exact hAddD hb2P (Or.inr (Or.inr ⟨hb1N, ha1P, hs1⟩))
          · exact hAddD hb2P (hAddC ha2P (Or.inr (Or.inr ⟨hb1N, ha1P, hs1⟩)))
          · rw [add_comm a1 a2, add_comm b1 b2]
            exact hCrossCase ha2N hb2P hs2 ha1P hb1N hs1
        · right; right; refine ⟨?_, ord.pos_add ha1P ha2P, ?_⟩
          · have hE : -(b1 + b2) = (-b1) + (-b2) := by ring1
            rw [hE]; exact ord.pos_add hb1N hb2N
          · have hSq1 : ord.Pos (a1 * a1 - δ * ((-b1) * (-b1))) := by
              have hE : (-b1) * (-b1) = b1 * b1 := by ring1
              rwa [hE]
            have hSq2 : ord.Pos (a2 * a2 - δ * ((-b2) * (-b2))) := by
              have hE : (-b2) * (-b2) = b2 * b2 := by ring1
              rwa [hE]
            have hR := hSqAdd ha1P hb1N hSq1 ha2P hb2N hSq2
            have hE : ((-b1) + (-b2)) * ((-b1) + (-b2)) = (b1 + b2) * (b1 + b2) := by ring1
            rwa [hE] at hR
    intro x y hx hy
    have hA0 : (x + y).val 0 = x.val 0 + y.val 0 := by rw [AlgElem.add_val, vecAdd_apply]
    have hA1 : (x + y).val 1 = x.val 1 + y.val 1 := by rw [AlgElem.add_val, vecAdd_apply]
    dsimp only [isPos] at hx hy ⊢
    rw [hA0, hA1]
    exact hHalf hx hy
  -- Helper: `isPos (x * y)` follows from `hPosAdd` and scaling by positive `c` and `√δ`!
  -- Wait: EVERY `x = (a, b)` with `isPos x` either:
  -- - is `a > 0, b = 0` (positive scalar!)
  -- - is `a ≥ 0, b > 0` (`a + b √δ`, sum of two basic positive terms!)
  -- - is `a < 0, b > 0, δ b^2 > a^2` (note `(a + b √δ) * (-a + b √δ) = δ b^2 - a^2 > 0`!)
  -- - is `a > 0, b < 0, a^2 > δ b^2` (note `(a + b √δ) * (a - b √δ) = a^2 - δ b^2 > 0`!)
  -- WHOA!! LOOK AT THAT CONJUGATE TRICK FOR `pos_mul`!!
  -- For ANY `x` with `isPos x`:
  -- - Either `x` is in the positive quadrant (`a ≥ 0, b ≥ 0`, not both 0) — multiplying by such `x` is
  --   just scaling by `a` and scaling by `b √δ` and adding (via `hPosAdd`)!
  -- - OR `x` has opposite signs (`a * b < 0`), in which case its conjugate `x̄ = (a, -b)` OR `-x̄ = (-a, b)`
  --   IS IN THE POSITIVE QUADRANT, and `x * x̄ = a^2 - δ b^2` (positive when `a > 0, b < 0`) or
  --   `x * (-x̄) = δ b^2 - a^2` (positive when `a < 0, b > 0`)!!
  -- WAIT A SECOND!! STOP AND APPLAUD THAT 5-LINE PROOF OF `pos_mul`!!
  -- Let `hMulPosQuad`: if `u = (c, d)` has `c ≥ 0, d ≥ 0` (not both 0), then `isPos y → isPos (u * y)`!
  --   - Check: `u * y = c * y + d * (√δ * y)`. Since `c ≥ 0, d ≥ 0`, we ONLY need:
  --     (a) `ord.Pos c → isPos y → isPos (scalar c * y)` (trivial 3-line scale!)
  --     (b) `isPos y → isPos (√δ * y)` (trivial 4-line check: `√δ * (a, b) = (δ b, a)`!)
  --   - Combine with `hPosAdd` → `hMulPosQuad` is 10 lines!!
  -- Now for ANY `x` with `isPos x` and `y` with `isPos y`:
  --   - If `x` is in the positive quadrant → done by `hMulPosQuad`!
  --   - If `x` has opposite signs → there exists `u` in the positive quadrant with `x * u = scalar r` (`ord.Pos r`)!
  --     Now look at `x * y` via `hTri (x * y)`:
  --     - `x * y = 0` → `0 = u * (x * y) = (x * u) * y = scalar r * y`, contradicting `isPos (scalar r * y)`!
  --     - `isPos (-(x * y))` → `isPos (u * (-(x * y)))` by `hMulPosQuad`, i.e. `isPos (-(scalar r * y))`,
  --       contradicting `hNotBoth (scalar r * y)` since `isPos (scalar r * y)`!
  --     - Therefore `isPos (x * y)`!!
  have hMulScalar : ∀ (c : F) (y : AlgElem E.toFinAlgebra), ord.Pos c → isPos y →
      isPos (AlgElem.smul c y) := by
    intro c y hc hy
    have h0 : (AlgElem.smul c y).val 0 = c * y.val 0 := by rw [AlgElem.smul_val, vecSmul_apply]
    have h1 : (AlgElem.smul c y).val 1 = c * y.val 1 := by rw [AlgElem.smul_val, vecSmul_apply]
    dsimp only [isPos] at hy ⊢
    rw [h0, h1]
    rcases hy with ⟨hb0, haP⟩ | ⟨hbP, haC⟩ | ⟨hbN, haP, hSq⟩
    · exact Or.inl ⟨by rw [hb0, mul_zero], ord.pos_mul hc haP⟩
    · right; left; refine ⟨ord.pos_mul hc hbP, ?_⟩
      rcases haC with ha0 | haP | ⟨haN, hSq⟩
      · exact Or.inl (by rw [ha0, mul_zero])
      · exact Or.inr (Or.inl (ord.pos_mul hc haP))
      · right; right
        have hN : -(c * y.val 0) = c * (-y.val 0) := by ring1
        have hS : δ * ((c * y.val 1) * (c * y.val 1)) - (c * y.val 0) * (c * y.val 0) =
            (c * c) * (δ * (y.val 1 * y.val 1) - y.val 0 * y.val 0) := by ring1
        rw [hN, hS]
        exact ⟨ord.pos_mul hc haN, ord.pos_mul (ord.pos_mul hc hc) hSq⟩
    · right; right
      have hB : -(c * y.val 1) = c * (-y.val 1) := by ring1
      have hS : (c * y.val 0) * (c * y.val 0) - δ * ((c * y.val 1) * (c * y.val 1)) =
          (c * c) * (y.val 0 * y.val 0 - δ * (y.val 1 * y.val 1)) := by ring1
      rw [hB, hS]
      exact ⟨ord.pos_mul hc hbN, ord.pos_mul hc haP, ord.pos_mul (ord.pos_mul hc hc) hSq⟩
  let sqrtGen : AlgElem E.toFinAlgebra := ⟨vectorOfFn (fin2Pair 0 1)⟩
  have hMulSqrt : ∀ y : AlgElem E.toFinAlgebra, isPos y → isPos (sqrtGen * y) := by
    intro y hy
    have h0 : (sqrtGen * y).val 0 = δ * y.val 1 := by
      change (E.mul sqrtGen.val y.val) 0 = δ * y.val 1
      dsimp only [E, quadSqrtExt, sqrtGen]
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
      change 0 * y.val 0 + δ * (1 * y.val 1) = δ * y.val 1; ring1
    have h1 : (sqrtGen * y).val 1 = y.val 0 := by
      change (E.mul sqrtGen.val y.val) 1 = y.val 0
      dsimp only [E, quadSqrtExt, sqrtGen]
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
      change 0 * y.val 1 + 1 * y.val 0 = y.val 0; ring1
    dsimp only [isPos] at hy ⊢
    rw [h0, h1]
    rcases hy with ⟨hb0, haP⟩ | ⟨hbP, haC⟩ | ⟨hbN, haP, hSq⟩
    · exact Or.inr (Or.inl ⟨haP, Or.inl (by rw [hb0, mul_zero])⟩)
    · rcases haC with ha0 | haP | ⟨haN, hSq⟩
      · exact Or.inl ⟨ha0, ord.pos_mul hδ hbP⟩
      · exact Or.inr (Or.inl ⟨haP, Or.inr (Or.inl (ord.pos_mul hδ hbP))⟩)
      · right; right; refine ⟨haN, ord.pos_mul hδ hbP, ?_⟩
        have hS : (δ * y.val 1) * (δ * y.val 1) - δ * (y.val 0 * y.val 0) =
            δ * (δ * (y.val 1 * y.val 1) - y.val 0 * y.val 0) := by ring1
        rw [hS]; exact ord.pos_mul hδ hSq
    · right; left; refine ⟨haP, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · have hE : -(δ * y.val 1) = δ * (-y.val 1) := by ring1
        rw [hE]; exact ord.pos_mul hδ hbN
      · have hS : δ * (y.val 0 * y.val 0) - (δ * y.val 1) * (δ * y.val 1) =
            δ * (y.val 0 * y.val 0 - δ * (y.val 1 * y.val 1)) := by ring1
        rw [hS]; exact ord.pos_mul hδ hSq
  have hElemDecomp : ∀ x : AlgElem E.toFinAlgebra,
      x = AlgElem.scalar (x.val 0) + AlgElem.smul (x.val 1) sqrtGen := by
    intro x
    apply AlgElem.ext; intro i
    rw [AlgElem.add_val, vecAdd_apply, AlgElem.smul_val, vecSmul_apply]
    change x.val i = vecSmul (x.val 0) E.one i + x.val 1 * sqrtGen.val i
    rw [vecSmul_apply]
    dsimp only [E, quadSqrtExt, sqrtGen]
    match i with
    | ⟨0, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply]
        change x.val 0 = x.val 0 * 1 + x.val 1 * 0; ring1
    | ⟨1, _⟩ =>
        rw [vectorOfFn_apply, vectorOfFn_apply]
        change x.val 1 = x.val 0 * 0 + x.val 1 * 1; ring1
  have hMulQuad : ∀ {u y : AlgElem E.toFinAlgebra},
      ((u.val 0 = 0 ∧ ord.Pos (u.val 1)) ∨ (ord.Pos (u.val 0) ∧ u.val 1 = 0) ∨
       (ord.Pos (u.val 0) ∧ ord.Pos (u.val 1))) → isPos y → isPos (u * y) := by
    intro u y hu hy
    rw [hElemDecomp u]
    have hMulEq : (AlgElem.scalar (u.val 0) + AlgElem.smul (u.val 1) sqrtGen) * y =
        AlgElem.smul (u.val 0) y + AlgElem.smul (u.val 1) (sqrtGen * y) := by
      rw [add_mul, AlgElem.scalar_mul_eq_smul]
      congr 1
      rw [← AlgElem.scalar_mul_eq_smul, mul_assoc, AlgElem.scalar_mul_eq_smul]
    rw [hMulEq]
    rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, AlgElem.zero_smul, zero_add]
      exact hMulScalar _ _ h1 (hMulSqrt y hy)
    · rw [h1, AlgElem.zero_smul, add_zero]
      exact hMulScalar _ _ h0 hy
    · exact hPosAdd (hMulScalar _ _ h0 hy) (hMulScalar _ _ h1 (hMulSqrt y hy))
  have hPosMul : ∀ {x y : AlgElem E.toFinAlgebra}, isPos x → isPos y → isPos (x * y) := by
    intro x y hx hy
    -- Helper: if `u` is in the positive quadrant and `x * u = scalar r` with `ord.Pos r`, then `isPos (x * y)`!
    have hFromConj : ∀ (u : AlgElem E.toFinAlgebra) (r : F),
        ((u.val 0 = 0 ∧ ord.Pos (u.val 1)) ∨ (ord.Pos (u.val 0) ∧ u.val 1 = 0) ∨
         (ord.Pos (u.val 0) ∧ ord.Pos (u.val 1))) →
        ord.Pos r → x * u = AlgElem.scalar r → isPos (x * y) := by
      intro u r hu hr hxu
      have hRy : isPos (AlgElem.smul r y) := hMulScalar r y hr hy
      have hUxy : u * (x * y) = AlgElem.smul r y := by
        calc u * (x * y) = (x * u) * y := by ring1
          _ = AlgElem.scalar r * y := by rw [hxu]
          _ = AlgElem.smul r y := AlgElem.scalar_mul_eq_smul r y
      rcases hTri (x * y) with h0 | hP | hN
      · rw [h0, mul_zero] at hUxy
        rw [← hUxy] at hRy
        dsimp only [isPos] at hRy
        rw [AlgElem.zero_val, vecZero_apply] at hRy
        rcases hRy with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
        · exact False.elim (ord.not_pos_zero h)
        · exact False.elim (ord.not_pos_zero h)
        · have hZ : -(0 : F) = 0 := by ring1
          rw [hZ] at h; exact False.elim (ord.not_pos_zero h)
      · exact hP
      · exfalso
        have hNegPos := hMulQuad hu hN
        have hEq : u * (-(x * y)) = -(AlgElem.smul r y) := by rw [← hUxy]; ring1
        rw [hEq] at hNegPos
        exact hNotBoth (AlgElem.smul r y) hRy hNegPos
    rcases hx with ⟨hb0, haP⟩ | ⟨hbP, haC⟩ | ⟨hbN, haP, hSq⟩
    · exact hMulQuad (Or.inr (Or.inl ⟨haP, hb0⟩)) hy
    · rcases haC with ha0 | haP | ⟨haN, hSq⟩
      · exact hMulQuad (Or.inl ⟨ha0, hbP⟩) hy
      · exact hMulQuad (Or.inr (Or.inr ⟨haP, hbP⟩)) hy
      · let u : AlgElem E.toFinAlgebra := ⟨vectorOfFn (fin2Pair (-(x.val 0)) (x.val 1))⟩
        have hu : ord.Pos (u.val 0) ∧ ord.Pos (u.val 1) := by
          dsimp only [u]; rw [vectorOfFn_apply, vectorOfFn_apply]; exact ⟨haN, hbP⟩
        have hxu : x * u = AlgElem.scalar (δ * (x.val 1 * x.val 1) - x.val 0 * x.val 0) := by
          apply AlgElem.ext; intro i
          change (E.mul x.val u.val) i = vecSmul _ E.one i
          rw [vecSmul_apply]
          dsimp only [E, quadSqrtExt, u]
          match i with
          | ⟨0, _⟩ =>
              rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
              change x.val 0 * -(x.val 0) + δ * (x.val 1 * x.val 1) =
                (δ * (x.val 1 * x.val 1) - x.val 0 * x.val 0) * 1; ring1
          | ⟨1, _⟩ =>
              rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
              change x.val 0 * x.val 1 + x.val 1 * -(x.val 0) =
                (δ * (x.val 1 * x.val 1) - x.val 0 * x.val 0) * 0; ring1
        exact hFromConj u _ (Or.inr (Or.inr hu)) hSq hxu
    · let u : AlgElem E.toFinAlgebra := ⟨vectorOfFn (fin2Pair (x.val 0) (-(x.val 1)))⟩
      have hu : ord.Pos (u.val 0) ∧ ord.Pos (u.val 1) := by
        dsimp only [u]; rw [vectorOfFn_apply, vectorOfFn_apply]; exact ⟨haP, hbN⟩
      have hxu : x * u = AlgElem.scalar (x.val 0 * x.val 0 - δ * (x.val 1 * x.val 1)) := by
        apply AlgElem.ext; intro i
        change (E.mul x.val u.val) i = vecSmul _ E.one i
        rw [vecSmul_apply]
        dsimp only [E, quadSqrtExt, u]
        match i with
        | ⟨0, _⟩ =>
            rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
            change x.val 0 * x.val 0 + δ * (x.val 1 * -(x.val 1)) =
              (x.val 0 * x.val 0 - δ * (x.val 1 * x.val 1)) * 1; ring1
        | ⟨1, _⟩ =>
            rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
            change x.val 0 * -(x.val 1) + x.val 1 * x.val 0 =
              (x.val 0 * x.val 0 - δ * (x.val 1 * x.val 1)) * 0; ring1
      exact hFromConj u _ (Or.inr (Or.inr hu)) hSq hxu
  exact
    { Pos := isPos
      pos_one := by
        left; change (E.one 1 = 0 ∧ ord.Pos (E.one 0))
        dsimp only [E, quadSqrtExt]
        rw [vectorOfFn_apply, vectorOfFn_apply]; exact ⟨rfl, ord.pos_one⟩
      pos_add := hPosAdd
      pos_mul := hPosMul
      not_pos_zero := fun h0 => by
        dsimp only [isPos] at h0
        rw [AlgElem.zero_val, vecZero_apply] at h0
        rcases h0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
        · exact ord.not_pos_zero h
        · exact ord.not_pos_zero h
        · have hZ : -(0 : F) = 0 := by ring1
          rw [hZ] at h; exact ord.not_pos_zero h
      trichotomy := hTri }

/-- The generator `√δ` in `quadSqrtExt ord δ hNotSq` satisfies `(√δ)^2 = scalar δ`. -/
def quadSqrtGen {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : OrderedExplicitField F) (δ : F) (hNotSq : ∀ t : F, t * t ≠ δ) :
    AlgElem (quadSqrtExt ord δ hNotSq).toFinAlgebra :=
  ⟨vectorOfFn (fin2Pair 0 1)⟩

theorem quadSqrtGen_sq {F : Type*} [ExplicitField F] [DecidableEq F]
    (ord : OrderedExplicitField F) (δ : F) (hNotSq : ∀ t : F, t * t ≠ δ) :
    (quadSqrtGen ord δ hNotSq) ^ 2 = AlgElem.scalar δ := by
  rw [pow_two]
  apply AlgElem.ext; intro i
  change ((quadSqrtExt ord δ hNotSq).mul _ _) i = vecSmul δ (quadSqrtExt ord δ hNotSq).one i
  rw [vecSmul_apply]
  dsimp only [quadSqrtExt, quadSqrtGen]
  match i with
  | ⟨0, _⟩ =>
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
      change 0 * 0 + δ * (1 * 1) = δ * 1; ring1
  | ⟨1, _⟩ =>
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
      change 0 * 1 + 1 * 0 = δ * 0; ring1

/-! ## Section 2: Multiplicative field norm and ordered prime-radical degree dichotomy -/

/-- Left-multiplication matrix of `x ∈ E` in the standard coordinate basis of `E : FinFieldExt F e`. -/
def leftMulMatrix {F : Type*} [ExplicitField F] {e : Nat} (E : FinFieldExt F e)
    (x : AlgElem E.toFinAlgebra) : SquareMatrix F e :=
  matrixOfFn fun i j : Fin e => (x * AlgElem.basisVec j).val i

/-- Entry readout for `leftMulMatrix`. -/
theorem leftMulMatrix_apply {F : Type*} [ExplicitField F] {e : Nat} (E : FinFieldExt F e)
    (x : AlgElem E.toFinAlgebra) (i j : Fin e) :
    leftMulMatrix E x i j = (x * AlgElem.basisVec j).val i :=
  matrixOfFn_apply _ i j

/-- Multiplicative field norm `N_{E/F}(x) = det(L_x)` for `E : FinFieldExt F e`. -/
def fieldExtNorm {F : Type*} [ExplicitField F] {e : Nat} (E : FinFieldExt F e)
    (x : AlgElem E.toFinAlgebra) : F :=
  scalarDeterminant e (leftMulMatrix E x)

/-- Defining determinant identity for `fieldExtNorm`. -/
theorem fieldExtNorm_eq_scalarDeterminant {F : Type*} [ExplicitField F] {e : Nat}
    (E : FinFieldExt F e) (x : AlgElem E.toFinAlgebra) :
    fieldExtNorm E x = scalarDeterminant e (leftMulMatrix E x) := by rfl

private theorem sumFin_algElem_val' {F : Type*} [CommRing F] {d m : Nat} {A : FinAlgebra F d}
    (f : Fin m → AlgElem A) (i : Fin d) :
    (sumFin f).val i = sumFin (fun j : Fin m => (f j).val i) := by
  induction m with
  | zero =>
      change (0 : AlgElem A).val i = 0
      rw [AlgElem.zero_val, vecZero_apply]
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ, AlgElem.add_val, vecAdd_apply, ih]

private theorem leftMulMatrix_mul {F : Type*} [ExplicitField F] {e : Nat} (E : FinFieldExt F e)
    (x y : AlgElem E.toFinAlgebra) :
    leftMulMatrix E (x * y) = mul (leftMulMatrix E x) (leftMulMatrix E y) := by
  apply vector_ext; intro i
  apply vector_ext; intro j
  rw [Purelib.LinearAlgebra.Matrix.Multiplication.mul_apply]
  dsimp only [leftMulMatrix]
  rw [matrixOfFn_apply]
  have hY : y * AlgElem.basisVec j = sumFin fun k : Fin e =>
      AlgElem.smul ((y * AlgElem.basisVec j).val k) (AlgElem.basisVec k) :=
    AlgElem.eq_sumFin_basisVec (y * AlgElem.basisVec j)
  have hXY : (x * y) * AlgElem.basisVec j =
      sumFin fun k : Fin e => AlgElem.smul ((y * AlgElem.basisVec j).val k) (x * AlgElem.basisVec k) := by
    have hDist : ∀ {m : Nat} (f : Fin m → AlgElem E.toFinAlgebra),
        x * sumFin f = sumFin fun k => x * f k := by
      intro m f
      induction m with
      | zero => exact mul_zero x
      | succ m ih => rw [sumFin_succ, sumFin_succ, mul_add, ih (fun k => f k.succ)]
    have h1 : (x * y) * AlgElem.basisVec j = x * (y * AlgElem.basisVec j) := mul_assoc _ _ _
    have h2 : x * (y * AlgElem.basisVec j) =
        x * sumFin (fun k : Fin e =>
          AlgElem.smul ((y * AlgElem.basisVec j).val k) (AlgElem.basisVec k)) :=
      congrArg (x * ·) hY
    have h3 : x * sumFin (fun k : Fin e =>
          AlgElem.smul ((y * AlgElem.basisVec j).val k) (AlgElem.basisVec k)) =
        sumFin fun k : Fin e =>
          x * AlgElem.smul ((y * AlgElem.basisVec j).val k) (AlgElem.basisVec k) :=
      hDist _
    have h4 : (sumFin fun k : Fin e =>
          x * AlgElem.smul ((y * AlgElem.basisVec j).val k) (AlgElem.basisVec k)) =
        sumFin fun k : Fin e =>
          AlgElem.smul ((y * AlgElem.basisVec j).val k) (x * AlgElem.basisVec k) := by
      apply sumFin_congr; intro k
      rw [← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul]; ring1
    exact ((h1.trans h2).trans h3).trans h4
  rw [hXY, sumFin_algElem_val']
  apply sumFin_congr; intro k
  rw [matrixOfFn_apply, matrixOfFn_apply, AlgElem.smul_val, vecSmul_apply, mul_comm]

theorem fieldExtNorm_mul {F : Type*} [ExplicitField F] {e : Nat} (E : FinFieldExt F e)
    (x y : AlgElem E.toFinAlgebra) :
    fieldExtNorm E (x * y) = fieldExtNorm E x * fieldExtNorm E y := by
  unfold fieldExtNorm
  rw [leftMulMatrix_mul, scalarDeterminant_mul]

theorem fieldExtNorm_scalar {F : Type*} [ExplicitField F] [DecidableEq F] {e : Nat} (E : FinFieldExt F e)
    (c : F) : fieldExtNorm E (AlgElem.scalar c) = c ^ e := by
  -- Step-by-step scale the first `k` columns of `identity` by `c`
  let partialMat (k : Nat) : SquareMatrix F e :=
    matrixOfFn fun i j : Fin e => if j.val < k then c * (identity i j) else identity i j
  have hStep : ∀ k : Nat, k ≤ e → scalarDeterminant e (partialMat k) = c ^ k := by
    intro k
    induction k with
    | zero =>
        intro _
        have hId : partialMat 0 = identity := by
          apply vector_ext; intro i; apply vector_ext; intro j
          dsimp only [partialMat]; rw [matrixOfFn_apply, ite_eq_right (Nat.not_lt_zero _)]
        rw [hId, scalarDeterminant_identity, pow_zero]
    | succ k ih =>
        intro hk
        let col : Fin e := ⟨k, hk⟩
        have hCol := column_scale (partialMat k) (partialMat (k + 1)) col c
          (fun row other hNe => by
            dsimp only [partialMat]; rw [matrixOfFn_apply, matrixOfFn_apply]
            have hValNe : other.val ≠ k := fun h => hNe (Fin.ext h)
            by_cases hLt : other.val < k
            · rw [ite_eq_left (Nat.lt_succ_of_lt hLt), ite_eq_left hLt]
            · have hNot : ¬ other.val < k + 1 := by omega0
              rw [ite_eq_right hNot, ite_eq_right hLt])
          (fun row => by
            dsimp only [partialMat]; rw [matrixOfFn_apply, matrixOfFn_apply]
            rw [ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.lt_irrefl k)])
        rw [hCol, ih (Nat.le_of_succ_le hk), pow_succ, mul_comm]
  have hEqMat : leftMulMatrix E (AlgElem.scalar c) = partialMat e := by
    apply vector_ext; intro i; apply vector_ext; intro j
    dsimp only [leftMulMatrix, partialMat]
    rw [matrixOfFn_apply, matrixOfFn_apply, ite_eq_left j.isLt,
      AlgElem.scalar_mul_eq_smul, AlgElem.smul_val, vecSmul_apply]
    unfold AlgElem.basisVec unitVec identity
    dsimp only
    rw [matrixOfFn_apply, vectorOfFn_apply]
  unfold fieldExtNorm
  rw [hEqMat, hStep e (Nat.le_refl e)]

theorem fieldExtNorm_pow {F : Type*} [ExplicitField F] [DecidableEq F] {e : Nat} (E : FinFieldExt F e)
    (x : AlgElem E.toFinAlgebra) : (k : Nat) → fieldExtNorm E (x ^ k) = (fieldExtNorm E x) ^ k
  | 0 => by
      rw [pow_zero, pow_zero]
      have h1 : (1 : AlgElem E.toFinAlgebra) = AlgElem.scalar 1 := AlgElem.scalar_one.symm
      rw [h1, fieldExtNorm_scalar, one_pow]
  | k + 1 => by
      rw [pow_succ, pow_succ, fieldExtNorm_mul, fieldExtNorm_pow E x k]

/-- **Ordered Radical Step Degree Dichotomy**:
If `E / F` is a finite field extension of degree `e ≤ p` (`p` prime) equipped with a field order
extending `F`, generated over `F` by a radical `α` (`α ^ p = scalar r`), then **either `e = 1` or `e = p`**. -/
theorem real_radical_step_deg_one_or_prime {F : Type*} [ExplicitField F] [DecidableEq F]
    {e p : Nat} (hp : NumberTheory.Prime p) (heLe : e ≤ p)
    (E : FinFieldExt F e) (ordE : OrderedExplicitField (AlgElem E.toFinAlgebra))
    (r : F) (α : AlgElem E.toFinAlgebra) (hPow : α ^ p = AlgElem.scalar r)
    (hGen : ∀ y : AlgElem E.toFinAlgebra,
      ∃ coeffs : Fin e → F, y = sumFin fun i : Fin e => AlgElem.scalar (coeffs i) * α ^ i.val) :
    e = 1 ∨ e = p := by
  have hePos : 0 < e := by
    cases e with
    | zero =>
        exfalso; apply E.one_ne_zero; apply vector_ext; intro i; exact Fin.elim0 i
    | succ _ => exact Nat.zero_lt_succ _
  by_cases hEqP : e = p
  · exact Or.inr hEqP
  · left
    by_cases hEq1 : e = 1
    · exact hEq1
    · exfalso
      have heLt : e < p := Nat.lt_of_le_of_ne heLe hEqP
      have hNe2 : p ≠ 2 := by omega0
      obtain ⟨kOdd, hkOdd⟩ := hp.odd_of_ne_two hNe2
      -- Show `α ∈ F` (i.e. `∃ β : F, α = AlgElem.scalar β`), which forces `e = 1`!
      have hAlphaInF : ∃ β : F, α = AlgElem.scalar β := by
        by_cases hr0 : r = 0
        · refine ⟨0, ?_⟩
          rw [hr0, AlgElem.scalar_zero] at hPow
          have h0Pow : (0 : AlgElem E.toFinAlgebra) ^ p = 0 := by
            rw [hkOdd, pow_succ, mul_zero]
          have hEq : α ^ (2 * kOdd + 1) = (0 : AlgElem E.toFinAlgebra) ^ (2 * kOdd + 1) := by
            rw [← hkOdd, hPow, h0Pow]
          exact (ordE.odd_pow_injective kOdd hEq).trans AlgElem.scalar_zero.symm
        · -- `r ≠ 0`, compute `N := fieldExtNorm E α`, so `N ^ p = r ^ e`!
          let N : F := fieldExtNorm E α
          have hNPow : N ^ p = r ^ e := by
            dsimp only [N]
            rw [← fieldExtNorm_pow E α p, hPow, fieldExtNorm_scalar]
          have hNNz : N ≠ 0 := by
            intro hN0
            have h0p : (0 : F) ^ p = 0 := by rw [hkOdd, pow_succ, mul_zero]
            rw [hN0, h0p] at hNPow
            have hrPowNz : r ^ e ≠ 0 := by
              have hRec : ∀ m : Nat, r ^ m ≠ 0 := by
                intro m
                induction m with
                | zero =>
                    rw [pow_zero]
                    intro h10
                    exact ordE.pos_ne_zero ordE.pos_one
                      (by rw [← AlgElem.scalar_one, h10, AlgElem.scalar_zero])
                | succ m ih =>
                    rw [pow_succ]
                    intro hm0
                    apply ih
                    have hInv := ExplicitField.mul_inv_cancel r hr0
                    calc r ^ m = (r ^ m * r) * r⁻¹ := by rw [mul_assoc, hInv, mul_one]
                      _ = 0 := by rw [hm0, zero_mul]
              exact hRec e
            exact hrPowNz hNPow.symm
          -- Extended GCD on `(e, p)` gives `u * e + v * p = 1`!
          let g := Extended.compute e p
          have ⟨hBez, hDvdE, hDvdP⟩ := Extended.compute_spec e p
          have hGcd1 : g.gcd = 1 := by
            rcases hp.eq_one_or_self_of_dvd g.gcd hDvdP with h1 | hP
            · exact h1
            · rw [hP] at hDvdE
              have hLe := Divisibility.le_of_dvd hePos hDvdE
              omega0
          rw [hGcd1] at hBez
          -- Extract nonnegative `a b : Nat` with `a * e = b * p + 1 ∨ b * p = a * e + 1`
          have hAB : (∃ a b : Nat, a * e = b * p + 1) ∨ (∃ a b : Nat, b * p = a * e + 1) := by
            have he2 : 2 ≤ e := by omega0
            have hp2 : 2 ≤ p := hp.two_le
            cases hL : g.left with
            | ofNat a =>
                cases hR : g.right with
                | ofNat b =>
                    exfalso
                    rw [hL, hR] at hBez
                    have hNat : 1 = a * e + b * p := Int.ofNat.inj hBez
                    cases a with
                    | zero =>
                        cases b with
                        | zero => omega0
                        | succ b' =>
                            have : (b' + 1) * p ≥ p := by
                              rw [Nat.mul_comm, Nat.mul_succ]; omega0
                            omega0
                    | succ a' =>
                        have : (a' + 1) * e ≥ e := by
                          rw [Nat.mul_comm, Nat.mul_succ]; omega0
                        omega0
                | negSucc b =>
                    left; refine ⟨a, b + 1, ?_⟩
                    rw [hL, hR] at hBez
                    have hBez' : (1 : Int) = (a : Int) * (e : Int) + -((b + 1 : Nat) : Int) * (p : Int) := hBez
                    have hInt : Int.ofNat (a * e) = Int.ofNat ((b + 1) * p + 1) := by
                      change (a : Int) * (e : Int) = ((b + 1 : Nat) : Int) * (p : Int) + 1
                      calc (a : Int) * (e : Int)
                          = ((a : Int) * (e : Int) + -((b + 1 : Nat) : Int) * (p : Int)) +
                              ((b + 1 : Nat) : Int) * (p : Int) := by ring1
                        _ = 1 + ((b + 1 : Nat) : Int) * (p : Int) := by rw [← hBez']
                        _ = ((b + 1 : Nat) : Int) * (p : Int) + 1 := by ring1
                    exact Int.ofNat.inj hInt
            | negSucc a =>
                cases hR : g.right with
                | ofNat b =>
                    right; refine ⟨a + 1, b, ?_⟩
                    rw [hL, hR] at hBez
                    have hBez' : (1 : Int) = -((a + 1 : Nat) : Int) * (e : Int) + (b : Int) * (p : Int) := hBez
                    have hInt : Int.ofNat (b * p) = Int.ofNat ((a + 1) * e + 1) := by
                      change (b : Int) * (p : Int) = ((a + 1 : Nat) : Int) * (e : Int) + 1
                      calc (b : Int) * (p : Int)
                          = (-((a + 1 : Nat) : Int) * (e : Int) + (b : Int) * (p : Int)) +
                              ((a + 1 : Nat) : Int) * (e : Int) := by ring1
                        _ = 1 + ((a + 1 : Nat) : Int) * (e : Int) := by rw [← hBez']
                        _ = ((a + 1 : Nat) : Int) * (e : Int) + 1 := by ring1
                    exact Int.ofNat.inj hInt
                | negSucc b =>
                    exfalso
                    rw [hL, hR] at hBez
                    have hBez' : (1 : Int) =
                        -((a + 1 : Nat) : Int) * (e : Int) + -((b + 1 : Nat) : Int) * (p : Int) := hBez
                    have hInt : Int.ofNat ((a + 1) * e + (b + 1) * p + 1) = Int.ofNat 0 := by
                      change ((a + 1 : Nat) : Int) * (e : Int) + ((b + 1 : Nat) : Int) * (p : Int) + 1 = 0
                      calc ((a + 1 : Nat) : Int) * (e : Int) + ((b + 1 : Nat) : Int) * (p : Int) + 1
                          = ((a + 1 : Nat) : Int) * (e : Int) + ((b + 1 : Nat) : Int) * (p : Int) +
                              (-((a + 1 : Nat) : Int) * (e : Int) + -((b + 1 : Nat) : Int) * (p : Int)) := by
                                rw [← hBez']
                        _ = 0 := by ring1
                    have hZ := Int.ofNat.inj hInt
                    omega0
          have hPowNz : ∀ (c : F), c ≠ 0 → ∀ m : Nat, c ^ m ≠ 0 := by
            intro c hc m
            induction m with
            | zero =>
                rw [pow_zero]; intro h10
                exact ordE.pos_ne_zero ordE.pos_one
                  (by rw [← AlgElem.scalar_one, h10, AlgElem.scalar_zero])
            | succ m ih =>
                rw [pow_succ]; intro hm0; apply ih
                have hInv := ExplicitField.mul_inv_cancel c hc
                calc c ^ m = (c ^ m * c) * c⁻¹ := by rw [mul_assoc, hInv, mul_one]
                  _ = 0 := by rw [hm0, zero_mul]
          have hInvPow : ∀ (c : F) (hc : c ≠ 0) (m : Nat), (c⁻¹) ^ m * c ^ m = 1 := by
            intro c hc m
            induction m with
            | zero => rw [pow_zero, pow_zero, mul_one]
            | succ m ih =>
                have hInv := ExplicitField.mul_inv_cancel c hc
                calc (c⁻¹) ^ (m + 1) * c ^ (m + 1)
                    = ((c⁻¹) ^ m * c ^ m) * (c * c⁻¹) := by rw [pow_succ, pow_succ]; ring1
                  _ = 1 := by rw [ih, hInv, mul_one]
          have hBeta : ∃ β : F, β ^ p = r := by
            rcases hAB with ⟨a, b, hEq⟩ | ⟨a, b, hEq⟩
            · refine ⟨N ^ a * (r ^ b)⁻¹, ?_⟩
              have hrbNz := hPowNz r hr0 b
              have hInvP := hInvPow (r ^ b) hrbNz p
              calc (N ^ a * (r ^ b)⁻¹) ^ p
                  = (N ^ p) ^ a * ((r ^ b)⁻¹) ^ p := by
                      have hMulP : ∀ (u v : F) (m : Nat), (u * v) ^ m = u ^ m * v ^ m := by
                        intro u v m
                        induction m with
                        | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
                        | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring1
                      have hPowM : ∀ (u : F) (m n : Nat), (u ^ m) ^ n = u ^ (m * n) := by
                        intro u m n
                        induction n with
                        | zero => rw [pow_zero, Nat.mul_zero, pow_zero]
                        | succ n ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]
                      rw [hMulP, hPowM, hPowM, Nat.mul_comm a p]
                _ = r ^ (a * e) * ((r ^ b)⁻¹) ^ p := by
                      have hPowM : ∀ (u : F) (m n : Nat), (u ^ m) ^ n = u ^ (m * n) := by
                        intro u m n
                        induction n with
                        | zero => rw [pow_zero, Nat.mul_zero, pow_zero]
                        | succ n ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]
                      rw [hNPow, hPowM, Nat.mul_comm e a]
                _ = r * (((r ^ b)⁻¹) ^ p * (r ^ b) ^ p) := by
                      have hPowM : ∀ (u : F) (m n : Nat), (u ^ m) ^ n = u ^ (m * n) := by
                        intro u m n
                        induction n with
                        | zero => rw [pow_zero, Nat.mul_zero, pow_zero]
                        | succ n ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]
                      rw [hEq, pow_succ, hPowM]; ring1
                _ = r := by rw [hInvP, mul_one]
            · refine ⟨r ^ b * (N ^ a)⁻¹, ?_⟩
              have hNaNz := hPowNz N hNNz a
              have hInvP := hInvPow (N ^ a) hNaNz p
              have hMulP : ∀ (u v : F) (m : Nat), (u * v) ^ m = u ^ m * v ^ m := by
                intro u v m
                induction m with
                | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
                | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring1
              have hPowM : ∀ (u : F) (m n : Nat), (u ^ m) ^ n = u ^ (m * n) := by
                intro u m n
                induction n with
                | zero => rw [pow_zero, Nat.mul_zero, pow_zero]
                | succ n ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]
              calc (r ^ b * (N ^ a)⁻¹) ^ p
                  = r ^ (b * p) * ((N ^ a)⁻¹) ^ p := by rw [hMulP, hPowM]
                _ = r * (((N ^ a)⁻¹) ^ p * (N ^ a) ^ p) := by
                      have hSwap : r ^ (a * e) = (N ^ a) ^ p := by
                        rw [Nat.mul_comm a e, ← hPowM, ← hNPow, hPowM, hPowM, Nat.mul_comm p a]
                      rw [hEq, pow_succ, hSwap]; ring1
                _ = r := by rw [hInvP, mul_one]
          obtain ⟨β, hβ⟩ := hBeta
          refine ⟨β, ?_⟩
          have hScPow : (AlgElem.scalar (A := E.toFinAlgebra) β) ^ p = AlgElem.scalar r := by
            have hP : ∀ (c : F) (m : Nat), (AlgElem.scalar (A := E.toFinAlgebra) c) ^ m =
                AlgElem.scalar (c ^ m) := by
              intro c m
              induction m with
              | zero => rw [pow_zero, pow_zero, AlgElem.scalar_one]
              | succ m ih => rw [pow_succ, pow_succ, ih, AlgElem.scalar_mul]
            rw [hP, hβ]
          have hEq : α ^ (2 * kOdd + 1) = (AlgElem.scalar β) ^ (2 * kOdd + 1) := by
            rw [← hkOdd, hPow, hScPow]
          exact ordE.odd_pow_injective kOdd hEq
      -- Now `α = AlgElem.scalar β`, so every `y ∈ E` is `AlgElem.scalar c`, forcing `e ≤ 1`!
      obtain ⟨β, hα⟩ := hAlphaInF
      have hAllSc : ∀ y : AlgElem E.toFinAlgebra, ∃ c : F, y = AlgElem.scalar c := by
        intro y
        obtain ⟨coeffs, hy⟩ := hGen y
        have hScSum : ∀ {m : Nat} (f : Fin m → F),
            (sumFin fun i : Fin m => AlgElem.scalar (A := E.toFinAlgebra) (f i)) =
              AlgElem.scalar (sumFin f) := by
          intro m f
          induction m with
          | zero => exact AlgElem.scalar_zero.symm
          | succ m ih =>
              rw [sumFin_succ, sumFin_succ, ih (fun i => f i.succ), AlgElem.scalar_add]
        have hScPow : ∀ (c : F) (m : Nat), (AlgElem.scalar (A := E.toFinAlgebra) c) ^ m =
            AlgElem.scalar (c ^ m) := by
          intro c m
          induction m with
          | zero => rw [pow_zero, pow_zero, AlgElem.scalar_one]
          | succ m ih => rw [pow_succ, pow_succ, ih, AlgElem.scalar_mul]
        refine ⟨sumFin fun i : Fin e => coeffs i * β ^ i.val, ?_⟩
        rw [hy, hα, ← hScSum]
        apply sumFin_congr; intro i
        rw [hScPow, AlgElem.scalar_mul]
      -- Since `e ≥ 2`, `AlgElem.basisVec 0` and `AlgElem.basisVec 1` are linearly independent,
      -- yet both are scalar multiples of `1` — contradiction!
      have he2 : 2 ≤ e := by omega0
      obtain ⟨c0, hc0⟩ := hAllSc (AlgElem.basisVec ⟨0, by omega0⟩)
      obtain ⟨c1, hc1⟩ := hAllSc (AlgElem.basisVec ⟨1, by omega0⟩)
      -- Wait: `AlgElem.basisVec 0 ≠ 0` and `AlgElem.basisVec 1 ≠ 0`, so `c0 ≠ 0` and `c1 ≠ 0`,
      -- hence `c1 * basisVec 0 = c0 * basisVec 1`, contradicting coordinate `0`!
      have hc0Nz : c0 ≠ 0 := by
        intro h0; rw [h0, AlgElem.scalar_zero] at hc0
        have hAt := congrArg (fun v : AlgElem E.toFinAlgebra => v.val ⟨0, by omega0⟩) hc0
        unfold AlgElem.basisVec unitVec at hAt
        rw [vectorOfFn_apply, ite_eq_left rfl, AlgElem.zero_val, vecZero_apply] at hAt
        exact ordE.pos_ne_zero ordE.pos_one (by rw [← AlgElem.scalar_one, hAt, AlgElem.scalar_zero])
      have hc1Nz : c1 ≠ 0 := by
        intro h0; rw [h0, AlgElem.scalar_zero] at hc1
        have hAt := congrArg (fun v : AlgElem E.toFinAlgebra => v.val ⟨1, by omega0⟩) hc1
        unfold AlgElem.basisVec unitVec at hAt
        rw [vectorOfFn_apply, ite_eq_left rfl, AlgElem.zero_val, vecZero_apply] at hAt
        exact ordE.pos_ne_zero ordE.pos_one (by rw [← AlgElem.scalar_one, hAt, AlgElem.scalar_zero])
      have hDep : AlgElem.smul c1 (AlgElem.basisVec ⟨0, by omega0⟩ : AlgElem E.toFinAlgebra) =
          AlgElem.smul c0 (AlgElem.basisVec ⟨1, by omega0⟩ : AlgElem E.toFinAlgebra) := by
        rw [hc0, hc1, ← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul,
          ← AlgElem.scalar_mul, ← AlgElem.scalar_mul, mul_comm]
      have hAt0 := congrArg (fun v : AlgElem E.toFinAlgebra => v.val ⟨0, by omega0⟩) hDep
      rw [AlgElem.smul_val, AlgElem.smul_val, vecSmul_apply, vecSmul_apply] at hAt0
      unfold AlgElem.basisVec unitVec at hAt0
      rw [vectorOfFn_apply, vectorOfFn_apply, ite_eq_left rfl,
        ite_eq_right (fun h : (⟨0, by omega0⟩ : Fin e) = ⟨1, by omega0⟩ => Nat.noConfusion (congrArg Fin.val h)),
        mul_one, mul_zero] at hAt0
      exact hc1Nz hAt0

/-! ## Section 3: Ordered Real Radical Towers & Wantzel–Hölder *Casus Irreducibilis* -/

/-- Ordered field structure on `baseFieldExt Rational`. -/
def baseRationalOrderedField :
    OrderedExplicitField
      (AlgElem (baseFieldExt Rational (one_ne_zero_of_charZero charZero_rational)).toFinAlgebra) where
  Pos x := rationalOrderedField.Pos (x.val 0)
  pos_one := by
    change rationalOrderedField.Pos ((vectorOfFn fun _ : Fin 1 => (1 : Rational)) 0)
    rw [vectorOfFn_apply]; exact rationalOrderedField.pos_one
  pos_add {a b} ha hb := by
    rw [AlgElem.add_val, vecAdd_apply]; exact rationalOrderedField.pos_add ha hb
  pos_mul {a b} ha hb := by
    change rationalOrderedField.Pos ((vectorOfFn fun _ : Fin 1 => a.val 0 * b.val 0) 0)
    rw [vectorOfFn_apply]; exact rationalOrderedField.pos_mul ha hb
  not_pos_zero h0 := by
    rw [AlgElem.zero_val, vecZero_apply] at h0; exact rationalOrderedField.not_pos_zero h0
  trichotomy a := by
    rcases rationalOrderedField.trichotomy (a.val 0) with h0 | hP | hN
    · left; apply AlgElem.ext; intro i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega0)
      subst hi; rw [AlgElem.zero_val, vecZero_apply]; exact h0
    · exact Or.inr (Or.inl hP)
    · right; right
      change rationalOrderedField.Pos ((vecNeg a.val) 0)
      rw [vecNeg_apply]; exact hN

set_option genInjectivity false in
/-- Radical generator and order-extension data for a single ordered prime-degree radical step `E / F`. -/
structure RealRadicalStep {d e : Nat} (F : FinFieldExt Rational d)
    (ordF : OrderedExplicitField (AlgElem F.toFinAlgebra))
    (E : FinFieldExt (AlgElem F.toFinAlgebra) e)
    (ordE : OrderedExplicitField (AlgElem (towerFieldExt F E).toFinAlgebra)) where
  /-- Prime radical exponent `p`. -/
  prime : Nat
  /-- Proof that `prime` is prime. -/
  primeProof : NumberTheory.Prime prime
  /-- Base radicand `r ∈ F` whose `prime`-th root is adjoined. -/
  radicand : AlgElem F.toFinAlgebra
  /-- Order on `E` extends the order on `F`. -/
  ordExt : ∀ x : AlgElem F.toFinAlgebra, ordF.Pos x → ordE.Pos ((towerIncl F E).toFun x)
  /-- Radical generator `gen ∈ E` satisfying `gen ^ prime = r`. -/
  gen : AlgElem (towerFieldExt F E).toFinAlgebra
  /-- Defining radical equation `gen ^ prime = r`. -/
  genPow : gen ^ prime = (towerIncl F E).toFun radicand
  /-- Powers `1, gen, …, gen^(e-1)` span `E` over `F`. -/
  genSpan : ∀ y : AlgElem (towerFieldExt F E).toFinAlgebra,
    ∃ coeffs : Fin e → AlgElem F.toFinAlgebra,
      y = sumFin fun i : Fin e => (towerIncl F E).toFun (coeffs i) * gen ^ i.val
  /-- Extension degree is at most `prime`. -/
  degLe : e ≤ prime

set_option genInjectivity false in
/-- An ordered finite real radical tower over `ℚ`: each step adjoins a real `p`-th root
(`p` prime, `gen ^ p = r`) inside an ordered extension `E / F` of degree `e ≤ p` whose
order extends the previous stage's order. -/
inductive RealRadicalTower : (h d : Nat) → (F : FinFieldExt Rational d) →
    OrderedExplicitField (AlgElem F.toFinAlgebra) → Type _ where
  /-- Base field `ℚ` with its standard order. -/
  | nil : RealRadicalTower 0 1 (baseFieldExt Rational (one_ne_zero_of_charZero charZero_rational))
      baseRationalOrderedField
  /-- Adjoin one real `p`-th radical `gen ^ p = r` (`p` prime) in an ordered extension `E / F`. -/
  | step {h d : Nat} {F : FinFieldExt Rational d} {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
      (base : RealRadicalTower h d F ordF)
      {e : Nat} (E : FinFieldExt (AlgElem F.toFinAlgebra) e)
      (ordE : OrderedExplicitField (AlgElem (towerFieldExt F E).toFinAlgebra))
      (stepData : RealRadicalStep F ordF E ordE) :
      RealRadicalTower (h + 1) (e * d) (towerFieldExt F E) ordE

/-- Every strictly positive rational `0 < q` stays strictly positive at every level of a `RealRadicalTower`. -/
theorem RealRadicalTower.pos_scalar : {h d : Nat} → {F : FinFieldExt Rational d} →
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)} →
    RealRadicalTower h d F ordF → ∀ q : Rational, 0 < q → ordF.Pos (AlgElem.scalar q)
  | 0, 1, _, _, .nil, q, hq => by
      change rationalOrderedField.Pos
        (vecSmul q (baseFieldExt Rational (one_ne_zero_of_charZero charZero_rational)).one 0)
      rw [vecSmul_apply]
      change rationalOrderedField.Pos (q * (vectorOfFn fun _ : Fin 1 => (1 : Rational)) 0)
      rw [vectorOfFn_apply, mul_one]
      exact hq
  | _ + 1, _, _, _, .step base E _ stepData, q, hq => by
      have hPrev := base.pos_scalar q hq
      have hExt := stepData.ordExt (AlgElem.scalar q) hPrev
      rwa [(towerIncl _ E).map_scalar q] at hExt

-- Pure commutative-ring identities for the Wantzel–Hölder depressed-cubic argument
private theorem cubic_disc_factor {R : Type*} [CommRing R] {p q β : R}
    (hRoot : β ^ 3 + p * β + q = 0) :
    (3 * β ^ 2 + p) ^ 2 * (-3 * β ^ 2 - 4 * p) = -4 * p ^ 3 - 27 * q ^ 2 := by
  calc (3 * β ^ 2 + p) ^ 2 * (-3 * β ^ 2 - 4 * p)
      = -4 * p ^ 3 - 27 * q ^ 2 - 27 * (β ^ 3 + p * β + q) * (β ^ 3 + p * β - q) := by ring1
    _ = -4 * p ^ 3 - 27 * q ^ 2 := by rw [hRoot]; ring1

private theorem cubic_second_root_eq {R : Type*} [CommRing R] {p q β s : R}
    (hRoot : β ^ 3 + p * β + q = 0) (hs : s ^ 2 = -3 * β ^ 2 - 4 * p) :
    ((-β + s) ^ 3 + 4 * p * (-β + s) + 8 * q) = 0 := by
  calc (-β + s) ^ 3 + 4 * p * (-β + s) + 8 * q
      = 8 * (β ^ 3 + p * β + q) + (-3 * β + s) * (s ^ 2 - (-3 * β ^ 2 - 4 * p)) := by ring1
    _ = 0 := by rw [hRoot, hs]; ring1

/-- Core step contradiction: a depressed cubic `X^3 + p X + q` with positive discriminant
`Δ = -4 p^3 - 27 q^2 > 0` that has no root in `F` cannot acquire a root in an ordered degree-`e ≤ p'`
radical step `E / F` (`p'` prime). -/
private theorem depressed_cubic_no_root_in_step {d e p' : Nat} {F : FinFieldExt Rational d}
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
    (hp' : NumberTheory.Prime p') (heLe : e ≤ p')
    (E : FinFieldExt (AlgElem F.toFinAlgebra) e)
    (ordE : OrderedExplicitField (AlgElem (towerFieldExt F E).toFinAlgebra))
    (r : AlgElem F.toFinAlgebra)
    (gen : AlgElem (towerFieldExt F E).toFinAlgebra)
    (hPow : gen ^ p' = (towerIncl F E).toFun r)
    (hGen : ∀ y : AlgElem (towerFieldExt F E).toFinAlgebra,
      ∃ coeffs : Fin e → AlgElem F.toFinAlgebra,
        y = sumFin fun i : Fin e => (towerIncl F E).toFun (coeffs i) * gen ^ i.val)
    (p q : Rational)
    (hDeltaPos : ordE.Pos (AlgElem.scalar (-4 * p ^ 3 - 27 * q ^ 2)))
    (hNoRootF : ∀ x : AlgElem F.toFinAlgebra, evalPolyAlg (⟨[1, 0, p, q]⟩ : DensePolynomial Rational) x ≠ 0)
    (β : AlgElem (towerFieldExt F E).toFinAlgebra)
    (hRootE : evalPolyAlg (⟨[1, 0, p, q]⟩ : DensePolynomial Rational) β = 0) : False := by
  let L := towerFieldExt F E
  -- Transport `ordE` onto `AlgElem E.toFinAlgebra` via `toTowerElem` / `fromTowerElem`
  let ordE_rel : OrderedExplicitField (AlgElem E.toFinAlgebra) :=
    { Pos := fun u => ordE.Pos (toTowerElem u)
      pos_one := by rw [toTowerElem_one]; exact ordE.pos_one
      pos_add := fun ha hb => by rw [toTowerElem_add]; exact ordE.pos_add ha hb
      pos_mul := fun ha hb => by rw [toTowerElem_mul]; exact ordE.pos_mul ha hb
      not_pos_zero := fun h0 => by rw [toTowerElem_zero] at h0; exact ordE.not_pos_zero h0
      trichotomy := fun u => by
        rcases ordE.trichotomy (toTowerElem u) with h0 | hP | hN
        · left
          have h1 := congrArg fromTowerElem h0
          rw [fromTowerElem_toTowerElem] at h1
          have hZ : fromTowerElem (0 : AlgElem L.toFinAlgebra) = (0 : AlgElem E.toFinAlgebra) := by
            rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
          exact h1.trans hZ
        · exact Or.inr (Or.inl hP)
        · right; right
          have hNeg : toTowerElem (-u) = -(toTowerElem u) := by
            have h := toTowerElem_add (-u) u
            have h0 : (-u) + u = 0 := by ring1
            rw [h0, toTowerElem_zero] at h
            calc toTowerElem (-u) = (toTowerElem (-u) + toTowerElem u) - toTowerElem u := by ring1
              _ = 0 - toTowerElem u := by rw [← h]
              _ = -(toTowerElem u) := by ring1
          rw [hNeg]; exact hN }
  let αE : AlgElem E.toFinAlgebra := fromTowerElem gen
  have hPowE : αE ^ p' = AlgElem.scalar r := by
    have h1 := congrArg fromTowerElem hPow
    have hLP : fromTowerElem (gen ^ p') = αE ^ p' := by
      have h2 := toTowerElem_pow αE p'
      rw [toTowerElem_fromTowerElem] at h2
      rw [← h2, fromTowerElem_toTowerElem]
    rw [hLP, towerIncl_apply, fromTowerElem_toTowerElem] at h1
    exact h1
  have hGenE : ∀ y : AlgElem E.toFinAlgebra,
      ∃ coeffs : Fin e → AlgElem F.toFinAlgebra,
        y = sumFin fun i : Fin e => AlgElem.scalar (coeffs i) * αE ^ i.val := by
    intro y
    obtain ⟨coeffs, hy⟩ := hGen (toTowerElem y)
    refine ⟨coeffs, ?_⟩
    have h1 := congrArg fromTowerElem hy
    rw [fromTowerElem_toTowerElem] at h1
    rw [h1]
    have hTo : toTowerElem (sumFin fun i : Fin e => AlgElem.scalar (A := E.toFinAlgebra) (coeffs i) * αE ^ i.val) =
        sumFin fun i : Fin e => (towerIncl F E).toFun (coeffs i) * gen ^ i.val := by
      rw [toTowerElem_sumFin]
      apply sumFin_congr; intro i
      rw [toTowerElem_mul, toTowerElem_pow, toTowerElem_fromTowerElem, towerIncl_apply]
    rw [← hTo, fromTowerElem_toTowerElem]
  -- Lift `f = X^3 + p X + q` to `F[X]`
  let pF : AlgElem F.toFinAlgebra := AlgElem.scalar p
  let qF : AlgElem F.toFinAlgebra := AlgElem.scalar q
  let fF : DensePolynomial (AlgElem F.toFinAlgebra) := ⟨[1, 0, pF, qF]⟩
  have hCharF : CharZeroField (AlgElem F.toFinAlgebra) := ordF.charZero
  have h1FNz : (1 : AlgElem F.toFinAlgebra) ≠ 0 := one_ne_zero_of_charZero hCharF
  have hfFDeg : fF.natDegree = 3 := by
    unfold fF DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
    have hD : ([1, 0, pF, qF] : List (AlgElem F.toFinAlgebra)).dropWhile (fun x => decide (x = 0)) =
        [1, 0, pF, qF] := by
      change (match decide ((1 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
      rw [decide_eq_false h1FNz]
    rw [hD]; rfl
  have hfFNz : fF.isZero = false := by
    unfold fF DensePolynomial.isZero DensePolynomial.normalize
    have hD : ([1, 0, pF, qF] : List (AlgElem F.toFinAlgebra)).dropWhile (fun x => decide (x = 0)) =
        [1, 0, pF, qF] := by
      change (match decide ((1 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
      rw [decide_eq_false h1FNz]
    rw [hD]; rfl
  have hfFIrred : PolyIrreducible fF := by
    apply cubic_irred_of_no_root hCharF fF hfFDeg
    intro x hx
    apply hNoRootF x
    have hEq : evalPolyAlg (⟨[1, 0, p, q]⟩ : DensePolynomial Rational) x = fF.eval x := by
      change (((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar p) * x +
          AlgElem.scalar q = (((0 * x + 1) * x + 0) * x + pF) * x + qF
      rw [AlgElem.scalar_one, AlgElem.scalar_zero]
    rw [hEq]; exact hx
  -- `βE := fromTowerElem β` is a root of `fF` in `E`
  let βE : AlgElem E.toFinAlgebra := fromTowerElem β
  have hRootFE : evalPolyAlg fF βE = 0 := by
    have hEqL : toTowerElem (evalPolyAlg fF βE) =
        evalPolyAlg (⟨[1, 0, p, q]⟩ : DensePolynomial Rational) β := by
      change toTowerElem ((((0 * βE + AlgElem.scalar 1) * βE + AlgElem.scalar 0) * βE +
          AlgElem.scalar pF) * βE + AlgElem.scalar qF) =
        (((0 * β + AlgElem.scalar 1) * β + AlgElem.scalar 0) * β + AlgElem.scalar p) * β +
          AlgElem.scalar q
      rw [toTowerElem_add, toTowerElem_mul, toTowerElem_add, toTowerElem_mul, toTowerElem_add,
        toTowerElem_mul, toTowerElem_add, toTowerElem_mul, toTowerElem_zero,
        toTowerElem_fromTowerElem]
      have hSc : ∀ c : Rational, toTowerElem (AlgElem.scalar (A := E.toFinAlgebra)
          (AlgElem.scalar (A := F.toFinAlgebra) c)) = AlgElem.scalar (A := L.toFinAlgebra) c :=
        fun c => (towerIncl_apply F E (AlgElem.scalar c)).symm.trans ((towerIncl F E).map_scalar c)
      rw [← AlgElem.scalar_one (A := F.toFinAlgebra), ← AlgElem.scalar_zero (A := F.toFinAlgebra)]
      change (((0 * β + toTowerElem (AlgElem.scalar (AlgElem.scalar 1))) * β +
          toTowerElem (AlgElem.scalar (AlgElem.scalar 0))) * β +
          toTowerElem (AlgElem.scalar (AlgElem.scalar p))) * β +
          toTowerElem (AlgElem.scalar (AlgElem.scalar q)) = _
      rw [hSc 1, hSc 0, hSc p, hSc q]
    have hZ : toTowerElem (evalPolyAlg fF βE) = 0 := hEqL.trans hRootE
    have h1 := congrArg fromTowerElem hZ
    rw [fromTowerElem_toTowerElem] at h1
    have hZ0 : fromTowerElem (0 : AlgElem L.toFinAlgebra) = (0 : AlgElem E.toFinAlgebra) := by
      rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
    exact h1.trans hZ0
  -- Hence `M := F[X]/(fF)` (degree 3) embeds into `E` (degree `e`), so `3 ∣ e`!
  let M := monogenicFieldExt hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred
  let φ : AlgHom M.toFinAlgebra E.toFinAlgebra :=
    monogenicHom hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred βE hRootFE
  have hInj : ∀ {x y : AlgElem M.toFinAlgebra}, φ.toFun x = φ.toFun y → x = y := by
    intro x y hEq
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hSubNz : x - y ≠ 0 := fun h0 => hxy (by calc x = (x - y) + y := by ring1
        _ = y := by rw [h0, zero_add])
      have h1 : φ.toFun (x - y) = 0 := by rw [φ.map_sub, hEq]; ring1
      have hOne0 : (1 : AlgElem E.toFinAlgebra) = 0 := by
        calc (1 : AlgElem E.toFinAlgebra) = φ.toFun ((x - y) * (x - y)⁻¹) := by
              rw [ExplicitField.mul_inv_cancel _ hSubNz, φ.map_one]
          _ = φ.toFun (x - y) * φ.toFun (x - y)⁻¹ := φ.map_mul _ _
          _ = 0 := by rw [h1, zero_mul]
      exact E.one_ne_zero (congrArg AlgElem.val hOne0)
  obtain ⟨cof, hCof⟩ := finFieldExt_dim_dvd M E ⟨φ, hInj⟩
  have h3DvdE : 3 ∣ e := ⟨cof, by rw [← hCof, hfFDeg, Nat.mul_comm]⟩
  -- By `real_radical_step_deg_one_or_prime`, `e = 1 ∨ e = p'`, so `e = p' = 3`!
  have hDich := real_radical_step_deg_one_or_prime hp' heLe E ordE_rel r αE hPowE hGenE
  have heEq3 : e = 3 := by
    rcases hDich with he1 | hep
    · obtain ⟨k, hk⟩ := h3DvdE; omega0
    · rw [hep] at h3DvdE
      rcases hp'.eq_one_or_self_of_dvd 3 h3DvdE with h1 | h3
      · omega0
      · exact hep.trans h3.symm
  have hp'Eq3 : p' = 3 := by
    rcases hDich with he1 | hep
    · omega0
    · exact hep.symm.trans heEq3
  -- Therefore `φ : M ≃_F E` is an explicit `F`-algebra isomorphism!
  let isoME : AlgIso M.toFinAlgebra E.toFinAlgebra :=
    algIso_of_injective_eq_dim M E φ hInj (hfFDeg.trans heEq3.symm)
  -- Express `βE^3 + pF * βE + qF = 0` in `E`
  have hCubeE : βE ^ 3 + AlgElem.scalar pF * βE + AlgElem.scalar qF = 0 := by
    have hEq : evalPolyAlg fF βE = βE ^ 3 + AlgElem.scalar pF * βE + AlgElem.scalar qF := by
      change (((0 * βE + AlgElem.scalar 1) * βE + AlgElem.scalar 0) * βE + AlgElem.scalar pF) * βE +
          AlgElem.scalar qF = _
      rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
    rw [← hEq]; exact hRootFE
  -- Discriminant `ΔE := scalar (-4 pF^3 - 27 qF^2) ∈ E` is strictly positive in `ordE_rel`!
  let ΔE : AlgElem E.toFinAlgebra :=
    -4 * (AlgElem.scalar pF) ^ 3 - 27 * (AlgElem.scalar qF) ^ 2
  have hDeltaEPos : ordE_rel.Pos ΔE := by
    change ordE.Pos (toTowerElem ΔE)
    have hEq : toTowerElem ΔE = AlgElem.scalar (-4 * p ^ 3 - 27 * q ^ 2) := by
      have hSc : ∀ c : Rational, toTowerElem (AlgElem.scalar (A := E.toFinAlgebra)
          (AlgElem.scalar (A := F.toFinAlgebra) c)) = AlgElem.scalar (A := L.toFinAlgebra) c :=
        fun c => (towerIncl_apply F E (AlgElem.scalar c)).symm.trans ((towerIncl F E).map_scalar c)
      have hToSub : ∀ a b : AlgElem E.toFinAlgebra, toTowerElem (a - b) = toTowerElem a - toTowerElem b := by
        intro a b
        have h := toTowerElem_add (a - b) b
        have h0 : (a - b) + b = a := by ring1
        rw [h0] at h
        calc toTowerElem (a - b) = (toTowerElem (a - b) + toTowerElem b) - toTowerElem b := by ring1
          _ = toTowerElem a - toTowerElem b := by rw [← h]
      have hToNeg : ∀ a : AlgElem E.toFinAlgebra, toTowerElem (-a) = -(toTowerElem a) := by
        intro a
        have h := hToSub 0 a
        rw [toTowerElem_zero] at h
        calc toTowerElem (-a) = toTowerElem (0 - a) := by congr 1; ring1
          _ = 0 - toTowerElem a := h
          _ = -(toTowerElem a) := by ring1
      have hToNat : ∀ n : Nat, toTowerElem (n : AlgElem E.toFinAlgebra) = (n : AlgElem L.toFinAlgebra) := by
        intro n
        induction n with
        | zero => exact toTowerElem_zero
        | succ n ih =>
            rw [Nat.cast_succ, Nat.cast_succ, toTowerElem_add, toTowerElem_one, ih]
      have hScNat : ∀ n : Nat, AlgElem.scalar (A := L.toFinAlgebra) (n : Rational) = (n : AlgElem L.toFinAlgebra) := by
        intro n
        induction n with
        | zero => exact AlgElem.scalar_zero
        | succ n ih =>
            have h1 : ((n + 1 : Nat) : Rational) = (n : Rational) + 1 :=
              Purelib.Data.Rat.Fraction.Cast.natCast_add_direct n 1
            rw [h1, Nat.cast_succ, AlgElem.scalar_add, AlgElem.scalar_one, ih]
      have hScSub : ∀ a b : Rational, AlgElem.scalar (A := L.toFinAlgebra) (a - b) =
          AlgElem.scalar a - AlgElem.scalar b := fun a b => by
        have h := AlgElem.scalar_add (A := L.toFinAlgebra) (a - b) b
        have h0 : (a - b) + b = a := by ring1
        rw [h0] at h
        calc AlgElem.scalar (a - b) = (AlgElem.scalar (a - b) + AlgElem.scalar b) - AlgElem.scalar b := by ring1
          _ = AlgElem.scalar a - AlgElem.scalar b := by rw [← h]
      have hScNeg : ∀ a : Rational, AlgElem.scalar (A := L.toFinAlgebra) (-a) = -(AlgElem.scalar a) := fun a => by
        have h := hScSub 0 a
        rw [AlgElem.scalar_zero] at h
        calc AlgElem.scalar (-a) = AlgElem.scalar (0 - a) := by congr 1; ring1
          _ = 0 - AlgElem.scalar a := h
          _ = -(AlgElem.scalar a) := by ring1
      have hScPow : ∀ (a : Rational) (m : Nat), AlgElem.scalar (A := L.toFinAlgebra) (a ^ m) =
          (AlgElem.scalar a) ^ m := fun a m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, AlgElem.scalar_one]
        | succ m ih => rw [pow_succ, pow_succ, AlgElem.scalar_mul, ih]
      dsimp only [ΔE]
      have hT4 : toTowerElem (4 : AlgElem E.toFinAlgebra) = 4 := hToNat 4
      have hT27 : toTowerElem (27 : AlgElem E.toFinAlgebra) = 27 := hToNat 27
      have hS4 : AlgElem.scalar (A := L.toFinAlgebra) (4 : Rational) = 4 := hScNat 4
      have hS27 : AlgElem.scalar (A := L.toFinAlgebra) (27 : Rational) = 27 := hScNat 27
      rw [hToSub, toTowerElem_mul, toTowerElem_mul, hToNeg, hT4, hT27,
        toTowerElem_pow, toTowerElem_pow, hSc p, hSc q,
        hScSub, AlgElem.scalar_mul, AlgElem.scalar_mul, hScNeg 4, hS4, hS27,
        hScPow, hScPow]
    rw [hEq]; exact hDeltaPos
  -- Unified contradiction given ANY ordered extension `A' : FinFieldExt (AlgElem F.toFinAlgebra) d'`
  -- equipped with an `F`-algebra homomorphism `ι : E → A'` and `t ∈ A'` with `t^2 = ι ΔE`!
  have hContradictionFromSqrt :
      ∀ {d' : Nat} (A' : FinFieldExt (AlgElem F.toFinAlgebra) d')
        (ord' : OrderedExplicitField (AlgElem A'.toFinAlgebra))
        (ι : AlgHom E.toFinAlgebra A'.toFinAlgebra)
        (hPos : ∀ a, ordE_rel.Pos a → ord'.Pos (ι.toFun a))
        (t : AlgElem A'.toFinAlgebra) (ht : t * t = ι.toFun ΔE), False := by
    intro d' A' ord' ι hPos t ht
    let p'K : AlgElem A'.toFinAlgebra := AlgElem.scalar pF
    let q'K : AlgElem A'.toFinAlgebra := AlgElem.scalar qF
    let β' : AlgElem A'.toFinAlgebra := ι.toFun βE
    have hCube' : β' ^ 3 + p'K * β' + q'K = 0 := by
      have h := congrArg ι.toFun hCubeE
      rw [ι.map_add, ι.map_add, ι.map_pow, ι.map_mul, ι.map_scalar, ι.map_scalar, ι.map_zero] at h
      exact h
    have hNatMap : ∀ n : Nat, ι.toFun (n : AlgElem E.toFinAlgebra) = (n : AlgElem A'.toFinAlgebra) := fun n => by
      induction n with
      | zero => exact ι.map_zero
      | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ι.map_add, ι.map_one, ih]
    have hDisc' : (3 * β' ^ 2 + p'K) ^ 2 * (-3 * β' ^ 2 - 4 * p'K) = ι.toFun ΔE := by
      have h1 := cubic_disc_factor hCube'
      have hI4 : ι.toFun (4 : AlgElem E.toFinAlgebra) = 4 := hNatMap 4
      have hI27 : ι.toFun (27 : AlgElem E.toFinAlgebra) = 27 := hNatMap 27
      have hΔ : ι.toFun ΔE = -4 * p'K ^ 3 - 27 * q'K ^ 2 := by
        dsimp only [ΔE]
        rw [ι.map_sub, ι.map_mul, ι.map_mul, ι.map_neg, hI4, hI27,
          ι.map_pow, ι.map_pow, ι.map_scalar, ι.map_scalar]
      rw [hΔ]; exact h1
    have hDerivNz : 3 * β' ^ 2 + p'K ≠ 0 := by
      intro h0
      rw [h0] at hDisc'
      have hZ : (0 : AlgElem A'.toFinAlgebra) ^ 2 * (-3 * β' ^ 2 - 4 * p'K) = 0 := by ring1
      rw [hZ] at hDisc'
      exact ord'.pos_ne_zero (hPos ΔE hDeltaEPos) hDisc'.symm
    let s : AlgElem A'.toFinAlgebra := t * (3 * β' ^ 2 + p'K)⁻¹
    have hsSq : s ^ 2 = -3 * β' ^ 2 - 4 * p'K := by
      have hInv := ExplicitField.mul_inv_cancel (3 * β' ^ 2 + p'K) hDerivNz
      calc s ^ 2 = (t * t) * ((3 * β' ^ 2 + p'K)⁻¹ * (3 * β' ^ 2 + p'K)⁻¹) := by dsimp only [s]; ring1
        _ = ((3 * β' ^ 2 + p'K) ^ 2 * (-3 * β' ^ 2 - 4 * p'K)) *
              ((3 * β' ^ 2 + p'K)⁻¹ * (3 * β' ^ 2 + p'K)⁻¹) := by rw [ht, ← hDisc']
        _ = (-3 * β' ^ 2 - 4 * p'K) *
              (((3 * β' ^ 2 + p'K) * (3 * β' ^ 2 + p'K)⁻¹) *
               ((3 * β' ^ 2 + p'K) * (3 * β' ^ 2 + p'K)⁻¹)) := by ring1
        _ = -3 * β' ^ 2 - 4 * p'K := by rw [hInv]; ring1
    have h2Nz : (2 : AlgElem A'.toFinAlgebra) ≠ 0 := ord'.pos_ne_zero (ord'.pos_natCast_succ 1)
    let β2 : AlgElem A'.toFinAlgebra := (-β' + s) * (2 : AlgElem A'.toFinAlgebra)⁻¹
    have hβ2Root : evalPolyAlg fF β2 = 0 := by
      have hInv2 := ExplicitField.mul_inv_cancel (2 : AlgElem A'.toFinAlgebra) h2Nz
      have hSc := cubic_second_root_eq hCube' hsSq
      have hEval : evalPolyAlg fF β2 = β2 ^ 3 + p'K * β2 + q'K := by
        change (((0 * β2 + AlgElem.scalar 1) * β2 + AlgElem.scalar 0) * β2 + AlgElem.scalar pF) * β2 +
            AlgElem.scalar qF = _
        rw [AlgElem.scalar_one, AlgElem.scalar_zero]; ring1
      rw [hEval]
      calc β2 ^ 3 + p'K * β2 + q'K
          = ((2 : AlgElem A'.toFinAlgebra)⁻¹ ^ 3) * ((-β' + s) ^ 3 + 4 * p'K * (-β' + s) + 8 * q'K) +
              (p'K * (-β' + s) * (2 : AlgElem A'.toFinAlgebra)⁻¹ *
                (1 - ((2 : AlgElem A'.toFinAlgebra) * (2 : AlgElem A'.toFinAlgebra)⁻¹) ^ 2)) +
              q'K * (1 - ((2 : AlgElem A'.toFinAlgebra) * (2 : AlgElem A'.toFinAlgebra)⁻¹) ^ 3) := by
                dsimp only [β2]; ring1
        _ = 0 := by rw [hSc, hInv2]; ring1
    -- Form `F`-algebra homomorphism `ψ : E → A'` sending `βE ↦ β2`!
    let homM : AlgHom M.toFinAlgebra A'.toFinAlgebra :=
      monogenicHom hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred β2 hβ2Root
    let ψ : AlgHom E.toFinAlgebra A'.toFinAlgebra := homM.comp isoME.invHom
    have hPsiBeta : ψ.toFun βE = β2 := by
      have hGenM : φ.toFun (monogenicGen hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred) = βE :=
        monogenicHom_gen hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred βE hRootFE
      have hInvB : isoME.invHom.toFun βE = monogenicGen hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred := by
        have hTo : isoME.toHom = φ := algIso_of_injective_eq_dim_toHom M E φ hInj (hfFDeg.trans heEq3.symm)
        rw [← hGenM, ← hTo]; exact isoME.left_inv _
      change homM.toFun (isoME.invHom.toFun βE) = β2
      rw [hInvB]
      exact monogenicHom_gen hCharF fF hfFNz (by rw [hfFDeg]; decide) hfFIrred β2 hβ2Root
    -- Since `(ψ αE)^3 = AlgElem.scalar r = (ι αE)^3` in the ordered field `A'`, `ψ αE = ι αE`!
    have hPsiAlpha : ψ.toFun αE = ι.toFun αE := by
      have hPow3 : αE ^ 3 = AlgElem.scalar r := hp'Eq3 ▸ hPowE
      have hEq3 : (ψ.toFun αE) ^ (2 * 1 + 1) = (ι.toFun αE) ^ (2 * 1 + 1) := by
        change (ψ.toFun αE) ^ 3 = (ι.toFun αE) ^ 3
        rw [← ψ.map_pow, ← ι.map_pow, hPow3, ψ.map_scalar, ι.map_scalar]
      exact ord'.odd_pow_injective 1 hEq3
    -- Since `αE` generates `E` over `F`, `ψ` and `ι` agree on `βE`, so `β2 = β'`!
    have hBetaEq : β2 = β' := by
      obtain ⟨coeffs, hβE⟩ := hGenE βE
      rw [← hPsiBeta]
      change ψ.toFun βE = ι.toFun βE
      rw [hβE, ψ.map_sumFin, ι.map_sumFin]
      apply sumFin_congr; intro i
      rw [ψ.map_mul, ι.map_mul, ψ.map_scalar, ι.map_scalar, ψ.map_pow, ι.map_pow, hPsiAlpha]
    -- Yet `β2 = β'` implies `s = 3 * β'`, hence `4 * (3 * β'^2 + p'K) = 0`, contradicting `hDerivNz`!
    have hS3B : s = 3 * β' := by
      have hInv2 := ExplicitField.mul_inv_cancel (2 : AlgElem A'.toFinAlgebra) h2Nz
      have h2Eq : (2 : AlgElem A'.toFinAlgebra) * β2 = (2 : AlgElem A'.toFinAlgebra) * β' :=
        congrArg ((2 : AlgElem A'.toFinAlgebra) * ·) hBetaEq
      have hLHS : (2 : AlgElem A'.toFinAlgebra) * β2 = -β' + s := by
        dsimp only [β2]
        calc (2 : AlgElem A'.toFinAlgebra) * ((-β' + s) * (2 : AlgElem A'.toFinAlgebra)⁻¹)
            = (-β' + s) * ((2 : AlgElem A'.toFinAlgebra) * (2 : AlgElem A'.toFinAlgebra)⁻¹) := by ring1
          _ = -β' + s := by rw [hInv2, mul_one]
      rw [hLHS] at h2Eq
      calc s = (-β' + s) + β' := by ring1
        _ = 2 * β' + β' := by rw [h2Eq]
        _ = 3 * β' := by ring1
    have h4D : (4 : AlgElem A'.toFinAlgebra) * (3 * β' ^ 2 + p'K) = 0 := by
      calc (4 : AlgElem A'.toFinAlgebra) * (3 * β' ^ 2 + p'K)
          = (3 * β') ^ 2 - (-3 * β' ^ 2 - 4 * p'K) := by ring1
        _ = s ^ 2 - (-3 * β' ^ 2 - 4 * p'K) := by rw [hS3B]
        _ = 0 := by rw [hsSq]; ring1
    have h4Nz : (4 : AlgElem A'.toFinAlgebra) ≠ 0 := ord'.pos_ne_zero (ord'.pos_natCast_succ 3)
    have hInv4 := ExplicitField.mul_inv_cancel (4 : AlgElem A'.toFinAlgebra) h4Nz
    apply hDerivNz
    calc 3 * β' ^ 2 + p'K
        = ((4 : AlgElem A'.toFinAlgebra) * (4 : AlgElem A'.toFinAlgebra)⁻¹) * (3 * β' ^ 2 + p'K) := by
          rw [hInv4, one_mul]
      _ = (4 : AlgElem A'.toFinAlgebra)⁻¹ * ((4 : AlgElem A'.toFinAlgebra) * (3 * β' ^ 2 + p'K)) := by ring1
      _ = 0 := by rw [h4D, mul_zero]
  -- Intuitionistic case split on whether `ΔE` has a square root in `E`!
  have hNotSq : ∀ t : AlgElem E.toFinAlgebra, t * t ≠ ΔE := fun t ht =>
    hContradictionFromSqrt E ordE_rel (AlgHom.id E.toFinAlgebra) (fun _ h => h) t ht
  -- Case 2: adjoin `√ΔE` via `quadSqrtExt ordE_rel ΔE hNotSq` and flatten over `F` via `towerFieldExt`!
  let E2 := quadSqrtExt ordE_rel ΔE hNotSq
  let ordE2 := quadSqrtOrderedField ordE_rel ΔE hDeltaEPos hNotSq
  let E2F := towerFieldExt E E2
  let ordE2F : OrderedExplicitField (AlgElem E2F.toFinAlgebra) :=
    { Pos := fun u => ordE2.Pos (fromTowerElem u)
      pos_one := by
        have h1 : fromTowerElem (1 : AlgElem E2F.toFinAlgebra) = (1 : AlgElem E2.toFinAlgebra) := by
          rw [← toTowerElem_one, fromTowerElem_toTowerElem]
        rw [h1]; exact ordE2.pos_one
      pos_add := fun ha hb => by
        have hA : ∀ x y : AlgElem E2F.toFinAlgebra, fromTowerElem (x + y) = fromTowerElem x + fromTowerElem y := by
          intro x y
          have h := toTowerElem_add (fromTowerElem x) (fromTowerElem y)
          rw [toTowerElem_fromTowerElem, toTowerElem_fromTowerElem] at h
          rw [← h, fromTowerElem_toTowerElem]
        rw [hA]; exact ordE2.pos_add ha hb
      pos_mul := fun ha hb => by
        have hM : ∀ x y : AlgElem E2F.toFinAlgebra, fromTowerElem (x * y) = fromTowerElem x * fromTowerElem y := by
          intro x y
          have h := toTowerElem_mul (fromTowerElem x) (fromTowerElem y)
          rw [toTowerElem_fromTowerElem, toTowerElem_fromTowerElem] at h
          rw [← h, fromTowerElem_toTowerElem]
        rw [hM]; exact ordE2.pos_mul ha hb
      not_pos_zero := fun h0 => by
        have hZ : fromTowerElem (0 : AlgElem E2F.toFinAlgebra) = (0 : AlgElem E2.toFinAlgebra) := by
          rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
        rw [hZ] at h0; exact ordE2.not_pos_zero h0
      trichotomy := fun u => by
        rcases ordE2.trichotomy (fromTowerElem u) with h0 | hP | hN
        · left
          have h1 := congrArg toTowerElem h0
          rw [toTowerElem_fromTowerElem, toTowerElem_zero] at h1; exact h1
        · exact Or.inr (Or.inl hP)
        · right; right
          have hNeg : fromTowerElem (-u) = -(fromTowerElem u) := by
            have hA : fromTowerElem (-u) + fromTowerElem u = 0 := by
              have h := toTowerElem_add (fromTowerElem (-u)) (fromTowerElem u)
              rw [toTowerElem_fromTowerElem, toTowerElem_fromTowerElem] at h
              have h0 : (-u) + u = 0 := by ring1
              rw [h0] at h
              have h2 := congrArg fromTowerElem h
              rw [fromTowerElem_toTowerElem] at h2
              have hZ : fromTowerElem (0 : AlgElem E2F.toFinAlgebra) = (0 : AlgElem E2.toFinAlgebra) := by
                rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
              exact h2.trans hZ
            calc fromTowerElem (-u) = (fromTowerElem (-u) + fromTowerElem u) - fromTowerElem u := by ring1
              _ = 0 - fromTowerElem u := by rw [hA]
              _ = -(fromTowerElem u) := by ring1
          rw [hNeg]; exact hN }
  exact hContradictionFromSqrt E2F ordE2F (towerIncl E E2)
    (fun a ha => by
      change ordE2.Pos (fromTowerElem ((towerIncl E E2).toFun a))
      rw [towerIncl_apply, fromTowerElem_toTowerElem]
      left
      change (vecSmul a E2.one 1 = 0 ∧ ordE_rel.Pos (vecSmul a E2.one 0))
      rw [vecSmul_apply, vecSmul_apply]
      dsimp only [E2, quadSqrtExt]
      rw [vectorOfFn_apply, vectorOfFn_apply]
      change (a * 0 = 0 ∧ ordE_rel.Pos (a * 1))
      rw [mul_zero, mul_one]
      exact ⟨rfl, ha⟩)
    (toTowerElem (quadSqrtGen ordE_rel ΔE hNotSq))
    (by
      rw [← toTowerElem_mul, ← pow_two, quadSqrtGen_sq ordE_rel ΔE hNotSq, ← towerIncl_apply])

/-- **Wantzel–Hölder *Casus Irreducibilis* Theorem (Depressed Monic Cubics)**:
Let `f(X) = X^3 + p X + q ∈ ℚ[X]` have no rational root (hence irreducible over `ℚ`) and
strictly positive discriminant `0 < -4 * p^3 - 27 * q^2`. Then `f` has **no root in any
ordered real radical tower** `RealRadicalTower` over `ℚ`. -/
theorem casus_irreducibilis_no_real_radical_tower (p q : Rational)
    (hNoRatRoot : ∀ r : Rational, (⟨[1, 0, p, q]⟩ : DensePolynomial Rational).eval r ≠ 0)
    (hDiscPos : 0 < -4 * p ^ 3 - 27 * q ^ 2) :
    {h d : Nat} → {F : FinFieldExt Rational d} → {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)} →
    RealRadicalTower h d F ordF →
    ∀ β : AlgElem F.toFinAlgebra, evalPolyAlg (⟨[1, 0, p, q]⟩ : DensePolynomial Rational) β ≠ 0
  | 0, 1, _, _, .nil, β, hRoot => by
      have hEv : (⟨[1, 0, p, q]⟩ : DensePolynomial Rational).eval (β.val 0) = 0 := by
        let B := baseFieldExt Rational (one_ne_zero_of_charZero charZero_rational)
        have hAt := congrArg (fun v : AlgElem B.toFinAlgebra => v.val 0) hRoot
        change ((((0 * β + AlgElem.scalar 1) * β + AlgElem.scalar 0) * β + AlgElem.scalar p) * β +
            AlgElem.scalar q).val 0 = (0 : AlgElem B.toFinAlgebra).val 0 at hAt
        have hSc : ∀ c : Rational, (AlgElem.scalar (A := B.toFinAlgebra) c).val 0 = c := by
          intro c; change vecSmul c B.one 0 = c; rw [vecSmul_apply]
          change c * (vectorOfFn fun _ : Fin 1 => (1 : Rational)) 0 = c
          rw [vectorOfFn_apply, mul_one]
        have hM : ∀ x y : AlgElem B.toFinAlgebra, (x * y).val 0 = x.val 0 * y.val 0 := by
          intro x y; change (vectorOfFn fun _ : Fin 1 => x.val 0 * y.val 0) 0 = _; rw [vectorOfFn_apply]
        have hA : ∀ x y : AlgElem B.toFinAlgebra, (x + y).val 0 = x.val 0 + y.val 0 := by
          intro x y; rw [AlgElem.add_val, vecAdd_apply]
        rw [hA, hM, hA, hM, hA, hM, hA, hM, hSc 1, hSc 0, hSc p, hSc q,
          AlgElem.zero_val, vecZero_apply] at hAt
        exact hAt
      exact hNoRatRoot (β.val 0) hEv
  | _ + 1, _, _, _, .step (ordF := ordF) base E ordE stepData, β, hRoot => by
      have hIH := casus_irreducibilis_no_real_radical_tower p q hNoRatRoot hDiscPos base
      have hDeltaPos := (RealRadicalTower.step base E ordE stepData).pos_scalar
        (-4 * p ^ 3 - 27 * q ^ 2) hDiscPos
      exact depressed_cubic_no_root_in_step (ordF := ordF) stepData.primeProof stepData.degLe E ordE
        stepData.radicand stepData.gen stepData.genPow stepData.genSpan p q hDeltaPos hIH β hRoot

/-- **Flagship *Casus Irreducibilis* Corollary (`X^3 - 3X + 1`)**:
Even though `X^3 - 3X + 1` has three distinct real roots (and is solved over `ℚ` by adjoining `ζ_3`
via `solvable_galois_radical_tower`), it has **no root in any ordered real radical tower** over `ℚ`. -/
theorem casus_irreducibilis_x3_sub_3x_add_1 {h d : Nat} {F : FinFieldExt Rational d}
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
    (T : RealRadicalTower h d F ordF) (β : AlgElem F.toFinAlgebra) :
    evalPolyAlg nonagonCosPoly β ≠ 0 := by
  have hNoRat : ∀ r : Rational, nonagonCosPoly.eval r ≠ 0 := by
    intro r hr
    -- If `r` is a root of `nonagonCosPoly`, then `(X - r)` divides `nonagonCosPoly`, contradicting irreducibility!
    have hIrred := nonagonCosPoly_irred
    let lin : DensePolynomial Rational := ⟨[1, -r]⟩
    -- Direct synthetic division of `X^3 - 3X + 1` by `X - r`:
    let quot : DensePolynomial Rational := ⟨[1, r, r ^ 2 - 3]⟩
    have hFac : ∀ x : Rational, nonagonCosPoly.eval x = lin.eval x * quot.eval x := by
      intro x
      have hR : r ^ 3 - 3 * r + 1 = 0 := by
        have h1 : nonagonCosPoly.eval r = r ^ 3 - 3 * r + 1 := by
          change (((0 * r + 1) * r + 0) * r + (-3)) * r + 1 = _; ring1
        rw [← h1]; exact hr
      change (((0 * x + 1) * x + 0) * x + (-3)) * x + 1 =
        ((0 * x + 1) * x + (-r)) * (((0 * x + 1) * x + r) * x + (r ^ 2 - 3))
      calc (((0 * x + 1) * x + 0) * x + (-3)) * x + 1
          = ((0 * x + 1) * x + (-r)) * (((0 * x + 1) * x + r) * x + (r ^ 2 - 3)) +
              (r ^ 3 - 3 * r + 1) := by ring1
        _ = ((0 * x + 1) * x + (-r)) * (((0 * x + 1) * x + r) * x + (r ^ 2 - 3)) := by rw [hR]; ring1
    have h1Nz : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
    have hDrop : ∀ (a : Rational) (as : List Rational), a ≠ 0 →
        (a :: as).dropWhile (fun x => decide (x = 0)) = a :: as := by
      intro a as ha
      unfold List.dropWhile
      rw [decide_eq_false ha]
    have hLinNz : lin.isZero = false := by
      unfold lin DensePolynomial.isZero DensePolynomial.normalize
      rw [hDrop 1 [-r] h1Nz]; rfl
    have hQuotNz : quot.isZero = false := by
      unfold quot DensePolynomial.isZero DensePolynomial.normalize
      rw [hDrop 1 [r, r ^ 2 - 3] h1Nz]; rfl
    have hLinDeg : lin.natDegree = 1 := by
      unfold lin DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
      rw [hDrop 1 [-r] h1Nz]; rfl
    have hQuotDeg : quot.natDegree = 2 := by
      unfold quot DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
      rw [hDrop 1 [r, r ^ 2 - 3] h1Nz]; rfl
    rcases hIrred lin quot hLinNz hQuotNz hFac with hL0 | hQ0
    · omega0
    · omega0
  have hDisc : (0 : Rational) < -4 * (-3 : Rational) ^ 3 - 27 * (1 : Rational) ^ 2 := by
    have h1 : rationalOrderedField.Pos (1 : Rational) := rationalOrderedField.pos_one
    have h3 : rationalOrderedField.Pos (1 + 1 + 1 : Rational) :=
      rationalOrderedField.pos_add (rationalOrderedField.pos_add h1 h1) h1
    have h9 : rationalOrderedField.Pos ((1 + 1 + 1) * (1 + 1 + 1) : Rational) :=
      rationalOrderedField.pos_mul h3 h3
    have h81 : rationalOrderedField.Pos
        (((1 + 1 + 1) * (1 + 1 + 1)) * ((1 + 1 + 1) * (1 + 1 + 1)) : Rational) :=
      rationalOrderedField.pos_mul h9 h9
    have hEq : (((1 + 1 + 1) * (1 + 1 + 1)) * ((1 + 1 + 1) * (1 + 1 + 1)) : Rational) =
        -4 * (-3 : Rational) ^ 3 - 27 * (1 : Rational) ^ 2 := by ring1
    rw [← hEq]
    exact h81
  exact casus_irreducibilis_no_real_radical_tower (-3) 1 hNoRat hDisc T β

/-- **Wantzel–Hölder *Casus Irreducibilis* Theorem (General Monic Cubics)**:
Any monic cubic `f(X) = X^3 + a X^2 + b X + c ∈ ℚ[X]` with no rational root and strictly positive
discriminant `0 < 18 a b c - 4 a^3 c + a^2 b^2 - 4 b^3 - 27 c^2` has **no root in any ordered
real radical tower** `RealRadicalTower` over `ℚ`. -/
theorem casus_irreducibilis_monic_cubic (a b c : Rational)
    (hNoRatRoot : ∀ r : Rational, (⟨[1, a, b, c]⟩ : DensePolynomial Rational).eval r ≠ 0)
    (hDiscPos : 0 < 18 * a * b * c - 4 * a ^ 3 * c + a ^ 2 * b ^ 2 - 4 * b ^ 3 - 27 * c ^ 2)
    {h d : Nat} {F : FinFieldExt Rational d}
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
    (T : RealRadicalTower h d F ordF) (β : AlgElem F.toFinAlgebra) :
    evalPolyAlg (⟨[1, a, b, c]⟩ : DensePolynomial Rational) β ≠ 0 := by
  have h3Nz : (3 : Rational) ≠ 0 := by
    have h1 : rationalOrderedField.Pos (1 : Rational) := rationalOrderedField.pos_one
    have h3 : rationalOrderedField.Pos (1 + 1 + 1 : Rational) :=
      rationalOrderedField.pos_add (rationalOrderedField.pos_add h1 h1) h1
    have hEq : (1 + 1 + 1 : Rational) = 3 := by ring1
    rw [hEq] at h3
    exact rationalOrderedField.pos_ne_zero h3
  let inv3 : Rational := (3 : Rational)⁻¹
  have hInv3 : (3 : Rational) * inv3 = 1 := ExplicitField.mul_inv_cancel 3 h3Nz
  let shift : Rational := a * inv3
  let p : Rational := b - 3 * shift ^ 2
  let q : Rational := 2 * shift ^ 3 - b * shift + c
  have hShift3 : 3 * shift = a := by
    change 3 * (a * inv3) = a
    calc 3 * (a * inv3) = a * (3 * inv3) := by ring1
      _ = a * 1 := by rw [hInv3]
      _ = a := by ring1
  have hDepNoRat : ∀ r : Rational, (⟨[1, 0, p, q]⟩ : DensePolynomial Rational).eval r ≠ 0 := by
    intro r hr
    apply hNoRatRoot (r - shift)
    have hEq : (⟨[1, a, b, c]⟩ : DensePolynomial Rational).eval (r - shift) =
        (⟨[1, 0, p, q]⟩ : DensePolynomial Rational).eval r := by
      change ((((0 * (r - shift) + 1) * (r - shift) + a) * (r - shift) + b) * (r - shift) + c) =
        ((((0 * r + 1) * r + 0) * r + p) * r + q)
      dsimp only [p, q]
      rw [← hShift3]; ring1
    rw [hEq]; exact hr
  have hDepDisc : 0 < -4 * p ^ 3 - 27 * q ^ 2 := by
    have hEq : -4 * p ^ 3 - 27 * q ^ 2 =
        18 * a * b * c - 4 * a ^ 3 * c + a ^ 2 * b ^ 2 - 4 * b ^ 3 - 27 * c ^ 2 := by
      dsimp only [p, q]
      rw [← hShift3]; ring1
    rw [hEq]; exact hDiscPos
  intro hRoot
  apply casus_irreducibilis_no_real_radical_tower p q hDepNoRat hDepDisc T (β + AlgElem.scalar shift)
  have hEv : evalPolyAlg (⟨[1, 0, p, q]⟩ : DensePolynomial Rational) (β + AlgElem.scalar shift) =
      evalPolyAlg (⟨[1, a, b, c]⟩ : DensePolynomial Rational) β := by
    change ((((0 * (β + AlgElem.scalar shift) + AlgElem.scalar 1) * (β + AlgElem.scalar shift) +
        AlgElem.scalar 0) * (β + AlgElem.scalar shift) + AlgElem.scalar p) *
        (β + AlgElem.scalar shift) + AlgElem.scalar q) =
      ((((0 * β + AlgElem.scalar 1) * β + AlgElem.scalar a) * β + AlgElem.scalar b) * β +
        AlgElem.scalar c)
    have hSub : ∀ u v : Rational,
        AlgElem.scalar (A := F.toFinAlgebra) (u - v) =
          AlgElem.scalar u - AlgElem.scalar v := by
      intro u v
      have h1 : u - v = u + (-v) := sub_eq_add_neg u v
      have h2 : AlgElem.scalar (A := F.toFinAlgebra) u - AlgElem.scalar v =
          AlgElem.scalar u + -(AlgElem.scalar v) := sub_eq_add_neg _ _
      rw [h1, h2, AlgElem.scalar_add, AlgElem.scalar_neg]
    have hP : AlgElem.scalar (A := F.toFinAlgebra) p =
        AlgElem.scalar b - 3 * (AlgElem.scalar shift) ^ 2 := by
      change AlgElem.scalar (b - 3 * shift ^ 2) = _
      have h3S : AlgElem.scalar (A := F.toFinAlgebra) 3 = 3 := by
        have h111 : (3 : Rational) = 1 + 1 + 1 := by ring1
        rw [h111, AlgElem.scalar_add, AlgElem.scalar_add, AlgElem.scalar_one]; ring1
      rw [hSub, AlgElem.scalar_mul, h3S, pow_two, pow_two, AlgElem.scalar_mul]
    have hQ : AlgElem.scalar (A := F.toFinAlgebra) q =
        2 * (AlgElem.scalar shift) ^ 3 - AlgElem.scalar b * AlgElem.scalar shift + AlgElem.scalar c := by
      change AlgElem.scalar (2 * shift ^ 3 - b * shift + c) = _
      have h2S : AlgElem.scalar (A := F.toFinAlgebra) 2 = 2 := by
        have h11 : (2 : Rational) = 1 + 1 := by ring1
        rw [h11, AlgElem.scalar_add, AlgElem.scalar_one]; ring1
      have hCube : AlgElem.scalar (A := F.toFinAlgebra) (shift ^ 3) = (AlgElem.scalar shift) ^ 3 := by
        have hC : shift ^ 3 = shift * shift * shift := by ring1
        have hC' : (AlgElem.scalar (A := F.toFinAlgebra) shift) ^ 3 =
            AlgElem.scalar shift * AlgElem.scalar shift * AlgElem.scalar shift := by ring1
        rw [hC, hC', AlgElem.scalar_mul, AlgElem.scalar_mul]
      rw [AlgElem.scalar_add, hSub, AlgElem.scalar_mul, AlgElem.scalar_mul, h2S, hCube]
    have hA : AlgElem.scalar (A := F.toFinAlgebra) a = 3 * AlgElem.scalar shift := by
      have h3S : AlgElem.scalar (A := F.toFinAlgebra) 3 = 3 := by
        have h111 : (3 : Rational) = 1 + 1 + 1 := by ring1
        rw [h111, AlgElem.scalar_add, AlgElem.scalar_add, AlgElem.scalar_one]; ring1
      rw [← hShift3, AlgElem.scalar_mul, h3S]
    rw [hP, hQ, hA, AlgElem.scalar_one, AlgElem.scalar_zero]
    ring1
  rw [hEv]; exact hRoot

/-- **Heptagon *Casus Irreducibilis* Corollary (`X^3 + X^2 - 2X - 1`, `disc = 49 > 0`)**:
The minimal polynomial of `2 cos(2π/7)` has three distinct real roots yet admits no root in any
ordered real radical tower over `ℚ`. -/
theorem casus_irreducibilis_heptagon_cos {h d : Nat} {F : FinFieldExt Rational d}
    {ordF : OrderedExplicitField (AlgElem F.toFinAlgebra)}
    (T : RealRadicalTower h d F ordF) (β : AlgElem F.toFinAlgebra) :
    evalPolyAlg heptagonCosPoly β ≠ 0 := by
  have hNoRat : ∀ r : Rational, heptagonCosPoly.eval r ≠ 0 := by
    intro r hr
    have hIrred := heptagonCosPoly_irred
    let lin : DensePolynomial Rational := ⟨[1, -r]⟩
    let quot : DensePolynomial Rational := ⟨[1, r + 1, r ^ 2 + r - 2]⟩
    have hFac : ∀ x : Rational, heptagonCosPoly.eval x = lin.eval x * quot.eval x := by
      intro x
      have hR : r ^ 3 + r ^ 2 - 2 * r - 1 = 0 := by
        have h1 : heptagonCosPoly.eval r = r ^ 3 + r ^ 2 - 2 * r - 1 := by
          change (((0 * r + 1) * r + 1) * r + (-2)) * r + (-1) = _; ring1
        rw [← h1]; exact hr
      change (((0 * x + 1) * x + 1) * x + (-2)) * x + (-1) =
        ((0 * x + 1) * x + (-r)) * (((0 * x + 1) * x + (r + 1)) * x + (r ^ 2 + r - 2))
      calc (((0 * x + 1) * x + 1) * x + (-2)) * x + (-1)
          = ((0 * x + 1) * x + (-r)) * (((0 * x + 1) * x + (r + 1)) * x + (r ^ 2 + r - 2)) +
              (r ^ 3 + r ^ 2 - 2 * r - 1) := by ring1
        _ = ((0 * x + 1) * x + (-r)) * (((0 * x + 1) * x + (r + 1)) * x + (r ^ 2 + r - 2)) := by
            rw [hR]; ring1
    have h1Nz : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
    have hDrop : ∀ (a : Rational) (as : List Rational), a ≠ 0 →
        (a :: as).dropWhile (fun x => decide (x = 0)) = a :: as := by
      intro a as ha; unfold List.dropWhile; rw [decide_eq_false ha]
    have hLinNz : lin.isZero = false := by
      unfold lin DensePolynomial.isZero DensePolynomial.normalize; rw [hDrop 1 [-r] h1Nz]; rfl
    have hQuotNz : quot.isZero = false := by
      unfold quot DensePolynomial.isZero DensePolynomial.normalize
      rw [hDrop 1 [r + 1, r ^ 2 + r - 2] h1Nz]; rfl
    have hLinDeg : lin.natDegree = 1 := by
      unfold lin DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
      rw [hDrop 1 [-r] h1Nz]; rfl
    have hQuotDeg : quot.natDegree = 2 := by
      unfold quot DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
      rw [hDrop 1 [r + 1, r ^ 2 + r - 2] h1Nz]; rfl
    rcases hIrred lin quot hLinNz hQuotNz hFac with hL0 | hQ0
    · omega0
    · omega0
  have hDisc : (0 : Rational) <
      18 * 1 * (-2) * (-1) - 4 * 1 ^ 3 * (-1) + 1 ^ 2 * (-2) ^ 2 - 4 * (-2) ^ 3 - 27 * (-1) ^ 2 := by
    have h1 : rationalOrderedField.Pos (1 : Rational) := rationalOrderedField.pos_one
    have h2 : rationalOrderedField.Pos ((1 : Rational) + 1) := rationalOrderedField.pos_add h1 h1
    have h4 := rationalOrderedField.pos_add h2 h2
    have h6 := rationalOrderedField.pos_add h4 h2
    have h7 := rationalOrderedField.pos_add h6 h1
    have h49 := rationalOrderedField.pos_mul h7 h7
    have hEq : (((1 : Rational) + 1) + ((1 : Rational) + 1) + ((1 : Rational) + 1) + 1) *
        (((1 : Rational) + 1) + ((1 : Rational) + 1) + ((1 : Rational) + 1) + 1) =
        18 * 1 * (-2) * (-1) - 4 * 1 ^ 3 * (-1) + 1 ^ 2 * (-2) ^ 2 - 4 * (-2) ^ 3 - 27 * (-1) ^ 2 := by
      ring1
    rw [← hEq]; exact h49
  exact casus_irreducibilis_monic_cubic 1 (-2) (-1) hNoRat hDisc T β

end Purelib.Algebra.Galois

end
