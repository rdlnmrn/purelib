module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Horner.Sample
public import Purelib.Approximation.Gaussian.Exponential.Horner.Sequence
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Exact
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Rational.Pi.Endpoint
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Constants
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Rat.Fraction
import Purelib.Algebra.NatCast
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Exponential.Horner.Bounds
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Scale
import Purelib.Data.List.Map
import Purelib.Data.List.Range.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Grid.Uniform

/-!
# Rational Cayley curve and finite exponential product telescoping

Compares the unit-norm rational Cayley curve `u(t) = (1 + i t) / (1 - i t)`
on `[0, 1]` with finite exponential Horner products along the uniform grid
`k / M`, certifying `‖(exp(i Φ_M / 2))² - i‖ ≤ 17 / M` where `2 Φ_M` is the
upper circle-source integral on `M` uniform cells.
-/

namespace Purelib.Approximation.Gaussian.Trigonometric.Euler.Cayley

open Purelib.Algebra
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Rational.Pi
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_weighted)

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem one_add_sq_pos (t : Rational) : (0 : Rational) < 1 + t ^ 2 :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct t)

private theorem one_add_sq_ge_one (t : Rational) : (1 : Rational) ≤ 1 + t ^ 2 := by
  have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) (Arithmetic.sq_nonneg_direct t)
  calc
    (1 : Rational) = 1 + 0 := by ring1
    _ ≤ 1 + t ^ 2 := h

private theorem rat_inv_inv {a : Rational} (ha : a ≠ 0) : a⁻¹⁻¹ = a := by
  have hinvNe : a⁻¹ ≠ 0 := by
    intro h0
    have h1 := Fraction.Field.mul_inv_cancel a ha
    rw [h0] at h1
    have h2 : a * 0 = 0 := by ring1
    rw [h2] at h1
    exact (show (0 : Rational) ≠ 1 by decide +kernel) h1
  apply Fraction.Field.mul_right_cancel_of_ne hinvNe
  rw [Fraction.Field.inv_mul_cancel a⁻¹ hinvNe, Fraction.Field.mul_inv_cancel a ha]

private theorem normSq_add_le_sq {u v : Canonical} {A B : Rational}
    (hA : 0 < A) (hB : 0 < B)
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u + v) ≤ (A + B) ^ 2 := by
  have hδ : 0 < B / A := Field.div_pos_direct hB hA
  have hw0 := normSq_add_le_weighted (B / A) hδ u v
  have hwEq : (B / A + 1) * normSq u + ((B / A + 1) / (B / A)) * normSq v =
      (1 + B / A) * normSq u + (1 + 1 / (B / A)) * normSq v := by
    have hcoeff : (B / A + 1) / (B / A) = 1 + 1 / (B / A) := by
      rw [Fraction.Field.div_eq_mul_inv_direct (B / A + 1), Fraction.Field.div_eq_mul_inv_direct 1]
      have hne : (B / A) * (B / A)⁻¹ = 1 := Fraction.Field.mul_inv_cancel (B / A) hδ.ne'
      calc
        (B / A + 1) * (B / A)⁻¹ = (B / A) * (B / A)⁻¹ + 1 * (B / A)⁻¹ := by ring1
        _ = 1 + 1 * (B / A)⁻¹ := by rw [hne]
    rw [hcoeff]
    ring1
  have hw : normSq (u + v) ≤ (1 + B / A) * normSq u + (1 + 1 / (B / A)) * normSq v := by
    rw [← hwEq]
    exact hw0
  have h1pos : 0 ≤ 1 + B / A :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hδ.le).le
  have h2pos : 0 ≤ 1 + 1 / (B / A) :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (Field.div_pos_direct (by decide +kernel) hδ).le).le
  have hterm1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hu h1pos
  have hterm2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hv h2pos
  have hsum := Arithmetic.add_le_add_direct hterm1 hterm2
  have hinv : 1 / (B / A) = A / B := by
    rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct B,
      Fraction.Field.div_eq_mul_inv_direct A, Fraction.Field.one_mul,
      Fraction.Field.inv_mul_direct, rat_inv_inv hA.ne']
    ring1
  have halg : (1 + B / A) * A ^ 2 + (1 + 1 / (B / A)) * B ^ 2 = (A + B) ^ 2 := by
    rw [hinv, Fraction.Field.div_eq_mul_inv_direct B A, Fraction.Field.div_eq_mul_inv_direct A B]
    have hAA : A * A⁻¹ = 1 := Fraction.Field.mul_inv_cancel A hA.ne'
    have hBB : B * B⁻¹ = 1 := Fraction.Field.mul_inv_cancel B hB.ne'
    calc
      (1 + B * A⁻¹) * A ^ 2 + (1 + A * B⁻¹) * B ^ 2
          = A ^ 2 + B * (A * A⁻¹) * A + B ^ 2 + A * (B * B⁻¹) * B := by ring1
      _ = A ^ 2 + B * 1 * A + B ^ 2 + A * 1 * B := by rw [hAA, hBB]
      _ = (A + B) ^ 2 := by ring1
  rw [halg] at hsum
  exact hw.trans hsum

private theorem normSq_add_le_sq_nonneg {u v : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u + v) ≤ (A + B) ^ 2 := by
  by_cases hAz : A = 0
  · subst hAz
    have hu0 : normSq u = 0 := by
      have h0 : (0 : Rational) ^ 2 = 0 := by decide +kernel
      rw [h0] at hu
      exact Basic.le_antisymm _ _ hu (Norm.Basic.normSq_nonneg u)
    have huz : u = 0 := Norm.Basic.normSq_eq_zero.mp hu0
    rw [huz, Basic.zero_add]
    have h0B : (0 + B) ^ 2 = B ^ 2 := by ring1
    rw [h0B]
    exact hv
  · by_cases hBz : B = 0
    · subst hBz
      have hv0 : normSq v = 0 := by
        have h0 : (0 : Rational) ^ 2 = 0 := by decide +kernel
        rw [h0] at hv
        exact Basic.le_antisymm _ _ hv (Norm.Basic.normSq_nonneg v)
      have hvz : v = 0 := Norm.Basic.normSq_eq_zero.mp hv0
      rw [hvz, Basic.add_zero]
      have hA0 : (A + 0) ^ 2 = A ^ 2 := by ring1
      rw [hA0]
      exact hu
    · exact normSq_add_le_sq ⟨hA, fun h => hAz (Basic.le_antisymm _ _ h hA)⟩
        ⟨hB, fun h => hBz (Basic.le_antisymm _ _ h hB)⟩ hu hv

private theorem normSq_imaginary_real (x : Rational) :
    normSq (imaginaryUnit * realPoint x) = x ^ 2 := by
  rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
  have hi : normSq imaginaryUnit = 1 := by decide +kernel
  rw [hi]
  ring1

private theorem imaginary_real_add (x y : Rational) :
    imaginaryUnit * realPoint x + imaginaryUnit * realPoint y =
      imaginaryUnit * realPoint (x + y) := by
  apply Basic.Canonical.ext
  · change (0 * x - 1 * 0) + (0 * y - 1 * 0) = 0 * (x + y) - 1 * 0
    ring1
  · change (0 * 0 + 1 * x) + (0 * 0 + 1 * y) = 0 * 0 + 1 * (x + y)
    ring1

public section

/-! ## Rational Cayley curve `u(t) = (1 + i t) / (1 - i t)` -/

/-- The rational unit-circle Cayley point `(1 + i t) / (1 - i t)`. -/
@[expose] def cayley (t : Rational) : Canonical :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩

/-- At `t = 0`, the Cayley curve starts at `1`. -/
theorem cayley_zero : cayley 0 = 1 := by decide +kernel

/-- At `t = 1`, the Cayley curve reaches `i`. -/
theorem cayley_one : cayley 1 = imaginaryUnit := by decide +kernel

/-- Every point on the rational Cayley curve lies on the unit circle. -/
theorem normSq_cayley (t : Rational) : normSq (cayley t) = 1 := by
  have hd : 1 + t ^ 2 ≠ 0 := (one_add_sq_pos t).ne'
  change ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + ((2 * t) / (1 + t ^ 2)) ^ 2 = 1
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have hinv := Fraction.Field.mul_inv_cancel (1 + t ^ 2) hd
  calc
    ((1 - t ^ 2) * (1 + t ^ 2)⁻¹) ^ 2 + ((2 * t) * (1 + t ^ 2)⁻¹) ^ 2
        = ((1 + t ^ 2) * (1 + t ^ 2)⁻¹) ^ 2 := by ring1
    _ = 1 ^ 2 := by rw [hinv]
    _ = 1 := by decide +kernel

/-- Exact multiplicative step law on the rational Cayley curve for nonnegative parameters. -/
theorem cayley_step {t0 t1 : Rational} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) :
    cayley t1 = cayley t0 * cayley ((t1 - t0) / (1 + t0 * t1)) := by
  have hden0 : 1 + t0 ^ 2 ≠ 0 := (one_add_sq_pos t0).ne'
  have hden1 : 1 + t1 ^ 2 ≠ 0 := (one_add_sq_pos t1).ne'
  have hprodNonneg : 0 ≤ t0 * t1 := Arithmetic.mul_nonneg_direct h0 h1
  have hden01Pos : 0 < 1 + t0 * t1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hprodNonneg
  have hden01 : 1 + t0 * t1 ≠ 0 := hden01Pos.ne'
  let s : Rational := (t1 - t0) / (1 + t0 * t1)
  have h1s : 1 + s ^ 2 = ((1 + t0 ^ 2) * (1 + t1 ^ 2)) / (1 + t0 * t1) ^ 2 := by
    dsimp only [s]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hinv := Fraction.Field.mul_inv_cancel (1 + t0 * t1) hden01
    calc
      1 + ((t1 - t0) * (1 + t0 * t1)⁻¹) ^ 2
          = ((1 + t0 * t1) * (1 + t0 * t1)⁻¹) ^ 2 + (t1 - t0) ^ 2 * ((1 + t0 * t1)⁻¹) ^ 2 := by
              rw [hinv]; ring1
      _ = ((1 + t0 * t1) ^ 2 + (t1 - t0) ^ 2) * ((1 + t0 * t1)⁻¹) ^ 2 := by ring1
      _ = ((1 + t0 ^ 2) * (1 + t1 ^ 2)) * ((1 + t0 * t1) ^ 2)⁻¹ := by
              rw [Fraction.Field.inv_pow_direct]; ring1
  have h1sInv : (1 + s ^ 2)⁻¹ = (1 + t0 * t1) ^ 2 * ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹) := by
    have hden01SqNe : (1 + t0 * t1) ^ 2 ≠ 0 := (Arithmetic.pow_pos_direct hden01Pos 2).ne'
    rw [h1s, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct,
      rat_inv_inv hden01SqNe, Fraction.Field.inv_mul_direct]
    ring1
  have hinv0 := Fraction.Field.mul_inv_cancel (1 + t0 ^ 2) hden0
  have hinv01 := Fraction.Field.mul_inv_cancel (1 + t0 * t1) hden01
  have hcsRe : (cayley s).re =
      (((1 + t0 * t1) ^ 2 - (t1 - t0) ^ 2) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹ := by
    change (1 - s ^ 2) / (1 + s ^ 2) = _
    rw [Fraction.Field.div_eq_mul_inv_direct, h1sInv]
    dsimp only [s]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (1 - ((t1 - t0) * (1 + t0 * t1)⁻¹) ^ 2) *
          ((1 + t0 * t1) ^ 2 * ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹))
          = ((1 + t0 * t1) ^ 2 - (t1 - t0) ^ 2 * ((1 + t0 * t1) * (1 + t0 * t1)⁻¹) ^ 2) *
              ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹) := by ring1
      _ = ((1 + t0 * t1) ^ 2 - (t1 - t0) ^ 2 * 1 ^ 2) * ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹) := by
              rw [hinv01]
      _ = (((1 + t0 * t1) ^ 2 - (t1 - t0) ^ 2) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹ := by ring1
  have hcsIm : (cayley s).im =
      ((2 * (t1 - t0) * (1 + t0 * t1)) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹ := by
    change (2 * s) / (1 + s ^ 2) = _
    rw [Fraction.Field.div_eq_mul_inv_direct, h1sInv]
    dsimp only [s]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (2 * ((t1 - t0) * (1 + t0 * t1)⁻¹)) *
          ((1 + t0 * t1) ^ 2 * ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹))
          = (2 * (t1 - t0) * (1 + t0 * t1) * ((1 + t0 * t1) * (1 + t0 * t1)⁻¹)) *
              ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹) := by ring1
      _ = (2 * (t1 - t0) * (1 + t0 * t1) * 1) * ((1 + t0 ^ 2)⁻¹ * (1 + t1 ^ 2)⁻¹) := by
              rw [hinv01]
      _ = ((2 * (t1 - t0) * (1 + t0 * t1)) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹ := by ring1
  apply Basic.Canonical.ext
  · change (1 - t1 ^ 2) / (1 + t1 ^ 2) =
      (cayley t0).re * (cayley s).re - (cayley t0).im * (cayley s).im
    rw [hcsRe, hcsIm]
    change (1 - t1 ^ 2) / (1 + t1 ^ 2) =
      ((1 - t0 ^ 2) / (1 + t0 ^ 2)) * ((((1 + t0 * t1) ^ 2 - (t1 - t0) ^ 2) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹) -
      ((2 * t0) / (1 + t0 ^ 2)) * (((2 * (t1 - t0) * (1 + t0 * t1)) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹)
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    calc
      (1 - t1 ^ 2) * (1 + t1 ^ 2)⁻¹
          = ((1 - t1 ^ 2) * ((1 + t0 ^ 2) * (1 + t0 ^ 2)⁻¹) ^ 2) * (1 + t1 ^ 2)⁻¹ := by
              rw [hinv0]; ring1
      _ = _ := by ring1
  · change (2 * t1) / (1 + t1 ^ 2) =
      (cayley t0).re * (cayley s).im + (cayley t0).im * (cayley s).re
    rw [hcsRe, hcsIm]
    change (2 * t1) / (1 + t1 ^ 2) =
      ((1 - t0 ^ 2) / (1 + t0 ^ 2)) * (((2 * (t1 - t0) * (1 + t0 * t1)) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹) +
      ((2 * t0) / (1 + t0 ^ 2)) * ((((1 + t0 * t1) ^ 2 - (t1 - t0) ^ 2) * (1 + t0 ^ 2)⁻¹) * (1 + t1 ^ 2)⁻¹)
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    calc
      (2 * t1) * (1 + t1 ^ 2)⁻¹
          = ((2 * t1) * ((1 + t0 ^ 2) * (1 + t0 ^ 2)⁻¹) ^ 2) * (1 + t1 ^ 2)⁻¹ := by
              rw [hinv0]; ring1
      _ = _ := by ring1

/-- First-order approximation error of the Cayley point:
`‖cayley s - (1 + 2 i s)‖² ≤ 4 s⁴`. -/
theorem cayley_sub_linear (s : Rational) :
    normSq (cayley s - (1 + imaginaryUnit * realPoint (2 * s))) ≤ 4 * s ^ 4 := by
  have hdPos : 0 < 1 + s ^ 2 := one_add_sq_pos s
  have hdNe : 1 + s ^ 2 ≠ 0 := hdPos.ne'
  have hinv := Fraction.Field.mul_inv_cancel (1 + s ^ 2) hdNe
  have hre : (cayley s - (1 + imaginaryUnit * realPoint (2 * s))).re =
      (-2 * s ^ 2) * (1 + s ^ 2)⁻¹ := by
    change (1 - s ^ 2) / (1 + s ^ 2) - (1 + (0 * (2 * s) - 1 * 0)) = _
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (1 - s ^ 2) * (1 + s ^ 2)⁻¹ - (1 + (0 * (2 * s) - 1 * 0))
          = (1 - s ^ 2) * (1 + s ^ 2)⁻¹ - ((1 + s ^ 2) * (1 + s ^ 2)⁻¹) := by
              rw [hinv]; ring1
      _ = (-2 * s ^ 2) * (1 + s ^ 2)⁻¹ := by ring1
  have him : (cayley s - (1 + imaginaryUnit * realPoint (2 * s))).im =
      (-2 * s ^ 3) * (1 + s ^ 2)⁻¹ := by
    change (2 * s) / (1 + s ^ 2) - (0 + (0 * 0 + 1 * (2 * s))) = _
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (2 * s) * (1 + s ^ 2)⁻¹ - (0 + (0 * 0 + 1 * (2 * s)))
          = (2 * s) * (1 + s ^ 2)⁻¹ - (2 * s) * ((1 + s ^ 2) * (1 + s ^ 2)⁻¹) := by
              rw [hinv]; ring1
      _ = (-2 * s ^ 3) * (1 + s ^ 2)⁻¹ := by ring1
  change (cayley s - (1 + imaginaryUnit * realPoint (2 * s))).re ^ 2 +
      (cayley s - (1 + imaginaryUnit * realPoint (2 * s))).im ^ 2 ≤ 4 * s ^ 4
  rw [hre, him]
  have hfactor : ((-2 * s ^ 2) * (1 + s ^ 2)⁻¹) ^ 2 + ((-2 * s ^ 3) * (1 + s ^ 2)⁻¹) ^ 2 =
      (4 * s ^ 4) / (1 + s ^ 2) := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      ((-2 * s ^ 2) * (1 + s ^ 2)⁻¹) ^ 2 + ((-2 * s ^ 3) * (1 + s ^ 2)⁻¹) ^ 2
          = (4 * s ^ 4) * ((1 + s ^ 2) * (1 + s ^ 2)⁻¹) * (1 + s ^ 2)⁻¹ := by ring1
      _ = (4 * s ^ 4) * 1 * (1 + s ^ 2)⁻¹ := by rw [hinv]
      _ = (4 * s ^ 4) * (1 + s ^ 2)⁻¹ := by ring1
  rw [hfactor]
  have h4nonneg : (0 : Rational) ≤ 4 * s ^ 4 := by
    have hs4 : (0 : Rational) ≤ s ^ 4 := by
      have h := Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct s) 2
      have heq : (s ^ 2) ^ 2 = s ^ 4 := by ring1
      rw [heq] at h
      exact h
    exact Arithmetic.mul_nonneg_direct (by decide +kernel) hs4
  exact Field.divide_le_self h4nonneg (one_add_sq_ge_one s)

/-- On the unit disk, every finite Horner exponential sample differs from `1 + z` by at most `‖z‖²`. -/
theorem horner_sample_sub_linear (z : Canonical) (hz : normSq z ≤ 1) (d : Nat) :
    normSq (Horner.Sample.sample z d - (1 + z)) ≤ (normSq z) ^ 2 := by
  cases d with
  | zero =>
      have h0 : Horner.Sample.sample z 0 = 1 + z := by
        change 1 + Scale.scale (1 / ((1 : Nat) : Rational)) (z * 1) = 1 + z
        have h1 : (1 / ((1 : Nat) : Rational)) = 1 := by decide +kernel
        rw [h1]
        apply Basic.Canonical.ext
        · change 1 + 1 * (z.re * 1 - z.im * 0) = 1 + z.re
          ring1
        · change 0 + 1 * (z.re * 0 + z.im * 1) = 0 + z.im
          ring1
      rw [h0]
      have hz0 : (1 + z) - (1 + z) = 0 := by ring1
      rw [hz0, Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct _
  | succ d =>
      let tail := Horner.Basic.horner z 3 d
      have htail : normSq tail ≤ 4 := Horner.Bounds.horner_bounded z hz d 3 (by decide)
      have hdiff : Horner.Sample.sample z (d + 1) - (1 + z) =
          Scale.scale (1 / 2 : Rational) ((z * z) * tail) := by
        change (1 + Scale.scale (1 / ((1 : Nat) : Rational))
            (z * (1 + Scale.scale (1 / ((2 : Nat) : Rational)) (z * tail)))) - (1 + z) = _
        have h1 : (1 / ((1 : Nat) : Rational)) = 1 := by decide +kernel
        have h2 : (1 / ((2 : Nat) : Rational)) = (1 / 2 : Rational) := by decide +kernel
        rw [h1, h2]
        apply Basic.Canonical.ext
        · change (1 + 1 * (z.re * (1 + (1 / 2 : Rational) * (z.re * tail.re - z.im * tail.im)) -
              z.im * (0 + (1 / 2 : Rational) * (z.re * tail.im + z.im * tail.re)))) - (1 + z.re) =
            (1 / 2 : Rational) * ((z.re * z.re - z.im * z.im) * tail.re -
              (z.re * z.im + z.im * z.re) * tail.im)
          ring1
        · change (0 + 1 * (z.re * (0 + (1 / 2 : Rational) * (z.re * tail.im + z.im * tail.re)) +
              z.im * (1 + (1 / 2 : Rational) * (z.re * tail.re - z.im * tail.im)))) - (0 + z.im) =
            (1 / 2 : Rational) * ((z.re * z.re - z.im * z.im) * tail.im +
              (z.re * z.im + z.im * z.re) * tail.re)
          ring1
      rw [hdiff, Scale.normSq_scale, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul]
      have hq : (1 / 2 : Rational) ^ 2 = 1 / 4 := by decide +kernel
      rw [hq]
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct htail
        (Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg z) (Norm.Basic.normSq_nonneg z))
      have hscale := Arithmetic.mul_le_mul_of_nonneg_left_direct hmul (by decide +kernel : (0 : Rational) ≤ 1 / 4)
      have h4 : (1 / 4 : Rational) * (normSq z * normSq z * 4) = (normSq z) ^ 2 := by
        have hc : (1 / 4 : Rational) * 4 = 1 := by decide +kernel
        calc
          (1 / 4 : Rational) * (normSq z * normSq z * 4)
              = ((1 / 4 : Rational) * 4) * (normSq z * normSq z) := by ring1
          _ = 1 * (normSq z * normSq z) := by rw [hc]
          _ = (normSq z) ^ 2 := by ring1
      rw [h4] at hscale
      exact hscale

/-! ## Uniform grid angle steps and finite product telescoping -/

/-- Half of the `k`-th upper Riemann step for `∫_0^1 4 / (1 + t²) dt` on `M` uniform cells. -/
@[expose] def stepAngle (M k : Nat) : Rational :=
  (1 / (M : Rational)) * (2 / (1 + ((k : Rational) / (M : Rational)) ^ 2))

/-- The purely imaginary input `i * stepAngle M k`. -/
@[expose] def stepInput (M k : Nat) : Canonical :=
  imaginaryUnit * realPoint (stepAngle M k)

/-- Running partial sum of the first `j` half-steps `stepAngle M k`. -/
@[expose] def partialAngleSum (M : Nat) : Nat → Rational
  | 0 => 0
  | j + 1 => partialAngleSum M j + stepAngle M j

/-- Nonnegativity of `stepAngle M k`. -/
theorem stepAngle_nonneg (M k : Nat) (hM : 0 < M) : 0 ≤ stepAngle M k := by
  unfold stepAngle
  exact Arithmetic.mul_nonneg_direct
    (Field.div_pos_direct (by decide +kernel) (natCast_pos hM)).le
    (Field.div_pos_direct (by decide +kernel) (one_add_sq_pos _)).le

/-- Upper bound `stepAngle M k ≤ 2 / M`. -/
theorem stepAngle_le (M k : Nat) (hM : 0 < M) : stepAngle M k ≤ 2 / (M : Rational) := by
  unfold stepAngle
  have h1 : 2 / (1 + ((k : Rational) / (M : Rational)) ^ 2) ≤ 2 :=
    Field.divide_le_self (by decide +kernel) (one_add_sq_ge_one _)
  have hMpos : (0 : Rational) ≤ 1 / (M : Rational) :=
    (Field.div_pos_direct (by decide +kernel) (natCast_pos hM)).le
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 hMpos
  have heq : (1 / (M : Rational)) * 2 = 2 / (M : Rational) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [heq] at hmul
  exact hmul

/-- For `4 ≤ M`, every `stepInput M k` lies in the closed disk of radius `1/2`, hence the unit disk. -/
theorem stepInput_unit (M k : Nat) (hM : 4 ≤ M) : normSq (stepInput M k) ≤ 1 := by
  have hMpos : 0 < M := by omega0
  unfold stepInput
  rw [normSq_imaginary_real]
  have hle : stepAngle M k ≤ 1 := by
    have h1 := stepAngle_le M k hMpos
    have h2 : 2 / (M : Rational) ≤ 1 := by
      apply (Field.div_le_iff_pos (natCast_pos hMpos)).mpr
      have h2leM : (2 : Rational) ≤ (M : Rational) := natCast_le (show 2 ≤ M by omega0)
      calc
        (2 : Rational) ≤ (M : Rational) := h2leM
        _ = 1 * (M : Rational) := by ring1
    exact h1.trans h2
  have hsq := Arithmetic.pow_le_pow_direct (stepAngle_nonneg M k hMpos) hle 2
  have h1 : (1 : Rational) ^ 2 = 1 := by decide +kernel
  rw [h1] at hsq
  exact hsq

/-- Every partial sum `partialAngleSum M j` for `j ≤ M` is nonnegative and at most `2`. -/
theorem partialAngleSum_bounds (M : Nat) (hM : 0 < M) :
    ∀ j : Nat, j ≤ M →
      0 ≤ partialAngleSum M j ∧ partialAngleSum M j ≤ (2 * (j : Rational)) / (M : Rational)
  | 0, _ => by
      constructor
      · exact Basic.le_refl 0
      · change (0 : Rational) ≤ (2 * (0 : Rational)) / (M : Rational)
        have hz : (2 * (0 : Rational)) / (M : Rational) = 0 := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [hz]
  | j + 1, hj => by
      have ih := partialAngleSum_bounds M hM j (Nat.le_of_succ_le hj)
      have hstepNonneg := stepAngle_nonneg M j hM
      have hstepLe := stepAngle_le M j hM
      constructor
      · change 0 ≤ partialAngleSum M j + stepAngle M j
        have h := Arithmetic.add_le_add_direct ih.1 hstepNonneg
        calc
          (0 : Rational) = 0 + 0 := by ring1
          _ ≤ partialAngleSum M j + stepAngle M j := h
      · change partialAngleSum M j + stepAngle M j ≤ (2 * ((j + 1 : Nat) : Rational)) / (M : Rational)
        have h := Arithmetic.add_le_add_direct ih.2 hstepLe
        have heq : (2 * (j : Rational)) / (M : Rational) + 2 / (M : Rational) =
            (2 * ((j + 1 : Nat) : Rational)) / (M : Rational) := by
          rw [Nat.cast_succ, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [heq] at h
        exact h

/-- Half of `partialAngleSum M j` for `j ≤ M` has squared norm at most `1`. -/
theorem half_partialAngleSum_unit (M j : Nat) (hM : 0 < M) (hj : j ≤ M) :
    normSq (imaginaryUnit * realPoint (partialAngleSum M j / 2)) ≤ 1 := by
  rw [normSq_imaginary_real]
  have hb := partialAngleSum_bounds M hM j hj
  have hnonneg : 0 ≤ partialAngleSum M j / 2 :=
    Field.div_nonneg_direct hb.1 (by decide +kernel : (0 : Rational) < 2).le
  have hle2 : partialAngleSum M j ≤ 2 := by
    have hjM : (j : Rational) ≤ (M : Rational) := natCast_le hj
    have h2 : (2 * (j : Rational)) / (M : Rational) ≤ 2 := by
      apply (Field.div_le_iff_pos (natCast_pos hM)).mpr
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct hjM (by decide +kernel)
    exact hb.2.trans h2
  have hle1 : partialAngleSum M j / 2 ≤ 1 := by
    apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    calc
      partialAngleSum M j ≤ 2 := hle2
      _ = 1 * 2 := by decide +kernel
  have hsq := Arithmetic.pow_le_pow_direct hnonneg hle1 2
  have h1 : (1 : Rational) ^ 2 = 1 := by decide +kernel
  rw [h1] at hsq
  exact hsq

/-- Per-step comparison between any finite Horner exponential sample at `stepInput M k`
and the exact Cayley ratio from `k / M` to `(k + 1) / M`. -/
theorem step_sample_close_cayley (M k : Nat) (hM : 4 ≤ M) (hk : k < M) (d : Nat) :
    let t0 : Rational := (k : Rational) / (M : Rational)
    let t1 : Rational := ((k + 1 : Nat) : Rational) / (M : Rational)
    let s : Rational := (t1 - t0) / (1 + t0 * t1)
    normSq (Horner.Sample.sample (stepInput M k) d - cayley s) ≤ (8 / ((M : Rational) ^ 2)) ^ 2 := by
  have hMpos : 0 < M := by omega0
  have hMratPos : (0 : Rational) < (M : Rational) := natCast_pos hMpos
  have hMsqPos : (0 : Rational) < (M : Rational) ^ 2 := Arithmetic.pow_pos_direct hMratPos 2
  let t0 : Rational := (k : Rational) / (M : Rational)
  let t1 : Rational := ((k + 1 : Nat) : Rational) / (M : Rational)
  let s : Rational := (t1 - t0) / (1 + t0 * t1)
  have ht0Nonneg : 0 ≤ t0 := Field.div_nonneg_direct (natCast_le (Nat.zero_le k)) hMratPos.le
  have ht1Nonneg : 0 ≤ t1 := Field.div_nonneg_direct (natCast_le (Nat.zero_le (k + 1))) hMratPos.le
  have ht0Le1 : t0 ≤ 1 := by
    apply (Field.div_le_iff_pos hMratPos).mpr
    have : (k : Rational) ≤ (M : Rational) := natCast_le (Nat.le_of_lt hk)
    calc
      (k : Rational) ≤ (M : Rational) := this
      _ = 1 * (M : Rational) := by ring1
  have hgap : t1 - t0 = 1 / (M : Rational) := by
    dsimp only [t0, t1]
    rw [Nat.cast_succ, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have hden01Ge1 : (1 : Rational) ≤ 1 + t0 * t1 := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational))
      (Arithmetic.mul_nonneg_direct ht0Nonneg ht1Nonneg)
    calc
      (1 : Rational) = 1 + 0 := by ring1
      _ ≤ 1 + t0 * t1 := h
  have hden01Pos : 0 < 1 + t0 * t1 := (by decide +kernel : (0 : Rational) < 1).trans_le hden01Ge1
  have hsNonneg : 0 ≤ s := by
    dsimp only [s]
    rw [hgap]
    exact Field.div_nonneg_direct (Field.div_pos_direct (by decide +kernel) hMratPos).le hden01Pos.le
  have hsLe : s ≤ 1 / (M : Rational) := by
    dsimp only [s]
    rw [hgap]
    exact Field.divide_le_self (Field.div_pos_direct (by decide +kernel) hMratPos).le hden01Ge1
  -- Term 1: ‖sample (stepInput M k) d - (1 + stepInput M k)‖² ≤ (4 / M²)²
  have hTerm1 : normSq (Horner.Sample.sample (stepInput M k) d - (1 + stepInput M k)) ≤
      (4 / (M : Rational) ^ 2) ^ 2 := by
    have hlin := horner_sample_sub_linear (stepInput M k) (stepInput_unit M k hM) d
    have hstepSq : normSq (stepInput M k) ≤ 4 / (M : Rational) ^ 2 := by
      unfold stepInput
      rw [normSq_imaginary_real]
      have hsq := Arithmetic.pow_le_pow_direct (stepAngle_nonneg M k hMpos) (stepAngle_le M k hMpos) 2
      have h4 : (2 / (M : Rational)) ^ 2 = 4 / (M : Rational) ^ 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.inv_pow_direct]
        ring1
      rw [h4] at hsq
      exact hsq
    have hsq2 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hstepSq 2
    exact hlin.trans hsq2
  -- Term 2: ‖(1 + stepInput M k) - (1 + 2 i s)‖² ≤ (2 / M²)²
  have hTerm2 : normSq ((1 + stepInput M k) - (1 + imaginaryUnit * realPoint (2 * s))) ≤
      (2 / (M : Rational) ^ 2) ^ 2 := by
    have hsubEq : (1 + stepInput M k) - (1 + imaginaryUnit * realPoint (2 * s)) =
        imaginaryUnit * realPoint (stepAngle M k - 2 * s) := by
      unfold stepInput
      apply Basic.Canonical.ext
      · change (1 + (0 * stepAngle M k - 1 * 0)) - (1 + (0 * (2 * s) - 1 * 0)) =
            0 * (stepAngle M k - 2 * s) - 1 * 0
        ring1
      · change (0 + (0 * 0 + 1 * stepAngle M k)) - (0 + (0 * 0 + 1 * (2 * s))) =
            0 * 0 + 1 * (stepAngle M k - 2 * s)
        ring1
    rw [hsubEq, normSq_imaginary_real]
    have hdiffEq : stepAngle M k - 2 * s =
        (2 * t0 / (M : Rational) ^ 2) / ((1 + t0 ^ 2) * (1 + t0 * t1)) := by
      unfold stepAngle
      dsimp only [s]
      rw [hgap]
      have ht1Eq : t1 = t0 + 1 / (M : Rational) := by
        rw [← hgap]
        ring1
      have hinv1 := Fraction.Field.mul_inv_cancel (1 + t0 ^ 2) (one_add_sq_pos t0).ne'
      have hinv2 := Fraction.Field.mul_inv_cancel (1 + t0 * t1) hden01Pos.ne'
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct, Fraction.Field.inv_pow_direct]
      calc
        1 * (M : Rational)⁻¹ * (2 * (1 + t0 ^ 2)⁻¹) -
            2 * (1 * (M : Rational)⁻¹ * (1 + t0 * t1)⁻¹)
            = 2 * (M : Rational)⁻¹ * ((1 + t0 * t1) * (1 + t0 * t1)⁻¹) * (1 + t0 ^ 2)⁻¹ -
                2 * (M : Rational)⁻¹ * ((1 + t0 ^ 2) * (1 + t0 ^ 2)⁻¹) * (1 + t0 * t1)⁻¹ := by
                rw [hinv1, hinv2]; ring1
        _ = 2 * (M : Rational)⁻¹ * (t0 * (t1 - t0)) * ((1 + t0 ^ 2)⁻¹ * (1 + t0 * t1)⁻¹) := by
                ring1
        _ = 2 * (M : Rational)⁻¹ * (t0 * (1 * (M : Rational)⁻¹)) * ((1 + t0 ^ 2)⁻¹ * (1 + t0 * t1)⁻¹) := by
                rw [hgap, Fraction.Field.div_eq_mul_inv_direct]
        _ = 2 * t0 * ((M : Rational)⁻¹) ^ 2 * ((1 + t0 ^ 2)⁻¹ * (1 + t0 * t1)⁻¹) := by ring1
    rw [hdiffEq]
    have hprodGe1 : (1 : Rational) ≤ (1 + t0 ^ 2) * (1 + t0 * t1) := by
      have h := Arithmetic.mul_le_mul_direct (one_add_sq_ge_one t0) hden01Ge1
        (by decide +kernel : (0 : Rational) ≤ 1) (one_add_sq_pos t0).le
      calc
        (1 : Rational) = 1 * 1 := by decide +kernel
        _ ≤ (1 + t0 ^ 2) * (1 + t0 * t1) := h
    have hnumNonneg : 0 ≤ 2 * t0 / (M : Rational) ^ 2 :=
      Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) ht0Nonneg) hMsqPos.le
    have hdiffNonneg : 0 ≤ (2 * t0 / (M : Rational) ^ 2) / ((1 + t0 ^ 2) * (1 + t0 * t1)) :=
      Field.div_nonneg_direct hnumNonneg ((by decide +kernel : (0 : Rational) < 1).trans_le hprodGe1).le
    have hdiffLe1 : (2 * t0 / (M : Rational) ^ 2) / ((1 + t0 ^ 2) * (1 + t0 * t1)) ≤
        2 * t0 / (M : Rational) ^ 2 :=
      Field.divide_le_self hnumNonneg hprodGe1
    have hdiffLe2 : 2 * t0 / (M : Rational) ^ 2 ≤ 2 / (M : Rational) ^ 2 := by
      have h2t0 : 2 * t0 ≤ 2 := by
        have := Arithmetic.mul_le_mul_of_nonneg_left_direct ht0Le1 (by decide +kernel : (0 : Rational) ≤ 2)
        calc
          2 * t0 ≤ 2 * 1 := this
          _ = 2 := by decide +kernel
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      have hinvPos : (0 : Rational) ≤ ((M : Rational) ^ 2)⁻¹ := by
        have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hMsqPos).le
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
        exact h
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct h2t0 hinvPos
    exact Arithmetic.pow_le_pow_direct hdiffNonneg (hdiffLe1.trans hdiffLe2) 2
  -- Term 3: ‖(1 + 2 i s) - cayley s‖² ≤ (2 / M²)²
  have hTerm3 : normSq ((1 + imaginaryUnit * realPoint (2 * s)) - cayley s) ≤
      (2 / (M : Rational) ^ 2) ^ 2 := by
    have hneg : (1 + imaginaryUnit * realPoint (2 * s)) - cayley s =
        -(cayley s - (1 + imaginaryUnit * realPoint (2 * s))) := by ring1
    rw [hneg, Norm.Basic.normSq_neg]
    have hlin := cayley_sub_linear s
    have hs4 : s ^ 4 ≤ (1 / (M : Rational)) ^ 4 := Arithmetic.pow_le_pow_direct hsNonneg hsLe 4
    have h4mul := Arithmetic.mul_le_mul_of_nonneg_left_direct hs4 (by decide +kernel : (0 : Rational) ≤ 4)
    have hrhs : 4 * (1 / (M : Rational)) ^ 4 = (2 / (M : Rational) ^ 2) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_pow_direct]
      ring1
    rw [hrhs] at h4mul
    exact hlin.trans h4mul
  -- Combine all 3 terms via normSq_add_le_sq
  have h12 : normSq (Horner.Sample.sample (stepInput M k) d - (1 + imaginaryUnit * realPoint (2 * s))) ≤
      (6 / (M : Rational) ^ 2) ^ 2 := by
    have hsplit : Horner.Sample.sample (stepInput M k) d - (1 + imaginaryUnit * realPoint (2 * s)) =
        (Horner.Sample.sample (stepInput M k) d - (1 + stepInput M k)) +
        ((1 + stepInput M k) - (1 + imaginaryUnit * realPoint (2 * s))) := by ring1
    rw [hsplit]
    have hcomb := normSq_add_le_sq
      (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 4) hMsqPos)
      (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 2) hMsqPos)
      hTerm1 hTerm2
    have hsum : 4 / (M : Rational) ^ 2 + 2 / (M : Rational) ^ 2 = 6 / (M : Rational) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [hsum] at hcomb
    exact hcomb
  have hsplitAll : Horner.Sample.sample (stepInput M k) d - cayley s =
      (Horner.Sample.sample (stepInput M k) d - (1 + imaginaryUnit * realPoint (2 * s))) +
      ((1 + imaginaryUnit * realPoint (2 * s)) - cayley s) := by ring1
  dsimp only
  rw [hsplitAll]
  have hcombAll := normSq_add_le_sq
    (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 6) hMsqPos)
    (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 2) hMsqPos)
    h12 hTerm3
  have hsumAll : 6 / (M : Rational) ^ 2 + 2 / (M : Rational) ^ 2 = 8 / (M : Rational) ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [hsumAll] at hcombAll
  exact hcombAll

/-- Finite coherent product of local exponentials `∏_{k=0}^{j-1} exp(i · stepAngle M k)`. -/
@[expose] def stepExpProduct (M : Nat) (hM : 4 ≤ M) : Nat → CoherentNamed
  | 0 => CoherentNamed.Coherence.exact 1
  | j + 1 =>
      CoherentNamed.mul (stepExpProduct M hM j)
        (CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation (stepInput M j) (stepInput_unit M j hM)))

/-- Every possible reading of `stepExpProduct M hM j` at its initial state lies within
`16 * j / M²` of `cayley (j / M)` whenever `16 ≤ M` and `j ≤ M`. -/
theorem stepExpProduct_possible_close_cayley (M : Nat) (hM : 16 ≤ M) :
    ∀ (j : Nat), j ≤ M →
      ∀ v : Canonical,
        (stepExpProduct M (by omega0) j).name.process.Possible
            (stepExpProduct M (by omega0) j).name.state v →
          normSq (v - cayley ((j : Rational) / (M : Rational))) ≤
            ((16 * (j : Rational)) / ((M : Rational) ^ 2)) ^ 2
  | 0, _, v, hv => by
      change v = 1 at hv
      rw [hv]
      have h0 : ((0 : Nat) : Rational) / (M : Rational) = 0 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [h0, cayley_zero]
      have hz : (1 : Canonical) - 1 = 0 := by ring1
      rw [hz, Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct _
  | j + 1, hj, v, hv => by
      have hMpos : 0 < M := by omega0
      have hMratPos : (0 : Rational) < (M : Rational) := natCast_pos hMpos
      have hMsqPos : (0 : Rational) < (M : Rational) ^ 2 := Arithmetic.pow_pos_direct hMratPos 2
      rcases hv with ⟨p, f, hpPoss, hfPoss, rfl⟩
      rcases hfPoss with ⟨d, _, rfl⟩
      have hpClose := stepExpProduct_possible_close_cayley M hM j (Nat.le_of_succ_le hj) p hpPoss
      let t0 : Rational := (j : Rational) / (M : Rational)
      let t1 : Rational := ((j + 1 : Nat) : Rational) / (M : Rational)
      let s : Rational := (t1 - t0) / (1 + t0 * t1)
      have ht0Nonneg : 0 ≤ t0 := Field.div_nonneg_direct (natCast_le (Nat.zero_le j)) hMratPos.le
      have ht1Nonneg : 0 ≤ t1 := Field.div_nonneg_direct (natCast_le (Nat.zero_le (j + 1))) hMratPos.le
      have hfClose : normSq (Horner.Sample.sample (stepInput M j) d - cayley s) ≤
          (8 / (M : Rational) ^ 2) ^ 2 :=
        step_sample_close_cayley M j (by omega0) (Nat.lt_of_succ_le hj) d
      -- Bound ‖p‖² ≤ 2² using ‖cayley t0‖ = 1 and 16 * j / M² ≤ 1
      have h16jLe1 : (16 * (j : Rational)) / (M : Rational) ^ 2 ≤ 1 := by
        apply (Field.div_le_iff_pos hMsqPos).mpr
        have hnat : 16 * j ≤ M * M := Nat.mul_le_mul hM (Nat.le_of_succ_le hj)
        have hrat : ((16 * j : Nat) : Rational) ≤ ((M * M : Nat) : Rational) := natCast_le hnat
        rw [NatCast.mul, NatCast.mul] at hrat
        calc
          16 * (j : Rational) ≤ (M : Rational) * (M : Rational) := hrat
          _ = 1 * (M : Rational) ^ 2 := by ring1
      have h16jNonneg : 0 ≤ (16 * (j : Rational)) / (M : Rational) ^ 2 :=
        Field.div_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide +kernel) (natCast_le (Nat.zero_le j))) hMsqPos.le
      have hpNorm : normSq p ≤ (2 : Rational) ^ 2 := by
        have hsplit : p = cayley t0 + (p - cayley t0) := by ring1
        rw [hsplit]
        have hq : normSq (cayley t0) ≤ (1 : Rational) ^ 2 := by
          rw [normSq_cayley]
          decide +kernel
        have hcomb := normSq_add_le_sq_nonneg (by decide +kernel : (0 : Rational) ≤ 1)
          h16jNonneg hq hpClose
        have hle2 : 1 + (16 * (j : Rational)) / (M : Rational) ^ 2 ≤ 2 := by
          have := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) h16jLe1
          calc
            1 + (16 * (j : Rational)) / (M : Rational) ^ 2 ≤ 1 + 1 := this
            _ = 2 := by decide +kernel
        have hnonnegSum : 0 ≤ 1 + (16 * (j : Rational)) / (M : Rational) ^ 2 :=
          (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) h16jNonneg).le
        exact hcomb.trans (Arithmetic.pow_le_pow_direct hnonnegSum hle2 2)
      -- Split p * f - cayley t1 = p * (f - cayley s) + (p - cayley t0) * cayley s
      have hcstep : cayley t1 = cayley t0 * cayley s := cayley_step ht0Nonneg ht1Nonneg
      have hsplitProd : p * Horner.Sample.sample (stepInput M j) d - cayley t1 =
          p * (Horner.Sample.sample (stepInput M j) d - cayley s) +
          (p - cayley t0) * cayley s := by
        rw [hcstep]
        ring1
      change normSq (p * Horner.Sample.sample (stepInput M j) d - cayley t1) ≤ _
      rw [hsplitProd]
      have hA : normSq (p * (Horner.Sample.sample (stepInput M j) d - cayley s)) ≤
          (16 / (M : Rational) ^ 2) ^ 2 := by
        rw [Norm.Basic.normSq_mul]
        have hmul := Arithmetic.mul_le_mul_direct hpNorm hfClose
          (Norm.Basic.normSq_nonneg _) (by decide +kernel : (0 : Rational) ≤ 2 ^ 2)
        have h16 : (2 : Rational) ^ 2 * (8 / (M : Rational) ^ 2) ^ 2 = (16 / (M : Rational) ^ 2) ^ 2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [h16] at hmul
        exact hmul
      have hB : normSq ((p - cayley t0) * cayley s) ≤
          ((16 * (j : Rational)) / (M : Rational) ^ 2) ^ 2 := by
        rw [Norm.Basic.normSq_mul, normSq_cayley]
        calc
          normSq (p - cayley t0) * 1 = normSq (p - cayley t0) := by ring1
          _ ≤ ((16 * (j : Rational)) / (M : Rational) ^ 2) ^ 2 := hpClose
      have hcomb := normSq_add_le_sq_nonneg
        (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 16) hMsqPos).le
        h16jNonneg hA hB
      have hsumEq : 16 / (M : Rational) ^ 2 + (16 * (j : Rational)) / (M : Rational) ^ 2 =
          (16 * ((j + 1 : Nat) : Rational)) / (M : Rational) ^ 2 := by
        rw [Nat.cast_succ, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hsumEq] at hcomb
      exact hcomb

/-- Exact operational equivalence: `stepExpProduct M hM j` equals the square of the local
exponential at `i * partialAngleSum M j / 2`. -/
def stepExpProduct_equivalent_sq_localExp (M : Nat) (hM : 4 ≤ M) :
    ∀ (j : Nat) (hj : j ≤ M),
      let halfExp : CoherentNamed :=
        CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation
            (imaginaryUnit * realPoint (partialAngleSum M j / 2))
            (half_partialAngleSum_unit M j (by omega0) hj))
      NamedEquivalent (stepExpProduct M hM j).name (CoherentNamed.mul halfExp halfExp).name
  | 0, hj => by
      dsimp only
      have h0 : imaginaryUnit * realPoint (partialAngleSum M 0 / 2) = 0 := by
        change imaginaryUnit * realPoint (0 / 2) = 0
        have hz : (0 : Rational) / 2 = 0 := by decide +kernel
        rw [hz]
        decide +kernel
      let halfExp : CoherentNamed :=
        CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation
            (imaginaryUnit * realPoint (partialAngleSum M 0 / 2))
            (half_partialAngleSum_unit M 0 (by omega0) hj))
      have hhalf1 : NamedEquivalent halfExp.name (CoherentNamed.Coherence.exact 1).name := by
        refine ⟨fun leftStart rightStart _target hpos => ?_⟩
        refine ⟨leftStart, rightStart, Nat.le_refl _, Nat.le_refl _, ?_⟩
        intro leftLater _ _ _
        change normSq ((Name.Sampling.approximation halfExp.name).sample leftLater - 1) < _
        have hposs : halfExp.name.process.Possible halfExp.name.state
            ((Name.Sampling.approximation halfExp.name).sample leftLater) :=
          Process.Sampling.witnessAt_possible_start _ _ leftLater
        rcases hposs with ⟨d, _, hd⟩
        rw [hd]
        change normSq (Horner.Sample.sample (imaginaryUnit * realPoint (partialAngleSum M 0 / 2)) d - 1) < _
        rw [h0, Horner.Sample.sample_zero]
        have hz : (1 : Canonical) - 1 = 0 := by ring1
        rw [hz, Norm.Basic.normSq_zero]
        exact hpos
      have hmul1 : NamedEquivalent (CoherentNamed.mul halfExp halfExp).name
          (CoherentNamed.mul (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1)).name :=
        Congruence.coherentMul_respects
          halfExp (CoherentNamed.Coherence.exact 1) halfExp (CoherentNamed.Coherence.exact 1)
          hhalf1 hhalf1
      exact (Arithmetic.Mul.coherentMul_one_right (CoherentNamed.Coherence.exact 1)).symm.trans hmul1.symm
  | j + 1, hj => by
      dsimp only
      have hMpos : 0 < M := by omega0
      have ih := stepExpProduct_equivalent_sq_localExp M hM j (Nat.le_of_succ_le hj)
      let halfPrev : CoherentNamed :=
        CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation
            (imaginaryUnit * realPoint (partialAngleSum M j / 2))
            (half_partialAngleSum_unit M j hMpos (Nat.le_of_succ_le hj)))
      let halfNext : CoherentNamed :=
        CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation
            (imaginaryUnit * realPoint (partialAngleSum M (j + 1) / 2))
            (half_partialAngleSum_unit M (j + 1) hMpos hj))
      let halfStepInput : Canonical := imaginaryUnit * realPoint (stepAngle M j / 2)
      have hhalfStepUnit : normSq halfStepInput ≤ 1 := by
        dsimp only [halfStepInput]
        rw [normSq_imaginary_real]
        have hle : stepAngle M j / 2 ≤ 1 := by
          have h1 := stepAngle_le M j hMpos
          have h2 : 2 / (M : Rational) ≤ 2 := by
            have hMge1 : (1 : Rational) ≤ (M : Rational) := natCast_le (show 1 ≤ M by omega0)
            exact Field.divide_le_self (by decide +kernel) hMge1
          apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
          calc
            stepAngle M j ≤ 2 := h1.trans h2
            _ = 1 * 2 := by decide +kernel
        have hnonneg : 0 ≤ stepAngle M j / 2 :=
          Field.div_nonneg_direct (stepAngle_nonneg M j hMpos) (by decide +kernel : (0 : Rational) < 2).le
        have hsq := Arithmetic.pow_le_pow_direct hnonneg hle 2
        have h1 : (1 : Rational) ^ 2 = 1 := by decide +kernel
        rw [h1] at hsq
        exact hsq
      let halfStep : CoherentNamed :=
        CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation halfStepInput hhalfStepUnit)
      let fullStep : CoherentNamed :=
        CoherentNamed.ofApproximation
          (Local.Exact.exactLocalExpApproximation (stepInput M j) (stepInput_unit M j hM))
      -- halfStep * halfStep ~ fullStep via localExp_add_actual_named_equivalent
      have hstepAdd : halfStepInput + halfStepInput = stepInput M j := by
        dsimp only [halfStepInput, stepInput]
        rw [imaginary_real_add]
        have h2 : stepAngle M j / 2 + stepAngle M j / 2 = stepAngle M j := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hc : (2 : Rational) * (2 : Rational)⁻¹ = 1 :=
            Fraction.Field.mul_inv_cancel 2 (by decide +kernel)
          calc
            stepAngle M j * (2 : Rational)⁻¹ + stepAngle M j * (2 : Rational)⁻¹
                = stepAngle M j * (2 * (2 : Rational)⁻¹) := by ring1
            _ = stepAngle M j * 1 := by rw [hc]
            _ = stepAngle M j := by ring1
        rw [h2]
      have hhalfStepSq : NamedEquivalent (CoherentNamed.mul halfStep halfStep).name fullStep.name := by
        have hraw := Local.Exact.localExp_add_actual_named_equivalent hhalfStepUnit hhalfStepUnit
          (by rw [hstepAdd]; exact stepInput_unit M j hM)
        have hcast : Local.Exact.exactLocalExpNamed (halfStepInput + halfStepInput)
            (by rw [hstepAdd]; exact stepInput_unit M j hM) = fullStep.name := by
          congr 1
        rw [hcast] at hraw
        exact hraw
      -- halfPrev * halfStep ~ halfNext via localExp_add_actual_named_equivalent
      have hsumAdd : imaginaryUnit * realPoint (partialAngleSum M j / 2) + halfStepInput =
          imaginaryUnit * realPoint (partialAngleSum M (j + 1) / 2) := by
        dsimp only [halfStepInput]
        rw [imaginary_real_add]
        have hdiv : partialAngleSum M j / 2 + stepAngle M j / 2 =
            (partialAngleSum M j + stepAngle M j) / 2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [hdiv]
        rfl
      have hhalfProd : NamedEquivalent (CoherentNamed.mul halfPrev halfStep).name halfNext.name := by
        have hraw := Local.Exact.localExp_add_actual_named_equivalent
          (half_partialAngleSum_unit M j hMpos (Nat.le_of_succ_le hj))
          hhalfStepUnit
          (by rw [hsumAdd]; exact half_partialAngleSum_unit M (j + 1) hMpos hj)
        have hcast : Local.Exact.exactLocalExpNamed
            (imaginaryUnit * realPoint (partialAngleSum M j / 2) + halfStepInput)
            (by rw [hsumAdd]; exact half_partialAngleSum_unit M (j + 1) hMpos hj) = halfNext.name := by
          congr 1
        rw [hcast] at hraw
        exact hraw
      -- Rearrange (halfPrev * halfPrev) * (halfStep * halfStep) ~ (halfPrev * halfStep) * (halfPrev * halfStep)
      have hstep1 : NamedEquivalent
          (CoherentNamed.mul (stepExpProduct M hM j) fullStep).name
          (CoherentNamed.mul (CoherentNamed.mul halfPrev halfPrev)
            (CoherentNamed.mul halfStep halfStep)).name :=
        Congruence.coherentMul_respects
          (stepExpProduct M hM j) (CoherentNamed.mul halfPrev halfPrev)
          fullStep (CoherentNamed.mul halfStep halfStep)
          ih hhalfStepSq.symm
      have hreassoc1 : NamedEquivalent
          (CoherentNamed.mul (CoherentNamed.mul halfPrev halfPrev)
            (CoherentNamed.mul halfStep halfStep)).name
          (CoherentNamed.mul halfPrev
            (CoherentNamed.mul halfPrev (CoherentNamed.mul halfStep halfStep))).name :=
        Laws.coherentMul_assoc
          halfPrev halfPrev (CoherentNamed.mul halfStep halfStep)
      have hinner1 : NamedEquivalent
          (CoherentNamed.mul halfPrev (CoherentNamed.mul halfStep halfStep)).name
          (CoherentNamed.mul (CoherentNamed.mul halfPrev halfStep) halfStep).name :=
        (Laws.coherentMul_assoc halfPrev halfStep halfStep).symm
      have hinner2 : NamedEquivalent
          (CoherentNamed.mul (CoherentNamed.mul halfPrev halfStep) halfStep).name
          (CoherentNamed.mul halfStep (CoherentNamed.mul halfPrev halfStep)).name :=
        Laws.coherentMul_comm
          (CoherentNamed.mul halfPrev halfStep) halfStep
      have hreassoc2 : NamedEquivalent
          (CoherentNamed.mul halfPrev
            (CoherentNamed.mul halfPrev (CoherentNamed.mul halfStep halfStep))).name
          (CoherentNamed.mul halfPrev
            (CoherentNamed.mul halfStep (CoherentNamed.mul halfPrev halfStep))).name :=
        Congruence.coherentMul_respects
          halfPrev halfPrev _ _ (NamedEquivalent.refl _) (hinner1.trans hinner2)
      have hreassoc3 : NamedEquivalent
          (CoherentNamed.mul halfPrev
            (CoherentNamed.mul halfStep (CoherentNamed.mul halfPrev halfStep))).name
          (CoherentNamed.mul (CoherentNamed.mul halfPrev halfStep)
            (CoherentNamed.mul halfPrev halfStep)).name :=
        (Laws.coherentMul_assoc
          halfPrev halfStep (CoherentNamed.mul halfPrev halfStep)).symm
      have hfinal : NamedEquivalent
          (CoherentNamed.mul (CoherentNamed.mul halfPrev halfStep)
            (CoherentNamed.mul halfPrev halfStep)).name
          (CoherentNamed.mul halfNext halfNext).name :=
        Congruence.coherentMul_respects
          (CoherentNamed.mul halfPrev halfStep) halfNext
          (CoherentNamed.mul halfPrev halfStep) halfNext
          hhalfProd hhalfProd
      exact hstep1.trans (hreassoc1.trans (hreassoc2.trans (hreassoc3.trans hfinal)))

private theorem list_sum_append (a b : List Rational) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil =>
      change b.sum = 0 + b.sum
      ring1
  | cons x xs ih =>
      change x + (xs ++ b).sum = (x + xs.sum) + b.sum
      rw [ih]
      ring1

/-- `2 * partialAngleSum M M` equals the upper integral of `4 / (1 + t²)` on `M` uniform cells. -/
theorem two_mul_partialAngleSum_eq_upperIntegral (extra : Nat) :
    2 * partialAngleSum (extra + 1) (extra + 1) =
      Purelib.Integration.upperIntegral (Endpoint.frontier extra).cells := by
  rw [Endpoint.upperIntegral_eq]
  have hgen : ∀ j : Nat,
      2 * partialAngleSum (extra + 1) j =
        ((List.range j).map (fun index =>
          (1 / ((extra + 1 : Nat) : Rational)) *
            Source.value (Grid.Uniform.point (extra + 1) index))).sum := by
    intro j
    induction j with
    | zero =>
        change 2 * (0 : Rational) = 0
        ring1
    | succ j ih =>
        rw [Purelib.Data.List.Range.Basic.range_succ, Purelib.Data.List.Map.map_append,
          list_sum_append]
        change 2 * (partialAngleSum (extra + 1) j + stepAngle (extra + 1) j) =
          _ + ((1 / ((extra + 1 : Nat) : Rational)) *
            Source.value (Grid.Uniform.point (extra + 1) j) + 0)
        have hstep : 2 * stepAngle (extra + 1) j =
            (1 / ((extra + 1 : Nat) : Rational)) *
              Source.value (Grid.Uniform.point (extra + 1) j) := by
          unfold stepAngle Source.value Source.denominator
            Grid.Uniform.point
          rw [Fraction.Field.div_eq_mul_inv_direct 2, Fraction.Field.div_eq_mul_inv_direct 4]
          ring1
        rw [← ih, ← hstep]
        ring1
  exact hgen (extra + 1)

end

end Purelib.Approximation.Gaussian.Trigonometric.Euler.Cayley
