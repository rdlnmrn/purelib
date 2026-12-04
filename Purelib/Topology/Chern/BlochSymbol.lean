module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Bivariate Hermitian Laurent Bloch symbols on the rational 2-torus

Defines bivariate matrix Laurent symbols
`H(z₁, z₂) = ∑_k A_k z₁^{a_k} z₂^{b_k}` over `Canonical` on `S¹_ℚ × S¹_ℚ`,
using division-free unit-circle powers (`z⁻¹ = conj z`), exact 4-chart
Weierstrass parameterization of `T²_ℚ`, sharp rational variation bounds, and a
certified finite cellwise bulk-gap verifier `certifyGap` returning a typed
certificate of uniform bulk gap, explicit gap-closure witness, or unresolved
cells on budget exhaustion.
-/

namespace Purelib.Topology.Chern.BlochSymbol

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_mul conj_conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_one normSq_mul)
open Purelib.Data.Gaussian.Norm.Weighted (normSq_add_le_parameter)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_mul_left)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

/-! ## Division-free unit-circle integer powers and sharp Lipschitz bounds -/

public section

/-- Unit-circle integer power: on `S¹_ℚ` (`z.normSq = 1`), `z⁻¹ = conj z`, so negative
exponents evaluate without division as `(conj z)^m`. -/
@[expose] def unitPow (z : Canonical) : Int → Canonical
  | .ofNat m => z ^ m
  | .negSucc m => (conj z) ^ (m + 1)

/-- `normSq (conj z) = normSq z`. -/
theorem normSq_conj (z : Canonical) : normSq (conj z) = normSq z := by
  rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
  unfold Canonical.normSq
  change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  ring0

/-- Natural power of a unit-circle Gaussian rational stays on the unit circle. -/
theorem normSq_pow_unit {z : Canonical} (hz : normSq z = 1) : ∀ m : Nat, normSq (z ^ m) = 1
  | 0 => normSq_one
  | m + 1 => by
      change normSq (z ^ m * z) = 1
      rw [normSq_mul, normSq_pow_unit hz m, hz, one_mul]

/-- Conjugation distributes over natural powers of Gaussian rationals. -/
theorem conj_pow (z : Canonical) : ∀ m : Nat, conj (z ^ m) = (conj z) ^ m
  | 0 => by change conj (1 : Canonical) = 1; decide +kernel
  | m + 1 => by
      change conj (z ^ m * z) = (conj z) ^ m * conj z
      rw [conj_mul, conj_pow z m]

/-- Negating the integer exponent of `unitPow` conjugates the value. -/
theorem unitPow_neg (z : Canonical) : ∀ k : Int, unitPow z (-k) = conj (unitPow z k)
  | .ofNat 0 => by change (1 : Canonical) = conj 1; decide +kernel
  | .ofNat (m + 1) => by
      change (conj z) ^ (m + 1) = conj (z ^ (m + 1))
      exact (conj_pow z (m + 1)).symm
  | .negSucc m => by
      change z ^ (m + 1) = conj ((conj z) ^ (m + 1))
      rw [conj_pow, conj_conj]

/-- Every integer unit-circle power of `z ∈ S¹_ℚ` has `normSq = 1`. -/
theorem normSq_unitPow {z : Canonical} (hz : normSq z = 1) : ∀ k : Int, normSq (unitPow z k) = 1
  | .ofNat m => normSq_pow_unit hz m
  | .negSucc m => normSq_pow_unit (by rw [normSq_conj]; exact hz) (m + 1)

/-- Sharp squared Lipschitz bound for natural powers on the unit circle:
`normSq (z^m - w^m) ≤ (m : Rational)² * normSq (z - w)`. -/
theorem normSq_pow_sub_le {z w : Canonical} (hz : normSq z = 1) (hw : normSq w = 1) :
    ∀ m : Nat, normSq (z ^ m - w ^ m) ≤ ((m : Rational) ^ 2) * normSq (z - w)
  | 0 => by
      have h0 : (z ^ 0 : Canonical) - w ^ 0 = 0 := by change (1 : Canonical) - 1 = 0; ring0
      rw [h0, normSq_zero]
      have hR : ((0 : Nat) : Rational) ^ 2 * normSq (z - w) = 0 := by
        change (0 : Rational) ^ 2 * normSq (z - w) = 0; ring0
      rw [hR]
  | 1 => by
      have h1 : (z ^ 1 : Canonical) - w ^ 1 = z - w := by
        change (1 : Canonical) * z - 1 * w = z - w; ring0
      rw [h1]
      have hR : ((1 : Nat) : Rational) ^ 2 * normSq (z - w) = normSq (z - w) := by
        change (1 : Rational) ^ 2 * normSq (z - w) = normSq (z - w); ring0
      rw [hR]
  | m + 2 => by
      let k : Nat := m + 1
      have hkPos : (0 : Rational) < (k : Rational) :=
        Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)
      have hkNe : (k : Rational) ≠ 0 := fun h0 => hkPos.2 (by rw [h0])
      have hSplit : z ^ (k + 1) - w ^ (k + 1) = z * (z ^ k - w ^ k) + (z - w) * w ^ k := by
        change z ^ k * z - w ^ k * w = z * (z ^ k - w ^ k) + (z - w) * w ^ k; ring0
      rw [hSplit]
      have hW := normSq_add_le_parameter (weight := (k : Rational)⁻¹) (inv_pos_direct hkPos)
        (z * (z ^ k - w ^ k)) ((z - w) * w ^ k)
      have hA : normSq (z * (z ^ k - w ^ k)) ≤ (k : Rational) ^ 2 * normSq (z - w) := by
        rw [normSq_mul, hz, one_mul]
        exact normSq_pow_sub_le hz hw k
      have hB : normSq ((z - w) * w ^ k) = normSq (z - w) := by
        rw [normSq_mul, normSq_pow_unit hw k, mul_one]
      have hCoef1Nn : 0 ≤ (k : Rational)⁻¹ + 1 :=
        (add_pos_of_pos_of_nonneg_direct (inv_pos_direct hkPos) (by decide +kernel)).1
      have hStep1 := mul_le_mul_of_nonneg_left_direct hA hCoef1Nn
      have hComb := add_le_add_direct hStep1
        (le_refl (((k : Rational)⁻¹ + 1) / (k : Rational)⁻¹ * normSq ((z - w) * w ^ k)))
      have hAll := hW.trans hComb
      rw [hB] at hAll
      have hCast : ((k + 1 : Nat) : Rational) = (k : Rational) + 1 := by
        change ((k : Rational) + 1) = (k : Rational) + 1; rfl
      have hCoefEq :
          ((k : Rational)⁻¹ + 1) * ((k : Rational) ^ 2 * normSq (z - w)) +
            ((k : Rational)⁻¹ + 1) / (k : Rational)⁻¹ * normSq (z - w) =
          ((k + 1 : Nat) : Rational) ^ 2 * normSq (z - w) := by
        rw [hCast, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hInvInv : ((k : Rational)⁻¹)⁻¹ = (k : Rational) := by
          have hkInvNe : (k : Rational)⁻¹ ≠ 0 := fun h0 => (inv_pos_direct hkPos).2 (by rw [h0])
          apply Rat.Fraction.Field.mul_right_cancel_of_ne hkInvNe
          rw [Rat.Fraction.Field.inv_mul_cancel _ hkInvNe,
            mul_comm (k : Rational), Rat.Fraction.Field.inv_mul_cancel _ hkNe]
        have hInvK : (k : Rational)⁻¹ * (k : Rational) = 1 :=
          Rat.Fraction.Field.inv_mul_cancel _ hkNe
        rw [hInvInv]
        have hre : ((k : Rational)⁻¹ + 1) * ((k : Rational) ^ 2 * normSq (z - w)) =
            (((k : Rational)⁻¹ * (k : Rational)) * (k : Rational) + (k : Rational) ^ 2) *
              normSq (z - w) := by ring0
        have hre2 : ((k : Rational)⁻¹ + 1) * (k : Rational) * normSq (z - w) =
            ((k : Rational)⁻¹ * (k : Rational) + (k : Rational)) * normSq (z - w) := by ring0
        rw [hre, hre2, hInvK]; ring0
      rw [hCoefEq] at hAll
      exact hAll

/-- Sharp squared Lipschitz bound for integer unit-circle powers `unitPow`. -/
theorem normSq_unitPow_sub_le {z w : Canonical} (hz : normSq z = 1) (hw : normSq w = 1)
    (k : Int) : normSq (unitPow z k - unitPow w k) ≤ ((k.natAbs : Rational) ^ 2) * normSq (z - w) := by
  cases k with
  | ofNat m =>
      exact normSq_pow_sub_le hz hw m
  | negSucc m =>
      have hcz : normSq (conj z) = 1 := by rw [normSq_conj]; exact hz
      have hcw : normSq (conj w) = 1 := by rw [normSq_conj]; exact hw
      have hdiff : normSq (conj z - conj w) = normSq (z - w) := by
        have hc : conj z - conj w = conj (z - w) := by
          apply Gaussian.Basic.ext
          · change z.re - w.re = z.re - w.re; rfl
          · change -z.im - (-w.im) = -(z.im - w.im); ring0
        rw [hc, normSq_conj]
      have h := normSq_pow_sub_le hcz hcw (m + 1)
      rw [hdiff] at h
      exact h

/-- Bivariate unit-circle monomial difference bound:
`normSq (z₁^a z₂^b - w₁^a w₂^b) ≤ 2 a² normSq (z₁ - w₁) + 2 b² normSq (z₂ - w₂)`. -/
theorem normSq_bivariate_monomial_sub_le {z₁ z₂ w₁ w₂ : Canonical}
    (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1) (hw₁ : normSq w₁ = 1) (hw₂ : normSq w₂ = 1)
    (a b : Int) :
    normSq (unitPow z₁ a * unitPow z₂ b - unitPow w₁ a * unitPow w₂ b) ≤
      2 * ((a.natAbs : Rational) ^ 2) * normSq (z₁ - w₁) +
      2 * ((b.natAbs : Rational) ^ 2) * normSq (z₂ - w₂) := by
  have hSplit : unitPow z₁ a * unitPow z₂ b - unitPow w₁ a * unitPow w₂ b =
      (unitPow z₁ a - unitPow w₁ a) * unitPow z₂ b +
      unitPow w₁ a * (unitPow z₂ b - unitPow w₂ b) := by ring0
  rw [hSplit]
  have hW := normSq_add_le_parameter (weight := (1 : Rational)) (by decide +kernel)
    ((unitPow z₁ a - unitPow w₁ a) * unitPow z₂ b)
    (unitPow w₁ a * (unitPow z₂ b - unitPow w₂ b))
  have hc1 : (1 : Rational) + 1 = 2 := by decide +kernel
  have hc2 : (2 : Rational) / 1 = 2 := by decide +kernel
  rw [hc1, hc2, normSq_mul, normSq_unitPow hz₂ b, mul_one,
    normSq_mul, normSq_unitPow hw₁ a, one_mul] at hW
  have h1 := mul_le_mul_of_nonneg_left_direct (normSq_unitPow_sub_le hz₁ hw₁ a)
    (by decide +kernel : (0 : Rational) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left_direct (normSq_unitPow_sub_le hz₂ hw₂ b)
    (by decide +kernel : (0 : Rational) ≤ 2)
  have h1' : 2 * normSq (unitPow z₁ a - unitPow w₁ a) ≤
      2 * ((a.natAbs : Rational) ^ 2) * normSq (z₁ - w₁) := by
    have heq : 2 * ((a.natAbs : Rational) ^ 2 * normSq (z₁ - w₁)) =
        2 * ((a.natAbs : Rational) ^ 2) * normSq (z₁ - w₁) := by ring0
    rw [← heq]; exact h1
  have h2' : 2 * normSq (unitPow z₂ b - unitPow w₂ b) ≤
      2 * ((b.natAbs : Rational) ^ 2) * normSq (z₂ - w₂) := by
    have heq : 2 * ((b.natAbs : Rational) ^ 2 * normSq (z₂ - w₂)) =
        2 * ((b.natAbs : Rational) ^ 2) * normSq (z₂ - w₂) := by ring0
    rw [← heq]; exact h2
  exact hW.trans (add_le_add_direct h1' h2')

/-! ## Exact 4-chart Weierstrass cover of `S¹_ℚ × S¹_ℚ` -/

/-- Rational Weierstrass parameterization of the right semicircle (`z.re ≥ 0` for `t ∈ [-1, 1]`):
`t ↦ ((1 - t²) / (1 + t²), 2 t / (1 + t²))`. -/
@[expose] def weierstrassPos (t : Rational) : Canonical :=
  let den := 1 + t * t
  ⟨(1 - t * t) / den, (2 * t) / den⟩

/-- Opposite Weierstrass chart covering the left semicircle (`z.re ≤ 0` for `t ∈ [-1, 1]`):
`weierstrassNeg t = -weierstrassPos t`. -/
@[expose] def weierstrassNeg (t : Rational) : Canonical :=
  -(weierstrassPos t)

/-- Chart-indexed rational point on `S¹_ℚ`: `true ↦ weierstrassPos t`, `false ↦ weierstrassNeg t`. -/
@[expose] def weierstrassPoint (sign : Bool) (t : Rational) : Canonical :=
  if sign then weierstrassPos t else weierstrassNeg t

private theorem one_add_sq_pos (t : Rational) : 0 < 1 + t * t := by
  have hsq : 0 ≤ t * t := by
    have h := sq_nonneg_direct t
    have heq : t ^ 2 = t * t := by ring0
    rw [heq] at h; exact h
  exact add_pos_of_pos_of_nonneg_direct (by decide +kernel) hsq

private theorem one_add_sq_ne_zero (t : Rational) : 1 + t * t ≠ 0 :=
  fun h0 => (one_add_sq_pos t).2 (by rw [h0])

/-- Every Weierstrass point lies strictly on the rational unit circle (`normSq = 1`). -/
theorem normSq_weierstrassPos (t : Rational) : normSq (weierstrassPos t) = 1 := by
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  unfold Canonical.normSq weierstrassPos
  dsimp only
  rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
  have hden := one_add_sq_ne_zero t
  have h1 : (1 - t * t) * (1 + t * t)⁻¹ * ((1 - t * t) * (1 + t * t)⁻¹) +
      2 * t * (1 + t * t)⁻¹ * (2 * t * (1 + t * t)⁻¹) =
      ((1 + t * t)⁻¹ * (1 + t * t)) * ((1 + t * t)⁻¹ * (1 + t * t)) := by ring0
  rw [h1, Rat.Fraction.Field.inv_mul_cancel _ hden]; ring0

/-- Every chart point `weierstrassPoint s t` lies on `S¹_ℚ`. -/
theorem normSq_weierstrassPoint (s : Bool) (t : Rational) : normSq (weierstrassPoint s t) = 1 := by
  cases s with
  | true => exact normSq_weierstrassPos t
  | false =>
      change normSq (-(weierstrassPos t)) = 1
      have h : normSq (-(weierstrassPos t)) = normSq (weierstrassPos t) := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
        unfold Canonical.normSq
        change (-(weierstrassPos t).re) * (-(weierstrassPos t).re) +
            (-(weierstrassPos t).im) * (-(weierstrassPos t).im) = _
        ring0
      rw [h, normSq_weierstrassPos]

/-- Exact sharp Lipschitz bound on each Weierstrass chart (no domain restriction on `t, u`):
`normSq (weierstrassPoint s t - weierstrassPoint s u) ≤ 4 * (t - u)²`. -/
theorem normSq_weierstrassPoint_sub_le (s : Bool) (t u : Rational) :
    normSq (weierstrassPoint s t - weierstrassPoint s u) ≤ 4 * (t - u) ^ 2 := by
  have hPos : normSq (weierstrassPos t - weierstrassPos u) ≤ 4 * (t - u) ^ 2 := by
    let dt := 1 + t * t
    let du := 1 + u * u
    have hdtPos : 0 < dt := one_add_sq_pos t
    have hduPos : 0 < du := one_add_sq_pos u
    have hdtNe : dt ≠ 0 := one_add_sq_ne_zero t
    have hduNe : du ≠ 0 := one_add_sq_ne_zero u
    have hdtGe : (1 : Rational) ≤ dt := by
      dsimp only [dt]
      have hsq : 0 ≤ t * t := by
        have h := sq_nonneg_direct t; rw [show t ^ 2 = t * t by ring0] at h; exact h
      have h := add_le_add_right_direct hsq (1 : Rational)
      have hL : (0 : Rational) + 1 = 1 := by ring0
      have hR : t * t + 1 = 1 + t * t := by ring0
      rw [hL, hR] at h; exact h
    have hduGe : (1 : Rational) ≤ du := by
      dsimp only [du]
      have hsq : 0 ≤ u * u := by
        have h := sq_nonneg_direct u; rw [show u ^ 2 = u * u by ring0] at h; exact h
      have h := add_le_add_right_direct hsq (1 : Rational)
      have hL : (0 : Rational) + 1 = 1 := by ring0
      have hR : u * u + 1 = 1 + u * u := by ring0
      rw [hL, hR] at h; exact h
    have hProdGe : (1 : Rational) ≤ dt * du := by
      have h := mul_le_mul_direct hdtGe hduGe (by decide +kernel) hdtPos.1
      rw [one_mul] at h; exact h
    -- Exact algebraic identity: `dt * du * normSq (pos t - pos u) = 4 * (t - u)²`!
    have hExact : (dt * du) * normSq (weierstrassPos t - weierstrassPos u) = 4 * (t - u) ^ 2 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      unfold Canonical.normSq weierstrassPos
      dsimp only
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      change (dt * du) * (((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) *
            ((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) +
          (2 * t * dt⁻¹ - 2 * u * du⁻¹) * (2 * t * dt⁻¹ - 2 * u * du⁻¹)) = 4 * (t - u) ^ 2
      have hCt : dt⁻¹ * dt = 1 := Rat.Fraction.Field.inv_mul_cancel _ hdtNe
      have hCu : du⁻¹ * du = 1 := Rat.Fraction.Field.inv_mul_cancel _ hduNe
      have hReSub : (dt * du) * ((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) =
          (1 - t * t) * du - (1 - u * u) * dt := by
        have h1 : (dt * du) * ((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) =
            (1 - t * t) * du * (dt⁻¹ * dt) - (1 - u * u) * dt * (du⁻¹ * du) := by ring0
        rw [h1, hCt, hCu]; ring0
      have hImSub : (dt * du) * (2 * t * dt⁻¹ - 2 * u * du⁻¹) = 2 * t * du - 2 * u * dt := by
        have h1 : (dt * du) * (2 * t * dt⁻¹ - 2 * u * du⁻¹) =
            2 * t * du * (dt⁻¹ * dt) - 2 * u * dt * (du⁻¹ * du) := by ring0
        rw [h1, hCt, hCu]; ring0
      have hNumSq : ((1 - t * t) * du - (1 - u * u) * dt) ^ 2 + (2 * t * du - 2 * u * dt) ^ 2 =
          4 * (t - u) ^ 2 * (dt * du) := by
        dsimp only [dt, du]; ring0
      have hMulBoth : (dt * du) * ((dt * du) *
            (((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) *
                ((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) +
              (2 * t * dt⁻¹ - 2 * u * du⁻¹) * (2 * t * dt⁻¹ - 2 * u * du⁻¹))) =
          (dt * du) * (4 * (t - u) ^ 2) := by
        have hFactor : (dt * du) * ((dt * du) *
              (((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) *
                  ((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹) +
                (2 * t * dt⁻¹ - 2 * u * du⁻¹) * (2 * t * dt⁻¹ - 2 * u * du⁻¹))) =
            ((dt * du) * ((1 - t * t) * dt⁻¹ - (1 - u * u) * du⁻¹)) ^ 2 +
            ((dt * du) * (2 * t * dt⁻¹ - 2 * u * du⁻¹)) ^ 2 := by ring0
        rw [hFactor, hReSub, hImSub, hNumSq]; ring0
      have hProdNe : dt * du ≠ 0 := fun h0 => (mul_pos_direct hdtPos hduPos).2 (by rw [h0])
      apply Rat.Fraction.Field.mul_right_cancel_of_ne hProdNe
      rw [mul_comm _ (dt * du), mul_comm (4 * (t - u) ^ 2) (dt * du)]
      exact hMulBoth
    have hLe := mul_le_mul_of_nonneg_right_direct hProdGe
      (normSq_nonneg (weierstrassPos t - weierstrassPos u))
    rw [one_mul, hExact] at hLe
    exact hLe
  cases s with
  | true => exact hPos
  | false =>
      have hNeg : normSq (weierstrassNeg t - weierstrassNeg u) =
          normSq (weierstrassPos t - weierstrassPos u) := by
        have heq : weierstrassNeg t - weierstrassNeg u = -(weierstrassPos t - weierstrassPos u) := by
          unfold weierstrassNeg; ring0
        rw [heq, Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
        unfold Canonical.normSq
        change (-(weierstrassPos t - weierstrassPos u).re) *
              (-(weierstrassPos t - weierstrassPos u).re) +
            (-(weierstrassPos t - weierstrassPos u).im) *
              (-(weierstrassPos t - weierstrassPos u).im) = _
        ring0
      exact hNeg.le.trans hPos

/-- Exact completeness of the 2-chart Weierstrass cover on `[-1, 1]`:
every rational unit-circle point `z` (`normSq z = 1`) is `weierstrassPoint s t`
for some `s : Bool` and `-1 ≤ t ≤ 1`. -/
theorem weierstrass_cover {z : Canonical} (hz : normSq z = 1) :
    ∃ (s : Bool) (t : Rational), (-1 : Rational) ≤ t ∧ t ≤ 1 ∧ weierstrassPoint s t = z := by
  have hXY : z.re * z.re + z.im * z.im = 1 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical] at hz; exact hz
  have hAbsBound : ∀ a b : Rational, a * a + b * b = 1 → 0 ≤ a →
      (-1 : Rational) ≤ b / (1 + a) ∧ b / (1 + a) ≤ 1 ∧
      weierstrassPos (b / (1 + a)) = ⟨a, b⟩ := by
    intro a b hab ha
    have h1aPos : 0 < 1 + a := add_pos_of_pos_of_nonneg_direct (by decide +kernel) ha
    have h1aNe : 1 + a ≠ 0 := fun h0 => h1aPos.2 (by rw [h0])
    have hbSqLe : b * b ≤ (1 + a) * (1 + a) := by
      have hdiff : (1 + a) * (1 + a) - b * b = 2 * a * (1 + a) := by
        have h : (1 + a) * (1 + a) - b * b = (1 - b * b) + 2 * a + a * a := by ring0
        have h1b : 1 - b * b = a * a := by
          have := congrArg (· - b * b) hab
          have hL : a * a + b * b - b * b = a * a := by ring0
          rw [hL] at this; exact this.symm
        rw [h, h1b]; ring0
      have hnn : 0 ≤ 2 * a * (1 + a) :=
        mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) ha) h1aPos.1
      rw [← hdiff] at hnn
      have hadd := add_le_add_right_direct hnn (b * b)
      have hL : (0 : Rational) + b * b = b * b := by ring0
      have hR : (1 + a) * (1 + a) - b * b + b * b = (1 + a) * (1 + a) := by ring0
      rw [hL, hR] at hadd; exact hadd
    have hLo : -(1 + a) ≤ b := by
      cases le_total (-(1 + a)) b with
      | inl h => exact h
      | inr hle =>
          have hneg : 1 + a ≤ -b := by
            have h := neg_le_neg_direct hle
            have hR : -(-(1 + a)) = 1 + a := by ring0
            rw [hR] at h; exact h
          have hsq := mul_le_mul_direct hneg hneg h1aPos.1 (h1aPos.1.trans hneg)
          have hEqR : (-b) * (-b) = b * b := by ring0
          rw [hEqR] at hsq
          have hEq : b * b = (1 + a) * (1 + a) := le_antisymm hbSqLe hsq
          have hfac : (-(1 + a) - b) * (-(1 + a) + b) = 0 := by
            have h : (-(1 + a) - b) * (-(1 + a) + b) = (1 + a) * (1 + a) - b * b := by ring0
            rw [h, hEq]; ring0
          have hsumNeg : -(1 + a) + b < 0 := by
            have hpos := add_pos_of_pos_of_nonneg_direct h1aPos (h1aPos.1.trans hneg)
            have h : 0 < (1 + a) + (-b) := hpos
            have hneg2 : -((1 + a) + (-b)) < 0 := by
              have h1 := add_lt_add_right_direct h (-((1 + a) + (-b)))
              have hL : (0 : Rational) + -((1 + a) + (-b)) = -((1 + a) + (-b)) := by ring0
              have hR : (1 + a) + (-b) + -((1 + a) + (-b)) = 0 := by ring0
              rw [hL, hR] at h1; exact h1
            have heq : -((1 + a) + (-b)) = -(1 + a) + b := by ring0
            rw [heq] at hneg2; exact hneg2
          have hsumNe : -(1 + a) + b ≠ 0 := fun h0 => hsumNeg.2 (by rw [h0])
          have hzero := Rat.Fraction.Field.mul_right_cancel_of_ne hsumNe (hfac.trans (zero_mul _).symm)
          have hbeq : b = -(1 + a) := by
            have h := congrArg (· + b) hzero
            have hL : -(1 + a) - b + b = -(1 + a) := by ring0
            have hR : (0 : Rational) + b = b := by ring0
            rw [hL, hR] at h; exact h.symm
          rw [hbeq]
    have hHi : b ≤ 1 + a := by
      cases le_total b (1 + a) with
      | inl h => exact h
      | inr hle =>
          have hsq := mul_le_mul_direct hle hle h1aPos.1 (h1aPos.1.trans hle)
          have hEq : b * b = (1 + a) * (1 + a) := le_antisymm hbSqLe hsq
          have hfac : (b - (1 + a)) * (b + (1 + a)) = 0 := by
            have h : (b - (1 + a)) * (b + (1 + a)) = b * b - (1 + a) * (1 + a) := by ring0
            rw [h, hEq]; ring0
          have hsumPos : 0 < b + (1 + a) :=
            add_pos_of_pos_of_nonneg_direct (h1aPos.trans_le hle) h1aPos.1
          have hsumNe : b + (1 + a) ≠ 0 := fun h0 => hsumPos.2 (by rw [h0])
          have hzero := Rat.Fraction.Field.mul_right_cancel_of_ne hsumNe (hfac.trans (zero_mul _).symm)
          have hbeq : b = 1 + a := by
            have h := congrArg (· + (1 + a)) hzero
            have hL : b - (1 + a) + (1 + a) = b := by ring0
            have hR : (0 : Rational) + (1 + a) = 1 + a := by ring0
            rw [hL, hR] at h; exact h
          rw [hbeq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h := mul_le_mul_of_nonneg_right_direct hLo (inv_pos_direct h1aPos).1
      have hL : -(1 + a) * (1 + a)⁻¹ = -1 := by
        have hre : -(1 + a) * (1 + a)⁻¹ = -((1 + a)⁻¹ * (1 + a)) := by ring0
        rw [hre, Rat.Fraction.Field.inv_mul_cancel _ h1aNe]
      rw [hL] at h; exact h
    · rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h := mul_le_mul_of_nonneg_right_direct hHi (inv_pos_direct h1aPos).1
      have hR : (1 + a) * (1 + a)⁻¹ = 1 := by
        rw [mul_comm, Rat.Fraction.Field.inv_mul_cancel _ h1aNe]
      rw [hR] at h; exact h
    · unfold weierstrassPos
      dsimp only
      have hInv : (1 + a)⁻¹ * (1 + a) = 1 := Rat.Fraction.Field.inv_mul_cancel _ h1aNe
      have hDenEq : 1 + b / (1 + a) * (b / (1 + a)) = 2 / (1 + a) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        apply Rat.Fraction.Field.mul_right_cancel_of_ne h1aNe
        apply Rat.Fraction.Field.mul_right_cancel_of_ne h1aNe
        have hL : (1 + b * (1 + a)⁻¹ * (b * (1 + a)⁻¹)) * (1 + a) * (1 + a) =
            (1 + a) * (1 + a) + b * b * ((1 + a)⁻¹ * (1 + a)) * ((1 + a)⁻¹ * (1 + a)) := by ring0
        have hR : 2 * (1 + a)⁻¹ * (1 + a) * (1 + a) =
            2 * ((1 + a)⁻¹ * (1 + a)) * (1 + a) := by ring0
        rw [hL, hR, hInv]
        have hsub : (1 + a) * (1 + a) + b * b * 1 * 1 = (1 + a * a + b * b) + 2 * a := by ring0
        rw [hsub, show 1 + a * a + b * b = 1 + (a * a + b * b) by ring0, hab]; ring0
      have hNumRe : 1 - b / (1 + a) * (b / (1 + a)) = (2 * a) / (1 + a) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        apply Rat.Fraction.Field.mul_right_cancel_of_ne h1aNe
        apply Rat.Fraction.Field.mul_right_cancel_of_ne h1aNe
        have hL : (1 - b * (1 + a)⁻¹ * (b * (1 + a)⁻¹)) * (1 + a) * (1 + a) =
            (1 + a) * (1 + a) - b * b * ((1 + a)⁻¹ * (1 + a)) * ((1 + a)⁻¹ * (1 + a)) := by ring0
        have hR : 2 * a * (1 + a)⁻¹ * (1 + a) * (1 + a) =
            2 * a * ((1 + a)⁻¹ * (1 + a)) * (1 + a) := by ring0
        rw [hL, hR, hInv]
        have h1b : 1 - b * b = a * a := by
          have := congrArg (· - b * b) hab
          have h1 : a * a + b * b - b * b = a * a := by ring0
          rw [h1] at this; exact this.symm
        have hsub : (1 + a) * (1 + a) - b * b * 1 * 1 = (1 - b * b) + 2 * a + a * a := by ring0
        rw [hsub, h1b]; ring0
      have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
      have hDenNe : 2 / (1 + a) ≠ 0 := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        intro h0
        have h1 := congrArg (· * (1 + a)) h0
        have hL : 2 * (1 + a)⁻¹ * (1 + a) = 2 * ((1 + a)⁻¹ * (1 + a)) := by ring0
        have hR : (0 : Rational) * (1 + a) = 0 := by ring0
        rw [hL, hR, hInv] at h1
        exact h2Ne (by rw [mul_one] at h1; exact h1)
      apply Gaussian.Basic.ext
      · change (1 - b / (1 + a) * (b / (1 + a))) / (1 + b / (1 + a) * (b / (1 + a))) = a
        rw [hDenEq, hNumRe, Rat.Fraction.Field.div_eq_mul_inv_direct]
        apply Rat.Fraction.Field.mul_right_cancel_of_ne hDenNe
        have hL : 2 * a / (1 + a) * (2 / (1 + a))⁻¹ * (2 / (1 + a)) =
            2 * a / (1 + a) * ((2 / (1 + a))⁻¹ * (2 / (1 + a))) := by ring0
        rw [hL, Rat.Fraction.Field.inv_mul_cancel _ hDenNe,
          Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring0
      · change (2 * (b / (1 + a))) / (1 + b / (1 + a) * (b / (1 + a))) = b
        rw [hDenEq, Rat.Fraction.Field.div_eq_mul_inv_direct]
        apply Rat.Fraction.Field.mul_right_cancel_of_ne hDenNe
        have hL : 2 * (b / (1 + a)) * (2 / (1 + a))⁻¹ * (2 / (1 + a)) =
            2 * (b / (1 + a)) * ((2 / (1 + a))⁻¹ * (2 / (1 + a))) := by ring0
        rw [hL, Rat.Fraction.Field.inv_mul_cancel _ hDenNe,
          Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring0
  cases le_total 0 z.re with
  | inl hge =>
      have ⟨h1, h2, h3⟩ := hAbsBound z.re z.im hXY hge
      exact ⟨true, z.im / (1 + z.re), h1, h2, h3⟩
  | inr hle =>
      have hgeNeg : 0 ≤ -z.re := by
        have h := neg_le_neg_direct hle
        have hL : -(0 : Rational) = 0 := by ring0
        rw [hL] at h; exact h
      have hXYNeg : (-z.re) * (-z.re) + (-z.im) * (-z.im) = 1 := by
        have h : (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im := by ring0
        rw [h]; exact hXY
      have ⟨h1, h2, h3⟩ := hAbsBound (-z.re) (-z.im) hXYNeg hgeNeg
      refine ⟨false, (-z.im) / (1 + -z.re), h1, h2, ?_⟩
      change -(weierstrassPos ((-z.im) / (1 + -z.re))) = z
      rw [h3]
      apply Gaussian.Basic.ext
      · change -(-z.re) = z.re; ring0
      · change -(-z.im) = z.im; ring0

/-! ## Bivariate Hermitian matrix Laurent Bloch symbols -/

set_option genInjectivity false in
/-- One bivariate matrix Laurent term `coeff * z₁^{exp1} z₂^{exp2}`. -/
structure Term (n : Nat) where
  /-- Integer exponent of `z₁`. -/ exp1 : Int
  /-- Integer exponent of `z₂`. -/ exp2 : Int
  /-- Constant `n × n` Gaussian-rational matrix coefficient. -/ coeff : SquareMatrix Canonical n

constructive_injectivity Term

/-- Evaluate a list of bivariate Laurent terms at `(z₁, z₂) ∈ S¹_ℚ × S¹_ℚ`. -/
@[expose] def evalTerms {n : Nat} : List (Term n) → Canonical → Canonical → SquareMatrix Canonical n
  | [], _, _ => Arithmetic.zero
  | t :: rest, z₁, z₂ =>
      Arithmetic.add (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
        (evalTerms rest z₁ z₂)

set_option genInjectivity false in
/-- A bivariate Hermitian Laurent matrix Bloch symbol `H(z₁, z₂)` on `T²_ℚ = S¹_ℚ × S¹_ℚ`. -/
structure Symbol (n : Nat) where
  /-- Finite list of bivariate Laurent matrix terms. -/
  terms : List (Term n)
  /-- Hermiticity of `evalTerms terms z₁ z₂` at every rational torus point `(z₁, z₂)`. -/
  hermitian : ∀ z₁ z₂, normSq z₁ = 1 → normSq z₂ = 1 → IsHermitian (evalTerms terms z₁ z₂)

constructive_injectivity Symbol

/-- Expand a list of `(a, b, M)` hopping pairs into conjugate-symmetric Laurent terms
`M z₁^a z₂^b + M* z₁^{-a} z₂^{-b}`. -/
@[expose] def pairTerms {n : Nat} : List (Int × Int × SquareMatrix Canonical n) → List (Term n)
  | [] => []
  | (a, b, M) :: rest =>
      { exp1 := a, exp2 := b, coeff := M } ::
      { exp1 := -a, exp2 := -b, coeff := adjoint M } :: pairTerms rest

/-- `evalTerms` of conjugate-symmetric `pairTerms` is Hermitian at every `(z₁, z₂)`. -/
theorem evalTerms_pairTerms_isHermitian {n : Nat}
    (pairs : List (Int × Int × SquareMatrix Canonical n)) (z₁ z₂ : Canonical) :
    IsHermitian (evalTerms (pairTerms pairs) z₁ z₂) := by
  induction pairs with
  | nil =>
      intro i j
      unfold pairTerms evalTerms
      rw [Arithmetic.zero_apply, Arithmetic.zero_apply, Gaussian.Basic.conj_zero]
  | cons p rest ih =>
      rcases p with ⟨a, b, M⟩
      intro i j
      unfold pairTerms
      unfold evalTerms
      unfold evalTerms
      rw [Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply,
        Arithmetic.scale_apply, Arithmetic.scale_apply, Arithmetic.scale_apply,
        Arithmetic.scale_apply, adjoint_apply, adjoint_apply, unitPow_neg, unitPow_neg,
        conj_add, conj_add, conj_mul, conj_mul, conj_mul, conj_mul, conj_conj, conj_conj,
        conj_conj, ih i j]
      ring0

/-- Hermiticity of `const + evalTerms (pairTerms pairs) z₁ z₂` when `const` is Hermitian. -/
theorem evalTerms_constAndPairs_isHermitian {n : Nat}
    (const : SquareMatrix Canonical n) (hConst : IsHermitian const)
    (pairs : List (Int × Int × SquareMatrix Canonical n)) (z₁ z₂ : Canonical) :
    IsHermitian (evalTerms ({ exp1 := 0, exp2 := 0, coeff := const } :: pairTerms pairs) z₁ z₂) := by
  intro i j
  unfold evalTerms
  rw [Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.scale_apply, Arithmetic.scale_apply]
  have h1 : unitPow z₁ 0 * unitPow z₂ 0 = 1 := by change (1 : Canonical) * 1 = 1; ring0
  rw [h1, one_mul, one_mul, conj_add, hConst i j, evalTerms_pairTerms_isHermitian pairs z₁ z₂ i j]

/-- Construct a Hermitian bivariate Bloch `Symbol n` directly from a Hermitian constant matrix
`const` and a list of hopping pairs `(a, b, M)` (automatically adding `M* z₁^{-a} z₂^{-b}`). -/
@[expose] def Symbol.ofHermitianPairs {n : Nat}
    (const : SquareMatrix Canonical n) (hConst : IsHermitian const)
    (pairs : List (Int × Int × SquareMatrix Canonical n)) : Symbol n where
  terms := { exp1 := 0, exp2 := 0, coeff := const } :: pairTerms pairs
  hermitian z₁ z₂ _ _ := evalTerms_constAndPairs_isHermitian const hConst pairs z₁ z₂

namespace Symbol

/-- Evaluate a `Symbol` at `(z₁, z₂)`. -/
@[expose] def eval {n : Nat} (H : Symbol n) (z₁ z₂ : Canonical) : SquareMatrix Canonical n :=
  evalTerms H.terms z₁ z₂

/-- Sum of coefficient matrix squared norms across all terms. -/
@[expose] def coeffNormSum {n : Nat} : List (Term n) → Rational
  | [] => 0
  | t :: rest => Norm.matrix t.coeff + coeffNormSum rest

/-- Weighted `z₁`-variation coefficient sum `∑ 2 * a_k² * ‖A_k‖_F²`. -/
@[expose] def lip1Sum {n : Nat} : List (Term n) → Rational
  | [] => 0
  | t :: rest => 2 * ((t.exp1.natAbs : Rational) ^ 2) * Norm.matrix t.coeff + lip1Sum rest

/-- Weighted `z₂`-variation coefficient sum `∑ 2 * b_k² * ‖A_k‖_F²`. -/
@[expose] def lip2Sum {n : Nat} : List (Term n) → Rational
  | [] => 0
  | t :: rest => 2 * ((t.exp2.natAbs : Rational) ^ 2) * Norm.matrix t.coeff + lip2Sum rest

/-- Uniform Frobenius squared-norm bound on `T²_ℚ`: `‖H(z₁, z₂)‖_F² ≤ maxMatrixNormSq H`. -/
@[expose] def maxMatrixNormSq {n : Nat} (H : Symbol n) : Rational :=
  (H.terms.length : Rational) * coeffNormSum H.terms

/-- Uniform squared operator-action upper bound on `T²_ℚ`:
`‖H(z₁, z₂) v‖² ≤ actionUpper H * ‖v‖²`. -/
@[expose] def actionUpper {n : Nat} (H : Symbol n) : Rational :=
  (n : Rational) * H.maxMatrixNormSq

/-- Variation constant in `z₁`: `lip1 H = (terms.length : Rational) * lip1Sum H.terms`. -/
@[expose] def lip1 {n : Nat} (H : Symbol n) : Rational :=
  (H.terms.length : Rational) * lip1Sum H.terms

/-- Variation constant in `z₂`: `lip2 H = (terms.length : Rational) * lip2Sum H.terms`. -/
@[expose] def lip2 {n : Nat} (H : Symbol n) : Rational :=
  (H.terms.length : Rational) * lip2Sum H.terms

end Symbol

/-! ## Frobenius norm bounds for matrix sums and bivariate variation -/

private theorem matrix_norm_zero {n : Nat} :
    Norm.matrix (Arithmetic.zero : SquareMatrix Canonical n) = 0 := by
  unfold Norm.matrix Norm.vector
  have hrow : ∀ i : Fin n,
      sumFin (fun j : Fin n => normSq ((Arithmetic.zero : SquareMatrix Canonical n) i j)) = 0 := by
    intro i
    exact (sumFin_congr fun j => by rw [Arithmetic.zero_apply, normSq_zero]).trans sumFin_zero
  exact (sumFin_congr hrow).trans sumFin_zero

private theorem matrix_norm_scale {n : Nat} (c : Canonical) (A : SquareMatrix Canonical n) :
    Norm.matrix (Arithmetic.scale c A) = normSq c * Norm.matrix A := by
  unfold Norm.matrix Norm.vector
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  rw [Arithmetic.scale_apply, normSq_mul]

private theorem matrix_norm_add_le_param {n : Nat} {w : Rational} (hw : 0 < w)
    (A B : SquareMatrix Canonical n) :
    Norm.matrix (Arithmetic.add A B) ≤
      (w + 1) * Norm.matrix A + ((w + 1) / w) * Norm.matrix B := by
  unfold Norm.matrix Norm.vector
  have hrow : ∀ i : Fin n,
      sumFin (fun j => normSq (Arithmetic.add A B i j)) ≤
        (w + 1) * sumFin (fun j => normSq (A i j)) +
        ((w + 1) / w) * sumFin (fun j => normSq (B i j)) := by
    intro i
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    exact Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le (fun j => by
      rw [Arithmetic.add_apply]
      exact normSq_add_le_parameter w hw (A i j) (B i j))
  have hsum := Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le hrow
  rw [sumFin_add, sumFin_mul_left, sumFin_mul_left] at hsum
  exact hsum

private theorem matrix_norm_pairs_bound {n : Nat} :
    ∀ (P : List (SquareMatrix Canonical n × Rational)),
      (∀ p, p ∈ P → Norm.matrix p.1 ≤ p.2) →
      Norm.matrix (P.foldr (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero) ≤
        (P.length : Rational) * P.foldr (fun p acc => p.2 + acc) 0
  | [], _ => by
      change Norm.matrix (Arithmetic.zero : SquareMatrix Canonical n) ≤
        ((0 : Nat) : Rational) * 0
      rw [matrix_norm_zero]
      have h0 : ((0 : Nat) : Rational) * 0 = 0 := by change (0 : Rational) * 0 = 0; ring0
      rw [h0]
  | [(A, b)], hB => by
      have hA : Arithmetic.add A Arithmetic.zero = A := by
        apply matrix_ext; intro i j; rw [Arithmetic.add_apply, Arithmetic.zero_apply]; ring0
      change Norm.matrix (Arithmetic.add A Arithmetic.zero) ≤ ((1 : Nat) : Rational) * (b + 0)
      rw [hA]
      have h1 : ((1 : Nat) : Rational) * (b + 0) = b := by
        change (1 : Rational) * (b + 0) = b; ring0
      rw [h1]
      exact hB (A, b) (List.Mem.head [])
  | (A, b) :: (A2, b2) :: rest, hB => by
      let tail := (A2, b2) :: rest
      let k : Nat := tail.length
      have hkPos : (0 : Rational) < (k : Rational) :=
        Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos rest.length)
      have hkNe : (k : Rational) ≠ 0 := fun h0 => hkPos.2 (by rw [h0])
      have htailBound :
          Norm.matrix (tail.foldr (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero) ≤
            (k : Rational) * tail.foldr (fun p acc => p.2 + acc) 0 :=
        matrix_norm_pairs_bound tail (fun p hp => hB p (List.Mem.tail (A, b) hp))
      have hHead : Norm.matrix A ≤ b := hB (A, b) (List.Mem.head tail)
      have hW := matrix_norm_add_le_param (w := (k : Rational)) hkPos A
        (tail.foldr (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero)
      have hCoef1Nn : 0 ≤ (k : Rational) + 1 :=
        (add_pos_of_pos_of_nonneg_direct hkPos (by decide +kernel)).1
      have hCoef2Nn : 0 ≤ ((k : Rational) + 1) / (k : Rational) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        exact mul_nonneg_direct hCoef1Nn (inv_pos_direct hkPos).1
      have h1 := mul_le_mul_of_nonneg_left_direct hHead hCoef1Nn
      have h2 := mul_le_mul_of_nonneg_left_direct htailBound hCoef2Nn
      have hComb := hW.trans (add_le_add_direct h1 h2)
      have hCancel : ((k : Rational) + 1) / (k : Rational) *
          ((k : Rational) * tail.foldr (fun p acc => p.2 + acc) 0) =
          ((k : Rational) + 1) * tail.foldr (fun p acc => p.2 + acc) 0 := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hre : ((k : Rational) + 1) * (k : Rational)⁻¹ *
            ((k : Rational) * tail.foldr (fun p acc => p.2 + acc) 0) =
            ((k : Rational) + 1) * ((k : Rational)⁻¹ * (k : Rational)) *
              tail.foldr (fun p acc => p.2 + acc) 0 := by ring0
        rw [hre, Rat.Fraction.Field.inv_mul_cancel _ hkNe]; ring0
      rw [hCancel] at hComb
      have hLenEq : ((((A, b) :: tail).length : Nat) : Rational) = (k : Rational) + 1 := by
        change ((k + 1 : Nat) : Rational) = (k : Rational) + 1; rfl
      change Norm.matrix (Arithmetic.add A
          (tail.foldr (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero)) ≤
        ((((A, b) :: tail).length : Nat) : Rational) * (b + tail.foldr (fun p acc => p.2 + acc) 0)
      rw [hLenEq]
      have hDist : ((k : Rational) + 1) * (b + tail.foldr (fun p acc => p.2 + acc) 0) =
          ((k : Rational) + 1) * b + ((k : Rational) + 1) * tail.foldr (fun p acc => p.2 + acc) 0 := by
        ring0
      rw [hDist]
      exact hComb

private theorem list_length_map {α β : Type} (f : α → β) :
    ∀ L : List α, (L.map f).length = L.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_length_map f rest)

private theorem mem_map_elim {α β : Type} {f : α → β} {y : β} :
    ∀ {L : List α}, y ∈ L.map f → ∃ x, f x = y
  | [], h => by cases h
  | x :: rest, h => by
      cases h with
      | head _ => exact ⟨x, rfl⟩
      | tail _ h' => exact mem_map_elim h'

/-- Uniform Frobenius squared-norm bound for a `Symbol` on `T²_ℚ`. -/
theorem eval_matrix_norm_le {n : Nat} (H : Symbol n) {z₁ z₂ : Canonical}
    (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1) :
    Norm.matrix (H.eval z₁ z₂) ≤ H.maxMatrixNormSq := by
  let P := H.terms.map fun t =>
    (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff, Norm.matrix t.coeff)
  have hFold : H.eval z₁ z₂ = P.foldr (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero := by
    unfold Symbol.eval
    dsimp only [P]
    induction H.terms with
    | nil => rfl
    | cons t rest ih =>
        change Arithmetic.add (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
          (evalTerms rest z₁ z₂) = _
        rw [ih]; rfl
  have hBSum : P.foldr (fun p acc => p.2 + acc) 0 = Symbol.coeffNormSum H.terms := by
    dsimp only [P]
    induction H.terms with
    | nil => rfl
    | cons t rest ih =>
        change Norm.matrix t.coeff + _ = Norm.matrix t.coeff + Symbol.coeffNormSum rest
        rw [ih]
  rw [hFold]
  have hEntry : ∀ p, p ∈ P → Norm.matrix p.1 ≤ p.2 := by
    intro p hp
    rcases mem_map_elim hp with ⟨t, rfl⟩
    dsimp only
    rw [matrix_norm_scale, normSq_mul, normSq_unitPow hz₁, normSq_unitPow hz₂, one_mul, one_mul]
  have hBound := matrix_norm_pairs_bound P hEntry
  have hLenP : P.length = H.terms.length := list_length_map _ H.terms
  rw [hLenP, hBSum] at hBound
  exact hBound

/-- Uniform squared operator-action upper bound for a `Symbol` on `T²_ℚ`. -/
theorem eval_action_upper {n : Nat} (H : Symbol n) {z₁ z₂ : Canonical}
    (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (H.eval z₁ z₂) v) ≤ H.actionUpper * Norm.vector v := by
  have h1 := Norm.matrixVector_le (H.eval z₁ z₂) v
  have h2 := eval_matrix_norm_le H hz₁ hz₂
  have hnNn : (0 : Rational) ≤ (n : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have h3 := mul_le_mul_of_nonneg_left_direct h2 hnNn
  exact h1.trans (mul_le_mul_of_nonneg_right_direct h3 (Norm.vector_nonnegative v))

/-- Sharp bivariate matrix variation bound on `T²_ℚ`:
`Norm.matrix (H(z₁, z₂) - H(w₁, w₂)) ≤ H.lip1 * normSq (z₁ - w₁) + H.lip2 * normSq (z₂ - w₂)`. -/
theorem eval_sub_matrix_norm_le {n : Nat} (H : Symbol n) {z₁ z₂ w₁ w₂ : Canonical}
    (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1) (hw₁ : normSq w₁ = 1) (hw₂ : normSq w₂ = 1) :
    Norm.matrix (Arithmetic.add (H.eval z₁ z₂) (Arithmetic.neg (H.eval w₁ w₂))) ≤
      H.lip1 * normSq (z₁ - w₁) + H.lip2 * normSq (z₂ - w₂) := by
  let P := H.terms.map fun t =>
    (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2 -
      unitPow w₁ t.exp1 * unitPow w₂ t.exp2) t.coeff,
     (2 * ((t.exp1.natAbs : Rational) ^ 2) * normSq (z₁ - w₁) +
      2 * ((t.exp2.natAbs : Rational) ^ 2) * normSq (z₂ - w₂)) * Norm.matrix t.coeff)
  have hDiffFold : Arithmetic.add (H.eval z₁ z₂) (Arithmetic.neg (H.eval w₁ w₂)) =
      P.foldr (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero := by
    unfold Symbol.eval
    dsimp only [P]
    induction H.terms with
    | nil =>
        apply matrix_ext; intro i j
        change (Arithmetic.add Arithmetic.zero (Arithmetic.neg Arithmetic.zero) :
          SquareMatrix Canonical n) i j = (Arithmetic.zero : SquareMatrix Canonical n) i j
        rw [Arithmetic.add_apply, Arithmetic.neg_apply, Arithmetic.zero_apply]; ring0
    | cons t rest ih =>
        apply matrix_ext; intro i j
        change (Arithmetic.add
            (Arithmetic.add (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
              (evalTerms rest z₁ z₂))
            (Arithmetic.neg (Arithmetic.add
              (Arithmetic.scale (unitPow w₁ t.exp1 * unitPow w₂ t.exp2) t.coeff)
              (evalTerms rest w₁ w₂)))) i j =
          (Arithmetic.add
            (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2 -
              unitPow w₁ t.exp1 * unitPow w₂ t.exp2) t.coeff)
            ((rest.map fun t =>
              (Arithmetic.scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2 -
                unitPow w₁ t.exp1 * unitPow w₂ t.exp2) t.coeff,
               (2 * ((t.exp1.natAbs : Rational) ^ 2) * normSq (z₁ - w₁) +
                2 * ((t.exp2.natAbs : Rational) ^ 2) * normSq (z₂ - w₂)) *
                  Norm.matrix t.coeff)).foldr
              (fun p acc => Arithmetic.add p.1 acc) Arithmetic.zero)) i j
        rw [← ih]
        rw [Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.neg_apply,
          Arithmetic.add_apply, Arithmetic.scale_apply, Arithmetic.scale_apply,
          Arithmetic.add_apply, Arithmetic.scale_apply, Arithmetic.add_apply,
          Arithmetic.neg_apply]
        ring0
  have hBSum : P.foldr (fun p acc => p.2 + acc) 0 =
      Symbol.lip1Sum H.terms * normSq (z₁ - w₁) + Symbol.lip2Sum H.terms * normSq (z₂ - w₂) := by
    dsimp only [P]
    induction H.terms with
    | nil =>
        change (0 : Rational) = 0 * normSq (z₁ - w₁) + 0 * normSq (z₂ - w₂); ring0
    | cons t rest ih =>
        change (2 * ((t.exp1.natAbs : Rational) ^ 2) * normSq (z₁ - w₁) +
            2 * ((t.exp2.natAbs : Rational) ^ 2) * normSq (z₂ - w₂)) * Norm.matrix t.coeff + _ =
          (2 * ((t.exp1.natAbs : Rational) ^ 2) * Norm.matrix t.coeff + Symbol.lip1Sum rest) *
              normSq (z₁ - w₁) +
          (2 * ((t.exp2.natAbs : Rational) ^ 2) * Norm.matrix t.coeff + Symbol.lip2Sum rest) *
              normSq (z₂ - w₂)
        rw [ih]; ring0
  rw [hDiffFold]
  have hEntry : ∀ p, p ∈ P → Norm.matrix p.1 ≤ p.2 := by
    intro p hp
    rcases mem_map_elim hp with ⟨t, rfl⟩
    dsimp only
    rw [matrix_norm_scale]
    exact mul_le_mul_of_nonneg_right_direct
      (normSq_bivariate_monomial_sub_le hz₁ hz₂ hw₁ hw₂ _ _)
      (Norm.matrix_nonnegative _)
  have hBound := matrix_norm_pairs_bound P hEntry
  have hLenP : P.length = H.terms.length := list_length_map _ H.terms
  rw [hLenP, hBSum] at hBound
  unfold Symbol.lip1 Symbol.lip2
  have hDist : (H.terms.length : Rational) *
      (Symbol.lip1Sum H.terms * normSq (z₁ - w₁) + Symbol.lip2Sum H.terms * normSq (z₂ - w₂)) =
      (H.terms.length : Rational) * Symbol.lip1Sum H.terms * normSq (z₁ - w₁) +
      (H.terms.length : Rational) * Symbol.lip2Sum H.terms * normSq (z₂ - w₂) := by ring0
  rw [hDist] at hBound
  exact hBound

/-! ## Cellwise rational bulk-gap verifier on the 4-chart Weierstrass cover -/

set_option genInjectivity false in
/-- A rational parameter rectangle `[c1 - h1, c1 + h1] × [c2 - h2, c2 + h2]` in chart `(s1, s2)`. -/
structure ChartCell where
  /-- First circle chart sign (`true` = right semicircle, `false` = left). -/ s1 : Bool
  /-- Second circle chart sign. -/ s2 : Bool
  /-- First chart center `c1`. -/ c1 : Rational
  /-- Second chart center `c2`. -/ c2 : Rational
  /-- Nonnegative half-width `h1`. -/ h1 : Rational
  /-- Nonnegative half-width `h2`. -/ h2 : Rational
  /-- Nonnegativity of `h1`. -/ h1_nonneg : 0 ≤ h1
  /-- Nonnegativity of `h2`. -/ h2_nonneg : 0 ≤ h2

constructive_injectivity ChartCell

namespace ChartCell

/-- Membership of `(t1, t2)` in a `ChartCell`. -/
@[expose] def contains (cell : ChartCell) (t1 t2 : Rational) : Prop :=
  cell.c1 - cell.h1 ≤ t1 ∧ t1 ≤ cell.c1 + cell.h1 ∧
  cell.c2 - cell.h2 ≤ t2 ∧ t2 ≤ cell.c2 + cell.h2

/-- Squared distance from any point in `cell` to its center is bounded by `h²`. -/
theorem sub_center_sq_le {c h t : Rational} (hLo : c - h ≤ t) (hHi : t ≤ c + h) :
    (t - c) ^ 2 ≤ h ^ 2 := by
  have h1 : -h ≤ t - c := by
    have ha := add_le_add_right_direct hLo (-c)
    have hL : c - h + -c = -h := by ring0
    have hR : t + -c = t - c := by ring0
    rw [hL, hR] at ha; exact ha
  have h2 : t - c ≤ h := by
    have ha := add_le_add_right_direct hHi (-c)
    have hL : t + -c = t - c := by ring0
    have hR : c + h + -c = h := by ring0
    rw [hL, hR] at ha; exact ha
  have hDiff : h ^ 2 - (t - c) ^ 2 = (h - (t - c)) * (h + (t - c)) := by ring0
  have hf1 : 0 ≤ h - (t - c) := by
    have ha := add_le_add_right_direct h2 (-(t - c))
    have hL : t - c + -(t - c) = 0 := by ring0
    have hR : h + -(t - c) = h - (t - c) := by ring0
    rw [hL, hR] at ha; exact ha
  have hf2 : 0 ≤ h + (t - c) := by
    have ha := add_le_add_right_direct h1 h
    have hL : -h + h = 0 := by ring0
    have hR : t - c + h = h + (t - c) := by ring0
    rw [hL, hR] at ha; exact ha
  have hnn := mul_nonneg_direct hf1 hf2
  rw [← hDiff] at hnn
  have hadd := add_le_add_right_direct hnn ((t - c) ^ 2)
  have hL : (0 : Rational) + (t - c) ^ 2 = (t - c) ^ 2 := by ring0
  have hR : h ^ 2 - (t - c) ^ 2 + (t - c) ^ 2 = h ^ 2 := by ring0
  rw [hL, hR] at hadd; exact hadd

/-- Subdivide a cell into four quarter subcells. -/
@[expose] def quarter (cell : ChartCell) (dx dy : Bool) : ChartCell where
  s1 := cell.s1
  s2 := cell.s2
  c1 := match dx with | true => cell.c1 + cell.h1 / 2 | false => cell.c1 - cell.h1 / 2
  c2 := match dy with | true => cell.c2 + cell.h2 / 2 | false => cell.c2 - cell.h2 / 2
  h1 := cell.h1 / 2
  h2 := cell.h2 / 2
  h1_nonneg := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact mul_nonneg_direct cell.h1_nonneg (by decide +kernel)
  h2_nonneg := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact mul_nonneg_direct cell.h2_nonneg (by decide +kernel)

/-- Every point of `cell` belongs to one of its four quarter subcells. -/
theorem contains_quarter (cell : ChartCell) {t1 t2 : Rational} (hIn : cell.contains t1 t2) :
    (cell.quarter true true).contains t1 t2 ∨
    (cell.quarter true false).contains t1 t2 ∨
    (cell.quarter false true).contains t1 t2 ∨
    (cell.quarter false false).contains t1 t2 := by
  rcases hIn with ⟨h1L, h1U, h2L, h2U⟩
  have hHalf1 : cell.h1 / 2 + cell.h1 / 2 = cell.h1 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
    have hre : cell.h1 * (2 : Rational)⁻¹ + cell.h1 * (2 : Rational)⁻¹ =
        cell.h1 * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring0
    rw [hre, h2]; ring0
  have hHalf2 : cell.h2 / 2 + cell.h2 / 2 = cell.h2 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
    have hre : cell.h2 * (2 : Rational)⁻¹ + cell.h2 * (2 : Rational)⁻¹ =
        cell.h2 * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring0
    rw [hre, h2]; ring0
  have hsub1 : cell.c1 + cell.h1 / 2 - cell.h1 / 2 = cell.c1 := by ring0
  have hadd1 : cell.c1 + cell.h1 / 2 + cell.h1 / 2 = cell.c1 + cell.h1 := by
    rw [show cell.c1 + cell.h1 / 2 + cell.h1 / 2 = cell.c1 + (cell.h1 / 2 + cell.h1 / 2) by ring0,
      hHalf1]
  have hsub1b : cell.c1 - cell.h1 / 2 - cell.h1 / 2 = cell.c1 - cell.h1 := by
    rw [show cell.c1 - cell.h1 / 2 - cell.h1 / 2 = cell.c1 - (cell.h1 / 2 + cell.h1 / 2) by ring0,
      hHalf1]
  have hadd1b : cell.c1 - cell.h1 / 2 + cell.h1 / 2 = cell.c1 := by ring0
  have hsub2 : cell.c2 + cell.h2 / 2 - cell.h2 / 2 = cell.c2 := by ring0
  have hadd2 : cell.c2 + cell.h2 / 2 + cell.h2 / 2 = cell.c2 + cell.h2 := by
    rw [show cell.c2 + cell.h2 / 2 + cell.h2 / 2 = cell.c2 + (cell.h2 / 2 + cell.h2 / 2) by ring0,
      hHalf2]
  have hsub2b : cell.c2 - cell.h2 / 2 - cell.h2 / 2 = cell.c2 - cell.h2 := by
    rw [show cell.c2 - cell.h2 / 2 - cell.h2 / 2 = cell.c2 - (cell.h2 / 2 + cell.h2 / 2) by ring0,
      hHalf2]
  have hadd2b : cell.c2 - cell.h2 / 2 + cell.h2 / 2 = cell.c2 := by ring0
  cases le_total cell.c1 t1 with
  | inl hc1 =>
      cases le_total cell.c2 t2 with
      | inl hc2 =>
          exact Or.inl ⟨by dsimp only [quarter]; rw [hsub1]; exact hc1,
            by dsimp only [quarter]; rw [hadd1]; exact h1U,
            by dsimp only [quarter]; rw [hsub2]; exact hc2,
            by dsimp only [quarter]; rw [hadd2]; exact h2U⟩
      | inr hc2 =>
          exact Or.inr (Or.inl ⟨by dsimp only [quarter]; rw [hsub1]; exact hc1,
            by dsimp only [quarter]; rw [hadd1]; exact h1U,
            by dsimp only [quarter]; rw [hsub2b]; exact h2L,
            by dsimp only [quarter]; rw [hadd2b]; exact hc2⟩)
  | inr hc1 =>
      cases le_total cell.c2 t2 with
      | inl hc2 =>
          exact Or.inr (Or.inr (Or.inl ⟨by dsimp only [quarter]; rw [hsub1b]; exact h1L,
            by dsimp only [quarter]; rw [hadd1b]; exact hc1,
            by dsimp only [quarter]; rw [hsub2]; exact hc2,
            by dsimp only [quarter]; rw [hadd2]; exact h2U⟩))
      | inr hc2 =>
          exact Or.inr (Or.inr (Or.inr ⟨by dsimp only [quarter]; rw [hsub1b]; exact h1L,
            by dsimp only [quarter]; rw [hadd1b]; exact hc1,
            by dsimp only [quarter]; rw [hsub2b]; exact h2L,
            by dsimp only [quarter]; rw [hadd2b]; exact hc2⟩))

end ChartCell

set_option genInjectivity false in
/-- Outcome of certifying a bulk gap on a single `ChartCell`. -/
inductive CellGapOutcome {n : Nat} (H : Symbol n) (cell : ChartCell) where
  /-- Uniform positive squared action gap certified across every point of `cell`. -/
  | certified (gap : Rational) (gap_pos : 0 < gap)
      (bound : ∀ t1 t2, cell.contains t1 t2 → ∀ v,
        gap * Norm.vector v ≤
          Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
            (weierstrassPoint cell.s2 t2)) v))
  /-- Explicit rational gap-closure witness `(z₁, z₂) ∈ T²_ℚ` with nonzero kernel vector. -/
  | gapClosed (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
      (ker : Data.Vector Canonical n) (hker_ne : ker ≠ vectorOfFn (fun _ => 0))
      (hker_zero : matrixVector (H.eval z₁ z₂) ker = vectorOfFn (fun _ => 0))
  /-- Budget exhausted with unresolved subcells retained. -/
  | inconclusive (unresolved : List ChartCell)

constructive_injectivity CellGapOutcome

/-- Minimum of two rational numbers. -/
@[expose] def minRat (a b : Rational) : Rational := if a ≤ b then a else b

/-- `minRat a b ≤ a`. -/
theorem minRat_le_left (a b : Rational) : minRat a b ≤ a := by
  unfold minRat
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    cases le_total a b with
    | inl h1 => exact False.elim (h h1)
    | inr h2 => exact h2

/-- `minRat a b ≤ b`. -/
theorem minRat_le_right (a b : Rational) : minRat a b ≤ b := by
  unfold minRat
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

/-- `minRat` preserves positivity. -/
theorem minRat_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < minRat a b := by
  unfold minRat
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

/-- Cellwise perturbation gap theorem: if `4 * n * (4 * (lip1 * h1² + lip2 * h2²)) ≤ clear.actionGap`,
then every point in `cell` has squared action gap at least `clear.actionGap / 4`. -/
theorem cell_perturbation_gap {n : Nat} (H : Symbol n) (cell : ChartCell)
    {diag : Diagonalization (H.eval (weierstrassPoint cell.s1 cell.c1)
      (weierstrassPoint cell.s2 cell.c2))}
    (clear : ClearInverse diag)
    (hSmall : 4 * ((n : Rational) *
      (4 * (H.lip1 * cell.h1 ^ 2 + H.lip2 * cell.h2 ^ 2))) ≤ clear.actionGap)
    (t1 t2 : Rational) (hIn : cell.contains t1 t2) (v : Data.Vector Canonical n) :
    (clear.actionGap / 4) * Norm.vector v ≤
      Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
        (weierstrassPoint cell.s2 t2)) v) := by
  let z1 := weierstrassPoint cell.s1 cell.c1
  let z2 := weierstrassPoint cell.s2 cell.c2
  let w1 := weierstrassPoint cell.s1 t1
  let w2 := weierstrassPoint cell.s2 t2
  let err := Arithmetic.add (H.eval z1 z2) (Arithmetic.neg (H.eval w1 w2))
  have hSame : H.eval z1 z2 = SquareMatrix.add (H.eval w1 w2) err := by
    apply matrix_ext
    intro i j
    rw [SquareMatrix.add_apply, Arithmetic.add_apply, Arithmetic.neg_apply]; ring0
  have hLip1Nn : 0 ≤ H.lip1 := by
    have haux : ∀ L : List (Term n), 0 ≤ Symbol.lip1Sum L := by
      intro L
      induction L with
      | nil => exact le_refl 0
      | cons t rest ih =>
          unfold Symbol.lip1Sum
          have h1 := mul_nonneg_direct
            (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
              (sq_nonneg_direct (t.exp1.natAbs : Rational)))
            (Norm.matrix_nonnegative t.coeff)
          have h := add_le_add_direct h1 ih
          rw [zero_add] at h; exact h
    exact mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (haux H.terms)
  have hLip2Nn : 0 ≤ H.lip2 := by
    have haux : ∀ L : List (Term n), 0 ≤ Symbol.lip2Sum L := by
      intro L
      induction L with
      | nil => exact le_refl 0
      | cons t rest ih =>
          unfold Symbol.lip2Sum
          have h1 := mul_nonneg_direct
            (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
              (sq_nonneg_direct (t.exp2.natAbs : Rational)))
            (Norm.matrix_nonnegative t.coeff)
          have h := add_le_add_direct h1 ih
          rw [zero_add] at h; exact h
    exact mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (haux H.terms)
  have hErrLe : Norm.matrix err ≤ 4 * (H.lip1 * cell.h1 ^ 2 + H.lip2 * cell.h2 ^ 2) := by
    have hVar := eval_sub_matrix_norm_le H (normSq_weierstrassPoint cell.s1 cell.c1)
      (normSq_weierstrassPoint cell.s2 cell.c2)
      (normSq_weierstrassPoint cell.s1 t1) (normSq_weierstrassPoint cell.s2 t2)
    have hd1 : normSq (z1 - w1) ≤ 4 * cell.h1 ^ 2 := by
      have h := normSq_weierstrassPoint_sub_le cell.s1 cell.c1 t1
      have hsq : (cell.c1 - t1) ^ 2 = (t1 - cell.c1) ^ 2 := by ring0
      rw [hsq] at h
      exact h.trans (mul_le_mul_of_nonneg_left_direct (ChartCell.sub_center_sq_le hIn.1 hIn.2.1)
        (by decide +kernel))
    have hd2 : normSq (z2 - w2) ≤ 4 * cell.h2 ^ 2 := by
      have h := normSq_weierstrassPoint_sub_le cell.s2 cell.c2 t2
      have hsq : (cell.c2 - t2) ^ 2 = (t2 - cell.c2) ^ 2 := by ring0
      rw [hsq] at h
      exact h.trans (mul_le_mul_of_nonneg_left_direct (ChartCell.sub_center_sq_le hIn.2.2.1 hIn.2.2.2)
        (by decide +kernel))
    have h1 := mul_le_mul_of_nonneg_left_direct hd1 hLip1Nn
    have h2 := mul_le_mul_of_nonneg_left_direct hd2 hLip2Nn
    have hSum := add_le_add_direct h1 h2
    have hFac : H.lip1 * (4 * cell.h1 ^ 2) + H.lip2 * (4 * cell.h2 ^ 2) =
        4 * (H.lip1 * cell.h1 ^ 2 + H.lip2 * cell.h2 ^ 2) := by ring0
    rw [hFac] at hSum
    exact hVar.trans hSum
  have hnNn : (0 : Rational) ≤ (n : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have hSmallErr : 4 * ((n : Rational) * Norm.matrix err) ≤ clear.actionGap :=
    (mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_left_direct hErrLe hnNn)
      (by decide +kernel)).trans hSmall
  exact clear.perturbation_action_lower (H.eval w1 w2) err hSame hSmallErr v

/-- Positivity of `clear.actionGap / 4`. -/
theorem quarter_actionGap_pos {n : Nat} {M : SquareMatrix Canonical n}
    {diag : Diagonalization M} (clear : ClearInverse diag) :
    0 < clear.actionGap / 4 :=
  div_pos_direct clear.actionGap_pos (by decide +kernel)

/-- Combine four quarter-subcell gap bounds into a parent-cell gap bound. -/
theorem combine_quarter_bounds {n : Nat} (H : Symbol n) (cell : ChartCell)
    {g1 g2 g3 g4 : Rational}
    (b1 : ∀ t1 t2, (cell.quarter true true).contains t1 t2 → ∀ v,
      g1 * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
        (weierstrassPoint cell.s2 t2)) v))
    (b2 : ∀ t1 t2, (cell.quarter true false).contains t1 t2 → ∀ v,
      g2 * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
        (weierstrassPoint cell.s2 t2)) v))
    (b3 : ∀ t1 t2, (cell.quarter false true).contains t1 t2 → ∀ v,
      g3 * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
        (weierstrassPoint cell.s2 t2)) v))
    (b4 : ∀ t1 t2, (cell.quarter false false).contains t1 t2 → ∀ v,
      g4 * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
        (weierstrassPoint cell.s2 t2)) v))
    (t1 t2 : Rational) (hIn : cell.contains t1 t2) (v : Data.Vector Canonical n) :
    minRat (minRat g1 g2) (minRat g3 g4) * Norm.vector v ≤
      Norm.vector (matrixVector (H.eval (weierstrassPoint cell.s1 t1)
        (weierstrassPoint cell.s2 t2)) v) := by
  have hv := Norm.vector_nonnegative v
  rcases cell.contains_quarter hIn with h1 | h2 | h3 | h4
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_left _ _).trans (minRat_le_left _ _)) hv).trans (b1 t1 t2 h1 v)
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_left _ _).trans (minRat_le_right _ _)) hv).trans (b2 t1 t2 h2 v)
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_right _ _).trans (minRat_le_left _ _)) hv).trans (b3 t1 t2 h3 v)
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_right _ _).trans (minRat_le_right _ _)) hv).trans (b4 t1 t2 h4 v)

/-- Recursively certify a bulk gap on `cell` up to subdivision depth `fuel`. -/
@[expose] def certifyCell {n : Nat} (H : Symbol n) : Nat → (cell : ChartCell) → CellGapOutcome H cell
  | fuel, cell =>
      let z1 := weierstrassPoint cell.s1 cell.c1
      let z2 := weierstrassPoint cell.s2 cell.c2
      let diag := Diagonalization.build (H.eval z1 z2)
        (H.hermitian z1 z2 (normSq_weierstrassPoint _ _) (normSq_weierstrassPoint _ _))
      match diag.prepareInverse with
      | .singular idx hzero =>
          .gapClosed z1 z2 (normSq_weierstrassPoint _ _) (normSq_weierstrassPoint _ _)
            (diag.coordinateVector idx) (diag.coordinateVector_ne_zero idx)
            (diag.matrix_coordinateVector_zero idx hzero)
      | .invertible clear =>
          let rhs := 4 * ((n : Rational) *
            (4 * (H.lip1 * cell.h1 ^ 2 + H.lip2 * cell.h2 ^ 2)))
          if hSmall : rhs ≤ clear.actionGap then
            .certified (clear.actionGap / 4) (quarter_actionGap_pos clear)
              (cell_perturbation_gap H cell clear hSmall)
          else
            match fuel with
            | 0 => .inconclusive [cell]
            | fuel' + 1 =>
                match certifyCell H fuel' (cell.quarter true true) with
                | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
                | .inconclusive u1 => .inconclusive u1
                | .certified g1 hp1 b1 =>
                    match certifyCell H fuel' (cell.quarter true false) with
                    | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
                    | .inconclusive u2 => .inconclusive u2
                    | .certified g2 hp2 b2 =>
                        match certifyCell H fuel' (cell.quarter false true) with
                        | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
                        | .inconclusive u3 => .inconclusive u3
                        | .certified g3 hp3 b3 =>
                            match certifyCell H fuel' (cell.quarter false false) with
                            | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
                            | .inconclusive u4 => .inconclusive u4
                            | .certified g4 hp4 b4 =>
                                .certified (minRat (minRat g1 g2) (minRat g3 g4))
                                  (minRat_pos (minRat_pos hp1 hp2) (minRat_pos hp3 hp4))
                                  (combine_quarter_bounds H cell b1 b2 b3 b4)

set_option genInjectivity false in
/-- Complete typed outcome of bulk-gap certification on `T²_ℚ = S¹_ℚ × S¹_ℚ`. -/
inductive GapOutcome {n : Nat} (H : Symbol n) where
  /-- Uniform positive squared action gap certified across all of `T²_ℚ`. -/
  | certified (gap : Rational) (gap_pos : 0 < gap)
      (uniform : ∀ z₁ z₂, normSq z₁ = 1 → normSq z₂ = 1 → ∀ v,
        gap * Norm.vector v ≤ Norm.vector (matrixVector (H.eval z₁ z₂) v))
  /-- Explicit rational gap-closure witness `(z₁, z₂) ∈ T²_ℚ` with nonzero kernel vector. -/
  | gapClosed (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
      (ker : Data.Vector Canonical n) (hker_ne : ker ≠ vectorOfFn (fun _ => 0))
      (hker_zero : matrixVector (H.eval z₁ z₂) ker = vectorOfFn (fun _ => 0))
  /-- Finite budget exhausted on the retained unresolved chart cells. -/
  | inconclusive (budget : Nat) (unresolved : List ChartCell) (reason : String)

constructive_injectivity GapOutcome

/-- Unit square `[-1, 1] × [-1, 1]` on chart `(s1, s2)`. -/
@[expose] def unitChartCell (s1 s2 : Bool) : ChartCell where
  s1 := s1
  s2 := s2
  c1 := 0
  c2 := 0
  h1 := 1
  h2 := 1
  h1_nonneg := by decide +kernel
  h2_nonneg := by decide +kernel

/-- Combine four certified unit chart squares into a uniform bulk-gap bound on all of `T²_ℚ`. -/
theorem combine_four_charts {n : Nat} (H : Symbol n) {gTT gTF gFT gFF : Rational}
    (bTT : ∀ t1 t2, (unitChartCell true true).contains t1 t2 → ∀ v,
      gTT * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint true t1)
        (weierstrassPoint true t2)) v))
    (bTF : ∀ t1 t2, (unitChartCell true false).contains t1 t2 → ∀ v,
      gTF * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint true t1)
        (weierstrassPoint false t2)) v))
    (bFT : ∀ t1 t2, (unitChartCell false true).contains t1 t2 → ∀ v,
      gFT * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint false t1)
        (weierstrassPoint true t2)) v))
    (bFF : ∀ t1 t2, (unitChartCell false false).contains t1 t2 → ∀ v,
      gFF * Norm.vector v ≤ Norm.vector (matrixVector (H.eval (weierstrassPoint false t1)
        (weierstrassPoint false t2)) v))
    (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (v : Data.Vector Canonical n) :
    minRat (minRat gTT gTF) (minRat gFT gFF) * Norm.vector v ≤
      Norm.vector (matrixVector (H.eval z₁ z₂) v) := by
  rcases weierstrass_cover hz₁ with ⟨s1, t1, h1L, h1U, heq1⟩
  rcases weierstrass_cover hz₂ with ⟨s2, t2, h2L, h2U, heq2⟩
  rw [← heq1, ← heq2]
  have hv := Norm.vector_nonnegative v
  have hIn : ∀ a b : Bool, (unitChartCell a b).contains t1 t2 := fun _ _ =>
    ⟨by change (0 : Rational) - 1 ≤ t1; rw [show (0 : Rational) - 1 = -1 by decide +kernel]; exact h1L,
     by change t1 ≤ (0 : Rational) + 1; rw [show (0 : Rational) + 1 = 1 by decide +kernel]; exact h1U,
     by change (0 : Rational) - 1 ≤ t2; rw [show (0 : Rational) - 1 = -1 by decide +kernel]; exact h2L,
     by change t2 ≤ (0 : Rational) + 1; rw [show (0 : Rational) + 1 = 1 by decide +kernel]; exact h2U⟩
  cases s1 <;> cases s2
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_right _ _).trans (minRat_le_right _ _)) hv).trans (bFF t1 t2 (hIn false false) v)
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_right _ _).trans (minRat_le_left _ _)) hv).trans (bFT t1 t2 (hIn false true) v)
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_left _ _).trans (minRat_le_right _ _)) hv).trans (bTF t1 t2 (hIn true false) v)
  · exact (mul_le_mul_of_nonneg_right_direct
      ((minRat_le_left _ _).trans (minRat_le_left _ _)) hv).trans (bTT t1 t2 (hIn true true) v)

/-- Finite cellwise rational bulk-gap verifier across the 4-chart Weierstrass cover of `T²_ℚ`. -/
@[expose] def certifyGap {n : Nat} (H : Symbol n) (maxDepth : Nat) : GapOutcome H :=
  match certifyCell H maxDepth (unitChartCell true true) with
  | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
  | .inconclusive u => .inconclusive maxDepth u "chart (true, true) exceeded subdivision budget"
  | .certified gTT hpTT bTT =>
      match certifyCell H maxDepth (unitChartCell true false) with
      | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
      | .inconclusive u => .inconclusive maxDepth u "chart (true, false) exceeded subdivision budget"
      | .certified gTF hpTF bTF =>
          match certifyCell H maxDepth (unitChartCell false true) with
          | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
          | .inconclusive u => .inconclusive maxDepth u "chart (false, true) exceeded subdivision budget"
          | .certified gFT hpFT bFT =>
              match certifyCell H maxDepth (unitChartCell false false) with
              | .gapClosed z1 z2 h1 h2 k hne hz => .gapClosed z1 z2 h1 h2 k hne hz
              | .inconclusive u => .inconclusive maxDepth u "chart (false, false) exceeded subdivision budget"
              | .certified gFF hpFF bFF =>
                  .certified (minRat (minRat gTT gTF) (minRat gFT gFF))
                    (minRat_pos (minRat_pos hpTT hpTF) (minRat_pos hpFT hpFF))
                    (combine_four_charts H bTT bTF bFT bFF)

end

end Purelib.Topology.Chern.BlochSymbol
