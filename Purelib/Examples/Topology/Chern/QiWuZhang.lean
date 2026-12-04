module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Topology.Chern.BlochSymbol
public import Purelib.Topology.Chern.Prepare
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Tactic.Ring

/-!
# Qi–Wu–Zhang 2-band rational Chern insulator

Constructs the bivariate Hermitian Laurent Bloch symbol
`H_m(z₁, z₂) = Im(z₁) σ_x + Im(z₂) σ_y + (m + Re(z₁) + Re(z₂)) σ_z`
on `T²_ℚ = S¹_ℚ × S¹_ℚ`, proves exact uniform bulk gaps `Δ² = 1` for
`m ∈ {3, 1, -1, -3}`, and certifies the four topological phases via
`Prepare.prepare` on the `4 × 4` Gaussian unit-circle mesh `{1, i, -1, -i}²`:
`m = 3 → C = 0`, `m = 1 → C = +1`, `m = -1 → C = -1`, `m = -3 → C = 0`.
-/

namespace Purelib.Examples.Topology.Chern.QiWuZhang

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Gaussian.Basic (Canonical conj ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector vector_nonnegative)
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Arithmetic (scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming add_apply → matAdd_apply, zero_apply → matZero_apply
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.Prepare
open Purelib.Topology.Chern.TorusGrid

public section

/-! ## Pauli matrices and QWZ Bloch symbol -/

/-- Helper constructor for concrete `2 × 2` Gaussian-rational matrices. -/
@[expose] def mat2 (a b c d : Canonical) : SquareMatrix Canonical 2 :=
  matrixOfFn fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

/-- Pauli matrix `σ_x = [[0, 1], [1, 0]]`. -/
@[expose] def sigmaX : SquareMatrix Canonical 2 := mat2 0 1 1 0

/-- Pauli matrix `σ_y = [[0, -i], [i, 0]]`. -/
@[expose] def sigmaY : SquareMatrix Canonical 2 := mat2 0 ⟨0, -1⟩ ⟨0, 1⟩ 0

/-- Pauli matrix `σ_z = [[1, 0], [0, -1]]`. -/
@[expose] def sigmaZ : SquareMatrix Canonical 2 := mat2 1 0 0 (-1)

/-- Constant mass matrix `m σ_z`. -/
@[expose] def massMatrix (m : Rational) : SquareMatrix Canonical 2 :=
  mat2 ⟨m, 0⟩ 0 0 ⟨-m, 0⟩

/-- `m σ_z` is Hermitian for every rational mass `m`. -/
theorem massMatrix_isHermitian (m : Rational) : IsHermitian (massMatrix m) := by
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      change (⟨m, 0⟩ : Canonical) = ⟨m, -(0 : Rational)⟩
      apply ext <;> [rfl; ring0]
  | ⟨0, _⟩, ⟨1, _⟩ =>
      change (0 : Canonical) = conj 0; decide +kernel
  | ⟨1, _⟩, ⟨0, _⟩ =>
      change (0 : Canonical) = conj 0; decide +kernel
  | ⟨1, _⟩, ⟨1, _⟩ =>
      change (⟨-m, 0⟩ : Canonical) = ⟨-m, -(0 : Rational)⟩
      apply ext <;> [rfl; ring0]

/-- Nearest-neighbor `z₁` hopping matrix `(1/2) σ_z - (i/2) σ_x`. -/
@[expose] def hopX : SquareMatrix Canonical 2 :=
  mat2 ⟨1 / 2, 0⟩ ⟨0, -1 / 2⟩ ⟨0, -1 / 2⟩ ⟨-1 / 2, 0⟩

/-- Nearest-neighbor `z₂` hopping matrix `(1/2) σ_z - (i/2) σ_y`. -/
@[expose] def hopY : SquareMatrix Canonical 2 :=
  mat2 ⟨1 / 2, 0⟩ ⟨-1 / 2, 0⟩ ⟨1 / 2, 0⟩ ⟨-1 / 2, 0⟩

/-- Qi–Wu–Zhang 2-band Hermitian Bloch symbol on `S¹_ℚ × S¹_ℚ`:
`H_m(z₁, z₂) = Im(z₁) σ_x + Im(z₂) σ_y + (m + Re(z₁) + Re(z₂)) σ_z`. -/
@[expose] def qwzSymbol (m : Rational) : Symbol 2 :=
  Symbol.ofHermitianPairs (massMatrix m) (massMatrix_isHermitian m)
    [(1, 0, hopX), (0, 1, hopY)]

/-- The rational Bloch vector `(d_x, d_y, d_z)` of the QWZ model at `(z₁, z₂)`. -/
@[expose] def qwzVector (m : Rational) (z₁ z₂ : Canonical) : Rational × Rational × Rational :=
  (z₁.im, z₂.im, m + z₁.re + z₂.re)

private theorem half_add_half (a : Rational) : a * (1 / 2 : Rational) + a * (1 / 2 : Rational) = a := by
  have h : (1 / 2 : Rational) + (1 / 2 : Rational) = 1 := by decide +kernel
  have hr : a * (1 / 2 : Rational) + a * (1 / 2 : Rational) = a * ((1 / 2 : Rational) + 1 / 2) := by
    ring0
  rw [hr, h, mul_one]

private theorem negHalf_add_negHalf (a : Rational) :
    a * (-1 / 2 : Rational) + a * (-1 / 2 : Rational) = -a := by
  have h : (-1 / 2 : Rational) + (-1 / 2 : Rational) = -1 := by decide +kernel
  have hr : a * (-1 / 2 : Rational) + a * (-1 / 2 : Rational) =
      a * ((-1 / 2 : Rational) + (-1 / 2)) := by ring0
  rw [hr, h]; ring0

/-- Exact entrywise evaluation of `qwzSymbol m` at any `(z₁, z₂) ∈ S¹_ℚ × S¹_ℚ`. -/
theorem qwzSymbol_eval_entries (m : Rational) (z₁ z₂ : Canonical) :
    (qwzSymbol m).eval z₁ z₂ 0 0 = ⟨m + z₁.re + z₂.re, 0⟩ ∧
    (qwzSymbol m).eval z₁ z₂ 0 1 = ⟨z₁.im, -z₂.im⟩ ∧
    (qwzSymbol m).eval z₁ z₂ 1 0 = ⟨z₁.im, z₂.im⟩ ∧
    (qwzSymbol m).eval z₁ z₂ 1 1 = ⟨-(m + z₁.re + z₂.re), 0⟩ := by
  have hEntry : ∀ i j : Fin 2, (qwzSymbol m).eval z₁ z₂ i j =
      massMatrix m i j +
      (z₁ * hopX i j + (conj z₁ * adjoint hopX i j +
        (z₂ * hopY i j + conj z₂ * adjoint hopY i j))) := by
    intro i j
    unfold qwzSymbol Symbol.eval Symbol.ofHermitianPairs
    dsimp only [pairTerms, evalTerms]
    rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply,
      scale_apply, scale_apply, scale_apply, scale_apply, scale_apply, matZero_apply]
    change (1 * 1) * massMatrix m i j +
      (((1 * z₁) * 1) * hopX i j +
        (((1 * conj z₁) * 1) * adjoint hopX i j +
        ((1 * (1 * z₂)) * hopY i j +
          ((1 * (1 * conj z₂)) * adjoint hopY i j + 0)))) = _
    ring0
  rcases z₁ with ⟨x1, y1⟩
  rcases z₂ with ⟨x2, y2⟩
  have hNegHalfEq : (-1 / 2 : Rational) = -(1 / 2 : Rational) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEntry 0 0]
    have hM : massMatrix m 0 0 = ⟨m, 0⟩ := rfl
    have hX : hopX 0 0 = ⟨1 / 2, 0⟩ := by decide +kernel
    have hXa : adjoint hopX 0 0 = ⟨1 / 2, 0⟩ := by decide +kernel
    have hY : hopY 0 0 = ⟨1 / 2, 0⟩ := by decide +kernel
    have hYa : adjoint hopY 0 0 = ⟨1 / 2, 0⟩ := by decide +kernel
    rw [hM, hX, hXa, hY, hYa]
    apply ext
    · change m + ((x1 * (1 / 2) - y1 * 0) + ((x1 * (1 / 2) - (-y1) * 0) +
        ((x2 * (1 / 2) - y2 * 0) + (x2 * (1 / 2) - (-y2) * 0)))) = m + x1 + x2
      have hr : m + ((x1 * (1 / 2) - y1 * 0) + ((x1 * (1 / 2) - (-y1) * 0) +
          ((x2 * (1 / 2) - y2 * 0) + (x2 * (1 / 2) - (-y2) * 0)))) =
          m + (x1 * (1 / 2) + x1 * (1 / 2)) + (x2 * (1 / 2) + x2 * (1 / 2)) := by ring0
      rw [hr, half_add_half, half_add_half]
    · change 0 + ((x1 * 0 + y1 * (1 / 2)) + ((x1 * 0 + (-y1) * (1 / 2)) +
        ((x2 * 0 + y2 * (1 / 2)) + (x2 * 0 + (-y2) * (1 / 2))))) = 0
      ring0
  · rw [hEntry 0 1]
    have hM : massMatrix m 0 1 = 0 := rfl
    have hX : hopX 0 1 = ⟨0, -1 / 2⟩ := by decide +kernel
    have hXa : adjoint hopX 0 1 = ⟨0, 1 / 2⟩ := by decide +kernel
    have hY : hopY 0 1 = ⟨-1 / 2, 0⟩ := by decide +kernel
    have hYa : adjoint hopY 0 1 = ⟨1 / 2, 0⟩ := by decide +kernel
    rw [hM, hX, hXa, hY, hYa]
    apply ext
    · change 0 + ((x1 * 0 - y1 * (-1 / 2)) + ((x1 * 0 - (-y1) * (1 / 2)) +
        ((x2 * (-1 / 2) - y2 * 0) + (x2 * (1 / 2) - (-y2) * 0)))) = y1
      rw [hNegHalfEq]
      have hr : 0 + ((x1 * 0 - y1 * -(1 / 2)) + ((x1 * 0 - (-y1) * (1 / 2)) +
          ((x2 * -(1 / 2) - y2 * 0) + (x2 * (1 / 2) - (-y2) * 0)))) =
          y1 * (1 / 2) + y1 * (1 / 2) := by ring0
      rw [hr, half_add_half]
    · change 0 + ((x1 * (-1 / 2) + y1 * 0) + ((x1 * (1 / 2) + (-y1) * 0) +
        ((x2 * 0 + y2 * (-1 / 2)) + (x2 * 0 + (-y2) * (1 / 2))))) = -y2
      rw [hNegHalfEq]
      have hr : 0 + ((x1 * -(1 / 2) + y1 * 0) + ((x1 * (1 / 2) + (-y1) * 0) +
          ((x2 * 0 + y2 * -(1 / 2)) + (x2 * 0 + (-y2) * (1 / 2))))) =
          -(y2 * (1 / 2) + y2 * (1 / 2)) := by ring0
      rw [hr, half_add_half]
  · rw [hEntry 1 0]
    have hM : massMatrix m 1 0 = 0 := rfl
    have hX : hopX 1 0 = ⟨0, -1 / 2⟩ := by decide +kernel
    have hXa : adjoint hopX 1 0 = ⟨0, 1 / 2⟩ := by decide +kernel
    have hY : hopY 1 0 = ⟨1 / 2, 0⟩ := by decide +kernel
    have hYa : adjoint hopY 1 0 = ⟨-1 / 2, 0⟩ := by decide +kernel
    rw [hM, hX, hXa, hY, hYa]
    apply ext
    · change 0 + ((x1 * 0 - y1 * (-1 / 2)) + ((x1 * 0 - (-y1) * (1 / 2)) +
        ((x2 * (1 / 2) - y2 * 0) + (x2 * (-1 / 2) - (-y2) * 0)))) = y1
      rw [hNegHalfEq]
      have hr : 0 + ((x1 * 0 - y1 * -(1 / 2)) + ((x1 * 0 - (-y1) * (1 / 2)) +
          ((x2 * (1 / 2) - y2 * 0) + (x2 * -(1 / 2) - (-y2) * 0)))) =
          y1 * (1 / 2) + y1 * (1 / 2) := by ring0
      rw [hr, half_add_half]
    · change 0 + ((x1 * (-1 / 2) + y1 * 0) + ((x1 * (1 / 2) + (-y1) * 0) +
        ((x2 * 0 + y2 * (1 / 2)) + (x2 * 0 + (-y2) * (-1 / 2))))) = y2
      rw [hNegHalfEq]
      have hr : 0 + ((x1 * -(1 / 2) + y1 * 0) + ((x1 * (1 / 2) + (-y1) * 0) +
          ((x2 * 0 + y2 * (1 / 2)) + (x2 * 0 + (-y2) * -(1 / 2))))) =
          y2 * (1 / 2) + y2 * (1 / 2) := by ring0
      rw [hr, half_add_half]
  · rw [hEntry 1 1]
    have hM : massMatrix m 1 1 = ⟨-m, 0⟩ := rfl
    have hX : hopX 1 1 = ⟨-1 / 2, 0⟩ := by decide +kernel
    have hXa : adjoint hopX 1 1 = ⟨-1 / 2, 0⟩ := by decide +kernel
    have hY : hopY 1 1 = ⟨-1 / 2, 0⟩ := by decide +kernel
    have hYa : adjoint hopY 1 1 = ⟨-1 / 2, 0⟩ := by decide +kernel
    rw [hM, hX, hXa, hY, hYa]
    apply ext
    · change -m + ((x1 * (-1 / 2) - y1 * 0) + ((x1 * (-1 / 2) - (-y1) * 0) +
        ((x2 * (-1 / 2) - y2 * 0) + (x2 * (-1 / 2) - (-y2) * 0)))) = -(m + x1 + x2)
      have hr : -m + ((x1 * (-1 / 2) - y1 * 0) + ((x1 * (-1 / 2) - (-y1) * 0) +
          ((x2 * (-1 / 2) - y2 * 0) + (x2 * (-1 / 2) - (-y2) * 0)))) =
          -m + (x1 * (-1 / 2) + x1 * (-1 / 2)) + (x2 * (-1 / 2) + x2 * (-1 / 2)) := by ring0
      rw [hr, negHalf_add_negHalf, negHalf_add_negHalf]; ring0
    · change 0 + ((x1 * 0 + y1 * (-1 / 2)) + ((x1 * 0 + (-y1) * (-1 / 2)) +
        ((x2 * 0 + y2 * (-1 / 2)) + (x2 * 0 + (-y2) * (-1 / 2))))) = 0
      ring0

/-! ## Exact squared action formula and uniform bulk gaps for `m = 3, 1, -1, -3` -/

private theorem sumFin_two {α : Type} [CommRing α] (f : Fin 2 → α) :
    sumFin f = f 0 + f 1 := by
  rw [sumFin_succ, sumFin_succ]
  have h0 : sumFin (fun j : Fin 0 => f j.succ.succ) = 0 := rfl
  rw [h0, add_zero]; rfl

private theorem vector_two (v : Purelib.Data.Vector Canonical 2) :
    vector v = normSq (v 0) + normSq (v 1) := by
  unfold vector; exact sumFin_two (fun i => normSq (v i))

private theorem pauli_action_sq (dx dy dz : Rational) (v0 v1 : Canonical) :
    normSq (⟨dz, 0⟩ * v0 + ⟨dx, -dy⟩ * v1) + normSq (⟨dx, dy⟩ * v0 + ⟨-dz, 0⟩ * v1) =
      (dx * dx + dy * dy + dz * dz) * (normSq v0 + normSq v1) := by
  rcases v0 with ⟨a, b⟩
  rcases v1 with ⟨c, d⟩
  rw [normSq_eq_canonical, normSq_eq_canonical, normSq_eq_canonical, normSq_eq_canonical]
  unfold Canonical.normSq
  change (((dz * a - 0 * b) + (dx * c - (-dy) * d)) * ((dz * a - 0 * b) + (dx * c - (-dy) * d)) +
      ((dz * b + 0 * a) + (dx * d + (-dy) * c)) * ((dz * b + 0 * a) + (dx * d + (-dy) * c))) +
    (((dx * a - dy * b) + ((-dz) * c - 0 * d)) * ((dx * a - dy * b) + ((-dz) * c - 0 * d)) +
      ((dx * b + dy * a) + ((-dz) * d + 0 * c)) * ((dx * b + dy * a) + ((-dz) * d + 0 * c))) =
    (dx * dx + dy * dy + dz * dz) * ((a * a + b * b) + (c * c + d * d))
  ring0

/-- Exact squared operator action of the QWZ Hamiltonian:
`‖H_m(z₁, z₂) v‖² = (d_x² + d_y² + d_z²) ‖v‖²`. -/
theorem qwz_action_exact (m : Rational) (z₁ z₂ : Canonical) (v : Purelib.Data.Vector Canonical 2) :
    vector (matrixVector ((qwzSymbol m).eval z₁ z₂) v) =
      (z₁.im * z₁.im + z₂.im * z₂.im + (m + z₁.re + z₂.re) * (m + z₁.re + z₂.re)) * vector v := by
  have ⟨h00, h01, h10, h11⟩ := qwzSymbol_eval_entries m z₁ z₂
  rw [vector_two, vector_two]
  have hv0 : matrixVector ((qwzSymbol m).eval z₁ z₂) v 0 =
      ⟨m + z₁.re + z₂.re, 0⟩ * v 0 + ⟨z₁.im, -z₂.im⟩ * v 1 := by
    rw [matrixVector_apply, sumFin_two, h00, h01]
  have hv1 : matrixVector ((qwzSymbol m).eval z₁ z₂) v 1 =
      ⟨z₁.im, z₂.im⟩ * v 0 + ⟨-(m + z₁.re + z₂.re), 0⟩ * v 1 := by
    rw [matrixVector_apply, sumFin_two, h10, h11]
  rw [hv0, hv1]
  exact pauli_action_sq z₁.im z₂.im (m + z₁.re + z₂.re) (v 0) (v 1)

private theorem unit_re_bounds {z : Canonical} (hz : normSq z = 1) :
    0 ≤ 1 + z.re ∧ 0 ≤ 1 - z.re := by
  rw [normSq_eq_canonical] at hz
  unfold Canonical.normSq at hz
  have hSq : z.re * z.re ≤ 1 := by
    have hy : 0 ≤ z.im * z.im := by
      have := sq_nonneg_direct z.im
      have heq : z.im * z.im = z.im ^ 2 := by ring0
      rw [heq]; exact this
    have hadd := add_le_add_right_direct hy (z.re * z.re)
    have hL : (0 : Rational) + z.re * z.re = z.re * z.re := by ring0
    have hR : z.im * z.im + z.re * z.re = z.re * z.re + z.im * z.im := by ring0
    rw [hL, hR, hz] at hadd; exact hadd
  have hProd : 0 ≤ (1 - z.re) * (1 + z.re) := by
    have hdiff : (1 - z.re) * (1 + z.re) = 1 - z.re * z.re := by ring0
    rw [hdiff]
    have h := add_le_add_right_direct hSq (-(z.re * z.re))
    have hL : z.re * z.re + -(z.re * z.re) = 0 := by ring0
    have hR : 1 + -(z.re * z.re) = 1 - z.re * z.re := by ring0
    rw [hL, hR] at h; exact h
  constructor
  · cases le_total 0 (1 + z.re) with
    | inl h => exact h
    | inr hle =>
        have hpos : 0 < 1 - z.re := by
          have hneg : 0 ≤ -(1 + z.re) := by
            have := neg_le_neg_direct hle
            have h0 : -(0 : Rational) = 0 := by ring0
            rw [h0] at this; exact this
          have h2 : (0 : Rational) < 2 := by decide +kernel
          have hs := add_pos_of_pos_of_nonneg_direct h2 hneg
          have heq : 2 + -(1 + z.re) = 1 - z.re := by ring0
          rw [heq] at hs; exact hs
        have hProd' : 0 * (1 - z.re) ≤ (1 + z.re) * (1 - z.re) := by
          rw [zero_mul, mul_comm]; exact hProd
        exact le_of_mul_le_mul_right_direct hProd' hpos
  · cases le_total 0 (1 - z.re) with
    | inl h => exact h
    | inr hle =>
        have hpos : 0 < 1 + z.re := by
          have hneg : 0 ≤ -(1 - z.re) := by
            have := neg_le_neg_direct hle
            have h0 : -(0 : Rational) = 0 := by ring0
            rw [h0] at this; exact this
          have h2 : (0 : Rational) < 2 := by decide +kernel
          have hs := add_pos_of_pos_of_nonneg_direct h2 hneg
          have heq : 2 + -(1 - z.re) = 1 + z.re := by ring0
          rw [heq] at hs; exact hs
        have hProd' : 0 * (1 + z.re) ≤ (1 - z.re) * (1 + z.re) := by
          rw [zero_mul]; exact hProd
        exact le_of_mul_le_mul_right_direct hProd' hpos

private theorem qwz_normSq_algebra (m : Rational) {z₁ z₂ : Canonical}
    (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1) :
    z₁.im * z₁.im + z₂.im * z₂.im + (m + z₁.re + z₂.re) * (m + z₁.re + z₂.re) =
      2 + m * m + 2 * m * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by
  rw [normSq_eq_canonical] at hz₁ hz₂
  unfold Canonical.normSq at hz₁ hz₂
  have hy1 : z₁.im * z₁.im = 1 - z₁.re * z₁.re := by
    have h := congrArg (· - z₁.re * z₁.re) hz₁
    have hL : z₁.re * z₁.re + z₁.im * z₁.im - z₁.re * z₁.re = z₁.im * z₁.im := by ring0
    rw [hL] at h; exact h
  have hy2 : z₂.im * z₂.im = 1 - z₂.re * z₂.re := by
    have h := congrArg (· - z₂.re * z₂.re) hz₂
    have hL : z₂.re * z₂.re + z₂.im * z₂.im - z₂.re * z₂.re = z₂.im * z₂.im := by ring0
    rw [hL] at h; exact h
  rw [hy1, hy2]; ring0

/-- Uniform bulk gap `Δ² = 1` for QWZ at `m = 1`: `‖d‖² = 1 + 2(1 + x₁)(1 + x₂) ≥ 1`. -/
theorem qwz_gap_one (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (v : Purelib.Data.Vector Canonical 2) :
    (1 : Rational) * vector v ≤ vector (matrixVector ((qwzSymbol 1).eval z₁ z₂) v) := by
  rw [qwz_action_exact, qwz_normSq_algebra 1 hz₁ hz₂]
  have h1 := (unit_re_bounds hz₁).1
  have h2 := (unit_re_bounds hz₂).1
  have hGe : (1 : Rational) ≤ 2 + 1 * 1 + 2 * 1 * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by
    have hnn := mul_nonneg_direct (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) h1) h2
    have hadd := add_le_add_right_direct hnn (1 : Rational)
    have hL : (0 : Rational) + 1 = 1 := by ring0
    have hR : 2 * (1 + z₁.re) * (1 + z₂.re) + 1 =
        2 + 1 * 1 + 2 * 1 * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by ring0
    rw [hL, hR] at hadd; exact hadd
  exact mul_le_mul_of_nonneg_right_direct hGe (vector_nonnegative v)

/-- Uniform bulk gap `Δ² = 1` for QWZ at `m = -1`: `‖d‖² = 1 + 2(1 - x₁)(1 - x₂) ≥ 1`. -/
theorem qwz_gap_negOne (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (v : Purelib.Data.Vector Canonical 2) :
    (1 : Rational) * vector v ≤ vector (matrixVector ((qwzSymbol (-1)).eval z₁ z₂) v) := by
  rw [qwz_action_exact, qwz_normSq_algebra (-1) hz₁ hz₂]
  have h1 := (unit_re_bounds hz₁).2
  have h2 := (unit_re_bounds hz₂).2
  have hGe : (1 : Rational) ≤ 2 + (-1) * (-1) + 2 * (-1) * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by
    have hnn := mul_nonneg_direct (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) h1) h2
    have hadd := add_le_add_right_direct hnn (1 : Rational)
    have hL : (0 : Rational) + 1 = 1 := by ring0
    have hR : 2 * (1 - z₁.re) * (1 - z₂.re) + 1 =
        2 + (-1) * (-1) + 2 * (-1) * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by ring0
    rw [hL, hR] at hadd; exact hadd
  exact mul_le_mul_of_nonneg_right_direct hGe (vector_nonnegative v)

/-- Uniform bulk gap `Δ² = 1` for QWZ at `m = 3`:
`‖d‖² = 1 + 2(1 + x₁)(1 + x₂) + 4(1 + x₁) + 4(1 + x₂) ≥ 1`. -/
theorem qwz_gap_three (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (v : Purelib.Data.Vector Canonical 2) :
    (1 : Rational) * vector v ≤ vector (matrixVector ((qwzSymbol 3).eval z₁ z₂) v) := by
  rw [qwz_action_exact, qwz_normSq_algebra 3 hz₁ hz₂]
  have h1 := (unit_re_bounds hz₁).1
  have h2 := (unit_re_bounds hz₂).1
  have hGe : (1 : Rational) ≤ 2 + 3 * 3 + 2 * 3 * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by
    have hnn1 := mul_nonneg_direct (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) h1) h2
    have hnn2 := mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) h1
    have hnn3 := mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) h2
    have hsum1 := add_le_add_direct hnn1 hnn2
    rw [zero_add] at hsum1
    have hsum2 := add_le_add_direct hsum1 hnn3
    rw [zero_add] at hsum2
    have hadd := add_le_add_right_direct hsum2 (1 : Rational)
    have hL : (0 : Rational) + 1 = 1 := by ring0
    have hR : (2 * (1 + z₁.re) * (1 + z₂.re) + 4 * (1 + z₁.re) + 4 * (1 + z₂.re)) + 1 =
        2 + 3 * 3 + 2 * 3 * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by ring0
    rw [hL, hR] at hadd; exact hadd
  exact mul_le_mul_of_nonneg_right_direct hGe (vector_nonnegative v)

/-- Uniform bulk gap `Δ² = 1` for QWZ at `m = -3`:
`‖d‖² = 1 + 2(1 - x₁)(1 - x₂) + 4(1 - x₁) + 4(1 - x₂) ≥ 1`. -/
theorem qwz_gap_negThree (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (v : Purelib.Data.Vector Canonical 2) :
    (1 : Rational) * vector v ≤ vector (matrixVector ((qwzSymbol (-3)).eval z₁ z₂) v) := by
  rw [qwz_action_exact, qwz_normSq_algebra (-3) hz₁ hz₂]
  have h1 := (unit_re_bounds hz₁).2
  have h2 := (unit_re_bounds hz₂).2
  have hGe : (1 : Rational) ≤ 2 + (-3) * (-3) + 2 * (-3) * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by
    have hnn1 := mul_nonneg_direct (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) h1) h2
    have hnn2 := mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) h1
    have hnn3 := mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) h2
    have hsum1 := add_le_add_direct hnn1 hnn2
    rw [zero_add] at hsum1
    have hsum2 := add_le_add_direct hsum1 hnn3
    rw [zero_add] at hsum2
    have hadd := add_le_add_right_direct hsum2 (1 : Rational)
    have hL : (0 : Rational) + 1 = 1 := by ring0
    have hR : (2 * (1 - z₁.re) * (1 - z₂.re) + 4 * (1 - z₁.re) + 4 * (1 - z₂.re)) + 1 =
        2 + (-3) * (-3) + 2 * (-3) * (z₁.re + z₂.re) + 2 * z₁.re * z₂.re := by ring0
    rw [hL, hR] at hadd; exact hadd
  exact mul_le_mul_of_nonneg_right_direct hGe (vector_nonnegative v)

/-! ## `4 × 4` Gaussian unit-circle torus mesh and executable Chern certificates -/

/-- Exact `4 × 4` periodic torus grid. -/
@[expose] def grid4 : Grid := ⟨4, 4, by decide, by decide⟩

/-- The four exact Gaussian unit-circle cardinal points `{1, i, -1, -i}` in counterclockwise order. -/
@[expose] def cardinalPoint (k : Fin 4) : Canonical :=
  match k.val with
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | _ => ⟨0, -1⟩

/-- Every cardinal point lies on `S¹_ℚ`. -/
theorem cardinalPoint_unit : ∀ k : Fin 4, normSq (cardinalPoint k) = 1 := by decide

/-- Exact `4 × 4` rational torus mesh `{1, i, -1, -i}²`. -/
@[expose] def mesh4 : TorusMesh grid4 where
  zX := cardinalPoint
  zY := cardinalPoint
  zX_unit := cardinalPoint_unit
  zY_unit := cardinalPoint_unit

/-- Basis probe `e₁ = [1, 0]^T` (used where `d_z < 0`). -/
@[expose] def probeE1 : Rectangular Canonical 2 1 :=
  Rectangular.ofFn fun i _ => match i.val with | 0 => 1 | _ => 0

/-- Basis probe `e₂ = [0, 1]^T` (used where `0 ≤ d_z`). -/
@[expose] def probeE2 : Rectangular Canonical 2 1 :=
  Rectangular.ofFn fun i _ => match i.val with | 0 => 0 | _ => 1

/-- Hemisphere-adapted rational probe field for QWZ on `mesh4`: `e₂` where `0 ≤ d_z`, `e₁` where `d_z < 0`. -/
@[expose] def qwzProbes (m : Rational) (i j : Fin grid4.nx) : Rectangular Canonical 2 1 :=
  let dz := m + (mesh4.zX i).re + (mesh4.zY j).re
  if (0 : Rational) ≤ dz then probeE2 else probeE1

/-- Executable `Prepare.prepare` outcome for QWZ at `m = 3` (trivial phase, `C = 0`). -/
@[expose] def qwzOutcome3 : PrepareOutcome grid4 2 1 :=
  prepare (qwzSymbol 3) mesh4 (c := 3) (by decide +kernel) (by decide +kernel) qwz_gap_three 0
    (qwzProbes 3)

/-- Executable `Prepare.prepare` outcome for QWZ at `m = 1` (topological phase, `C = +1`). -/
@[expose] def qwzOutcome1 : PrepareOutcome grid4 2 1 :=
  prepare (qwzSymbol 1) mesh4 (c := 1) (by decide +kernel) (by decide +kernel) qwz_gap_one 0
    (qwzProbes 1)

/-- Executable `Prepare.prepare` outcome for QWZ at `m = -1` (inverted topological phase, `C = -1`). -/
@[expose] def qwzOutcomeNeg1 : PrepareOutcome grid4 2 1 :=
  prepare (qwzSymbol (-1)) mesh4 (c := 1) (by decide +kernel) (by decide +kernel) qwz_gap_negOne 0
    (qwzProbes (-1))

/-- Executable `Prepare.prepare` outcome for QWZ at `m = -3` (trivial phase, `C = 0`). -/
@[expose] def qwzOutcomeNeg3 : PrepareOutcome grid4 2 1 :=
  prepare (qwzSymbol (-3)) mesh4 (c := 3) (by decide +kernel) (by decide +kernel) qwz_gap_negThree 0
    (qwzProbes (-3))

/-- Certified `m = 3 → C = 0` theorem. -/
theorem qwz_chern_three :
    (match qwzOutcome3 with | .certified cert => decide (cert.chernNumber = 0) | _ => false) = true := by
  decide +kernel

/-- Certified `m = 1 → C = +1` theorem. -/
theorem qwz_chern_one :
    (match qwzOutcome1 with | .certified cert => decide (cert.chernNumber = 1) | _ => false) = true := by
  decide +kernel

/-- Certified `m = -1 → C = -1` theorem. -/
theorem qwz_chern_negOne :
    (match qwzOutcomeNeg1 with | .certified cert => decide (cert.chernNumber = -1) | _ => false) = true := by
  decide +kernel

/-- Certified `m = -3 → C = 0` theorem. -/
theorem qwz_chern_negThree :
    (match qwzOutcomeNeg3 with | .certified cert => decide (cert.chernNumber = 0) | _ => false) = true := by
  decide +kernel

end

end Purelib.Examples.Topology.Chern.QiWuZhang
