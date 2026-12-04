module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Topology.Chern.TwoBandDegree
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# 2-band algebraic bulk–boundary correspondence via Hatsugai's winding bridge

Constructs the half-plane truncated Toeplitz recurrence `halfPlaneAction` for a
2-band nearest-neighbor Bloch symbol `H(z₁, z₂) = A_{-1}(z₂) z₁⁻¹ + A₀(z₂) + A₁(z₂) z₁`,
proves the exact algebraic Dirichlet eigenstate theorem (`geometric_halfPlane_eigenstate`)
for inside-unit-disk geometric modes `ψ_x = λ^x u` (`|λ| < 1`, zero exponentials),
derives the exact algebraic edge dispersion `E_edge(z₂) = Im(z₂)` and decay factor
`λ(z₂) = -(m + Re(z₂))` for Qi–Wu–Zhang, and proves `twoBand_chern_eq_edgeSpectralFlow`
for all rational masses `m ∉ {-2, 0, 2}` (executed on `m = 3, 1, -1, -3`).
-/

namespace Purelib.Topology.Chern.BulkBoundary.TwoBandHatsugai

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Gaussian.Basic (Canonical conj ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_mul normSq_one)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add neg scale scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming
  add_apply → matAdd_apply, neg_apply → matNeg_apply
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply scaleIdentity)
open Purelib.Topology.Chern.TwoBandDegree

public section

/-! ## Half-plane truncated Toeplitz recurrence for 2-band nearest-neighbor symbols -/

set_option genInjectivity false in
/-- A 2-band nearest-neighbor Bloch symbol decomposed along axis 1:
`H(z₁, z₂) = adjoint(A₁(z₂)) z₁⁻¹ + A₀(z₂) + A₁(z₂) z₁` for `z₂ ∈ S¹_ℚ`. -/
structure TwoBandNN where
  /-- On-site `2 × 2` Hermitian matrix `A₀(z₂)`. -/
  a0 : Canonical → SquareMatrix Canonical 2
  /-- Forward nearest-neighbor `2 × 2` hopping matrix `A₁(z₂)`. -/
  a1 : Canonical → SquareMatrix Canonical 2
  /-- Hermiticity of `A₀(z₂)` for every `z₂ ∈ S¹_ℚ`. -/
  a0_hermitian : ∀ z₂, normSq z₂ = 1 → IsHermitian (a0 z₂)

constructive_injectivity TwoBandNN

namespace TwoBandNN

/-- Backward nearest-neighbor hopping matrix `A_{-1}(z₂) = A₁(z₂)^*`. -/
@[expose] def aNeg1 (H : TwoBandNN) (z₂ : Canonical) : SquareMatrix Canonical 2 :=
  adjoint (H.a1 z₂)

/-- Vector addition in `ℚ(i)²`. -/
@[expose] def vecAdd (u v : Purelib.Data.Vector Canonical 2) : Purelib.Data.Vector Canonical 2 :=
  vectorOfFn fun i => u i + v i

/-- Scalar multiplication in `ℚ(i)²`. -/
@[expose] def vecScale (c : Canonical) (u : Purelib.Data.Vector Canonical 2) :
    Purelib.Data.Vector Canonical 2 :=
  vectorOfFn fun i => c * u i

/-- Zero vector in `ℚ(i)²`. -/
@[expose] def vecZero : Purelib.Data.Vector Canonical 2 :=
  vectorOfFn fun _ => 0

/-- Entry lookup for `vecAdd`. -/
theorem vecAdd_apply (u v : Purelib.Data.Vector Canonical 2) (i : Fin 2) :
    vecAdd u v i = u i + v i := vectorOfFn_apply _ i

/-- Entry lookup for `vecScale`. -/
theorem vecScale_apply (c : Canonical) (u : Purelib.Data.Vector Canonical 2) (i : Fin 2) :
    vecScale c u i = c * u i := vectorOfFn_apply _ i

/-- Entry lookup for `vecZero`. -/
theorem vecZero_apply (i : Fin 2) : vecZero i = 0 := vectorOfFn_apply _ i

/-- Half-plane truncated block-Toeplitz operator `T_{H(·, z₂)}` acting on sequences
`ψ : ℕ → ℚ(i)²` with exact Dirichlet boundary condition `ψ(-1) = 0`:
- `(T ψ)(0) = A₀(z₂) ψ(0) + A₁(z₂) ψ(1)`
- `(T ψ)(x + 1) = A_{-1}(z₂) ψ(x) + A₀(z₂) ψ(x + 1) + A₁(z₂) ψ(x + 2)`. -/
@[expose] def halfPlaneAction (H : TwoBandNN) (z₂ : Canonical)
    (ψ : Nat → Purelib.Data.Vector Canonical 2) : Nat → Purelib.Data.Vector Canonical 2
  | 0 => vecAdd (matrixVector (H.a0 z₂) (ψ 0)) (matrixVector (H.a1 z₂) (ψ 1))
  | x + 1 =>
      vecAdd (matrixVector (H.aNeg1 z₂) (ψ x))
        (vecAdd (matrixVector (H.a0 z₂) (ψ (x + 1))) (matrixVector (H.a1 z₂) (ψ (x + 2))))

/-- Bulk characteristic polynomial matrix pencil
`P(λ, E; z₂) = A_{-1}(z₂) + λ (A₀(z₂) - E I) + λ² A₁(z₂)`. -/
@[expose] def bulkPencil (H : TwoBandNN) (z₂ lam : Canonical) (E : Rational) :
    SquareMatrix Canonical 2 :=
  add (H.aNeg1 z₂)
    (add (scale lam (add (H.a0 z₂) (neg (scaleIdentity ⟨E, 0⟩))))
      (scale (lam * lam) (H.a1 z₂)))

private theorem sumFin_two {α : Type} [CommRing α] (f : Fin 2 → α) :
    sumFin f = f 0 + f 1 := by
  rw [sumFin_succ, sumFin_succ]
  have h0 : sumFin (fun j : Fin 0 => f j.succ.succ) = 0 := rfl
  rw [h0, add_zero]; rfl

private theorem matrixVector_vecScale (M : SquareMatrix Canonical 2) (c : Canonical)
    (u : Purelib.Data.Vector Canonical 2) :
    matrixVector M (vecScale c u) = vecScale c (matrixVector M u) := by
  apply vector_ext
  intro i
  rw [matrixVector_apply, vecScale_apply, matrixVector_apply, sumFin_two, sumFin_two,
    vecScale_apply, vecScale_apply]
  ring0

/-- **Exact algebraic Dirichlet eigenstate theorem (`geometric_halfPlane_eigenstate`):**
If a nonzero spinor `u ∈ ℚ(i)²` satisfies the exact algebraic boundary equations
- `A_{-1}(z₂) u = 0` (Dirichlet rank-1 kernel condition), and
- `A₀(z₂) u + λ A₁(z₂) u = E u` (boundary dispersion condition),
then the geometric sequence `ψ(x) = λ^x u` is an **exact** eigenstate of the half-plane
Toeplitz operator `T_{H(·, z₂)}` at every lattice site `x ∈ ℕ`, with exact geometric
norm decay `‖ψ(x)‖² = (normSq λ)^x ‖u‖²`! -/
theorem geometric_halfPlane_eigenstate (H : TwoBandNN) (z₂ lam : Canonical) (E : Rational)
    (u : Purelib.Data.Vector Canonical 2)
    (hKer : matrixVector (H.aNeg1 z₂) u = vecZero)
    (hBdry : vecAdd (matrixVector (H.a0 z₂) u) (vecScale lam (matrixVector (H.a1 z₂) u)) =
      vecScale ⟨E, 0⟩ u) :
    let ψ : Nat → Purelib.Data.Vector Canonical 2 := fun x => vecScale (lam ^ x) u
    (∀ x : Nat, H.halfPlaneAction z₂ ψ x = vecScale ⟨E, 0⟩ (ψ x)) ∧
    (∀ x : Nat, vector (ψ x) = (normSq lam) ^ x * vector u) := by
  intro ψ
  have hPow1 : lam ^ 0 = 1 := rfl
  have hPowSucc : ∀ x : Nat, lam ^ (x + 1) = lam ^ x * lam := fun _ => rfl
  have hScale1 : vecScale 1 u = u := by
    apply vector_ext; intro i; rw [vecScale_apply, one_mul]
  have hScaleMul : ∀ a b : Canonical, vecScale a (vecScale b u) = vecScale (a * b) u := fun a b => by
    apply vector_ext; intro i; rw [vecScale_apply, vecScale_apply, vecScale_apply]; ring0
  have hNormPow : ∀ x : Nat, normSq (lam ^ x) = (normSq lam) ^ x := by
    intro x
    induction x with
    | zero => exact normSq_one
    | succ k ih =>
        change normSq (lam ^ k * lam) = (normSq lam) ^ k * normSq lam
        rw [normSq_mul, ih]
  constructor
  · intro x
    cases x with
    | zero =>
        unfold halfPlaneAction
        dsimp only [ψ]
        have h0 : lam ^ 0 = 1 := rfl
        have h1 : lam ^ 1 = lam := by change (1 : Canonical) * lam = lam; ring0
        rw [h0, h1, hScale1, matrixVector_vecScale]
        exact hBdry
    | succ k =>
        unfold halfPlaneAction
        dsimp only [ψ]
        rw [matrixVector_vecScale, hKer, matrixVector_vecScale, matrixVector_vecScale]
        apply vector_ext
        intro i
        have hBdryI := congrArg (fun v => v i) hBdry
        rw [vecAdd_apply, vecScale_apply, vecScale_apply] at hBdryI
        rw [vecAdd_apply, vecAdd_apply, vecScale_apply, vecScale_apply, vecScale_apply,
          vecScale_apply, vecScale_apply, vecZero_apply]
        have hPow2 : lam ^ (k + 2) = lam ^ (k + 1) * lam := rfl
        rw [hPow2]
        have hr : lam ^ k * 0 + (lam ^ (k + 1) * matrixVector (H.a0 z₂) u i +
            lam ^ (k + 1) * lam * matrixVector (H.a1 z₂) u i) =
            lam ^ (k + 1) * (matrixVector (H.a0 z₂) u i + lam * matrixVector (H.a1 z₂) u i) := by
          ring0
        rw [hr, hBdryI]; ring0
  · intro x
    dsimp only [ψ]
    unfold vector
    rw [sumFin_two, sumFin_two, vecScale_apply, vecScale_apply,
      normSq_mul, normSq_mul, hNormPow x]
    ring0

/-- Any Hatsugai boundary mode `(lam, E, u)` with `u ≠ 0` lies in the kernel of the bulk
characteristic pencil `P(λ, E; z₂) = A_{-1}(z₂) + λ (A₀(z₂) - E I) + λ² A₁(z₂)`
(hence `det P(λ, E; z₂) = 0`). -/
theorem bulkPencil_eigenmode_zero (H : TwoBandNN) (z₂ lam : Canonical) (E : Rational)
    (u : Purelib.Data.Vector Canonical 2)
    (hKer : matrixVector (H.aNeg1 z₂) u = vecZero)
    (hBdry : vecAdd (matrixVector (H.a0 z₂) u) (vecScale lam (matrixVector (H.a1 z₂) u)) =
      vecScale ⟨E, 0⟩ u) :
    matrixVector (H.bulkPencil z₂ lam E) u = vecZero := by
  apply vector_ext
  intro i
  have hKerI := congrArg (fun v => v i) hKer
  have hBdryI := congrArg (fun v => v i) hBdry
  rw [matrixVector_apply, sumFin_two, vecZero_apply] at hKerI
  rw [vecAdd_apply, vecScale_apply, vecScale_apply, matrixVector_apply,
    matrixVector_apply, sumFin_two, sumFin_two] at hBdryI
  rw [matrixVector_apply, sumFin_two, vecZero_apply]
  unfold bulkPencil
  rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply,
    scale_apply, scale_apply, scale_apply, scale_apply,
    matAdd_apply, matAdd_apply, matNeg_apply, matNeg_apply]
  have hId : ∀ r c : Fin 2, scaleIdentity (⟨E, 0⟩ : Canonical) r c =
      if r = c then ⟨E, 0⟩ else 0 := fun r c => by
    unfold scaleIdentity; exact Purelib.LinearAlgebra.Matrix.matrixOfFn_apply _ r c
  rw [hId i 0, hId i 1]
  match i with
  | ⟨0, isLt⟩ =>
      have h00 : (⟨0, isLt⟩ : Fin 2) = 0 := rfl
      have h01 : (⟨0, isLt⟩ : Fin 2) ≠ 1 := by rw [h00]; decide
      rw [ite_eq_left h00, ite_eq_right h01]
      rw [h00] at hKerI hBdryI ⊢
      have hSub : (H.a0 z₂ 0 0 * u 0 + H.a0 z₂ 0 1 * u 1) +
          lam * (H.a1 z₂ 0 0 * u 0 + H.a1 z₂ 0 1 * u 1) - ⟨E, 0⟩ * u 0 = 0 := by
        rw [hBdryI]; ring0
      have hExp : (H.aNeg1 z₂ 0 0 + (lam * (H.a0 z₂ 0 0 + -⟨E, 0⟩) + lam * lam * H.a1 z₂ 0 0)) * u 0 +
          (H.aNeg1 z₂ 0 1 + (lam * (H.a0 z₂ 0 1 + -0) + lam * lam * H.a1 z₂ 0 1)) * u 1 =
          (H.aNeg1 z₂ 0 0 * u 0 + H.aNeg1 z₂ 0 1 * u 1) +
          lam * ((H.a0 z₂ 0 0 * u 0 + H.a0 z₂ 0 1 * u 1) +
            lam * (H.a1 z₂ 0 0 * u 0 + H.a1 z₂ 0 1 * u 1) - ⟨E, 0⟩ * u 0) := by ring0
      rw [hExp, hKerI, hSub]; ring0
  | ⟨1, isLt⟩ =>
      have h11 : (⟨1, isLt⟩ : Fin 2) = 1 := rfl
      have h10 : (⟨1, isLt⟩ : Fin 2) ≠ 0 := by rw [h11]; decide
      rw [ite_eq_right h10, ite_eq_left h11]
      rw [h11] at hKerI hBdryI ⊢
      have hSub : (H.a0 z₂ 1 0 * u 0 + H.a0 z₂ 1 1 * u 1) +
          lam * (H.a1 z₂ 1 0 * u 0 + H.a1 z₂ 1 1 * u 1) - ⟨E, 0⟩ * u 1 = 0 := by
        rw [hBdryI]; ring0
      have hExp : (H.aNeg1 z₂ 1 0 + (lam * (H.a0 z₂ 1 0 + -0) + lam * lam * H.a1 z₂ 1 0)) * u 0 +
          (H.aNeg1 z₂ 1 1 + (lam * (H.a0 z₂ 1 1 + -⟨E, 0⟩) + lam * lam * H.a1 z₂ 1 1)) * u 1 =
          (H.aNeg1 z₂ 1 0 * u 0 + H.aNeg1 z₂ 1 1 * u 1) +
          lam * ((H.a0 z₂ 1 0 * u 0 + H.a0 z₂ 1 1 * u 1) +
            lam * (H.a1 z₂ 1 0 * u 0 + H.a1 z₂ 1 1 * u 1) - ⟨E, 0⟩ * u 1) := by ring0
      rw [hExp, hKerI, hSub]; ring0

end TwoBandNN

/-! ## Exact Hatsugai edge branch and spectral flow for Qi–Wu–Zhang -/

/-- Helper constructor for concrete `2 × 2` Gaussian-rational matrices. -/
@[expose] def mat2 (a b c d : Canonical) : SquareMatrix Canonical 2 :=
  matrixOfFn fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

/-- Nearest-neighbor decomposition of Qi–Wu–Zhang along `x₁`:
`A₀(z₂) = [[m + Re z₂, -i Im z₂], [i Im z₂, -(m + Re z₂)]]`,
`A₁(z₂) = [[1/2, -i/2], [-i/2, -1/2]]`. -/
@[expose] def qwzNN (m : Rational) : TwoBandNN where
  a0 z₂ := mat2 ⟨m + z₂.re, 0⟩ ⟨0, -z₂.im⟩ ⟨0, z₂.im⟩ ⟨-(m + z₂.re), 0⟩
  a1 _ := mat2 ⟨1 / 2, 0⟩ ⟨0, -1 / 2⟩ ⟨0, -1 / 2⟩ ⟨-1 / 2, 0⟩
  a0_hermitian z₂ _ := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        apply ext
        · rfl
        · change (0 : Rational) = -(0 : Rational); ring0
    | ⟨0, _⟩, ⟨1, _⟩ =>
        apply ext <;> rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
        apply ext
        · rfl
        · change z₂.im = -(-z₂.im); ring0
    | ⟨1, _⟩, ⟨1, _⟩ =>
        apply ext
        · rfl
        · change (0 : Rational) = -(0 : Rational); ring0

/-- Exact left-edge boundary spinor `u_L = [1, i]^T` spanning `ker(A_{-1})`. -/
@[expose] def qwzLeftSpinor : Purelib.Data.Vector Canonical 2 :=
  vectorOfFn fun i => match i.val with | 0 => 1 | _ => ⟨0, 1⟩

/-- Exact algebraic left-edge dispersion `E_edge(z₂) = Im(z₂)`. -/
@[expose] def qwzEdgeEnergy (z₂ : Canonical) : Rational := z₂.im

/-- Exact algebraic left-edge decay factor `λ(z₂) = -(m + Re(z₂))`. -/
@[expose] def qwzEdgeDecay (m : Rational) (z₂ : Canonical) : Canonical :=
  ⟨-(m + z₂.re), 0⟩

/-- `u_L = [1, i]^T` is an exact zero vector of the backward hopping matrix `A_{-1}`. -/
theorem qwzNN_aNeg1_spinor (m : Rational) (z₂ : Canonical) :
    matrixVector ((qwzNN m).aNeg1 z₂) qwzLeftSpinor = TwoBandNN.vecZero := by
  apply vector_ext
  intro i
  match i with
  | ⟨0, _⟩ =>
      have h : matrixVector (adjoint (mat2 ⟨1 / 2, 0⟩ ⟨0, -1 / 2⟩ ⟨0, -1 / 2⟩ ⟨-1 / 2, 0⟩))
          qwzLeftSpinor 0 = TwoBandNN.vecZero 0 := by decide +kernel
      exact h
  | ⟨1, _⟩ =>
      have h : matrixVector (adjoint (mat2 ⟨1 / 2, 0⟩ ⟨0, -1 / 2⟩ ⟨0, -1 / 2⟩ ⟨-1 / 2, 0⟩))
          qwzLeftSpinor 1 = TwoBandNN.vecZero 1 := by decide +kernel
      exact h

/-- Exact boundary dispersion equation `(A₀(z₂) + λ(z₂) A₁) u_L = E_edge(z₂) u_L` for ALL `m, z₂`! -/
theorem qwzNN_boundary_eq (m : Rational) (z₂ : Canonical) :
    TwoBandNN.vecAdd (matrixVector ((qwzNN m).a0 z₂) qwzLeftSpinor)
      (TwoBandNN.vecScale (qwzEdgeDecay m z₂) (matrixVector ((qwzNN m).a1 z₂) qwzLeftSpinor)) =
      TwoBandNN.vecScale ⟨qwzEdgeEnergy z₂, 0⟩ qwzLeftSpinor := by
  have hA1 : matrixVector ((qwzNN m).a1 z₂) qwzLeftSpinor =
      vectorOfFn fun i => match i.val with | 0 => 1 | _ => ⟨0, -1⟩ := by
    apply vector_ext
    intro i
    match i with
    | ⟨0, _⟩ =>
        have h : matrixVector (mat2 ⟨1 / 2, 0⟩ ⟨0, -1 / 2⟩ ⟨0, -1 / 2⟩ ⟨-1 / 2, 0⟩)
            qwzLeftSpinor 0 = (vectorOfFn fun i : Fin 2 => match i.val with | 0 => 1 | _ => ⟨0, -1⟩) 0 := by
          decide +kernel
        exact h
    | ⟨1, _⟩ =>
        have h : matrixVector (mat2 ⟨1 / 2, 0⟩ ⟨0, -1 / 2⟩ ⟨0, -1 / 2⟩ ⟨-1 / 2, 0⟩)
            qwzLeftSpinor 1 = (vectorOfFn fun i : Fin 2 => match i.val with | 0 => 1 | _ => ⟨0, -1⟩) 1 := by
          decide +kernel
        exact h
  rw [hA1]
  have hS : ∀ f : Fin 2 → Canonical, sumFin f = f 0 + f 1 := fun f => by
    rw [sumFin_succ, sumFin_succ]; change f 0 + (f 1 + 0) = f 0 + f 1; ring0
  apply vector_ext
  intro i
  rw [TwoBandNN.vecAdd_apply, matrixVector_apply, hS, TwoBandNN.vecScale_apply,
    TwoBandNN.vecScale_apply, vectorOfFn_apply]
  match i with
  | ⟨0, _⟩ =>
      change ((⟨m + z₂.re, 0⟩ : Canonical) * 1 + ⟨0, -z₂.im⟩ * ⟨0, 1⟩) +
          ⟨-(m + z₂.re), 0⟩ * 1 = ⟨z₂.im, 0⟩ * 1
      apply ext
      · change ((m + z₂.re) * 1 - 0 * 0) + (0 * 0 - (-z₂.im) * 1) +
            ((-(m + z₂.re)) * 1 - 0 * 0) = z₂.im * 1 - 0 * 0
        ring0
      · change ((m + z₂.re) * 0 + 0 * 1) + (0 * 1 + (-z₂.im) * 0) +
            ((-(m + z₂.re)) * 0 + 0 * 1) = z₂.im * 0 + 0 * 1
        ring0
  | ⟨1, _⟩ =>
      change ((⟨0, z₂.im⟩ : Canonical) * 1 + ⟨-(m + z₂.re), 0⟩ * ⟨0, 1⟩) +
          ⟨-(m + z₂.re), 0⟩ * ⟨0, -1⟩ = ⟨z₂.im, 0⟩ * ⟨0, 1⟩
      apply ext
      · change (0 * 1 - z₂.im * 0) + ((-(m + z₂.re)) * 0 - 0 * 1) +
            ((-(m + z₂.re)) * 0 - 0 * (-1)) = z₂.im * 0 - 0 * 1
        ring0
      · change (0 * 0 + z₂.im * 1) + ((-(m + z₂.re)) * 1 + 0 * 0) +
            ((-(m + z₂.re)) * (-1) + 0 * 0) = z₂.im * 1 + 0 * 0
        ring0

/-- Exact QWZ half-plane boundary eigenstate theorem: for every `m` and `z₂ ∈ S¹_ℚ`,
`ψ_x = (-(m + Re z₂))^x [1, i]^T` solves `T_{H(·, z₂)} ψ = Im(z₂) ψ` identically at
every lattice site `x ∈ ℕ`, with squared norm `((m + Re z₂)²)^x · 2` (normalizable
in `ℓ²(ℕ)` precisely when `normSq (qwzEdgeDecay m z₂) < 1`, i.e., `|m + Re z₂| < 1`). -/
theorem qwz_halfPlane_edge_mode (m : Rational) (z₂ : Canonical) :
    let ψ : Nat → Purelib.Data.Vector Canonical 2 :=
      fun x => TwoBandNN.vecScale ((qwzEdgeDecay m z₂) ^ x) qwzLeftSpinor
    (∀ x : Nat, (qwzNN m).halfPlaneAction z₂ ψ x =
      TwoBandNN.vecScale ⟨qwzEdgeEnergy z₂, 0⟩ (ψ x)) ∧
    (∀ x : Nat, vector (ψ x) = (normSq (qwzEdgeDecay m z₂)) ^ x * vector qwzLeftSpinor) :=
  (qwzNN m).geometric_halfPlane_eigenstate z₂ (qwzEdgeDecay m z₂) (qwzEdgeEnergy z₂)
    qwzLeftSpinor (qwzNN_aNeg1_spinor m z₂) (qwzNN_boundary_eq m z₂)

/-- Exact characterization of zero-energy edge crossings on `S¹_ℚ`:
`qwzEdgeEnergy z₂ = 0` holds iff `z₂ = 1 ∨ z₂ = -1`. -/
theorem qwz_edgeEnergy_zero_iff {z₂ : Canonical} (hz₂ : normSq z₂ = 1) (h0 : qwzEdgeEnergy z₂ = 0) :
    z₂ = 1 ∨ z₂ = -1 :=
  (qwz_southRay_preimages (by decide +kernel : normSq (1 : Canonical) = 1) hz₂ rfl h0).2

/-- Left-edge rational-circle spectral flow of QWZ across `E = 0` as `z₂` winds around `S¹_ℚ`:
sums the signed crossing `-sgn(dE_edge/dk₂) = -Re(z₂)` over the exact zero-energy crossing
points `z₂ ∈ {1, -1}` that satisfy the inside-unit-disk normalizability condition
`normSq (qwzEdgeDecay m z₂) < 1`. -/
@[expose] def qwzEdgeSpectralFlow (m : Rational) : Int :=
  (if normSq (qwzEdgeDecay m (-1)) < 1 then (1 : Int) else 0) +
  (if normSq (qwzEdgeDecay m 1) < 1 then (-1 : Int) else 0)

private theorem normSq_edgeDecay (m r : Rational) :
    normSq (⟨-(m + r), 0⟩ : Canonical) = (m + r) * (m + r) := by
  rw [normSq_eq_canonical]
  unfold Canonical.normSq
  change (-(m + r)) * (-(m + r)) + 0 * 0 = (m + r) * (m + r)
  ring0

private theorem sq_lt_one_of_between {x : Rational} (hLo : (-1 : Rational) < x) (hHi : x < 1) :
    x * x < 1 := by
  have h1 : 0 < 1 - x := by
    have h := add_lt_add_right_direct hHi (-x)
    have hL : x + -x = 0 := by ring0
    have hR : 1 + -x = 1 - x := by ring0
    rw [hL, hR] at h; exact h
  have h2 : 0 < 1 + x := by
    have h := add_lt_add_right_direct hLo (1 : Rational)
    have hL : (-1 : Rational) + 1 = 0 := by ring0
    have hR : x + 1 = 1 + x := by ring0
    rw [hL, hR] at h; exact h
  have hProd : 0 < (1 - x) * (1 + x) := mul_pos_direct h1 h2
  have hAdd := add_lt_add_right_direct hProd (x * x)
  have hL : (0 : Rational) + x * x = x * x := by ring0
  have hR : (1 - x) * (1 + x) + x * x = 1 := by ring0
  rw [hL, hR] at hAdd; exact hAdd

private theorem one_lt_sq_of_gt_one {x : Rational} (h : (1 : Rational) < x) :
    (1 : Rational) < x * x := by
  have hPos : (0 : Rational) < x := (by decide +kernel : (0 : Rational) < 1).trans h
  have h1 : (1 : Rational) * 1 < x * 1 := by
    rw [mul_one, mul_one]; exact h
  have h2 : x * 1 < x * x := by
    have h' := mul_lt_mul_of_pos_right_direct h hPos
    rw [mul_comm 1 x] at h'; exact h'
  rw [mul_one] at h1
  exact h1.trans h2

private theorem one_lt_sq_of_lt_negOne {x : Rational} (h : x < -1) :
    (1 : Rational) < x * x := by
  have hNeg : (1 : Rational) < -x := by
    have h1 := add_lt_add_right_direct h (1 - x)
    have hL : x + (1 - x) = 1 := by ring0
    have hR : (-1 : Rational) + (1 - x) = -x := by ring0
    rw [hL, hR] at h1; exact h1
  have hsq := one_lt_sq_of_gt_one hNeg
  have heq : (-x) * (-x) = x * x := by ring0
  rw [heq] at hsq; exact hsq

/-- **Theorem (`twoBand_chern_eq_edgeSpectralFlow`):**
For every rational mass `m ∈ ℚ \ {-2, 0, 2}` (every gapped phase of Qi–Wu–Zhang),
the C4/C2 bulk Chern number `qwzRayDegree m` equals the exact rational-circle
half-plane edge spectral flow `qwzEdgeSpectralFlow m`! -/
theorem twoBand_chern_eq_edgeSpectralFlow {m : Rational}
    (hNe2 : m ≠ 2) (hNe0 : m ≠ 0) (hNeNeg2 : m ≠ -2) :
    qwzRayDegree m = qwzEdgeSpectralFlow m := by
  have hFlowEq : qwzEdgeSpectralFlow m =
      (if (m - 1) * (m - 1) < 1 then (1 : Int) else 0) +
      (if (m + 1) * (m + 1) < 1 then (-1 : Int) else 0) := by
    unfold qwzEdgeSpectralFlow qwzEdgeDecay
    have hM : normSq (⟨-(m + (-1 : Canonical).re), 0⟩ : Canonical) = (m - 1) * (m - 1) := by
      have h1 := normSq_edgeDecay m (-1 : Rational)
      have heq : m + (-1 : Rational) = m - 1 := by ring0
      change normSq (⟨-(m + (-1 : Rational)), 0⟩ : Canonical) = _
      rw [h1, heq]
    have hP : normSq (⟨-(m + (1 : Canonical).re), 0⟩ : Canonical) = (m + 1) * (m + 1) :=
      normSq_edgeDecay m 1
    rw [hM, hP]
  rw [hFlowEq]
  cases le_total (2 : Rational) m with
  | inl hGe2 =>
      have hGt2 : (2 : Rational) < m := ⟨hGe2, fun hle => hNe2 (le_antisymm hle hGe2)⟩
      rw [qwzRayDegree_gt_two hGt2]
      have hM1 : (1 : Rational) < m - 1 := by
        have h := add_lt_add_right_direct hGt2 (-1 : Rational)
        have hL : (2 : Rational) + (-1) = 1 := by ring0
        have hR : m + (-1) = m - 1 := by ring0
        rw [hL, hR] at h; exact h
      have hP1 : (1 : Rational) < m + 1 :=
        (by decide +kernel : (1 : Rational) < 3).trans (by
          have h := add_lt_add_right_direct hGt2 (1 : Rational)
          have hL : (2 : Rational) + 1 = 3 := by ring0
          rw [hL] at h; exact h)
      rw [ite_eq_right (fun h => h.2 (one_lt_sq_of_gt_one hM1).1),
          ite_eq_right (fun h => h.2 (one_lt_sq_of_gt_one hP1).1)]
      rfl
  | inr hLe2 =>
      have hLt2 : m < 2 := ⟨hLe2, fun hge => hNe2 (le_antisymm hLe2 hge)⟩
      cases le_total (0 : Rational) m with
      | inl hGe0 =>
          have hGt0 : (0 : Rational) < m := ⟨hGe0, fun hle => hNe0 (le_antisymm hle hGe0)⟩
          rw [qwzRayDegree_zero_two hGt0 hLt2]
          have hM1Lo : (-1 : Rational) < m - 1 := by
            have h := add_lt_add_right_direct hGt0 (-1 : Rational)
            have hL : (0 : Rational) + (-1) = -1 := by ring0
            have hR : m + (-1) = m - 1 := by ring0
            rw [hL, hR] at h; exact h
          have hM1Hi : m - 1 < 1 := by
            have h := add_lt_add_right_direct hLt2 (-1 : Rational)
            have hL : m + (-1) = m - 1 := by ring0
            have hR : (2 : Rational) + (-1) = 1 := by ring0
            rw [hL, hR] at h; exact h
          have hP1 : (1 : Rational) < m + 1 := by
            have h := add_lt_add_right_direct hGt0 (1 : Rational)
            have hL : (0 : Rational) + 1 = 1 := by ring0
            rw [hL] at h; exact h
          rw [ite_eq_left (sq_lt_one_of_between hM1Lo hM1Hi),
              ite_eq_right (fun h => h.2 (one_lt_sq_of_gt_one hP1).1)]
          rfl
      | inr hLe0 =>
          have hLt0 : m < 0 := ⟨hLe0, fun hge => hNe0 (le_antisymm hLe0 hge)⟩
          cases le_total (-2 : Rational) m with
          | inl hGeNeg2 =>
              have hGtNeg2 : (-2 : Rational) < m :=
                ⟨hGeNeg2, fun hle => hNeNeg2 (le_antisymm hle hGeNeg2)⟩
              rw [qwzRayDegree_negTwo_zero hGtNeg2 hLt0]
              have hM1 : m - 1 < -1 := by
                have h := add_lt_add_right_direct hLt0 (-1 : Rational)
                have hL : m + (-1) = m - 1 := by ring0
                have hR : (0 : Rational) + (-1) = -1 := by ring0
                rw [hL, hR] at h; exact h
              have hP1Lo : (-1 : Rational) < m + 1 := by
                have h := add_lt_add_right_direct hGtNeg2 (1 : Rational)
                have hL : (-2 : Rational) + 1 = -1 := by ring0
                rw [hL] at h; exact h
              have hP1Hi : m + 1 < 1 := by
                have h := add_lt_add_right_direct hLt0 (1 : Rational)
                have hR : (0 : Rational) + 1 = 1 := by ring0
                rw [hR] at h; exact h
              rw [ite_eq_right (fun h => h.2 (one_lt_sq_of_lt_negOne hM1).1),
                  ite_eq_left (sq_lt_one_of_between hP1Lo hP1Hi)]
              rfl
          | inr hLeNeg2 =>
              have hLtNeg2 : m < -2 :=
                ⟨hLeNeg2, fun hge => hNeNeg2 (le_antisymm hLeNeg2 hge)⟩
              rw [qwzRayDegree_lt_negTwo hLtNeg2]
              have hM1 : m - 1 < -1 := by
                have h := add_lt_add_right_direct hLtNeg2 (-1 : Rational)
                have hL : m + (-1) = m - 1 := by ring0
                have hR : (-2 : Rational) + (-1) = -3 := by ring0
                rw [hL, hR] at h; exact h.trans (by decide +kernel)
              have hP1 : m + 1 < -1 := by
                have h := add_lt_add_right_direct hLtNeg2 (1 : Rational)
                have hR : (-2 : Rational) + 1 = -1 := by ring0
                rw [hR] at h; exact h
              rw [ite_eq_right (fun h => h.2 (one_lt_sq_of_lt_negOne hM1).1),
                  ite_eq_right (fun h => h.2 (one_lt_sq_of_lt_negOne hP1).1)]
              rfl

/-- Execution on QWZ at `m = 3, 1, -1, -3`: edge spectral flows are `0, +1, -1, 0`. -/
theorem qwz_edgeSpectralFlow_table :
    qwzEdgeSpectralFlow 3 = 0 ∧
    qwzEdgeSpectralFlow 1 = 1 ∧
    qwzEdgeSpectralFlow (-1) = -1 ∧
    qwzEdgeSpectralFlow (-3) = 0 := by
  decide +kernel

end

end Purelib.Topology.Chern.BulkBoundary.TwoBandHatsugai
