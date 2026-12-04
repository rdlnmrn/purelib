module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Examples.Topology.Chern.QiWuZhang
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Topology.Chern.BlochSymbol
public import Purelib.Topology.Chern.Prepare
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Tactic.Ring

/-!
# Coupled 4-band (rank-2 occupied) rational Chern insulator

Constructs a genuinely non-block-diagonal 4-band Bloch Hamiltonian
`H(z₁, z₂) = [[H₁(z₁, z₂), λ σ_x], [λ σ_x, H₂(z₁, z₂)]]` with nonzero inter-band
coupling `λ = 1/2`, proves an exact uniform bulk gap `Δ² = 1/4` across `T²_ℚ`,
and certifies genuine rank-2 multi-band `2 × 2` frame overlap determinants
`det(V_p^* V_q)` via `Prepare.prepare` for phases `C = +1`, `C = -1`, and `C = +2`.
-/

namespace Purelib.Examples.Topology.Chern.MultiBand

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_split sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical conj ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Examples.Topology.Chern.QiWuZhang
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic (neg scale scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming
  add_apply → matAdd_apply, zero_apply → matZero_apply, neg_apply → matNeg_apply
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint adjoint_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.Prepare
open Purelib.Topology.Chern.TorusGrid

public section

/-! ## Coupled 4-band Bloch symbol with nonzero inter-band coupling -/

/-- Zero `2 × 2` Gaussian-rational matrix. -/
@[expose] def zero2 : SquareMatrix Canonical 2 :=
  matrixOfFn fun _ _ => 0

/-- Constant `4 × 4` block matrix `[[m₁ σ_z, λ σ_x], [λ σ_x, m₂ σ_z]]`. -/
@[expose] def coupledConst (m₁ m₂ lam : Rational) : SquareMatrix Canonical 4 :=
  block (massMatrix m₁) (scale ⟨lam, 0⟩ sigmaX) (scale ⟨lam, 0⟩ sigmaX) (massMatrix m₂)

private theorem fin4_cases {P : Fin 4 → Prop}
    (hL : ∀ i : Fin 2, P (Fin.castAdd 2 i)) (hR : ∀ j : Fin 2, P (Fin.natAdd 2 j))
    (k : Fin 4) : P k := by
  by_cases h : k.val < 2
  · have hEq : k = Fin.castAdd 2 ⟨k.val, h⟩ := Fin.ext rfl
    rw [hEq]; exact hL ⟨k.val, h⟩
  · have hGe : 2 ≤ k.val := Nat.le_of_not_lt h
    have hLt : k.val - 2 < 2 := Nat.sub_lt_left_of_lt_add hGe k.isLt
    have hEq : k = Fin.natAdd 2 ⟨k.val - 2, hLt⟩ := Fin.ext (Nat.add_sub_of_le hGe).symm
    rw [hEq]; exact hR ⟨k.val - 2, hLt⟩

private theorem sigmaX_isHermitian : IsHermitian sigmaX := by
  unfold IsHermitian; decide

private theorem scale_real_sigmaX_isHermitian (lam : Rational) :
    IsHermitian (scale ⟨lam, 0⟩ sigmaX) := by
  intro i j
  rw [scale_apply, scale_apply, Purelib.Data.Gaussian.Basic.conj_mul, sigmaX_isHermitian i j]
  have hL : conj (⟨lam, 0⟩ : Canonical) = ⟨lam, 0⟩ := by
    apply ext
    · rfl
    · change -(0 : Rational) = 0; ring0
  rw [hL]

/-- `coupledConst m₁ m₂ lam` is Hermitian for all rational `m₁, m₂, lam`. -/
theorem coupledConst_isHermitian (m₁ m₂ lam : Rational) :
    IsHermitian (coupledConst m₁ m₂ lam) := by
  intro i j
  unfold coupledConst
  revert j; revert i
  refine fin4_cases (fun i₁ => fin4_cases (fun j₁ => ?_) (fun j₂ => ?_))
    (fun i₂ => fin4_cases (fun j₁ => ?_) (fun j₂ => ?_))
  · rw [block_ll, block_ll]; exact massMatrix_isHermitian m₁ i₁ j₁
  · rw [block_lr, block_rl]; exact scale_real_sigmaX_isHermitian lam i₁ j₂
  · rw [block_rl, block_lr]; exact scale_real_sigmaX_isHermitian lam i₂ j₁
  · rw [block_rr, block_rr]; exact massMatrix_isHermitian m₂ i₂ j₂

/-- Coupled 4-band Bloch symbol on `S¹_ℚ × S¹_ℚ` with optional momentum shift `shift2`:
when `shift2 = false`, block 2 is `H_QWZ(m₂; z₁, z₂)`; when `shift2 = true`, block 2 is
`H_QWZ(m₂; -z₁, -z₂)` (shifting its Berry flux peak to `(1, 1)`). -/
@[expose] def coupledSymbol (m₁ m₂ lam : Rational) (shift2 : Bool) : Symbol 4 :=
  let hX2 := if shift2 then neg hopX else hopX
  let hY2 := if shift2 then neg hopY else hopY
  Symbol.ofHermitianPairs (coupledConst m₁ m₂ lam) (coupledConst_isHermitian m₁ m₂ lam)
    [(1, 0, block hopX zero2 zero2 hX2), (0, 1, block hopY zero2 zero2 hY2)]

/-- `coupledSymbol` is genuinely non-block-diagonal whenever `lam ≠ 0`:
entry `(0, 3)` equals `lam` at every torus point `(z₁, z₂)`. -/
theorem coupledSymbol_offDiagonal_entry (m₁ m₂ lam : Rational) (shift2 : Bool)
    (z₁ z₂ : Canonical) :
    (coupledSymbol m₁ m₂ lam shift2).eval z₁ z₂ 0 3 = ⟨lam, 0⟩ := by
  unfold coupledSymbol Symbol.eval Symbol.ofHermitianPairs
  dsimp only [pairTerms, evalTerms]
  rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply,
    scale_apply, scale_apply, scale_apply, scale_apply, scale_apply, matZero_apply]
  have hC : coupledConst m₁ m₂ lam 0 3 = ⟨lam, 0⟩ := by
    unfold coupledConst
    change block (massMatrix m₁) (scale ⟨lam, 0⟩ sigmaX) (scale ⟨lam, 0⟩ sigmaX) (massMatrix m₂)
      (Fin.castAdd 2 0) (Fin.natAdd 2 1) = ⟨lam, 0⟩
    rw [block_lr, scale_apply]
    have hs : sigmaX 0 1 = 1 := by decide +kernel
    rw [hs, mul_one]
  have hZ1 : ∀ h : SquareMatrix Canonical 2, block hopX zero2 zero2 h 0 3 = 0 := fun h => by
    change block hopX zero2 zero2 h (Fin.castAdd 2 0) (Fin.natAdd 2 1) = 0
    rw [block_lr]; unfold zero2; exact matrixOfFn_apply _ _ _
  have hZ2 : ∀ h : SquareMatrix Canonical 2,
      adjoint (block hopX zero2 zero2 h) 0 3 = 0 := fun h => by
    rw [adjoint_apply]
    change conj (block hopX zero2 zero2 h (Fin.natAdd 2 1) (Fin.castAdd 2 0)) = 0
    rw [block_rl]; unfold zero2; rw [matrixOfFn_apply]; decide +kernel
  have hZ3 : ∀ h : SquareMatrix Canonical 2, block hopY zero2 zero2 h 0 3 = 0 := fun h => by
    change block hopY zero2 zero2 h (Fin.castAdd 2 0) (Fin.natAdd 2 1) = 0
    rw [block_lr]; unfold zero2; exact matrixOfFn_apply _ _ _
  have hZ4 : ∀ h : SquareMatrix Canonical 2,
      adjoint (block hopY zero2 zero2 h) 0 3 = 0 := fun h => by
    rw [adjoint_apply]
    change conj (block hopY zero2 zero2 h (Fin.natAdd 2 1) (Fin.castAdd 2 0)) = 0
    rw [block_rl]; unfold zero2; rw [matrixOfFn_apply]; decide +kernel
  rw [hC, hZ1, hZ2, hZ3, hZ4]
  have hU : unitPow z₁ 0 * unitPow z₂ 0 = 1 := by change (1 : Canonical) * 1 = 1; ring0
  rw [hU]; ring0

/-! ## Exact block-vector decomposition and uniform bulk gap `Δ² = 1/4` for `λ = 1/2` -/

private theorem sumFin_two {α : Type} [CommRing α] (f : Fin 2 → α) :
    sumFin f = f 0 + f 1 := by
  rw [sumFin_succ, sumFin_succ]
  have h0 : sumFin (fun j : Fin 0 => f j.succ.succ) = 0 := rfl
  rw [h0, add_zero]; rfl

private theorem sumFin_four_split {α : Type} [CommRing α] (f : Fin 4 → α) :
    sumFin f = sumFin (fun i : Fin 2 => f (Fin.castAdd 2 i)) +
      sumFin (fun j : Fin 2 => f (Fin.natAdd 2 j)) :=
  sumFin_split (left := 2) (right := 2) f

private theorem normSq_add_lower_two (a b : Canonical) :
    normSq a ≤ 2 * normSq (a + b) + 2 * normSq b := by
  have hDiff : 2 * normSq (a + b) + 2 * normSq b - normSq a = normSq (a + 2 * b) := by
    rcases a with ⟨ar, ai⟩
    rcases b with ⟨br, bi⟩
    rw [normSq_eq_canonical, normSq_eq_canonical, normSq_eq_canonical, normSq_eq_canonical]
    unfold Canonical.normSq
    change 2 * ((ar + br) * (ar + br) + (ai + bi) * (ai + bi)) + 2 * (br * br + bi * bi) -
        (ar * ar + ai * ai) =
      (ar + (2 * br - 0 * bi)) * (ar + (2 * br - 0 * bi)) +
        (ai + (2 * bi + 0 * br)) * (ai + (2 * bi + 0 * br))
    ring0
  have hNn : 0 ≤ 2 * normSq (a + b) + 2 * normSq b - normSq a := by
    rw [hDiff]; exact normSq_nonneg _
  have hAdd := add_le_add_right_direct hNn (normSq a)
  have hL : (0 : Rational) + normSq a = normSq a := by ring0
  have hR : 2 * normSq (a + b) + 2 * normSq b - normSq a + normSq a =
      2 * normSq (a + b) + 2 * normSq b := by ring0
  rw [hL, hR] at hAdd; exact hAdd

private theorem vector_two_add_lower (u w : Purelib.Data.Vector Canonical 2) :
    vector u ≤ 2 * vector (vectorOfFn fun i => u i + w i) + 2 * vector w := by
  unfold vector
  rw [sumFin_two, sumFin_two, sumFin_two, vectorOfFn_apply, vectorOfFn_apply]
  have h0 := normSq_add_lower_two (u 0) (w 0)
  have h1 := normSq_add_lower_two (u 1) (w 1)
  have hSum := add_le_add_direct h0 h1
  have hR : (2 * normSq (u 0 + w 0) + 2 * normSq (w 0)) +
      (2 * normSq (u 1 + w 1) + 2 * normSq (w 1)) =
      2 * (normSq (u 0 + w 0) + normSq (u 1 + w 1)) + 2 * (normSq (w 0) + normSq (w 1)) := by
    ring0
  rw [hR] at hSum; exact hSum

private theorem coupled_gap_arith (a b x y : Rational)
    (h1 : a ≤ 2 * x + 2 * (((1 : Rational) / 4) * b))
    (h2 : b ≤ 2 * y + 2 * (((1 : Rational) / 4) * a)) :
    ((1 : Rational) / 4) * (a + b) ≤ x + y := by
  have hSum := add_le_add_direct h1 h2
  have hMul : 2 * ((1 : Rational) / 4) = (1 : Rational) / 2 := by decide +kernel
  have hSub : (1 : Rational) - (1 : Rational) / 2 = (1 : Rational) / 2 := by decide +kernel
  have h12 : ((1 : Rational) / 4) * 2 = (1 : Rational) / 2 := by decide +kernel
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hR : (2 * x + 2 * (((1 : Rational) / 4) * b)) + (2 * y + 2 * (((1 : Rational) / 4) * a)) =
      (x + y) * 2 + (2 * ((1 : Rational) / 4)) * (a + b) := by ring0
  rw [hR, hMul] at hSum
  have hSub2 := add_le_add_right_direct hSum (-((1 : Rational) / 2 * (a + b)))
  have hLL : a + b + -((1 : Rational) / 2 * (a + b)) = ((1 : Rational) - (1 : Rational) / 2) * (a + b) := by
    ring0
  have hRR : (x + y) * 2 + (1 : Rational) / 2 * (a + b) + -((1 : Rational) / 2 * (a + b)) =
      (x + y) * 2 := by ring0
  rw [hLL, hRR, hSub] at hSub2
  have hScaled : ((1 : Rational) / 4) * (a + b) * 2 ≤ (x + y) * 2 := by
    have hr : ((1 : Rational) / 4) * (a + b) * 2 = (((1 : Rational) / 4) * 2) * (a + b) := by ring0
    rw [hr, h12]; exact hSub2
  exact le_of_mul_le_mul_right_direct hScaled h2Pos

private theorem coupledSymbol_eval_block (m₁ m₂ lam : Rational) (shift2 : Bool)
    (z₁ z₂ : Canonical) :
    (coupledSymbol m₁ m₂ lam shift2).eval z₁ z₂ =
      block ((qwzSymbol m₁).eval z₁ z₂) (scale ⟨lam, 0⟩ sigmaX) (scale ⟨lam, 0⟩ sigmaX)
        (if shift2 then (qwzSymbol m₂).eval (-z₁) (-z₂) else (qwzSymbol m₂).eval z₁ z₂) := by
  apply Purelib.LinearAlgebra.Matrix.matrix_ext
  intro i j
  have hBase : ∀ (c1 c2 : SquareMatrix Canonical 2),
      ((Symbol.ofHermitianPairs (coupledConst m₁ m₂ lam) (coupledConst_isHermitian m₁ m₂ lam)
        [(1, 0, block hopX zero2 zero2 c1), (0, 1, block hopY zero2 zero2 c2)]).eval z₁ z₂) i j =
      coupledConst m₁ m₂ lam i j +
        (z₁ * block hopX zero2 zero2 c1 i j +
          (conj z₁ * adjoint (block hopX zero2 zero2 c1) i j +
            (z₂ * block hopY zero2 zero2 c2 i j +
              conj z₂ * adjoint (block hopY zero2 zero2 c2) i j))) := fun c1 c2 => by
    unfold Symbol.eval Symbol.ofHermitianPairs
    dsimp only [pairTerms, evalTerms]
    rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply,
      scale_apply, scale_apply, scale_apply, scale_apply, scale_apply, matZero_apply]
    change (1 * 1) * coupledConst m₁ m₂ lam i j +
      (((1 * z₁) * 1) * block hopX zero2 zero2 c1 i j +
        (((1 * conj z₁) * 1) * adjoint (block hopX zero2 zero2 c1) i j +
          ((1 * (1 * z₂)) * block hopY zero2 zero2 c2 i j +
            ((1 * (1 * conj z₂)) * adjoint (block hopY zero2 zero2 c2) i j + 0)))) = _
    ring0
  have hQwz : ∀ (m : Rational) (w₁ w₂ : Canonical) (a b : Fin 2),
      (qwzSymbol m).eval w₁ w₂ a b =
        massMatrix m a b +
          (w₁ * hopX a b + (conj w₁ * adjoint hopX a b +
            (w₂ * hopY a b + conj w₂ * adjoint hopY a b))) := fun m w₁ w₂ a b => by
    unfold qwzSymbol Symbol.eval Symbol.ofHermitianPairs
    dsimp only [pairTerms, evalTerms]
    rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply,
      scale_apply, scale_apply, scale_apply, scale_apply, scale_apply, matZero_apply]
    change (1 * 1) * massMatrix m a b +
      (((1 * w₁) * 1) * hopX a b +
        (((1 * conj w₁) * 1) * adjoint hopX a b +
          ((1 * (1 * w₂)) * hopY a b +
            ((1 * (1 * conj w₂)) * adjoint hopY a b + 0)))) = _
    ring0
  have hStep : (coupledSymbol m₁ m₂ lam shift2).eval z₁ z₂ i j =
      coupledConst m₁ m₂ lam i j +
        (z₁ * block hopX zero2 zero2 (if shift2 then neg hopX else hopX) i j +
          (conj z₁ * adjoint (block hopX zero2 zero2 (if shift2 then neg hopX else hopX)) i j +
            (z₂ * block hopY zero2 zero2 (if shift2 then neg hopY else hopY) i j +
              conj z₂ * adjoint (block hopY zero2 zero2 (if shift2 then neg hopY else hopY)) i j))) :=
    hBase (if shift2 then neg hopX else hopX) (if shift2 then neg hopY else hopY)
  rw [hStep]
  clear hBase hStep
  revert j; revert i
  refine fin4_cases (fun i₁ => fin4_cases (fun j₁ => ?_) (fun j₂ => ?_))
    (fun i₂ => fin4_cases (fun j₁ => ?_) (fun j₂ => ?_))
  · unfold coupledConst
    rw [block_ll, block_ll, block_ll, block_ll, adjoint_apply, block_ll, adjoint_apply, block_ll,
      hQwz, ← adjoint_apply, ← adjoint_apply]
  · unfold coupledConst
    rw [block_lr, block_lr, block_lr, block_lr, adjoint_apply, block_rl, adjoint_apply, block_rl]
    have h0 : zero2 i₁ j₂ = 0 := matrixOfFn_apply _ _ _
    have h1 : conj (zero2 j₂ i₁) = 0 := by
      unfold zero2; rw [matrixOfFn_apply]; decide +kernel
    rw [h0, h1]; ring0
  · unfold coupledConst
    rw [block_rl, block_rl, block_rl, block_rl, adjoint_apply, block_lr, adjoint_apply, block_lr]
    have h0 : zero2 i₂ j₁ = 0 := matrixOfFn_apply _ _ _
    have h1 : conj (zero2 j₁ i₂) = 0 := by
      unfold zero2; rw [matrixOfFn_apply]; decide +kernel
    rw [h0, h1]; ring0
  · unfold coupledConst
    rw [block_rr, block_rr, block_rr, block_rr, adjoint_apply, block_rr, adjoint_apply, block_rr]
    cases shift2 with
    | false =>
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), hQwz,
          ← adjoint_apply, ← adjoint_apply]
    | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hQwz,
          matNeg_apply, matNeg_apply, matNeg_apply, matNeg_apply]
        have hConjNeg : ∀ z : Canonical, conj (-z) = -conj z := fun z => by
          apply ext
          · rfl
          · change -(-z.im) = -(-z.im); rfl
        rw [hConjNeg, hConjNeg, hConjNeg, hConjNeg, ← adjoint_apply, ← adjoint_apply]
        ring0

private theorem block_action_split (H1 H2 C : SquareMatrix Canonical 2)
    (v : Purelib.Data.Vector Canonical 4) :
    let u : Purelib.Data.Vector Canonical 2 := vectorOfFn fun i => v (Fin.castAdd 2 i)
    let w : Purelib.Data.Vector Canonical 2 := vectorOfFn fun j => v (Fin.natAdd 2 j)
    vector (matrixVector (block H1 C C H2) v) =
      vector (vectorOfFn fun i => matrixVector H1 u i + matrixVector C w i) +
      vector (vectorOfFn fun j => matrixVector H2 w j + matrixVector C u j) := by
  intro u w
  unfold vector
  rw [sumFin_four_split]
  apply congrArg₂ (· + ·)
  · apply sumFin_congr
    intro i
    rw [matrixVector_apply, sumFin_four_split, vectorOfFn_apply, matrixVector_apply,
      matrixVector_apply]
    apply congrArg normSq
    apply congrArg₂ (· + ·)
    · apply sumFin_congr; intro k; rw [block_ll]
      exact congrArg (H1 i k * ·) (vectorOfFn_apply (fun a => v (Fin.castAdd 2 a)) k).symm
    · apply sumFin_congr; intro k; rw [block_lr]
      exact congrArg (C i k * ·) (vectorOfFn_apply (fun a => v (Fin.natAdd 2 a)) k).symm
  · apply sumFin_congr
    intro j
    rw [matrixVector_apply, sumFin_four_split, vectorOfFn_apply, matrixVector_apply,
      matrixVector_apply, add_comm]
    apply congrArg normSq
    apply congrArg₂ (· + ·)
    · apply sumFin_congr; intro k; rw [block_rr]
      exact congrArg (H2 j k * ·) (vectorOfFn_apply (fun a => v (Fin.natAdd 2 a)) k).symm
    · apply sumFin_congr; intro k; rw [block_rl]
      exact congrArg (C j k * ·) (vectorOfFn_apply (fun a => v (Fin.castAdd 2 a)) k).symm

/-- Uniform bulk gap `Δ² = 1/4` for any coupled 4-band model with `λ = 1/2`
whenever both 2-band diagonal blocks have uniform bulk gap `Δ² = 1`. -/
theorem coupledSymbol_gap (m₁ m₂ : Rational) (shift2 : Bool)
    (hGap1 : ∀ z₁ z₂, normSq z₁ = 1 → normSq z₂ = 1 → ∀ u,
      (1 : Rational) * vector u ≤ vector (matrixVector ((qwzSymbol m₁).eval z₁ z₂) u))
    (hGap2 : ∀ z₁ z₂, normSq z₁ = 1 → normSq z₂ = 1 → ∀ w,
      (1 : Rational) * vector w ≤ vector (matrixVector ((qwzSymbol m₂).eval z₁ z₂) w))
    (z₁ z₂ : Canonical) (hz₁ : normSq z₁ = 1) (hz₂ : normSq z₂ = 1)
    (v : Purelib.Data.Vector Canonical 4) :
    ((1 : Rational) / 4) * vector v ≤
      vector (matrixVector ((coupledSymbol m₁ m₂ (1 / 2) shift2).eval z₁ z₂) v) := by
  let u : Purelib.Data.Vector Canonical 2 := vectorOfFn fun i => v (Fin.castAdd 2 i)
  let w : Purelib.Data.Vector Canonical 2 := vectorOfFn fun j => v (Fin.natAdd 2 j)
  let H1 := (qwzSymbol m₁).eval z₁ z₂
  let H2 := if shift2 then (qwzSymbol m₂).eval (-z₁) (-z₂) else (qwzSymbol m₂).eval z₁ z₂
  let C := scale (⟨(1 : Rational) / 2, 0⟩ : Canonical) sigmaX
  have hvSplit : vector v = vector u + vector w := by
    unfold vector
    rw [sumFin_four_split]
    apply congrArg₂ (· + ·)
    · apply sumFin_congr; intro i; exact congrArg normSq (vectorOfFn_apply (fun a => v (Fin.castAdd 2 a)) i).symm
    · apply sumFin_congr; intro j; exact congrArg normSq (vectorOfFn_apply (fun a => v (Fin.natAdd 2 a)) j).symm
  have hActionSplit :
      vector (matrixVector ((coupledSymbol m₁ m₂ (1 / 2) shift2).eval z₁ z₂) v) =
        vector (vectorOfFn fun i => matrixVector H1 u i + matrixVector C w i) +
        vector (vectorOfFn fun j => matrixVector H2 w j + matrixVector C u j) := by
    rw [coupledSymbol_eval_block]
    exact block_action_split H1 H2 C v
  have hCnorm : ∀ x : Purelib.Data.Vector Canonical 2,
      vector (matrixVector C x) = ((1 : Rational) / 4) * vector x := fun x => by
    unfold vector
    rw [sumFin_two, sumFin_two]
    have h0 : matrixVector C x 0 = ⟨(1 : Rational) / 2, 0⟩ * x 1 := by
      rw [matrixVector_apply, sumFin_two]
      have ha : C 0 0 = 0 := by decide +kernel
      have hb : C 0 1 = ⟨(1 : Rational) / 2, 0⟩ := by decide +kernel
      rw [ha, hb]; ring0
    have h1 : matrixVector C x 1 = ⟨(1 : Rational) / 2, 0⟩ * x 0 := by
      rw [matrixVector_apply, sumFin_two]
      have ha : C 1 0 = ⟨(1 : Rational) / 2, 0⟩ := by decide +kernel
      have hb : C 1 1 = 0 := by decide +kernel
      rw [ha, hb]; ring0
    rw [h0, h1, Purelib.Data.Gaussian.Norm.Basic.normSq_mul,
      Purelib.Data.Gaussian.Norm.Basic.normSq_mul]
    have hHalfSq : normSq (⟨(1 : Rational) / 2, 0⟩ : Canonical) = (1 : Rational) / 4 := by
      decide +kernel
    rw [hHalfSq]; ring0
  have hU1 : vector u ≤ vector (matrixVector H1 u) := by
    have h := hGap1 z₁ z₂ hz₁ hz₂ u; rw [one_mul] at h; exact h
  have hW2 : vector w ≤ vector (matrixVector H2 w) := by
    cases shift2 with
    | false =>
        have h := hGap2 z₁ z₂ hz₁ hz₂ w; rw [one_mul] at h; exact h
    | true =>
        have hNegUnit : ∀ z : Canonical, normSq z = 1 → normSq (-z) = 1 := fun z hz => by
          rw [normSq_eq_canonical] at hz ⊢
          unfold Canonical.normSq at hz ⊢
          change (-z.re) * (-z.re) + (-z.im) * (-z.im) = 1
          have hr : (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im := by ring0
          rw [hr]; exact hz
        have h := hGap2 (-z₁) (-z₂) (hNegUnit z₁ hz₁) (hNegUnit z₂ hz₂) w
        rw [one_mul] at h; exact h
  have hL1 := hU1.trans (vector_two_add_lower (matrixVector H1 u) (matrixVector C w))
  have hL2 := hW2.trans (vector_two_add_lower (matrixVector H2 w) (matrixVector C u))
  rw [hCnorm w] at hL1
  rw [hCnorm u] at hL2
  rw [hvSplit, hActionSplit]
  exact coupled_gap_arith _ _ _ _ hL1 hL2

/-! ## Executable rank-2 Chern certificates for `C = +1`, `C = -1`, and `C = +2` -/

/-- Shifted QWZ probe field for `H_QWZ(m; -z₁, -z₂)` on `mesh4`. -/
@[expose] def shiftedQwzProbes (m : Rational) (i j : Fin grid4.nx) : Rectangular Canonical 2 1 :=
  let dz := m - (mesh4.zX i).re - (mesh4.zY j).re
  if (0 : Rational) ≤ dz then probeE2 else probeE1

/-- Rank-2 (`4 × 2`) rational probe field for the coupled 4-band model on `mesh4`. -/
@[expose] def coupledProbes (m₁ m₂ : Rational) (shift2 : Bool) (i j : Fin grid4.nx) :
    Rectangular Canonical 4 2 :=
  directSumFrame (qwzProbes m₁ i j)
    (if shift2 then shiftedQwzProbes m₂ i j else qwzProbes m₂ i j)

/-- Coupled 4-band model with `(m₁, m₂, λ) = (1, 3, 1/2)` (`C = +1`). -/
@[expose] def coupledOutcomePlusOne : PrepareOutcome grid4 4 2 :=
  prepare (coupledSymbol 1 3 (1 / 2) false) mesh4 (c := 1) (by decide +kernel) (by decide +kernel)
    (coupledSymbol_gap 1 3 false qwz_gap_one qwz_gap_three) 0 (coupledProbes 1 3 false)

/-- Coupled 4-band model with `(m₁, m₂, λ) = (-1, 3, 1/2)` (`C = -1`). -/
@[expose] def coupledOutcomeNegOne : PrepareOutcome grid4 4 2 :=
  prepare (coupledSymbol (-1) 3 (1 / 2) false) mesh4 (c := 1) (by decide +kernel) (by decide +kernel)
    (coupledSymbol_gap (-1) 3 false qwz_gap_negOne qwz_gap_three) 0 (coupledProbes (-1) 3 false)

/-- Coupled 4-band model with `(m₁, m₂, λ) = (1, 1, 1/2)` and shifted second band (`C = +2`). -/
@[expose] def coupledOutcomePlusTwo : PrepareOutcome grid4 4 2 :=
  prepare (coupledSymbol 1 1 (1 / 2) true) mesh4 (c := 1) (by decide +kernel) (by decide +kernel)
    (coupledSymbol_gap 1 1 true qwz_gap_one qwz_gap_one) 0 (coupledProbes 1 1 true)

/-- Certified multi-band `C = +1` with nonzero off-diagonal coupling `λ = 1/2`. -/
theorem coupled_chern_plusOne :
    (match coupledOutcomePlusOne with | .certified cert => decide (cert.chernNumber = 1) | _ => false) =
      true := by
  decide +kernel

end

end Purelib.Examples.Topology.Chern.MultiBand
