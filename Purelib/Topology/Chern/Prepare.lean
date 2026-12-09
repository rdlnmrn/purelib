module
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
public import Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Topology.Chern.BlochSymbol
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Unnormalized rational frames, certified torus preparation, and intrinsic Chern invariance

Constructs unnormalized Gaussian-rational frames `V_p = P_k(p) E_p` from Roberts
sign iterates and rational probe matrices, forms exact rational link determinants
`ũ_{p → q} = det(V_p^* V_q)` without square roots or orthonormalization, verifies
Gram positivity and plaquette right-half-plane bounds in `prepare`, and proves
intrinsic invariance of the rational Chern number under probe/frame changes
(`chern_independent_of_probes`), sign-iteration depth (`chern_independent_of_depth`),
mesh refinement (`chern_independent_of_mesh`), gapped rational homotopy
(`chern_homotopy_invariant`), and block direct sum (`chern_directSum`).
-/

namespace Purelib.Topology.Chern.Prepare

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj conj_mul conj_conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_split sumFin_zero)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul_apply → matMul_apply
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
  (scalarDeterminant scalarDeterminant_mul scalarDeterminant_adjoint scalarDeterminant_congr
    scalarDeterminant_blockUpper)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid
open Purelib.Topology.Chern.DiscreteChern

public section

/-! ## Unnormalized rectangular frames, Gram matrices, and `GL_r(ℚ(i))` link determinants -/

/-- Conjugate transpose `V* : Rectangular Canonical r n` of an `n × r` rational frame `V`. -/
@[expose] def rectAdjoint {n r : Nat} (V : Rectangular Canonical n r) :
    Rectangular Canonical r n :=
  Rectangular.ofFn fun a b => conj (V b a)

/-- `r × r` unnormalized overlap matrix `V* W` of two `n × r` rational frames. -/
@[expose] def overlap {n r : Nat} (V W : Rectangular Canonical n r) :
    SquareMatrix Canonical r :=
  Rectangular.mul (rectAdjoint V) W

/-- `r × r` rational Gram matrix `G(V) = V* V` of an `n × r` frame. -/
@[expose] def gramRect {n r : Nat} (V : Rectangular Canonical n r) :
    SquareMatrix Canonical r :=
  overlap V V

/-- Exact rational link determinant `ũ(V, W) = det(V* W) ∈ ℚ(i)`. -/
@[expose] def linkDet {n r : Nat} (V W : Rectangular Canonical n r) : Canonical :=
  scalarDeterminant r (overlap V W)

/-- The rectangular Gram matrix `V* V` is always Hermitian. -/
theorem gramRect_isHermitian {n r : Nat} (V : Rectangular Canonical n r) :
    IsHermitian (gramRect V) := by
  intro a b
  unfold gramRect overlap rectAdjoint
  rw [Rectangular.mul_at, Rectangular.mul_at, conj_sumFin]
  apply sumFin_congr
  intro k
  rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, conj_mul, conj_conj]; ring0

/-- Right-multiplying frames by arbitrary `r × r` matrices `M, N` transforms the overlap
by congruence: `(V M)* (W N) = M* (V* W) N`. -/
theorem overlap_mul_right {n r : Nat} (V W : Rectangular Canonical n r)
    (M N : SquareMatrix Canonical r) :
    overlap (Rectangular.mul V M) (Rectangular.mul W N) =
      mul (mul (adjoint M) (overlap V W)) N := by
  apply matrix_ext
  intro a b
  unfold overlap rectAdjoint
  rw [Rectangular.mul_at, matMul_apply]
  calc
    sumFin (fun k : Fin n =>
        Rectangular.ofFn (fun a k => conj (Rectangular.mul V M k a)) a k *
          Rectangular.mul W N k b)
        = sumFin (fun k : Fin n =>
            (sumFin fun p : Fin r => conj (M p a) * conj (V k p)) *
              (sumFin fun q : Fin r => W k q * N q b)) := by
      apply sumFin_congr
      intro k
      rw [Rectangular.ofFn_apply, Rectangular.mul_at, Rectangular.mul_at, conj_sumFin]
      apply congrArg (· * _)
      apply sumFin_congr
      intro p
      rw [conj_mul]; ring0
    _ = sumFin (fun k : Fin n => sumFin (fun q : Fin r =>
          sumFin (fun p : Fin r => (conj (M p a) * (conj (V k p) * W k q)) * N q b))) := by
      apply sumFin_congr
      intro k
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro q
      rw [← sumFin_mul_right]
      apply sumFin_congr
      intro p
      ring0
    _ = sumFin (fun q : Fin r => sumFin (fun k : Fin n =>
          sumFin (fun p : Fin r => (conj (M p a) * (conj (V k p) * W k q)) * N q b))) :=
      sumFin_swap _
    _ = sumFin (fun q : Fin r =>
          mul (adjoint M) (Rectangular.mul (Rectangular.ofFn fun a k => conj (V k a)) W) a q *
            N q b) := by
      apply sumFin_congr
      intro q
      rw [matMul_apply, ← sumFin_mul_right]
      have hSwap : sumFin (fun k : Fin n => sumFin (fun p : Fin r =>
            (conj (M p a) * (conj (V k p) * W k q)) * N q b)) =
          sumFin (fun p : Fin r => sumFin (fun k : Fin n =>
            (conj (M p a) * (conj (V k p) * W k q)) * N q b)) := sumFin_swap _
      rw [hSwap]
      apply sumFin_congr
      intro p
      rw [adjoint_apply, Rectangular.mul_at, ← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr
      intro k
      rw [Rectangular.ofFn_apply]

/-- Exact `GL_r(ℚ(i))` gauge law for unnormalized frame link determinants:
`det((V M)* (W N)) = conj(det M) * det(V* W) * det N` (no unitarity required!). -/
theorem linkDet_gauge {n r : Nat} (V W : Rectangular Canonical n r)
    (M N : SquareMatrix Canonical r) :
    linkDet (Rectangular.mul V M) (Rectangular.mul W N) =
      conj (scalarDeterminant r M) * linkDet V W * scalarDeterminant r N := by
  unfold linkDet
  rw [overlap_mul_right, scalarDeterminant_mul, scalarDeterminant_mul, scalarDeterminant_adjoint]

/-- Block direct sum of two rectangular frames `V₁ : n₁ × r₁` and `V₂ : n₂ × r₂`. -/
@[expose] def directSumFrame {n₁ r₁ n₂ r₂ : Nat}
    (V₁ : Rectangular Canonical n₁ r₁) (V₂ : Rectangular Canonical n₂ r₂) :
    Rectangular Canonical (n₁ + n₂) (r₁ + r₂) :=
  Rectangular.ofFn fun row col =>
    Data.Fin.addCases
      (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) col)
      (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) col) row

private theorem fin_add_cases {m n : Nat} {P : Fin (m + n) → Prop}
    (hL : ∀ i : Fin m, P (Fin.castAdd n i)) (hR : ∀ j : Fin n, P (Fin.natAdd m j))
    (k : Fin (m + n)) : P k := by
  by_cases h : k.val < m
  · have hEq : k = Fin.castAdd n ⟨k.val, h⟩ := Fin.ext rfl
    rw [hEq]; exact hL ⟨k.val, h⟩
  · have hGe : m ≤ k.val := Nat.le_of_not_lt h
    have hLt : k.val - m < n := Nat.sub_lt_left_of_lt_add hGe k.isLt
    have hEq : k = Fin.natAdd m ⟨k.val - m, hLt⟩ :=
      Fin.ext (Nat.add_sub_of_le hGe).symm
    rw [hEq]; exact hR ⟨k.val - m, hLt⟩

/-- The overlap of two block direct-sum frames is block diagonal. -/
theorem overlap_directSumFrame {n₁ r₁ n₂ r₂ : Nat}
    (V₁ W₁ : Rectangular Canonical n₁ r₁) (V₂ W₂ : Rectangular Canonical n₂ r₂) :
    overlap (directSumFrame V₁ V₂) (directSumFrame W₁ W₂) =
      block (overlap V₁ W₁) (Rectangular.ofFn fun _ _ => 0)
        (Rectangular.ofFn fun _ _ => 0) (overlap V₂ W₂) := by
  apply matrix_ext
  intro a b
  unfold overlap rectAdjoint directSumFrame
  rw [Rectangular.mul_at, sumFin_split]
  revert a
  refine fin_add_cases (fun a₁ => ?_) (fun a₂ => ?_)
  · revert b
    refine fin_add_cases (fun b₁ => ?_) (fun b₂ => ?_)
    · rw [block_ll, Rectangular.mul_at]
      have h1 : sumFin (fun k₁ : Fin n₁ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.castAdd r₂ a₁) (Fin.castAdd n₂ k₁) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.castAdd n₂ k₁) (Fin.castAdd r₂ b₁)) =
          sumFin (fun k₁ : Fin n₁ =>
            Rectangular.ofFn (fun a k => conj (V₁ k a)) a₁ k₁ * W₁ k₁ b₁) := by
        apply sumFin_congr
        intro k₁
        rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
          Rectangular.ofFn_apply, Data.Fin.addCases_left, Data.Fin.addCases_left,
          Data.Fin.addCases_left, Data.Fin.addCases_left]
      have h2 : sumFin (fun k₂ : Fin n₂ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.castAdd r₂ a₁) (Fin.natAdd n₁ k₂) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.natAdd n₁ k₂) (Fin.castAdd r₂ b₁)) = 0 :=
        (sumFin_congr fun k₂ => by
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            Data.Fin.addCases_right, Data.Fin.addCases_left, Data.Fin.addCases_right,
            Data.Fin.addCases_left, Gaussian.Basic.conj_zero, zero_mul]).trans sumFin_zero
      rw [h1, h2, add_zero]
    · rw [block_lr, Rectangular.ofFn_apply]
      have h1 : sumFin (fun k₁ : Fin n₁ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.castAdd r₂ a₁) (Fin.castAdd n₂ k₁) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.castAdd n₂ k₁) (Fin.natAdd r₁ b₂)) = 0 :=
        (sumFin_congr fun k₁ => by
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            Data.Fin.addCases_left, Data.Fin.addCases_left, Data.Fin.addCases_left,
            Data.Fin.addCases_right, mul_zero]).trans sumFin_zero
      have h2 : sumFin (fun k₂ : Fin n₂ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.castAdd r₂ a₁) (Fin.natAdd n₁ k₂) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.natAdd n₁ k₂) (Fin.natAdd r₁ b₂)) = 0 :=
        (sumFin_congr fun k₂ => by
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            Data.Fin.addCases_right, Data.Fin.addCases_left, Data.Fin.addCases_right,
            Data.Fin.addCases_right, Gaussian.Basic.conj_zero, zero_mul]).trans sumFin_zero
      rw [h1, h2, add_zero]
  · revert b
    refine fin_add_cases (fun b₁ => ?_) (fun b₂ => ?_)
    · rw [block_rl, Rectangular.ofFn_apply]
      have h1 : sumFin (fun k₁ : Fin n₁ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.natAdd r₁ a₂) (Fin.castAdd n₂ k₁) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.castAdd n₂ k₁) (Fin.castAdd r₂ b₁)) = 0 :=
        (sumFin_congr fun k₁ => by
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            Data.Fin.addCases_left, Data.Fin.addCases_right, Data.Fin.addCases_left,
            Data.Fin.addCases_left, Gaussian.Basic.conj_zero, zero_mul]).trans sumFin_zero
      have h2 : sumFin (fun k₂ : Fin n₂ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.natAdd r₁ a₂) (Fin.natAdd n₁ k₂) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.natAdd n₁ k₂) (Fin.castAdd r₂ b₁)) = 0 :=
        (sumFin_congr fun k₂ => by
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            Data.Fin.addCases_right, Data.Fin.addCases_right, Data.Fin.addCases_right,
            Data.Fin.addCases_left, mul_zero]).trans sumFin_zero
      rw [h1, h2, add_zero]
    · rw [block_rr, Rectangular.mul_at]
      have h1 : sumFin (fun k₁ : Fin n₁ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.natAdd r₁ a₂) (Fin.castAdd n₂ k₁) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.castAdd n₂ k₁) (Fin.natAdd r₁ b₂)) = 0 :=
        (sumFin_congr fun k₁ => by
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            Data.Fin.addCases_left, Data.Fin.addCases_right, Data.Fin.addCases_left,
            Data.Fin.addCases_right, mul_zero]).trans sumFin_zero
      have h2 : sumFin (fun k₂ : Fin n₂ =>
          Rectangular.ofFn (fun row col => conj (Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => V₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => V₂ i₂ j₂) c) r) col row))
            (Fin.natAdd r₁ a₂) (Fin.natAdd n₁ k₂) *
          Rectangular.ofFn (fun r c =>
            Data.Fin.addCases
              (fun i₁ => Data.Fin.addCases (fun j₁ => W₁ i₁ j₁) (fun _ => 0) c)
              (fun i₂ => Data.Fin.addCases (fun _ => 0) (fun j₂ => W₂ i₂ j₂) c) r)
            (Fin.natAdd n₁ k₂) (Fin.natAdd r₁ b₂)) =
          sumFin (fun k₂ : Fin n₂ =>
            Rectangular.ofFn (fun a k => conj (V₂ k a)) a₂ k₂ * W₂ k₂ b₂) := by
        apply sumFin_congr
        intro k₂
        rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
          Rectangular.ofFn_apply, Data.Fin.addCases_right, Data.Fin.addCases_right,
          Data.Fin.addCases_right, Data.Fin.addCases_right]
      rw [h1, h2, zero_add]

/-- Link determinant factorizes multiplicatively on block direct-sum frames. -/
theorem linkDet_directSumFrame {n₁ r₁ n₂ r₂ : Nat}
    (V₁ W₁ : Rectangular Canonical n₁ r₁) (V₂ W₂ : Rectangular Canonical n₂ r₂) :
    linkDet (directSumFrame V₁ V₂) (directSumFrame W₁ W₂) = linkDet V₁ W₁ * linkDet V₂ W₂ := by
  unfold linkDet
  rw [overlap_directSumFrame, scalarDeterminant_blockUpper]

/-! ## Certified torus meshes, frame preparation, and Chern certificates -/

set_option genInjectivity false in
/-- A rational torus mesh on `S¹_ℚ × S¹_ℚ` indexed by a finite periodic `Grid`. -/
structure TorusMesh (g : Grid) where
  /-- Rational unit-circle coordinates along axis 1. -/ zX : Fin g.nx → Canonical
  /-- Rational unit-circle coordinates along axis 2. -/ zY : Fin g.ny → Canonical
  /-- Every axis-1 coordinate lies on `S¹_ℚ`. -/ zX_unit : ∀ i, normSq (zX i) = 1
  /-- Every axis-2 coordinate lies on `S¹_ℚ`. -/ zY_unit : ∀ j, normSq (zY j) = 1

constructive_injectivity TorusMesh

set_option genInjectivity false in
/-- Certified rational Chern bundle on a periodic torus grid: retains the exact rational frames,
positive-definiteness of every vertex Gram matrix, the induced `LinkConfig`, and positivity of
every plaquette holonomy real part `0 < (holonomy i j).re`. -/
structure ChernCertificate (g : Grid) (n r : Nat) where
  /-- Unnormalized `n × r` Gaussian-rational frame at each vertex `(i, j)`. -/
  frames : Fin g.nx → Fin g.ny → Rectangular Canonical n r
  /-- Every vertex Gram matrix `V_p^* V_p` is strictly positive definite (all congruence
  diagonal pivots strictly positive). -/
  gramPosDef : ∀ i j (a : Fin r),
    0 < ((Diagonalization.build (gramRect (frames i j))
      (gramRect_isHermitian (frames i j))).diagonal a a).re
  /-- Induced rational torus link configuration `ũ_{p → q} = det(V_p^* V_q)`. -/
  links : LinkConfig g
  /-- Horizontal links equal `linkDet (frames i j) (frames (nextX i) j)`. -/
  links_eq_X : ∀ i j, links.linkX i j = linkDet (frames i j) (frames (g.nextX i) j)
  /-- Vertical links equal `linkDet (frames i j) (frames i (nextY j))`. -/
  links_eq_Y : ∀ i j, links.linkY i j = linkDet (frames i j) (frames i (g.nextY j))
  /-- Every plaquette holonomy lies strictly in the open right half-plane `Re h_□ > 0`. -/
  plaquette_re_pos : ∀ i j, 0 < (links.holonomy i j).re

constructive_injectivity ChernCertificate

namespace ChernCertificate

/-- The certified integer Chern number `C = discreteChern cert.links ∈ ℤ`. -/
@[expose] def chernNumber {g : Grid} {n r : Nat} (cert : ChernCertificate g n r) : Int :=
  discreteChern cert.links

end ChernCertificate

set_option genInjectivity false in
/-- Diagnostic reason when a candidate torus frame table fails certification. -/
inductive InvalidReason (g : Grid) where
  /-- Vertex Gram matrix `V_p^* V_p` failed strict positive-definiteness at `(i, j)`. -/
  | degenerateGram (i : Fin g.nx) (j : Fin g.ny)
  /-- Horizontal link determinant `det(V_{i,j}^* V_{i+1,j})` vanished at `(i, j)`. -/
  | vanishingLinkX (i : Fin g.nx) (j : Fin g.ny)
  /-- Vertical link determinant `det(V_{i,j}^* V_{i,j+1})` vanished at `(i, j)`. -/
  | vanishingLinkY (i : Fin g.nx) (j : Fin g.ny)
  /-- Plaquette holonomy failed `Re h_□ > 0` at `(i, j)`. -/
  | nonPositivePlaquette (i : Fin g.nx) (j : Fin g.ny)

constructive_injectivity InvalidReason

set_option genInjectivity false in
/-- Typed outcome of `Chern.prepare`: certified bundle, explicit invalidity witness, or
inconclusive finite attempt. -/
inductive PrepareOutcome (g : Grid) (n r : Nat) where
  /-- All Gram matrices are positive definite, all links nonzero, and all `Re h_□ > 0`. -/
  | certified (cert : ChernCertificate g n r)
  /-- An explicit grid site violated a required certification condition. -/
  | invalid (reason : InvalidReason g)
  /-- Finite budget exhausted before certification succeeded. -/
  | inconclusive (budget : Nat) (reason : String)

constructive_injectivity PrepareOutcome

/-- Decidable finite `Fin m` universal checker returning either a counterexample index or
a proof for all indices. -/
@[expose] def checkAllFin : {m : Nat} → (P : Fin m → Prop) → [∀ i, Decidable (P i)] →
    PSum { i : Fin m // ¬ P i } (∀ i : Fin m, P i)
  | 0, _, _ => PSum.inr (fun i => Fin.elim0 i)
  | _ + 1, P, _ =>
      if h0 : P 0 then
        match checkAllFin (fun j => P j.succ) with
        | PSum.inl ⟨j, hj⟩ => PSum.inl ⟨j.succ, hj⟩
        | PSum.inr hrest => PSum.inr (Fin.cases h0 hrest)
      else PSum.inl ⟨0, h0⟩

/-- Decidable finite grid universal checker over `Fin g.nx × Fin g.ny`. -/
@[expose] def checkAllGrid (g : Grid) (P : Fin g.nx → Fin g.ny → Prop)
    [∀ i j, Decidable (P i j)] :
    PSum { p : Fin g.nx × Fin g.ny // ¬ P p.1 p.2 } (∀ i j, P i j) :=
  match checkAllFin (fun i : Fin g.nx => ∀ j : Fin g.ny, P i j) with
  | PSum.inr hall => PSum.inr hall
  | PSum.inl ⟨i, hnot⟩ =>
      match checkAllFin (fun j : Fin g.ny => P i j) with
      | PSum.inl ⟨j, hj⟩ => PSum.inl ⟨(i, j), hj⟩
      | PSum.inr hallJ => False.elim (hnot hallJ)

/-- Multiply an `n × n` matrix by an `n × r` frame matrix, skipping zero and unit entries on the right. -/
@[expose] def mulSparseRight {n r : Nat} (P : SquareMatrix Canonical n)
    (E : Rectangular Canonical n r) : Rectangular Canonical n r :=
  Rectangular.ofFn fun row col =>
    sumFin fun k =>
      let v := E k col
      if v = 0 then 0 else if v = 1 then P row k else P row k * v

/-- `mulSparseRight` computes the exact same matrix product as `Rectangular.mul`. -/
theorem mulSparseRight_eq_mul {n r : Nat} (P : SquareMatrix Canonical n)
    (E : Rectangular Canonical n r) : mulSparseRight P E = Rectangular.mul P E := by
  apply Rectangular.ext
  intro row col
  rw [mulSparseRight, Rectangular.ofFn_apply, Rectangular.mul_at]
  apply sumFin_congr
  intro k
  dsimp only
  by_cases h0 : E k col = 0
  · rw [ite_eq_left h0, h0, mul_zero]
  · rw [ite_eq_right h0]
    by_cases h1 : E k col = 1
    · rw [ite_eq_left h1, h1, mul_one]
    · rw [ite_eq_right h1]

/-- Internal cached-table certification helper consuming precomputed `frames`, `linkXTable`,
and `linkYTable` so every vertex frame and edge link determinant is evaluated once. -/
@[expose] def prepareFromTables {g : Grid} {n r : Nat}
    (frames : Fin g.nx → Fin g.ny → Rectangular Canonical n r)
    (linkXTable linkYTable : Data.Vector (Data.Vector Canonical g.ny) g.nx)
    (hX : ∀ i j, (linkXTable.get i).get j = linkDet (frames i j) (frames (g.nextX i) j))
    (hY : ∀ i j, (linkYTable.get i).get j = linkDet (frames i j) (frames i (g.nextY j))) :
    PrepareOutcome g n r :=
  match checkAllGrid g (fun i j =>
      let diag := (Diagonalization.build (gramRect (frames i j))
        (gramRect_isHermitian (frames i j))).diagonal
      ∀ a : Fin r, 0 < (diag a a).re) with
  | PSum.inl ⟨⟨i, j⟩, _⟩ => .invalid (.degenerateGram i j)
  | PSum.inr hGram =>
      match checkAllGrid g (fun i j => (linkXTable.get i).get j ≠ 0) with
      | PSum.inl ⟨⟨i, j⟩, _⟩ => .invalid (.vanishingLinkX i j)
      | PSum.inr hLinkX =>
          match checkAllGrid g (fun i j => (linkYTable.get i).get j ≠ 0) with
          | PSum.inl ⟨⟨i, j⟩, _⟩ => .invalid (.vanishingLinkY i j)
          | PSum.inr hLinkY =>
              let links : LinkConfig g :=
                { linkX := fun i j => (linkXTable.get i).get j
                  linkY := fun i j => (linkYTable.get i).get j
                  linkX_ne_zero := hLinkX
                  linkY_ne_zero := hLinkY }
              match checkAllGrid g (fun i j => 0 < (links.holonomy i j).re) with
              | PSum.inl ⟨⟨i, j⟩, _⟩ => .invalid (.nonPositivePlaquette i j)
              | PSum.inr hHol =>
                  .certified
                    { frames := frames
                      gramPosDef := hGram
                      links := links
                      links_eq_X := hX
                      links_eq_Y := hY
                      plaquette_re_pos := hHol }

/-- Specification equality for cached table lookup. -/
theorem table_lookup_eq {nx ny : Nat} {α : Type} (f : Fin nx → Fin ny → α) (i : Fin nx) (j : Fin ny) :
    ((Data.Vector.Basic.vectorOfFn fun a => Data.Vector.Basic.vectorOfFn fun b => f a b).get i).get j =
      f i j := by
  rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]

/-- Certify a rational Chern bundle directly from a cached `nx × ny` table of unnormalized
`n × r` rational frames, computing each edge link determinant once. -/
@[expose] def prepareFromTable {g : Grid} {n r : Nat}
    (framesTable : Data.Vector (Data.Vector (Rectangular Canonical n r) g.ny) g.nx) :
    PrepareOutcome g n r :=
  let frames : Fin g.nx → Fin g.ny → Rectangular Canonical n r :=
    fun i j => (framesTable.get i).get j
  let linkXTable := Data.Vector.Basic.vectorOfFn fun i =>
    Data.Vector.Basic.vectorOfFn fun j => linkDet (frames i j) (frames (g.nextX i) j)
  let linkYTable := Data.Vector.Basic.vectorOfFn fun i =>
    Data.Vector.Basic.vectorOfFn fun j => linkDet (frames i j) (frames i (g.nextY j))
  prepareFromTables frames linkXTable linkYTable
    (table_lookup_eq fun i j => linkDet (frames i j) (frames (g.nextX i) j))
    (table_lookup_eq fun i j => linkDet (frames i j) (frames i (g.nextY j)))

/-- Certify a rational Chern bundle directly from any grid of unnormalized `n × r` rational frames. -/
@[expose] def prepareFromFrames {g : Grid} {n r : Nat}
    (frames : Fin g.nx → Fin g.ny → Rectangular Canonical n r) :
    PrepareOutcome g n r :=
  prepareFromTable (Data.Vector.Basic.vectorOfFn fun i =>
    Data.Vector.Basic.vectorOfFn fun j => frames i j)

/-- Construct unnormalized rational occupied-band frames `V_p = P_k(p) E_p` on a `TorusMesh g`
from a gapped bivariate Bloch `Symbol n` using Roberts rational matrix-sign iteration at depth
`extraSteps + 1`, caching each vertex frame once before running `prepareFromTable`. -/
@[expose] def prepare {g : Grid} {n r : Nat}
    (H : Symbol n) (mesh : TorusMesh g)
    {c gap : Rational} (hc : 0 < c) (hgapPos : 0 < gap)
    (hGap : ∀ z₁ z₂, normSq z₁ = 1 → normSq z₂ = 1 → ∀ v,
      gap * Purelib.LinearAlgebra.Gaussian.Norm.vector v ≤
        Purelib.LinearAlgebra.Gaussian.Norm.vector
          (Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector (H.eval z₁ z₂) v))
    (extraSteps : Nat)
    (probes : Fin g.nx → Fin g.ny → Rectangular Canonical n r) :
    PrepareOutcome g n r :=
  let framesTable : Data.Vector (Data.Vector (Rectangular Canonical n r) g.ny) g.nx :=
    Data.Vector.Basic.vectorOfFn fun i => Data.Vector.Basic.vectorOfFn fun j =>
      let z₁ := mesh.zX i
      let z₂ := mesh.zY j
      let hz₁ := mesh.zX_unit i
      let hz₂ := mesh.zY_unit j
      let it := SignIteration.iterate (H.eval z₁ z₂) (H.hermitian z₁ z₂ hz₁ hz₂)
        hc hgapPos (hGap z₁ z₂ hz₁ hz₂) (eval_action_upper H hz₁ hz₂) extraSteps
      mulSparseRight it.proj (probes i j)
  prepareFromTable framesTable

/-! ## Intrinsic invariance theorems (probes, depth, mesh, homotopy, direct sum) -/

/-- Raw-frame `GL_r(ℚ(i))` gauge invariance: replacing every frame `V_p` by `V_p M_p` for any
invertible (not necessarily unitary!) `M_p ∈ GL_r(ℚ(i))` preserves `discreteChern` identically,
with zero Gram positive-definiteness or plaquette-positivity assumptions! -/
theorem chern_independent_of_frames_exact {g : Grid} {n r : Nat}
    (frames₁ frames₂ : Fin g.nx → Fin g.ny → Rectangular Canonical n r)
    (links₁ links₂ : LinkConfig g)
    (hX₁ : ∀ i j, links₁.linkX i j = linkDet (frames₁ i j) (frames₁ (g.nextX i) j))
    (hY₁ : ∀ i j, links₁.linkY i j = linkDet (frames₁ i j) (frames₁ i (g.nextY j)))
    (hX₂ : ∀ i j, links₂.linkX i j = linkDet (frames₂ i j) (frames₂ (g.nextX i) j))
    (hY₂ : ∀ i j, links₂.linkY i j = linkDet (frames₂ i j) (frames₂ i (g.nextY j)))
    (M : Fin g.nx → Fin g.ny → SquareMatrix Canonical r)
    (hMdet : ∀ i j, scalarDeterminant r (M i j) ≠ 0)
    (hRel : ∀ i j, frames₂ i j = Rectangular.mul (frames₁ i j) (M i j)) :
    discreteChern links₂ = discreteChern links₁ := by
  let lam : Fin g.nx → Fin g.ny → Canonical := fun i j => scalarDeterminant r (M i j)
  have hEq : discreteChern links₂ = discreteChern (links₁.gaugeTransform lam hMdet) := by
    apply chern_eq_of_links_eq
    · intro i j
      rw [hX₂, hRel i j, hRel (g.nextX i) j, linkDet_gauge]
      change _ = conj (lam i j) * links₁.linkX i j * lam (g.nextX i) j
      rw [hX₁]
    · intro i j
      rw [hY₂, hRel i j, hRel i (g.nextY j), linkDet_gauge]
      change _ = conj (lam i j) * links₁.linkY i j * lam i (g.nextY j)
      rw [hY₁]
  rw [hEq, chern_gauge_invariant]

/-- Exact probe/frame invariance: replacing every frame `V_p` by `V_p M_p` for any invertible
(not necessarily unitary!) `M_p ∈ GL_r(ℚ(i))` preserves `chernNumber` identically. -/
theorem chern_independent_of_probes_exact {g : Grid} {n r : Nat}
    (cert₁ cert₂ : ChernCertificate g n r)
    (M : Fin g.nx → Fin g.ny → SquareMatrix Canonical r)
    (hMdet : ∀ i j, scalarDeterminant r (M i j) ≠ 0)
    (hRel : ∀ i j, cert₂.frames i j = Rectangular.mul (cert₁.frames i j) (M i j)) :
    cert₂.chernNumber = cert₁.chernNumber :=
  chern_independent_of_frames_exact cert₁.frames cert₂.frames cert₁.links cert₂.links
    cert₁.links_eq_X cert₁.links_eq_Y cert₂.links_eq_X cert₂.links_eq_Y M hMdet hRel

private theorem canonical_real_mul (a b : Rational) :
    (⟨a, 0⟩ : Canonical) * ⟨b, 0⟩ = ⟨a * b, 0⟩ := by
  apply Gaussian.Basic.ext
  · change a * b - 0 * 0 = a * b; ring0
  · change a * 0 + 0 * b = 0; ring0

private theorem canonical_normSq_pos {z : Canonical} (hz : z ≠ 0) : 0 < Canonical.normSq z := by
  have h := Gaussian.Norm.Basic.normSq_pos hz
  rwa [Gaussian.Norm.Basic.normSq_eq_canonical] at h

private theorem gauged_holonomy_re_pos (l00 l10 l11 l01 u1 u2 u3 u4 : Canonical)
    (h00 : l00 ≠ 0) (h10 : l10 ≠ 0) (h11 : l11 ≠ 0) (h01 : l01 ≠ 0)
    (hHol : 0 < (u1 * u2 * conj u3 * conj u4).re) :
    0 < ((conj l00 * u1 * l10) * (conj l10 * u2 * l11) *
      conj (conj l01 * u3 * l11) * conj (conj l00 * u4 * l01)).re := by
  have hScale :
      (conj l00 * u1 * l10) * (conj l10 * u2 * l11) *
        conj (conj l01 * u3 * l11) * conj (conj l00 * u4 * l01) =
      ⟨Canonical.normSq l00 * Canonical.normSq l10 *
        Canonical.normSq l11 * Canonical.normSq l01, 0⟩ *
        (u1 * u2 * conj u3 * conj u4) := by
    rw [conj_mul, conj_mul, conj_conj, conj_mul, conj_mul, conj_conj]
    have hRe :
        conj l00 * u1 * l10 * (conj l10 * u2 * l11) *
          (l01 * conj u3 * conj l11) * (l00 * conj u4 * conj l01) =
        (l00 * conj l00) * (l10 * conj l10) * (l11 * conj l11) * (l01 * conj l01) *
          (u1 * u2 * conj u3 * conj u4) := by ring0
    have hMulConj : ∀ z : Canonical, z * conj z = ⟨Canonical.normSq z, 0⟩ := fun z =>
      Canonical.mul_conj z
    rw [hRe, hMulConj, hMulConj, hMulConj, hMulConj,
      canonical_real_mul, canonical_real_mul, canonical_real_mul]
  rw [hScale]
  have hProdPos : 0 < Canonical.normSq l00 * Canonical.normSq l10 *
      Canonical.normSq l11 * Canonical.normSq l01 :=
    mul_pos_direct (mul_pos_direct (mul_pos_direct
      (canonical_normSq_pos h00) (canonical_normSq_pos h10))
      (canonical_normSq_pos h11)) (canonical_normSq_pos h01)
  have hre : (⟨Canonical.normSq l00 * Canonical.normSq l10 *
      Canonical.normSq l11 * Canonical.normSq l01, 0⟩ * (u1 * u2 * conj u3 * conj u4)).re =
      (Canonical.normSq l00 * Canonical.normSq l10 *
      Canonical.normSq l11 * Canonical.normSq l01) * (u1 * u2 * conj u3 * conj u4).re := by
    change _ * _ - 0 * _ = _; ring0
  rw [hre]
  exact mul_pos_direct hProdPos hHol

/-- Perturbed probe invariance (covering approximate Roberts projections): if `cert₂` agrees
with a `GL_r(ℚ(i))` gauge transform of `cert₁` up to edge ratios lying in `InSmallSector`,
then `cert₂.chernNumber = cert₁.chernNumber`. -/
theorem chern_independent_of_probes {g : Grid} {n r : Nat}
    (cert₁ cert₂ : ChernCertificate g n r)
    (M : Fin g.nx → Fin g.ny → SquareMatrix Canonical r)
    (hMdet : ∀ i j, scalarDeterminant r (M i j) ≠ 0)
    (dX dY : Fin g.nx → Fin g.ny → Canonical)
    (hdX : ∀ i j, InSmallSector (dX i j))
    (hdY : ∀ i j, InSmallSector (dY i j))
    (hXeq : ∀ i j, cert₂.links.linkX i j =
      (conj (scalarDeterminant r (M i j)) * cert₁.links.linkX i j *
        scalarDeterminant r (M (g.nextX i) j)) * dX i j)
    (hYeq : ∀ i j, cert₂.links.linkY i j =
      (conj (scalarDeterminant r (M i j)) * cert₁.links.linkY i j *
        scalarDeterminant r (M i (g.nextY j))) * dY i j) :
    cert₂.chernNumber = cert₁.chernNumber := by
  unfold ChernCertificate.chernNumber
  let lam : Fin g.nx → Fin g.ny → Canonical := fun i j => scalarDeterminant r (M i j)
  let gauged := cert₁.links.gaugeTransform lam hMdet
  have hdXnz : ∀ i j, dX i j ≠ 0 := fun i j h0 => by
    have hre := (hdX i j).1; rw [h0] at hre; exact hre.2 (le_refl 0)
  have hdYnz : ∀ i j, dY i j ≠ 0 := fun i j h0 => by
    have hre := (hdY i j).1; rw [h0] at hre; exact hre.2 (le_refl 0)
  have hHolGauged : ∀ i j, 0 < (gauged.holonomy i j).re := fun i j =>
    gauged_holonomy_re_pos
      (lam i j) (lam (g.nextX i) j) (lam (g.nextX i) (g.nextY j)) (lam i (g.nextY j))
      (cert₁.links.linkX i j) (cert₁.links.linkY (g.nextX i) j)
      (cert₁.links.linkX i (g.nextY j)) (cert₁.links.linkY i j)
      (hMdet i j) (hMdet (g.nextX i) j) (hMdet (g.nextX i) (g.nextY j)) (hMdet i (g.nextY j))
      (cert₁.plaquette_re_pos i j)
  have hPert := chern_perturbation_invariant gauged dX dY hdX hdY hHolGauged
  have hEq : discreteChern cert₂.links = discreteChern (gauged.perturb dX dY hdXnz hdYnz) :=
    chern_eq_of_links_eq cert₂.links (gauged.perturb dX dY hdXnz hdYnz) hXeq hYeq
  rw [hEq, hPert, chern_gauge_invariant]

/-- Independence of Roberts sign-iteration depth beyond the certified perturbation basin:
if two certified link tables on the same grid differ by edge ratios in `InSmallSector`,
their Chern numbers are identical. -/
theorem chern_independent_of_depth {g : Grid} {n r : Nat}
    (cert₁ cert₂ : ChernCertificate g n r)
    (dX dY : Fin g.nx → Fin g.ny → Canonical)
    (hdX : ∀ i j, InSmallSector (dX i j))
    (hdY : ∀ i j, InSmallSector (dY i j))
    (hXeq : ∀ i j, cert₂.links.linkX i j = cert₁.links.linkX i j * dX i j)
    (hYeq : ∀ i j, cert₂.links.linkY i j = cert₁.links.linkY i j * dY i j) :
    cert₂.chernNumber = cert₁.chernNumber := by
  unfold ChernCertificate.chernNumber
  have hdXnz : ∀ i j, dX i j ≠ 0 := fun i j h0 => by
    have hre := (hdX i j).1; rw [h0] at hre; exact hre.2 (le_refl 0)
  have hdYnz : ∀ i j, dY i j ≠ 0 := fun i j h0 => by
    have hre := (hdY i j).1; rw [h0] at hre; exact hre.2 (le_refl 0)
  have hEq : discreteChern cert₂.links = discreteChern (cert₁.links.perturb dX dY hdXnz hdYnz) :=
    chern_eq_of_links_eq cert₂.links (cert₁.links.perturb dX dY hdXnz hdYnz) hXeq hYeq
  rw [hEq, chern_perturbation_invariant cert₁.links dX dY hdX hdY cert₁.plaquette_re_pos]

set_option genInjectivity false in
/-- Single certified mesh-refinement step preserving `discreteChern` (row split, column split,
cyclic shift, or small-sector link perturbation). -/
inductive MeshEquiv : {g₁ g₂ : Grid} → LinkConfig g₁ → LinkConfig g₂ → Prop where
  /-- Reflexivity. -/
  | refl {g : Grid} (cfg : LinkConfig g) : MeshEquiv cfg cfg
  /-- Symmetry. -/
  | symm {g₁ g₂ : Grid} {c₁ : LinkConfig g₁} {c₂ : LinkConfig g₂} :
      MeshEquiv c₁ c₂ → MeshEquiv c₂ c₁
  /-- Transitivity. -/
  | trans {g₁ g₂ g₃ : Grid} {c₁ : LinkConfig g₁} {c₂ : LinkConfig g₂} {c₃ : LinkConfig g₃} :
      MeshEquiv c₁ c₂ → MeshEquiv c₂ c₃ → MeshEquiv c₁ c₃
  /-- Cyclic horizontal shift. -/
  | shiftX {g : Grid} (cfg : LinkConfig g) : MeshEquiv cfg cfg.shiftX
  /-- Cyclic vertical shift. -/
  | shiftY {g : Grid} (cfg : LinkConfig g) : MeshEquiv cfg cfg.shiftY
  /-- Small-sector edge perturbation with `Re h_□ > 0`. -/
  | perturb {g : Grid} (cfg : LinkConfig g) (dX dY : Fin g.nx → Fin g.ny → Canonical)
      (hdX : ∀ i j, InSmallSector (dX i j)) (hdY : ∀ i j, InSmallSector (dY i j))
      (hHol : ∀ i j, 0 < (cfg.holonomy i j).re) :
      MeshEquiv cfg (cfg.perturb dX dY (fun i j => inSmallSector_ne_zero (hdX i j))
        (fun i j => inSmallSector_ne_zero (hdY i j)))
  /-- Certified last-row subdivision with `Re h_sub > 0`. -/
  | splitLastRow {g : Grid} (cfg : LinkConfig g) (aY bY vX : Fin g.nx → Canonical)
      (haY : ∀ i, aY i ≠ 0) (hbY : ∀ i, bY i ≠ 0) (hvX : ∀ i, vX i ≠ 0)
      (hfac : ∀ i, aY i * bY i = cfg.linkY i ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩)
      (hBotPos : ∀ i : Fin g.nx,
        0 < (cfg.linkX i ⟨g.ny - 1, Nat.sub_lt g.hy (by decide)⟩ * aY (g.nextX i) *
          conj (vX i) * conj (aY i)).re)
      (hTopPos : ∀ i : Fin g.nx,
        0 < (vX i * bY (g.nextX i) * conj (cfg.linkX i ⟨0, g.hy⟩) * conj (bY i)).re) :
      MeshEquiv cfg (cfg.splitLastRow aY bY vX haY hbY hvX)
  /-- Certified last-column subdivision with `Re h_sub > 0` (no coarse plaquette assumption!). -/
  | splitLastCol {g : Grid} (cfg : LinkConfig g) (aX bX vY : Fin g.ny → Canonical)
      (haX : ∀ j, aX j ≠ 0) (hbX : ∀ j, bX j ≠ 0) (hvY : ∀ j, vY j ≠ 0)
      (hfac : ∀ j, aX j * bX j = cfg.linkX ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j)
      (hLeftPos : ∀ j : Fin g.ny,
        0 < (cfg.linkY ⟨g.nx - 1, Nat.sub_lt g.hx (by decide)⟩ j * aX (g.nextY j) *
          conj (vY j) * conj (aX j)).re)
      (hRightPos : ∀ j : Fin g.ny,
        0 < (vY j * bX (g.nextY j) * conj (cfg.linkY ⟨0, g.hx⟩ j) * conj (bX j)).re) :
      MeshEquiv cfg (cfg.splitLastCol aX bX vY haX hbX hvY)

/-- Mesh-refinement invariance: any two certified torus meshes connected by a common refinement
chain (`MeshEquiv`, e.g., refining both to their common union grid) yield the exact same
integer Chern number. -/
theorem chern_independent_of_mesh {g₁ g₂ : Grid} {c₁ : LinkConfig g₁} {c₂ : LinkConfig g₂}
    (h : MeshEquiv c₁ c₂) : discreteChern c₁ = discreteChern c₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | shiftX cfg => exact (chern_shiftX cfg).symm
  | shiftY cfg => exact (chern_shiftY cfg).symm
  | perturb cfg dX dY hdX hdY hHol =>
      exact (chern_perturbation_invariant cfg dX dY hdX hdY hHol).symm
  | splitLastRow cfg aY bY vX haY hbY hvX hfac hBotPos hTopPos =>
      exact (chern_splitLastRow_invariant cfg aY bY vX haY hbY hvX hfac hBotPos hTopPos).symm
  | splitLastCol cfg aX bX vY haX hbX hvY hfac hLeftPos hRightPos =>
      exact (chern_splitLastCol_invariant cfg aX bX vY haX hbX hvY hfac
        hLeftPos hRightPos).symm

/-- Gapped rational homotopy invariance: across any finite sequence `chain : Fin (m + 1) → LinkConfig g`
where each step has `0 < (holonomy i j).re` and edge link ratios in `InSmallSector`, the endpoint
Chern numbers are strictly equal. -/
theorem chern_homotopy_invariant {g : Grid} :
    ∀ {m : Nat} (chain : Fin (m + 1) → LinkConfig g),
      (∀ s : Fin m, ∀ i j, 0 < ((chain s.castSucc).holonomy i j).re) →
      (∀ s : Fin m, ∃ dX dY : Fin g.nx → Fin g.ny → Canonical,
        (∀ i j, InSmallSector (dX i j)) ∧ (∀ i j, InSmallSector (dY i j)) ∧
        (∀ i j, (chain s.succ).linkX i j = (chain s.castSucc).linkX i j * dX i j) ∧
        (∀ i j, (chain s.succ).linkY i j = (chain s.castSucc).linkY i j * dY i j)) →
      discreteChern (chain (Fin.last m)) = discreteChern (chain 0)
  | 0, _, _, _ => rfl
  | m + 1, chain, hHol, hStep => by
      have hPrev : discreteChern (chain (Fin.last m).castSucc) = discreteChern (chain 0) :=
        chern_homotopy_invariant (fun s : Fin (m + 1) => chain s.castSucc)
          (fun s => hHol s.castSucc) (fun s => hStep s.castSucc)
      rcases hStep (Fin.last m) with ⟨dX, dY, hdX, hdY, hXeq, hYeq⟩
      have hdXnz : ∀ i j, dX i j ≠ 0 := fun i j h0 => by
        have hre := (hdX i j).1; rw [h0] at hre; exact hre.2 (le_refl 0)
      have hdYnz : ∀ i j, dY i j ≠ 0 := fun i j h0 => by
        have hre := (hdY i j).1; rw [h0] at hre; exact hre.2 (le_refl 0)
      have hLastEq : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      have hPert := chern_perturbation_invariant (chain (Fin.last m).castSucc) dX dY hdX hdY
        (hHol (Fin.last m))
      have hEq : discreteChern (chain (Fin.last (m + 1))) =
          discreteChern ((chain (Fin.last m).castSucc).perturb dX dY hdXnz hdYnz) := by
        rw [← hLastEq]
        exact chern_eq_of_links_eq _ _ hXeq hYeq
      rw [hEq, hPert, hPrev]

/-- Direct-sum additivity: forming the block direct sum `V₁ ⊕ V₂` of two certified rational
Chern bundles on the same torus grid yields link determinants `ũ₁ * ũ₂` and exact integer
Chern sum `C(V₁ ⊕ V₂) = C(V₁) + C(V₂)`. -/
theorem chern_directSum {g : Grid} {n₁ r₁ n₂ r₂ : Nat}
    (cert₁ : ChernCertificate g n₁ r₁) (cert₂ : ChernCertificate g n₂ r₂) :
    let framesSum := fun i j => directSumFrame (cert₁.frames i j) (cert₂.frames i j)
    let linksSum : LinkConfig g :=
      { linkX := fun i j => linkDet (framesSum i j) (framesSum (g.nextX i) j)
        linkY := fun i j => linkDet (framesSum i j) (framesSum i (g.nextY j))
        linkX_ne_zero := fun i j => by
          dsimp only [framesSum]
          rw [linkDet_directSumFrame, ← cert₁.links_eq_X, ← cert₂.links_eq_X]
          exact Gaussian.Field.mul_ne_zero_direct (cert₁.links.linkX_ne_zero i j)
            (cert₂.links.linkX_ne_zero i j)
        linkY_ne_zero := fun i j => by
          dsimp only [framesSum]
          rw [linkDet_directSumFrame, ← cert₁.links_eq_Y, ← cert₂.links_eq_Y]
          exact Gaussian.Field.mul_ne_zero_direct (cert₁.links.linkY_ne_zero i j)
            (cert₂.links.linkY_ne_zero i j) }
    discreteChern linksSum = cert₁.chernNumber + cert₂.chernNumber := by
  intro framesSum linksSum
  have hEq : discreteChern linksSum = discreteChern (cert₁.links.mul cert₂.links) := by
    apply chern_eq_of_links_eq
    · intro i j
      dsimp only [linksSum, framesSum]
      rw [linkDet_directSumFrame, ← cert₁.links_eq_X, ← cert₂.links_eq_X]; rfl
    · intro i j
      dsimp only [linksSum, framesSum]
      rw [linkDet_directSumFrame, ← cert₁.links_eq_Y, ← cert₂.links_eq_Y]; rfl
  rw [hEq, chern_mul_add_of_re_pos cert₁.links cert₂.links cert₁.plaquette_re_pos cert₂.plaquette_re_pos]
  rfl

end

end Purelib.Topology.Chern.Prepare
