module

public import Purelib.Polynomial.Laurent.Matrix
public import Purelib.Polynomial.Laurent.Crossing
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.LinearAlgebra.SpectralFlow.Suspension.Bounds
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive 1D discrete bulk–boundary correspondence for chiral Bloch Hamiltonians

Models finite-range 1D chiral Bloch Hamiltonians
`H_Bloch(z) = [[0, h(z)], [h*(z), 0]]` with off-diagonal `n × n` matrix Laurent
symbol `h(z)` and certified unit-circle bulk gap (`MatrixComparison h` / coupled
`BlockRecurrence h`). Proves chiral anticommutation, unit-circle Hermiticity,
exact bulk-gap equivalence `normSq (det H_Bloch(z)) = (normSq (det h(z)))^2`,
the constructive bulk–boundary index theorem
`dim ker_A T_{H_Bloch} - dim ker_B T_{H_Bloch} = -winding(det h)`,
stability under bulk-gapped 1-parameter deformations, and exact edge-mode jump
laws across topological phase transitions via `Laurent.Crossing`.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.BulkBoundary

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Basic.Canonical (normSq_zero)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul identity)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint adjoint_apply)
open Purelib.LinearAlgebra.SpectralFlow.Suspension (detDiffBound detDiffBound_nonneg scalarDeterminant_diff_normSq_le)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Matrix
open Purelib.Polynomial.Laurent.Crossing (EndpointLedger CrossingInventory IsolatedCrossingInventory)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Data.Int.Arithmetic (eq_of_mul_eq_mul_left)
open Purelib.Polynomial.Winding.Circle.Comparison (raw_eq_of_eval_eq raw_eq_of_close)

/-! ## Block chiral Bloch Hamiltonian `H_Bloch(z) = [[0, h(z)], [h*(z), 0]]` -/

/-- Split an index `i : Fin (n + n)` into upper `Fin.castAdd n` or lower `Fin.natAdd n`. -/
private theorem fin_add_split {n : Nat} {P : Fin (n + n) → Prop}
    (hL : ∀ i : Fin n, P (Fin.castAdd n i)) (hR : ∀ j : Fin n, P (Fin.natAdd n j))
    (k : Fin (n + n)) : P k := by
  by_cases h : k.val < n
  · have hEq : k = Fin.castAdd n ⟨k.val, h⟩ := Fin.ext rfl
    rw [hEq]; exact hL ⟨k.val, h⟩
  · have hEq : k = Fin.natAdd n ⟨k.val - n, by omega0⟩ := Fin.ext (by change k.val = n + (k.val - n); omega0)
    rw [hEq]; exact hR ⟨k.val - n, by omega0⟩

/-- Split a finite sum over `Fin (n + n)` into its upper and lower `Fin n` halves. -/
private theorem sumFin_add_half {n : Nat} (f : Fin (n + n) → Canonical) :
    sumFin f = sumFin (fun i : Fin n => f (Fin.castAdd n i)) + sumFin (fun j : Fin n => f (Fin.natAdd n j)) := by
  have aux : ∀ (m k : Nat) (g : Fin (m + k) → Canonical),
      sumFin g = sumFin (fun i : Fin m => g (Fin.castAdd k i)) + sumFin (fun j : Fin k => g (Fin.natAdd m j)) := by
    intro m k g
    induction m with
    | zero =>
        change sumFin g = 0 + sumFin (fun j : Fin k => g (Fin.natAdd 0 j))
        have hEq : ∀ (a : Nat) (h : a = k) (v : Fin a → Canonical),
            sumFin v = sumFin (fun j : Fin k => v ⟨j.val, h ▸ j.isLt⟩) := by
          intro a h v; subst h; rfl
        have hS : sumFin g = sumFin (fun j : Fin k => g (Fin.natAdd 0 j)) :=
          (hEq (0 + k) (Nat.zero_add k) g).trans
            (sumFin_congr fun j => congrArg g (Fin.ext (by change j.val = 0 + j.val; omega0)))
        exact hS.trans (zero_add _).symm
    | succ r ih =>
        have hSucc : (r + 1) + k = (r + k) + 1 := by omega0
        have hStep : sumFin g = g ⟨0, by omega0⟩ +
            sumFin (fun idx : Fin (r + k) => g ⟨idx.val + 1, by omega0⟩) := by
          have h1 : ∀ (a : Nat) (h : a = r + k + 1) (v : Fin a → Canonical),
              sumFin v = v ⟨0, h ▸ Nat.zero_lt_succ _⟩ +
                sumFin (fun idx : Fin (r + k) => v ⟨idx.val + 1, h ▸ Nat.succ_lt_succ idx.isLt⟩) := by
            intro a h v; subst h; rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]; rfl
          exact h1 ((r + 1) + k) hSucc g
        have hHead : g ⟨0, by omega0⟩ = g (Fin.castAdd k (0 : Fin (r + 1))) :=
          congrArg g (Fin.ext rfl)
        have hTailL : sumFin (fun i : Fin r => g ⟨(Fin.castAdd k i).val + 1, by omega0⟩) =
            sumFin (fun i : Fin r => g (Fin.castAdd k i.succ)) :=
          sumFin_congr fun i => congrArg g (Fin.ext rfl)
        have hTailR : sumFin (fun j : Fin k => g ⟨(Fin.natAdd r j).val + 1, by omega0⟩) =
            sumFin (fun j : Fin k => g (Fin.natAdd (r + 1) j)) :=
          sumFin_congr fun j => congrArg g (Fin.ext (by change (r + j.val) + 1 = (r + 1) + j.val; omega0))
        calc
          sumFin g = g ⟨0, by omega0⟩ + sumFin (fun idx : Fin (r + k) => g ⟨idx.val + 1, by omega0⟩) := hStep
          _ = g ⟨0, by omega0⟩ +
                (sumFin (fun i : Fin r => g ⟨(Fin.castAdd k i).val + 1, by omega0⟩) +
                 sumFin (fun j : Fin k => g ⟨(Fin.natAdd r j).val + 1, by omega0⟩)) := by
                rw [ih (fun idx : Fin (r + k) => g ⟨idx.val + 1, by omega0⟩)]
          _ = (g (Fin.castAdd k (0 : Fin (r + 1))) + sumFin (fun i : Fin r => g (Fin.castAdd k i.succ))) +
                sumFin (fun j : Fin k => g (Fin.natAdd (r + 1) j)) := by
                rw [hHead, hTailL, hTailR, add_assoc]
          _ = sumFin (fun i : Fin (r + 1) => g (Fin.castAdd k i)) +
                sumFin (fun j : Fin k => g (Fin.natAdd (r + 1) j)) := by
                rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
  exact aux n n f

/-- Build the `2n × 2n` chiral Bloch Hamiltonian matrix Laurent symbol
`H_Bloch(z) = [[0, h(z)], [h*(z), 0]]` from an `n × n` off-diagonal block `h : MatrixLaurent n`. -/
@[expose] def chiralBlochHamiltonian {n : Nat} (h : MatrixLaurent n) : MatrixLaurent (n + n) :=
  ⟨matrixOfFn fun r c =>
    if hr : r.val < n then
      if hc : c.val < n then ⟨[]⟩
      else h.entries ⟨r.val, hr⟩ ⟨c.val - n, by omega0⟩
    else
      if hc : c.val < n then h.adjointSymbol.entries ⟨r.val - n, by omega0⟩ ⟨c.val, hc⟩
      else ⟨[]⟩⟩

/-- Chiral grading matrix `C = diag(I_n, -I_n)` on `Canonical^(n + n)`. -/
@[expose] def chiralOperator (n : Nat) : SquareMatrix Canonical (n + n) :=
  block (identity : SquareMatrix Canonical n)
    (Rectangular.ofFn fun _ _ => 0)
    (Rectangular.ofFn fun _ _ => 0)
    (SquareMatrix.Arithmetic.scale (-1 : Canonical) identity)

/-- Scalar off-diagonal chiral block matrix `[[0, A], [B, 0]]`. -/
@[expose] def scalarChiralBlock {n : Nat} (A B : SquareMatrix Canonical n) : SquareMatrix Canonical (n + n) :=
  block (matrixOfFn fun _ _ => 0) (Rectangular.ofFn fun r c => A r c)
    (Rectangular.ofFn fun r c => B r c) (matrixOfFn fun _ _ => 0)

/-- Evaluating `chiralBlochHamiltonian h` on any unit-circle point `z` (`normSq z = 1`) yields
the exact Hermitian off-diagonal block matrix `[[0, h(z)], [h(z)*, 0]]`. -/
theorem eval_chiralBlochHamiltonian_unit {n : Nat} (h : MatrixLaurent n)
    {z : Canonical} (hUnit : normSq z = 1) :
    (chiralBlochHamiltonian h).eval z = scalarChiralBlock (h.eval z) (adjoint (h.eval z)) := by
  apply SquareMatrix.matrix_ext
  refine fin_add_split (fun r => ?_) (fun r => ?_)
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · have hr : (Fin.castAdd n r).val < n := r.isLt
      have hc : (Fin.castAdd n c).val < n := c.isLt
      rw [MatrixLaurent.eval_apply]; unfold chiralBlochHamiltonian scalarChiralBlock
      rw [matrixOfFn_apply, block_ll, matrixOfFn_apply, dite_eq_left hr, dite_eq_left hc]; rfl
    · have hr : (Fin.castAdd n r).val < n := r.isLt
      have hnc : ¬((Fin.natAdd n c).val < n) := by change ¬(n + c.val < n); omega0
      rw [MatrixLaurent.eval_apply]; unfold chiralBlochHamiltonian scalarChiralBlock
      rw [matrixOfFn_apply, block_lr, Rectangular.ofFn_apply, dite_eq_left hr, dite_eq_right hnc,
        MatrixLaurent.eval_apply]
      have hIdxR : (⟨(Fin.castAdd n r).val, hr⟩ : Fin n) = r := Fin.ext rfl
      have hIdxC : (⟨(Fin.natAdd n c).val - n, by change n + c.val - n < n; omega0⟩ : Fin n) = c :=
        Fin.ext (by change n + c.val - n = c.val; omega0)
      rw [hIdxR, hIdxC]
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · have hnr : ¬((Fin.natAdd n r).val < n) := by change ¬(n + r.val < n); omega0
      have hc : (Fin.castAdd n c).val < n := c.isLt
      rw [MatrixLaurent.eval_apply]; unfold chiralBlochHamiltonian scalarChiralBlock
      rw [matrixOfFn_apply, block_rl, Rectangular.ofFn_apply, dite_eq_right hnr, dite_eq_left hc]
      have hIdxR : (⟨(Fin.natAdd n r).val - n, by change n + r.val - n < n; omega0⟩ : Fin n) = r :=
        Fin.ext (by change n + r.val - n = r.val; omega0)
      have hIdxC : (⟨(Fin.castAdd n c).val, hc⟩ : Fin n) = c := Fin.ext rfl
      rw [hIdxR, hIdxC, ← MatrixLaurent.eval_apply, h.eval_adjointSymbol_unit hUnit]
    · have hnr : ¬((Fin.natAdd n r).val < n) := by change ¬(n + r.val < n); omega0
      have hnc : ¬((Fin.natAdd n c).val < n) := by change ¬(n + c.val < n); omega0
      rw [MatrixLaurent.eval_apply]; unfold chiralBlochHamiltonian scalarChiralBlock
      rw [matrixOfFn_apply, block_rr, matrixOfFn_apply, dite_eq_right hnr, dite_eq_right hnc]; rfl

/-- `chiralBlochHamiltonian h` is Hermitian at every unit-circle point `z ∈ S¹`. -/
theorem chiralBlochHamiltonian_hermitian_unit {n : Nat} (h : MatrixLaurent n)
    {z : Canonical} (hUnit : normSq z = 1) :
    IsHermitian ((chiralBlochHamiltonian h).eval z) := by
  rw [eval_chiralBlochHamiltonian_unit h hUnit]
  refine fin_add_split (fun r => ?_) (fun r => ?_)
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · unfold scalarChiralBlock
      rw [block_ll, block_ll, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero]
    · unfold scalarChiralBlock
      rw [block_lr, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply, adjoint_apply,
        Gaussian.Basic.conj_conj]
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · unfold scalarChiralBlock
      rw [block_rl, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply, adjoint_apply]
    · unfold scalarChiralBlock
      rw [block_rr, block_rr, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero]

/-- **Chiral symmetry anticommutation law:**
`C * H_Bloch(z) + H_Bloch(z) * C = 0` for every unit-circle point `z ∈ S¹`. -/
theorem chiral_anticommute_unit {n : Nat} (h : MatrixLaurent n)
    {z : Canonical} (hUnit : normSq z = 1) :
    SquareMatrix.add (mul (chiralOperator n) ((chiralBlochHamiltonian h).eval z))
      (mul ((chiralBlochHamiltonian h).eval z) (chiralOperator n)) =
      matrixOfFn fun _ _ => 0 := by
  rw [eval_chiralBlochHamiltonian_unit h hUnit]
  let A := h.eval z
  let B := adjoint (h.eval z)
  have hIdMul (r c : Fin n) (M : SquareMatrix Canonical n) :
      sumFin (fun k : Fin n => (identity : SquareMatrix Canonical n) r k * M k c) = M r c := by
    have h := congrArg (fun X : SquareMatrix Canonical n => X r c) (MatrixLaurent.scalar_identity_mul M)
    rwa [SquareMatrix.Multiplication.mul_apply] at h
  have hMulId (r c : Fin n) (M : SquareMatrix Canonical n) :
      sumFin (fun k : Fin n => M r k * (identity : SquareMatrix Canonical n) k c) = M r c := by
    have h := congrArg (fun X : SquareMatrix Canonical n => X r c) (MatrixLaurent.scalar_mul_identity M)
    rwa [SquareMatrix.Multiplication.mul_apply] at h
  apply SquareMatrix.matrix_ext
  refine fin_add_split (fun r => ?_) (fun r => ?_)
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
        SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply,
        sumFin_add_half, sumFin_add_half]
      have z1 : sumFin (fun k : Fin n => chiralOperator n (Fin.castAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_ll, matrixOfFn_apply, mul_zero]
      have z2 : sumFin (fun k : Fin n => chiralOperator n (Fin.castAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_lr, Rectangular.ofFn_apply, zero_mul]
      have z3 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.castAdd n k) *
          chiralOperator n (Fin.castAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_ll, matrixOfFn_apply, zero_mul]
      have z4 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.natAdd n k) *
          chiralOperator n (Fin.natAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_rl, Rectangular.ofFn_apply, mul_zero]
      rw [z1, z2, z3, z4]; ring1
    · rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
        SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply,
        sumFin_add_half, sumFin_add_half]
      have t1 : sumFin (fun k : Fin n => chiralOperator n (Fin.castAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.natAdd n c)) = A r c := by
        have hC : sumFin (fun k : Fin n => chiralOperator n (Fin.castAdd n r) (Fin.castAdd n k) *
            scalarChiralBlock A B (Fin.castAdd n k) (Fin.natAdd n c)) =
            sumFin (fun k : Fin n => (identity : SquareMatrix Canonical n) r k * A k c) :=
          sumFin_congr fun k => by
            unfold chiralOperator scalarChiralBlock; rw [block_ll, block_lr, Rectangular.ofFn_apply]
        rw [hC, hIdMul]
      have z2 : sumFin (fun k : Fin n => chiralOperator n (Fin.castAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_lr, Rectangular.ofFn_apply, zero_mul]
      have z3 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.castAdd n k) *
          chiralOperator n (Fin.castAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_lr, Rectangular.ofFn_apply, mul_zero]
      have t4 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.natAdd n k) *
          chiralOperator n (Fin.natAdd n k) (Fin.natAdd n c)) = -A r c := by
        have hC : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.natAdd n k) *
            chiralOperator n (Fin.natAdd n k) (Fin.natAdd n c)) =
            sumFin (fun k : Fin n => (-1 : Canonical) * (A r k * (identity : SquareMatrix Canonical n) k c)) :=
          sumFin_congr fun k => by
            unfold chiralOperator scalarChiralBlock
            rw [block_lr, block_rr, Rectangular.ofFn_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
        rw [hC, Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left, hMulId]; ring1
      rw [t1, z2, z3, t4]; ring1
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
        SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply,
        sumFin_add_half, sumFin_add_half]
      have z1 : sumFin (fun k : Fin n => chiralOperator n (Fin.natAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_rl, Rectangular.ofFn_apply, zero_mul]
      have t2 : sumFin (fun k : Fin n => chiralOperator n (Fin.natAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.castAdd n c)) = -B r c := by
        have hC : sumFin (fun k : Fin n => chiralOperator n (Fin.natAdd n r) (Fin.natAdd n k) *
            scalarChiralBlock A B (Fin.natAdd n k) (Fin.castAdd n c)) =
            sumFin (fun k : Fin n => (-1 : Canonical) * ((identity : SquareMatrix Canonical n) r k * B k c)) :=
          sumFin_congr fun k => by
            unfold chiralOperator scalarChiralBlock
            rw [block_rr, block_rl, Rectangular.ofFn_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
        rw [hC, Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left, hIdMul]; ring1
      have t3 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.castAdd n k) *
          chiralOperator n (Fin.castAdd n k) (Fin.castAdd n c)) = B r c := by
        have hC : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.castAdd n k) *
            chiralOperator n (Fin.castAdd n k) (Fin.castAdd n c)) =
            sumFin (fun k : Fin n => B r k * (identity : SquareMatrix Canonical n) k c) :=
          sumFin_congr fun k => by
            unfold chiralOperator scalarChiralBlock; rw [block_rl, block_ll, Rectangular.ofFn_apply]
        rw [hC, hMulId]
      have z4 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.natAdd n k) *
          chiralOperator n (Fin.natAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_rl, Rectangular.ofFn_apply, mul_zero]
      rw [z1, t2, t3, z4]; ring1
    · rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
        SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply,
        sumFin_add_half, sumFin_add_half]
      have z1 : sumFin (fun k : Fin n => chiralOperator n (Fin.natAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_rl, Rectangular.ofFn_apply, zero_mul]
      have z2 : sumFin (fun k : Fin n => chiralOperator n (Fin.natAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_rr, matrixOfFn_apply, mul_zero]
      have z3 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.castAdd n k) *
          chiralOperator n (Fin.castAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold chiralOperator; rw [block_lr, Rectangular.ofFn_apply, mul_zero]
      have z4 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.natAdd n k) *
          chiralOperator n (Fin.natAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_rr, matrixOfFn_apply, zero_mul]
      rw [z1, z2, z3, z4]; ring1

/-- Exact block square `[[0, A], [B, 0]]^2 = [[A B, 0], [0, B A]]`. -/
private theorem scalarChiralBlock_sq {n : Nat} (A B : SquareMatrix Canonical n) :
    mul (scalarChiralBlock A B) (scalarChiralBlock A B) =
      block (mul A B) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) (mul B A) := by
  apply SquareMatrix.matrix_ext
  refine fin_add_split (fun r => ?_) (fun r => ?_)
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · rw [SquareMatrix.Multiplication.mul_apply, sumFin_add_half, block_ll, SquareMatrix.Multiplication.mul_apply]
      have z1 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_ll, matrixOfFn_apply, zero_mul]
      have t2 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.castAdd n c)) =
          sumFin (fun k : Fin n => A r k * B k c) :=
        sumFin_congr fun k => by
          unfold scalarChiralBlock; rw [block_lr, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      rw [z1, t2, zero_add]
    · rw [SquareMatrix.Multiplication.mul_apply, sumFin_add_half, block_lr, Rectangular.ofFn_apply]
      have z1 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_ll, matrixOfFn_apply, zero_mul]
      have z2 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.castAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_rr, matrixOfFn_apply, mul_zero]
      rw [z1, z2, add_zero]
  · refine fin_add_split (fun c => ?_) (fun c => ?_)
    · rw [SquareMatrix.Multiplication.mul_apply, sumFin_add_half, block_rl, Rectangular.ofFn_apply]
      have z1 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_ll, matrixOfFn_apply, mul_zero]
      have z2 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.castAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_rr, matrixOfFn_apply, zero_mul]
      rw [z1, z2, add_zero]
    · rw [SquareMatrix.Multiplication.mul_apply, sumFin_add_half, block_rr, SquareMatrix.Multiplication.mul_apply]
      have t1 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.castAdd n k) *
          scalarChiralBlock A B (Fin.castAdd n k) (Fin.natAdd n c)) =
          sumFin (fun k : Fin n => B r k * A k c) :=
        sumFin_congr fun k => by
          unfold scalarChiralBlock; rw [block_rl, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      have z2 : sumFin (fun k : Fin n => scalarChiralBlock A B (Fin.natAdd n r) (Fin.natAdd n k) *
          scalarChiralBlock A B (Fin.natAdd n k) (Fin.natAdd n c)) = 0 := by
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        unfold scalarChiralBlock; rw [block_rr, matrixOfFn_apply, zero_mul]
      rw [t1, z2, add_zero]

/-- **Bulk-gap determinant identity on `S¹`:**
`normSq (det H_Bloch(z)) = (normSq (det h(z)))^2` for every unit-circle point `z ∈ S¹`.
In particular, `H_Bloch(z)` is bulk-gapped on `S¹` iff `det h(z)` is unit-circle boundary-clear. -/
theorem chiralBlochHamiltonian_det_normSq_unit {n : Nat} (h : MatrixLaurent n)
    {z : Canonical} (hUnit : normSq z = 1) :
    normSq (scalarDeterminant (n + n) ((chiralBlochHamiltonian h).eval z)) =
      (normSq (scalarDeterminant n (h.eval z))) ^ 2 := by
  rw [eval_chiralBlochHamiltonian_unit h hUnit]
  let A := h.eval z
  let lhs := normSq (scalarDeterminant (n + n) (scalarChiralBlock A (adjoint A)))
  let rhs := (normSq (scalarDeterminant n A)) ^ 2
  have hSq : lhs * lhs = rhs * rhs := by
    have hDetSq : scalarDeterminant (n + n) (scalarChiralBlock A (adjoint A)) *
        scalarDeterminant (n + n) (scalarChiralBlock A (adjoint A)) =
        (scalarDeterminant n A * conj (scalarDeterminant n A)) *
          (conj (scalarDeterminant n A) * scalarDeterminant n A) := by
      rw [← scalarDeterminant_mul, scalarChiralBlock_sq, scalarDeterminant_blockUpper,
        scalarDeterminant_mul, scalarDeterminant_mul, scalarDeterminant_adjoint]
    unfold lhs rhs
    rw [← Gaussian.Norm.Basic.normSq_mul, hDetSq, Gaussian.Norm.Basic.normSq_mul,
      Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_conj]
    ring1
  have hDiff : (lhs - rhs) * (lhs + rhs) = 0 := by
    calc (lhs - rhs) * (lhs + rhs) = lhs * lhs - rhs * rhs := by ring1
      _ = rhs * rhs - rhs * rhs := by rw [hSq]
      _ = 0 := by ring1
  have hLhsNn : 0 ≤ lhs := Gaussian.Norm.Basic.normSq_nonneg _
  have hRhsNn : 0 ≤ rhs := sq_nonneg_direct _
  by_cases hPos : (0 : Rational) < lhs + rhs
  · have hSub0 : lhs - rhs = 0 :=
      Rat.Fraction.Field.mul_right_cancel_of_ne hPos.ne.symm (hDiff.trans (zero_mul _).symm)
    calc lhs = (lhs - rhs) + rhs := by ring1
      _ = 0 + rhs := by rw [hSub0]
      _ = rhs := zero_add _
  · have hSumLe0 : lhs + rhs ≤ 0 := le_of_not_gt hPos
    have hL0 : lhs = 0 := by
      have hLe : lhs ≤ 0 := by
        have h1 := add_le_add_direct (Basic.le_refl lhs) hRhsNn
        rw [add_zero] at h1; exact h1.trans hSumLe0
      exact Basic.le_antisymm lhs 0 hLe hLhsNn
    have hR0 : rhs = 0 := by
      have hLe : rhs ≤ 0 := by
        have h1 := add_le_add_direct hLhsNn (Basic.le_refl rhs)
        rw [zero_add] at h1; exact h1.trans hSumLe0
      exact Basic.le_antisymm rhs 0 hLe hRhsNn
    exact hL0.trans hR0.symm

/-! ## Half-line Toeplitz chiral Hamiltonian and exact edge-mode models -/

/-- Action of the half-line chiral Toeplitz Hamiltonian `T_{H_Bloch}` on a paired sublattice
wavefunction `(ψB, ψA)`:
- upper output (sublattice `B`): `(T_h ψA)_m`
- lower output (sublattice `A`): `(T_{h*} ψB)_m`.
Zero-energy sublattice-`A` edge states satisfy `T_h ψA = 0`; zero-energy sublattice-`B`
edge states satisfy `T_{h*} ψB = 0` (`≅ coker T_h`). -/
@[expose] def halfLineChiralApply {n : Nat} (h : MatrixLaurent n)
    (ψB ψA : Nat → Data.Vector Canonical n) (m : Nat) :
    Data.Vector Canonical n × Data.Vector Canonical n :=
  (toeplitzApply h ψA m, toeplitzApply h.adjointSymbol ψB m)

set_option genInjectivity false in
/-- Bulk-gapped 1D chiral Bloch Hamiltonian model retaining the off-diagonal symbol `h`,
its complete `MatrixComparison h` (bulk winding and Fredholm boundary index), and certified
whole-circle bulk gap on `H_Bloch(z) = [[0, h(z)], [h*(z), 0]]`. -/
structure ChiralBlochModel {n : Nat} (h : MatrixLaurent n) : Type 1 where
  /-- Complete matrix Laurent–Toeplitz comparison certifying bulk gap and winding of `det h`. -/
  comparison : MatrixComparison h

constructive_injectivity ChiralBlochModel

namespace ChiralBlochModel

/-- Construct a `ChiralBlochModel h` from a whole-circle bulk gap lower bound on `normSq (det h(z))`. -/
def ofBulkGap {n : Nat} (h : MatrixLaurent n) (bound : Rational) (hPos : 0 < bound)
    (hLower : ∀ z : Canonical, z.normSq = 1 → bound ≤ normSq (h.detSymbol.eval z)) :
    ChiralBlochModel h :=
  ⟨MatrixComparison.ofDetBound h bound hPos hLower⟩

/-- Construct a `ChiralBlochModel h` from a `Certificate h.detPoly`. -/
def prepare {n : Nat} (h : MatrixLaurent n) (hCert : Certificate h.detPoly) : ChiralBlochModel h :=
  ⟨MatrixComparison.prepare h hCert⟩

/-- Bulk topological winding number `winding(det h)` on the Brillouin zone `S¹`. -/
@[expose] def bulkWinding {n : Nat} {h : MatrixLaurent n} (m : ChiralBlochModel h) : Int :=
  m.comparison.detWinding

/-- Signed half-line chiral edge index `dim ker_A T_{H_Bloch} - dim ker_B T_{H_Bloch}`. -/
@[expose] def chiralEdgeIndex {n : Nat} {h : MatrixLaurent n} (m : ChiralBlochModel h) : Int :=
  m.comparison.index

/-- Certified whole-circle bulk gap lower bound on the full `2n × 2n` chiral Hamiltonian `H_Bloch(z)`:
`m.comparison.detPolyCert.bound ^ 2 ≤ normSq (det H_Bloch(z))` on `S¹`. -/
theorem bulk_hamiltonian_det_gap {n : Nat} {h : MatrixLaurent n} (m : ChiralBlochModel h)
    {z : Canonical} (hUnit : z.normSq = 1) :
    m.comparison.detPolyCert.bound ^ 2 ≤
      normSq (scalarDeterminant (n + n) ((chiralBlochHamiltonian h).eval z)) := by
  have hz : z ≠ 0 := by
    intro h0; rw [h0, normSq_zero] at hUnit; exact (by decide : (0 : Rational) ≠ 1) hUnit
  have hUnit' : normSq z = 1 := (Gaussian.Norm.Basic.normSq_eq_canonical z).trans hUnit
  rw [chiralBlochHamiltonian_det_normSq_unit h hUnit']
  have hDet : m.comparison.detPolyCert.bound ≤ normSq (scalarDeterminant n (h.eval z)) := by
    have hLow := m.comparison.detPolyCert.lower z hUnit
    have hPow1 : normSq (z ^ (n * h.poleBound)) = 1 := by
      rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
    rw [h.eval_detPoly z hz, Gaussian.Norm.Basic.normSq_mul, hPow1, one_mul] at hLow
    exact hLow
  rw [pow_two, pow_two]
  exact mul_le_mul_direct hDet hDet m.comparison.detPolyCert.positive.le
    (Gaussian.Norm.Basic.normSq_nonneg _)

/-- **Constructive 1D bulk–boundary correspondence theorem:**
`m.chiralEdgeIndex = -m.bulkWinding`. -/
theorem chiral_edge_index_eq_neg_bulk_winding {n : Nat} {h : MatrixLaurent n} (m : ChiralBlochModel h) :
    m.chiralEdgeIndex = -m.bulkWinding :=
  m.comparison.index_eq_neg_winding_det

/-- Stacking two uncoupled 1D chiral chains (`h₁ ⊕ h₂`) adds their chiral edge indices. -/
theorem directSum_chiralEdgeIndex {m n : Nat} {h1 : MatrixLaurent m} {h2 : MatrixLaurent n}
    (m1 : ChiralBlochModel h1) (m2 : ChiralBlochModel h2)
    (mSum : ChiralBlochModel (h1.directSum h2)) :
    mSum.chiralEdgeIndex = m1.chiralEdgeIndex + m2.chiralEdgeIndex :=
  MatrixComparison.directSum_index m1.comparison m2.comparison mSum.comparison

/-- Swapping sublattices `A ↔ B` replaces `h` by `h*` and negates the chiral edge index. -/
theorem sublatticeSwap_chiralEdgeIndex {n : Nat} {h : MatrixLaurent n}
    (m : ChiralBlochModel h) (mAdj : ChiralBlochModel h.adjointSymbol) :
    mAdj.chiralEdgeIndex = -m.chiralEdgeIndex :=
  MatrixComparison.adjoint_index m.comparison mAdj.comparison

end ChiralBlochModel

set_option genInjectivity false in
/-- Complete half-line edge-mode realization of a 1D chiral Bloch Hamiltonian retaining the
coupled `BlockRecurrence h` normal form, explicit sublattice-`A` (`ker T_h`) and sublattice-`B`
(`coker T_h ≅ ker T_{h*}`) edge-mode dimensions, startup vectors, and dual edge functionals. -/
structure ChiralBlochRecurrence {n : Nat} (h : MatrixLaurent n) : Type 1 where
  /-- Coupled block recurrence normal form for the off-diagonal block `h`. -/
  recurrence : BlockRecurrence h
  /-- Associated bulk-gapped `ChiralBlochModel h` reusing `recurrence`. -/
  model : ChiralBlochModel h
  /-- Agreement of `model.comparison` with `MatrixComparison.ofBlockRecurrence recurrence`. -/
  model_eq : model = ⟨MatrixComparison.ofBlockRecurrence recurrence⟩

constructive_injectivity ChiralBlochRecurrence

namespace ChiralBlochRecurrence

/-- Build a complete `ChiralBlochRecurrence h` from a coupled `BlockRecurrence h`. -/
def ofBlockRecurrence {n : Nat} {h : MatrixLaurent n} (rec : BlockRecurrence h) :
    ChiralBlochRecurrence h :=
  ⟨rec, ⟨MatrixComparison.ofBlockRecurrence rec⟩, rfl⟩

/-- Exact dimension `dim ker_A T_{H_Bloch} = dim ker T_h` of zero-energy edge modes on sublattice `A`. -/
@[expose] def sublatticeAEdgeDim {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h) : Nat :=
  r.recurrence.kernelDim

/-- Exact dimension `dim ker_B T_{H_Bloch} = dim coker T_h` of zero-energy edge modes on sublattice `B`. -/
@[expose] def sublatticeBEdgeDim {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h) : Nat :=
  r.recurrence.cokerDim

/-- Explicit startup polynomial vector for any sublattice-`A` zero-energy edge mode. -/
@[expose] def sublatticeAEdgeStartup {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h)
    (coords : Data.Vector Canonical r.sublatticeAEdgeDim) (j : Fin n) : DensePolynomial Canonical :=
  r.recurrence.kernelStartup coords j

/-- Every constructed sublattice-`A` edge-mode startup vector satisfies exact inside-factor divisibility. -/
theorem sublatticeAEdgeStartup_divisible {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h)
    (coords : Data.Vector Canonical r.sublatticeAEdgeDim) (i : Fin n) (z : Canonical) :
    sumFin (fun j : Fin n => (r.recurrence.diag.u i j).eval z * (r.sublatticeAEdgeStartup coords j).eval z) =
      (r.recurrence.kernelQuotient coords i).eval z * (r.recurrence.splits i).inside.eval z :=
  r.recurrence.kernelStartup_divisible coords i z

/-- Distinct free edge-mode coordinates yield distinct sublattice-`A` startup polynomial vectors. -/
theorem sublatticeAEdgeStartup_injective {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h)
    (c₁ c₂ : Data.Vector Canonical r.sublatticeAEdgeDim)
    (hEq : ∀ (j : Fin n) (z : Canonical),
      (r.sublatticeAEdgeStartup c₁ j).eval z = (r.sublatticeAEdgeStartup c₂ j).eval z) :
    c₁ = c₂ :=
  r.recurrence.kernelStartup_injective c₁ c₂ hEq

/-- Every sublattice-`A` startup polynomial vector of degree `< h.poleBound` satisfying inside-factor
divisibility is uniquely realized by `r.sublatticeAEdgeStartup coords`. -/
theorem sublatticeAEdgeStartup_complete {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h)
    (s q : Fin n → DensePolynomial Canonical)
    (hLen : ∀ j : Fin n, (s j).coeffs.length ≤ h.poleBound)
    (hDiv : ∀ (i : Fin n) (z : Canonical),
      sumFin (fun j : Fin n => (r.recurrence.diag.u i j).eval z * (s j).eval z) =
        (q i).eval z * (r.recurrence.splits i).inside.eval z) :
    ∃ coords : Data.Vector Canonical r.sublatticeAEdgeDim,
      (∀ (j : Fin n) (z : Canonical), (s j).eval z = (r.sublatticeAEdgeStartup coords j).eval z) ∧
      (∀ other : Data.Vector Canonical r.sublatticeAEdgeDim,
        (∀ (j : Fin n) (z : Canonical), (s j).eval z = (r.sublatticeAEdgeStartup other j).eval z) →
        other = coords) :=
  r.recurrence.kernelStartup_complete s q hLen hDiv

/-- Bulk topological winding number `winding(det h)`. -/
@[expose] def bulkWinding {n : Nat} {h : MatrixLaurent n} (r : ChiralBlochRecurrence h) : Int :=
  r.model.bulkWinding

/-- **Constructive half-line bulk–boundary correspondence theorem (explicit sublattice dimensions):**
`dim ker_A T_{H_Bloch} - dim ker_B T_{H_Bloch} = -winding(det h)`. -/
theorem chiral_edge_index_eq_neg_bulk_winding {n : Nat} {h : MatrixLaurent n}
    (r : ChiralBlochRecurrence h) :
    (r.sublatticeAEdgeDim : Int) - (r.sublatticeBEdgeDim : Int) = -r.bulkWinding := by
  unfold sublatticeAEdgeDim sublatticeBEdgeDim bulkWinding ChiralBlochModel.bulkWinding
  rw [r.model_eq]
  exact MatrixComparison.blockRecurrence_index_eq_neg_winding_det r.recurrence

/-- Agreement between the coupled sublattice edge-mode difference and `r.model.chiralEdgeIndex`. -/
theorem sublattice_diff_eq_model_index {n : Nat} {h : MatrixLaurent n}
    (r : ChiralBlochRecurrence h) :
    (r.sublatticeAEdgeDim : Int) - (r.sublatticeBEdgeDim : Int) = r.model.chiralEdgeIndex := by
  rw [r.chiral_edge_index_eq_neg_bulk_winding, r.model.chiral_edge_index_eq_neg_bulk_winding]
  rfl

/-- Minimum protected number of zero-energy edge modes: if `bulkWinding < 0`, sublattice `A` hosts
at least `-bulkWinding` edge modes; if `0 < bulkWinding`, sublattice `B` hosts at least `bulkWinding`. -/
theorem protected_edge_mode_lower_bounds {n : Nat} {h : MatrixLaurent n}
    (r : ChiralBlochRecurrence h) :
    (-r.bulkWinding ≤ (r.sublatticeAEdgeDim : Int)) ∧ (r.bulkWinding ≤ (r.sublatticeBEdgeDim : Int)) := by
  have hIdx := r.chiral_edge_index_eq_neg_bulk_winding
  constructor
  · exact Purelib.Data.Int.Order.le_intro r.sublatticeBEdgeDim (by rw [← hIdx]; ring1)
  · exact Purelib.Data.Int.Order.le_intro r.sublatticeAEdgeDim (by
      have hNeg : r.bulkWinding = (r.sublatticeBEdgeDim : Int) - (r.sublatticeAEdgeDim : Int) := by
        calc r.bulkWinding = -(-r.bulkWinding) := by ring1
          _ = -((r.sublatticeAEdgeDim : Int) - (r.sublatticeBEdgeDim : Int)) := by rw [← hIdx]
          _ = (r.sublatticeBEdgeDim : Int) - (r.sublatticeAEdgeDim : Int) := by ring1
      rw [hNeg]; ring1)

/-- Exact duality between a coupled `BlockRecurrence h` and a coupled `BlockRecurrence h*`:
`(dim ker T_h - dim coker T_h) = -(dim ker T_{h*} - dim coker T_{h*})`. -/
theorem adjoint_recurrence_duality {n : Nat} {h : MatrixLaurent n}
    (r : ChiralBlochRecurrence h) (rAdj : ChiralBlochRecurrence h.adjointSymbol) :
    (r.sublatticeAEdgeDim : Int) - (r.sublatticeBEdgeDim : Int) =
      -((rAdj.sublatticeAEdgeDim : Int) - (rAdj.sublatticeBEdgeDim : Int)) := by
  rw [r.sublattice_diff_eq_model_index, rAdj.sublattice_diff_eq_model_index,
    r.model.sublatticeSwap_chiralEdgeIndex rAdj.model, neg_neg]

end ChiralBlochRecurrence

/-! ## Bulk-gapped deformation stability and topological phase-transition jump laws -/

/-- Positive natural upper bound `N : Nat` (`1 ≤ N`) with `a ≤ (N : Rational)`. -/
private def ratCeilPos (a : Rational) : Nat :=
  match a.num with
  | .ofNat k => k + 1
  | .negSucc _ => 1

private theorem ratCeilPos_pos (a : Rational) : 0 < ratCeilPos a := by
  unfold ratCeilPos; cases a.num <;> exact Nat.succ_pos _

private theorem rat_le_ratCeilPos (a : Rational) : a ≤ ((ratCeilPos a : Nat) : Rational) := by
  change a.num * ((ratCeilPos a : Rational).den : Int) ≤ (ratCeilPos a : Rational).num * (a.den : Int)
  rw [Rat.Fraction.Cast.natCast_eq_fromInt]
  change a.num * 1 ≤ (ratCeilPos a : Int) * (a.den : Int)
  rw [Purelib.Data.Int.Arithmetic.mul_one]
  unfold ratCeilPos
  cases hNum : a.num with
  | ofNat k =>
      dsimp only
      have hDen : 0 < a.den := a.den_pos
      cases hD : a.den with
      | zero => rw [hD] at hDen; exact False.elim (Nat.lt_irrefl 0 hDen)
      | succ r =>
          change (k : Int) ≤ (((k + 1) * (r + 1) : Nat) : Int)
          apply Purelib.Data.Int.Order.natCast_le_iff.mpr
          have hStep : k + 1 ≤ (k + 1) * (r + 1) := by
            clear hD hDen
            induction r with
            | zero => rw [Nat.mul_one]
            | succ s ih => rw [Nat.mul_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)
          exact Nat.le_trans (Nat.le_succ k) hStep
  | negSucc k =>
      dsimp only
      apply Purelib.Data.Int.Order.le_intro (k + 1 + a.den)
      change Int.negSucc k + ((k + 1 + a.den : Nat) : Int) = (1 : Int) * (a.den : Int)
      rw [Int.natCast_add, Int.natCast_add, Int.negSucc_eq]
      ring1

/-- **Bulk-gapped 1-parameter deformation stability of the chiral edge index:**
any 1-parameter family `u ↦ h(u)` on `u ∈ [0, 1]` maintaining a uniform bulk determinant gap
`margin > 0`, uniform entry bound `val`, and uniform Lipschitz bound `lip` on `S¹`
preserves the half-line chiral edge index `m0.chiralEdgeIndex = m1.chiralEdgeIndex`. -/
theorem chiral_edge_index_deform_stable {n : Nat} (fam : Rational → MatrixLaurent n)
    (margin val lip : Rational) (marginPos : 0 < margin)
    (hGap : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ z : Canonical, z.normSq = 1 →
      margin ≤ normSq ((fam u).detSymbol.eval z))
    (hVal : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ z : Canonical, z.normSq = 1 →
      ∀ r c, normSq ((fam u).eval z r c) ≤ val)
    (hLip : ∀ u1 u2, (0 : Rational) ≤ u1 ∧ u1 ≤ 1 → (0 : Rational) ≤ u2 ∧ u2 ≤ 1 →
      ∀ z : Canonical, z.normSq = 1 →
      ∀ r c, normSq ((fam u2).eval z r c - (fam u1).eval z r c) ≤ lip * (u2 - u1) ^ 2)
    (m0 : ChiralBlochModel (fam 0)) (m1 : ChiralBlochModel (fam 1)) :
    m0.chiralEdgeIndex = m1.chiralEdgeIndex := by
  by_cases hn : n = 0
  · subst hn
    unfold ChiralBlochModel.chiralEdgeIndex
    exact (MatrixComparison.index_eq_of_det_eval_eq m0.comparison m1.comparison fun z hUnit => by
      have hz : z ≠ 0 := by
        intro h0; rw [h0, normSq_zero] at hUnit; exact (by decide : (0 : Rational) ≠ 1) hUnit
      rw [(fam 1).eval_detSymbol z hz, (fam 0).eval_detSymbol z hz]
      rfl).symm
  have hNPos0 : 0 < n := Nat.pos_of_ne_zero hn
  let i0 : Fin n := ⟨0, hNPos0⟩
  have h1Unit : (1 : Canonical).normSq = 1 := by decide
  have h0In : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 := ⟨Basic.le_refl 0, by decide⟩
  have h1In : (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 := ⟨by decide, Basic.le_refl 1⟩
  have valNonneg : 0 ≤ val :=
    (Gaussian.Norm.Basic.normSq_nonneg _).trans (hVal 0 h0In 1 h1Unit i0 i0)
  have lipNonneg : 0 ≤ lip := by
    have hL1 := hLip 0 1 h0In h1In 1 h1Unit i0 i0
    have hSq1 : ((1 : Rational) - 0) ^ 2 = 1 := by decide
    rw [hSq1, mul_one] at hL1
    exact (Gaussian.Norm.Basic.normSq_nonneg _).trans hL1
  let L : Rational := detDiffBound n val * lip
  have LNonneg : 0 ≤ L := mul_nonneg_direct (detDiffBound_nonneg n valNonneg) lipNonneg
  let N : Nat := ratCeilPos (16 * L / margin)
  have hNPos : 0 < N := ratCeilPos_pos (16 * L / margin)
  have hNRatPos : (0 : Rational) < (N : Rational) := Rat.Fraction.Cast.Order.natCast_lt_direct hNPos
  have divLePos : ∀ {a b d : Rational}, a ≤ b → 0 < d → a / d ≤ b / d := fun hab hd => by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact mul_le_mul_of_nonneg_right_direct hab (inv_pos_direct hd).le
  have hStepBound : L * ((1 : Rational) / (N : Rational)) ^ 2 ≤ margin / 16 := by
    have hGe : 16 * L / margin ≤ (N : Rational) := rat_le_ratCeilPos (16 * L / margin)
    have h1LeN : (1 : Rational) ≤ (N : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct hNPos
    have hInvSq : ((1 : Rational) / (N : Rational)) ^ 2 ≤ (1 : Rational) / (N : Rational) := by
      have hInvLe1 : (1 : Rational) / (N : Rational) ≤ 1 := by
        have h := divLePos h1LeN hNRatPos
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
          Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm] at h
        rwa [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h0 : 0 ≤ (1 : Rational) / (N : Rational) := div_nonneg_direct (by decide) hNRatPos.le
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_left_direct hInvLe1 h0).trans_eq (mul_one _)
    have h1 := mul_le_mul_of_nonneg_left_direct hInvSq LNonneg
    have hMul := mul_le_mul_of_nonneg_right_direct hGe marginPos.le
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
      Rat.Fraction.Field.inv_mul_cancel _ marginPos.ne.symm, mul_one] at hMul
    have h2 : L * ((1 : Rational) / (N : Rational)) ≤ margin / 16 := by
      have hDivN := mul_le_mul_of_nonneg_right_direct hMul (inv_pos_direct hNRatPos).le
      have hDiv16 := mul_le_mul_of_nonneg_right_direct hDivN (by decide : (0 : Rational) ≤ (16 : Rational)⁻¹)
      have hL : 16 * L * (N : Rational)⁻¹ * (16 : Rational)⁻¹ = L * ((1 : Rational) / (N : Rational)) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hc : (16 : Rational) * (16 : Rational)⁻¹ = 1 := by decide
        calc
          16 * L * (N : Rational)⁻¹ * (16 : Rational)⁻¹ = (16 * (16 : Rational)⁻¹) * (L * (N : Rational)⁻¹) := by ring1
          _ = 1 * (L * (N : Rational)⁻¹) := by rw [hc]
          _ = L * (1 * (N : Rational)⁻¹) := by ring1
      have hR : (N : Rational) * margin * (N : Rational)⁻¹ * (16 : Rational)⁻¹ = margin / 16 := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        calc
          (N : Rational) * margin * (N : Rational)⁻¹ * (16 : Rational)⁻¹ =
              ((N : Rational) * (N : Rational)⁻¹) * (margin * (16 : Rational)⁻¹) := by ring1
          _ = 1 * (margin * (16 : Rational)⁻¹) := by rw [Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm]
          _ = margin * (16 : Rational)⁻¹ := one_mul _
      rwa [hL, hR] at hDiv16
    exact h1.trans h2
  let certAt (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) : Certificate (fam u).detPoly :=
    { bound := margin
      positive := marginPos
      lower := fun z hUnit => by
        have hz : z ≠ 0 := by
          intro h0; rw [h0, normSq_zero] at hUnit; exact (by decide : (0 : Rational) ≠ 1) hUnit
        have hPow1 : normSq (z ^ (n * (fam u).poleBound)) = 1 := by
          rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
        rw [(fam u).eval_detPoly z hz, ← (fam u).eval_detSymbol z hz,
          Gaussian.Norm.Basic.normSq_mul, hPow1, one_mul]
        exact hGap u hu z hUnit }
  let gridPt (k : Nat) : Rational := (k : Rational) / (N : Rational)
  let rawWindingAt (u : Rational) : Int :=
    Winding.Circle.raw (Boundary.Substitutions.prepare (fam u).detPoly) -
      4 * ((n * (fam u).poleBound : Nat) : Int)
  have gridMem (k : Nat) (hk : k ≤ N) : (0 : Rational) ≤ gridPt k ∧ gridPt k ≤ 1 := by
    unfold gridPt
    constructor
    · exact div_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) hNRatPos.le
    · have hLe : (k : Rational) ≤ (N : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct hk
      have h := divLePos hLe hNRatPos
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm] at h
      rwa [Rat.Fraction.Field.div_eq_mul_inv_direct]
  have gridStep (k : Nat) (hk : k + 1 ≤ N) :
      rawWindingAt (gridPt (k + 1)) = rawWindingAt (gridPt k) := by
    have hk0 := gridMem k (Nat.le_of_succ_le hk)
    have hk1 := gridMem (k + 1) hk
    let F0 := fam (gridPt k)
    let F1 := fam (gridPt (k + 1))
    let s0 := DensePolynomial.shift (n * F1.poleBound) F0.detPoly
    let s1 := DensePolynomial.shift (n * F0.poleBound) F1.detPoly
    have hClose : (certAt (gridPt k) hk0).shift (n * F1.poleBound) |>.Close s1 := by
      intro z hUnit
      have hz : z ≠ 0 := by
        intro h0; rw [h0, normSq_zero] at hUnit; exact (by decide : (0 : Rational) ≠ 1) hUnit
      change normSq (s1.eval z - s0.eval z) ≤ margin / 16
      unfold s0 s1
      rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, F0.eval_detPoly z hz, F1.eval_detPoly z hz]
      have hFact :
          z ^ (n * F1.poleBound) * scalarDeterminant n (F1.eval z) * z ^ (n * F0.poleBound) -
          z ^ (n * F0.poleBound) * scalarDeterminant n (F0.eval z) * z ^ (n * F1.poleBound) =
          (z ^ (n * F0.poleBound) * z ^ (n * F1.poleBound)) *
            (scalarDeterminant n (F1.eval z) - scalarDeterminant n (F0.eval z)) := by ring1
      rw [hFact, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
      have hP0 : normSq (z ^ (n * F0.poleBound)) = 1 := by
        rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
      have hP1 : normSq (z ^ (n * F1.poleBound)) = 1 := by
        rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
      rw [hP0, hP1, one_mul, one_mul]
      have hDiffStep : gridPt (k + 1) - gridPt k = (1 : Rational) / (N : Rational) := by
        unfold gridPt
        rw [Rat.Fraction.Cast.natCast_add_direct k 1,
          Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
          Rat.Fraction.Field.div_eq_mul_inv_direct]
        change ((k : Rational) + 1) * (N : Rational)⁻¹ - (k : Rational) * (N : Rational)⁻¹ =
          1 * (N : Rational)⁻¹
        ring1
      have hDiffDet := scalarDeterminant_diff_normSq_le n (F0.eval z) (F1.eval z)
        valNonneg (mul_nonneg_direct lipNonneg (sq_nonneg_direct ((1 : Rational) / (N : Rational))))
        (hVal _ hk0 z hUnit) (hVal _ hk1 z hUnit)
        (fun r c => by
          have hL := hLip (gridPt k) (gridPt (k + 1)) hk0 hk1 z hUnit r c
          rwa [hDiffStep] at hL)
      exact (hDiffDet.trans_eq (by unfold L; ring1)).trans hStepBound
    have hRawClose := raw_eq_of_close ((certAt (gridPt k) hk0).shift (n * F1.poleBound))
      (Boundary.Substitutions.prepare s0) (Boundary.Substitutions.prepare s1) hClose
    have hSh0 := Winding.Circle.raw_shift (certAt (gridPt k) hk0)
      (Boundary.Substitutions.prepare F0.detPoly) (n * F1.poleBound) (Boundary.Substitutions.prepare s0)
    have hSh1 := Winding.Circle.raw_shift (certAt (gridPt (k + 1)) hk1)
      (Boundary.Substitutions.prepare F1.detPoly) (n * F0.poleBound) (Boundary.Substitutions.prepare s1)
    unfold rawWindingAt
    change Winding.Circle.raw (Boundary.Substitutions.prepare F1.detPoly) - 4 * ((n * F1.poleBound : Nat) : Int) =
      Winding.Circle.raw (Boundary.Substitutions.prepare F0.detPoly) - 4 * ((n * F0.poleBound : Nat) : Int)
    have hEqSh : Winding.Circle.raw (Boundary.Substitutions.prepare F1.detPoly) + 4 * ((n * F0.poleBound : Nat) : Int) =
        Winding.Circle.raw (Boundary.Substitutions.prepare F0.detPoly) + 4 * ((n * F1.poleBound : Nat) : Int) := by
      rw [← hSh1, hRawClose, hSh0]
    omega0
  have hInd : ∀ k : Nat, k ≤ N → rawWindingAt (gridPt k) = rawWindingAt (gridPt 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih => exact (gridStep m hk).trans (ih (Nat.le_of_succ_le hk))
  have hRawEq := hInd N (Nat.le_refl N)
  have hPt0 : gridPt 0 = 0 := by
    unfold gridPt; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; exact zero_mul _
  have hPtN : gridPt N = 1 := by
    unfold gridPt; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm
  rw [hPt0, hPtN] at hRawEq
  have hW0 := detCircle_winding_eq_detPoly_raw m0.comparison.detPolyCert m0.comparison.detNormalized
    m0.comparison.detPaths m0.comparison.detClearance m0.comparison.detCircle
  have hW1 := detCircle_winding_eq_detPoly_raw m1.comparison.detPolyCert m1.comparison.detNormalized
    m1.comparison.detPaths m1.comparison.detClearance m1.comparison.detCircle
  rw [m0.chiral_edge_index_eq_neg_bulk_winding, m1.chiral_edge_index_eq_neg_bulk_winding]
  apply congrArg Neg.neg
  unfold ChiralBlochModel.bulkWinding MatrixComparison.detWinding
  apply eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
  rw [hW0, hW1]
  exact hRawEq.symm

/-- Whenever a bulk-gapped `ChiralBlochModel h` has `h.detSymbol` agreeing on `S¹` with a scalar
`EndpointLedger path t`, its chiral edge index equals `ep.ledger.index`. -/
theorem chiralEdgeIndex_eq_endpointLedger {n : Nat} {h : MatrixLaurent n}
    (m : ChiralBlochModel h) {path : Laurent.Path} {t : Rational}
    (ep : EndpointLedger path t)
    (hDetEq : ∀ z : Canonical, z.normSq = 1 → h.detSymbol.eval z = (path.symbol t).eval z) :
    m.chiralEdgeIndex = ep.ledger.index := by
  rw [m.chiral_edge_index_eq_neg_bulk_winding, ep.ledger.index_eq_neg_winding]
  apply congrArg Neg.neg
  let lhs := DensePolynomial.shift ep.normalized.poleOrder h.detPoly
  let rhs := DensePolynomial.shift (n * h.poleBound) ep.normalized.polynomial
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhs.eval z = lhs.eval z := by
    intro z hUnit
    have hz : z ≠ 0 := by
      intro h0; rw [h0, normSq_zero] at hUnit; exact (by decide : (0 : Rational) ≠ 1) hUnit
    unfold lhs rhs
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift,
      h.eval_detPoly z hz, ← h.eval_detSymbol z hz,
      ep.normalized.polynomial_eval z ((path.symbol t).definedAt_of_nonzero hz),
      hDetEq z hUnit]
    ring1
  have hRawEq := raw_eq_of_eval_eq (m.comparison.detPolyCert.shift ep.normalized.poleOrder)
    (Boundary.Substitutions.prepare lhs) (Boundary.Substitutions.prepare rhs) hEvalEq
  have hShL := Winding.Circle.raw_shift m.comparison.detPolyCert
    (Boundary.Substitutions.prepare h.detPoly) ep.normalized.poleOrder (Boundary.Substitutions.prepare lhs)
  let epMargin : Certificate ep.normalized.polynomial :=
    { bound := min ep.clearance.primary.bound ep.clearance.reciprocal.bound /
        (4 : Rational) ^ ep.normalized.polynomial.coeffs.length
      positive := div_pos_direct
        (Basic.lt_min ep.clearance.primary.positive ep.clearance.reciprocal.positive)
        (pow_pos_direct (by decide : (0 : Rational) < 4) _)
      lower := fun point unit => Clearance.Circle.lower ep.paths ep.clearance point unit }
  have hShR := Winding.Circle.raw_shift epMargin ep.paths (n * h.poleBound) (Boundary.Substitutions.prepare rhs)
  have hWM := detCircle_winding_eq_detPoly_raw m.comparison.detPolyCert m.comparison.detNormalized
    m.comparison.detPaths m.comparison.detClearance m.comparison.detCircle
  have hEpRaw : Winding.Circle.raw ep.paths = 4 * (ep.ledger.circle.polynomial.inventory.insideCount : Int) :=
    ep.ledger.circle.polynomial.raw_eq
  have hEpWind : ep.ledger.circle.reading.winding =
      (ep.ledger.circle.polynomial.inventory.insideCount : Int) - (ep.normalized.poleOrder : Int) :=
    ep.ledger.circle.winding_eq
  have hComb : Winding.Circle.raw (Boundary.Substitutions.prepare h.detPoly) + 4 * (ep.normalized.poleOrder : Int) =
      Winding.Circle.raw ep.paths + 4 * ((n * h.poleBound : Nat) : Int) := by
    rw [← hShL, ← hRawEq, hShR]
  rw [hEpRaw] at hComb
  unfold ChiralBlochModel.bulkWinding MatrixComparison.detWinding
  exact eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by omega0)

/-- **Topological phase-transition jump theorem (transverse bulk gap closure):**
when a 1-parameter chiral Bloch family crosses a bulk gap closure whose determinant path is
certified by `CrossingInventory path lo hi`, the exact jump in half-line chiral edge index equals
the signed bulk unit-circle crossing count:
`mHi.chiralEdgeIndex - mLo.chiralEdgeIndex = inv.signedCrossings`. -/
theorem chiral_edge_index_phase_transition_jump {n : Nat} {hLo hHi : MatrixLaurent n}
    (mLo : ChiralBlochModel hLo) (mHi : ChiralBlochModel hHi)
    {path : Laurent.Path} {lo hi : Rational}
    (inv : CrossingInventory path lo hi)
    (epLo : EndpointLedger path lo) (epHi : EndpointLedger path hi)
    (hDetLo : ∀ z : Canonical, z.normSq = 1 → hLo.detSymbol.eval z = (path.symbol lo).eval z)
    (hDetHi : ∀ z : Canonical, z.normSq = 1 → hHi.detSymbol.eval z = (path.symbol hi).eval z) :
    mHi.chiralEdgeIndex - mLo.chiralEdgeIndex = inv.signedCrossings := by
  rw [chiralEdgeIndex_eq_endpointLedger mLo epLo hDetLo,
    chiralEdgeIndex_eq_endpointLedger mHi epHi hDetHi]
  exact inv.laurent_index_jump_eq_signedCrossings epLo epHi

/-- **Topological phase-transition jump theorem (higher-order isolated bulk gap closure):**
covers both odd-order bulk gap closures (which change the chiral edge index) and even-order
bulk gap touches (which leave the chiral edge index unchanged). -/
theorem chiral_edge_index_phase_transition_isolated_jump {n : Nat} {hLo hHi : MatrixLaurent n}
    (mLo : ChiralBlochModel hLo) (mHi : ChiralBlochModel hHi)
    {path : Laurent.Path} {lo hi : Rational}
    (inv : IsolatedCrossingInventory path lo hi)
    (epLo : EndpointLedger path lo) (epHi : EndpointLedger path hi)
    (hDetLo : ∀ z : Canonical, z.normSq = 1 → hLo.detSymbol.eval z = (path.symbol lo).eval z)
    (hDetHi : ∀ z : Canonical, z.normSq = 1 → hHi.detSymbol.eval z = (path.symbol hi).eval z) :
    mHi.chiralEdgeIndex - mLo.chiralEdgeIndex = inv.signedCrossings := by
  rw [chiralEdgeIndex_eq_endpointLedger mLo epLo hDetLo,
    chiralEdgeIndex_eq_endpointLedger mHi epHi hDetHi]
  exact inv.laurent_isolated_index_jump_eq_signedCrossings epLo epHi

end Purelib.LinearAlgebra.SpectralFlow.BulkBoundary
