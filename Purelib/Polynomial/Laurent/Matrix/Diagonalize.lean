module

public import Purelib.Polynomial.Laurent.Matrix.Basic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive unimodular diagonalization of polynomial matrices over `Canonical[z]`

Computes explicit polynomial unimodular factors `U(z), V(z) ∈ GL_n(Canonical[z])`
(retaining exact polynomial inverses `U⁻¹(z), V⁻¹(z)`) and normalized diagonal
polynomials `d₀(z), …, d_{n-1}(z)` satisfying `U(z) P(z) V(z) = diag(d₀(z), …, d_{n-1}(z))`
by Euclidean row/column elimination with exact structural decrease.
-/

public section

namespace Purelib.Polynomial.Laurent.Matrix

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ## Polynomial matrix algebra helpers -/

/-- Polynomial identity matrix `I_n` over `DensePolynomial Canonical`. -/
@[expose] def polyIdentity (n : Nat) : PolyMatrix n :=
  matrixOfFn fun r c => if r = c then DensePolynomial.constant 1 else 0

/-- Evaluating `polyIdentity n` at any `z` yields `Multiplication.identity`. -/
theorem eval_polyIdentity (n : Nat) (z : Canonical) :
    Evaluation.evalMatrix z (polyIdentity n) = identity := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [Evaluation.evalMatrix_apply]; unfold polyIdentity identity
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h, DensePolynomial.eval_constant]
  · rw [ite_eq_right h, ite_eq_right h, DensePolynomial.eval_zero]

/-- Finite product of a `Fin k`-indexed family of `Canonical` values. -/
@[expose] def prodFin : {k : Nat} → (Fin k → Canonical) → Canonical
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFin fun i => f i.succ

/-- Scalar diagonal matrix `diag(f 0, ..., f (n-1))`. -/
@[expose] def scalarDiag {n : Nat} (f : Fin n → Canonical) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => if r = c then f r else 0

/-- Determinant of a scalar diagonal matrix equals `prodFin f`. -/
theorem scalarDeterminant_scalarDiag : {n : Nat} → (f : Fin n → Canonical) →
    scalarDeterminant n (scalarDiag f) = prodFin f
  | 0, _ => rfl
  | m + 1, f => by
      have hAdd : 1 + m = m + 1 := Nat.add_comm 1 m
      let B : SquareMatrix Canonical (1 + m) :=
        SquareMatrix.Blocks.block (m := 1) (n := m)
          (matrixOfFn fun _ _ => f 0)
          (Rectangular.ofFn fun _ _ => 0)
          (Rectangular.ofFn fun _ _ => 0)
          (scalarDiag fun i => f i.succ)
      have hCastEntry : ∀ {a b : Nat} (he : a = b) (M : SquareMatrix Canonical a) (i j : Fin b),
          (he ▸ M) i j = M ⟨i.val, he.symm ▸ i.isLt⟩ ⟨j.val, he.symm ▸ j.isLt⟩ := by
        intro a b he M i j; subst he; rfl
      have hM : scalarDiag f = hAdd ▸ B := by
        apply SquareMatrix.matrix_ext; intro r c
        rw [hCastEntry hAdd B r c]
        unfold scalarDiag; rw [matrixOfFn_apply]
        refine Fin.cases_induction ?_ (fun r' => ?_) r
        · refine Fin.cases_induction ?_ (fun c' => ?_) c
          · have h0 : (⟨0, hAdd.symm ▸ Nat.zero_lt_succ m⟩ : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) := Fin.ext rfl
            rw [ite_eq_left rfl, h0]; dsimp only [B]
            rw [SquareMatrix.Blocks.block_ll, matrixOfFn_apply]; rfl
          · have h0 : (⟨0, hAdd.symm ▸ Nat.zero_lt_succ m⟩ : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) := Fin.ext rfl
            have hc : (⟨c'.succ.val, hAdd.symm ▸ c'.succ.isLt⟩ : Fin (1 + m)) = Fin.natAdd 1 c' :=
              Fin.ext (by change c'.val + 1 = 1 + c'.val; omega0)
            rw [ite_eq_right (fun h => by have := congrArg Fin.val h; change 0 = c'.val + 1 at this; omega0),
              h0, hc]; dsimp only [B]
            rw [SquareMatrix.Blocks.block_lr, Rectangular.ofFn_apply]
        · refine Fin.cases_induction ?_ (fun c' => ?_) c
          · have hr : (⟨r'.succ.val, hAdd.symm ▸ r'.succ.isLt⟩ : Fin (1 + m)) = Fin.natAdd 1 r' :=
              Fin.ext (by change r'.val + 1 = 1 + r'.val; omega0)
            have h0 : (⟨0, hAdd.symm ▸ Nat.zero_lt_succ m⟩ : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) := Fin.ext rfl
            rw [ite_eq_right (fun h => by have := congrArg Fin.val h; change r'.val + 1 = 0 at this; omega0),
              hr, h0]; dsimp only [B]
            rw [SquareMatrix.Blocks.block_rl, Rectangular.ofFn_apply]
          · have hr : (⟨r'.succ.val, hAdd.symm ▸ r'.succ.isLt⟩ : Fin (1 + m)) = Fin.natAdd 1 r' :=
              Fin.ext (by change r'.val + 1 = 1 + r'.val; omega0)
            have hc : (⟨c'.succ.val, hAdd.symm ▸ c'.succ.isLt⟩ : Fin (1 + m)) = Fin.natAdd 1 c' :=
              Fin.ext (by change c'.val + 1 = 1 + c'.val; omega0)
            rw [hr, hc]; dsimp only [B]
            rw [SquareMatrix.Blocks.block_rr]; unfold scalarDiag; rw [matrixOfFn_apply]
            by_cases h : r' = c'
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hNe : r'.succ ≠ c'.succ := fun heq => h (Fin.ext (by
                have := congrArg Fin.val heq; change r'.val + 1 = c'.val + 1 at this; omega0))
              rw [ite_eq_right hNe, ite_eq_right h]
      have hDet1 : scalarDeterminant 1 (matrixOfFn fun _ _ => f 0) = f 0 := by
        rw [scalarDeterminant_one, matrixOfFn_apply]
      have hUpper := scalarDeterminant_blockUpper 1 m
        (matrixOfFn fun _ _ => f 0)
        (Rectangular.ofFn fun _ _ => 0)
        (scalarDiag fun i => f i.succ)
      have hCast : ∀ {a b : Nat} (h : a = b) (M : SquareMatrix Canonical a),
          scalarDeterminant b (h ▸ M) = scalarDeterminant a M := by
        intro a b h M; subst h; rfl
      rw [hM, hCast hAdd B]
      change scalarDeterminant (1 + m)
        (SquareMatrix.Blocks.block (m := 1) (n := m) (matrixOfFn fun _ _ => f 0)
          (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0)
          (scalarDiag fun i => f i.succ)) = _
      rw [hUpper, hDet1, scalarDeterminant_scalarDiag]
      rfl

/-- Finite sum of `DensePolynomial Canonical` over `Fin k`. -/
@[expose] def polySumFin : {k : Nat} → (Fin k → DensePolynomial Canonical) → DensePolynomial Canonical
  | 0, _ => 0
  | _ + 1, f => f 0 + polySumFin fun i => f i.succ

/-- Evaluating `polySumFin f` equals `sumFin (fun i => (f i).eval z)`. -/
theorem eval_polySumFin : {k : Nat} → (f : Fin k → DensePolynomial Canonical) → (z : Canonical) →
    (polySumFin f).eval z = sumFin (fun i => (f i).eval z)
  | 0, _, _ => DensePolynomial.eval_zero _
  | _ + 1, f, z => by
      change (f 0 + polySumFin fun i => f i.succ).eval z = _
      rw [DensePolynomial.eval_add, eval_polySumFin, sumFin_succ]

/-- Multiply two `n × n` polynomial matrices with normalized entries. -/
@[expose] def polyMatMul {n : Nat} (A B : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => (polySumFin fun k : Fin n => A r k * B k c).normalize

/-- Evaluating `polyMatMul A B` equals `mul (evalMatrix z A) (evalMatrix z B)`. -/
theorem eval_polyMatMul {n : Nat} (A B : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (polyMatMul A B) =
      mul (Evaluation.evalMatrix z A) (Evaluation.evalMatrix z B) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [Evaluation.evalMatrix_apply, SquareMatrix.Multiplication.mul_apply]
  unfold polyMatMul; rw [matrixOfFn_apply, DensePolynomial.eval_normalize, eval_polySumFin]
  apply sumFin_congr; intro k
  rw [DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]

/-! ## Elementary unimodular row/column operations on `StepState` -/

set_option genInjectivity false in
/-- Normalization, unimodularity, and invariant laws for a `StepState`. -/
private structure StepStateLaws {n : Nat} (P cur u uInv v vInv : PolyMatrix n) : Prop where
  /-- Every entry of `cur` is normalized. -/
  cur_norm : ∀ r c, (cur r c).normalize = cur r c
  /-- Pointwise right inverse `U(z) U(z)⁻¹ = I_n`. -/
  u_mul_uInv : ∀ z, mul (Evaluation.evalMatrix z u) (Evaluation.evalMatrix z uInv) = identity
  /-- Pointwise left inverse `U(z)⁻¹ U(z) = I_n`. -/
  uInv_mul_u : ∀ z, mul (Evaluation.evalMatrix z uInv) (Evaluation.evalMatrix z u) = identity
  /-- Pointwise right inverse `V(z) V(z)⁻¹ = I_n`. -/
  v_mul_vInv : ∀ z, mul (Evaluation.evalMatrix z v) (Evaluation.evalMatrix z vInv) = identity
  /-- Pointwise left inverse `V(z)⁻¹ V(z) = I_n`. -/
  vInv_mul_v : ∀ z, mul (Evaluation.evalMatrix z vInv) (Evaluation.evalMatrix z v) = identity
  /-- Pointwise reduction invariant `U(z) P(z) V(z) = cur(z)`. -/
  inv_eq : ∀ z, mul (mul (Evaluation.evalMatrix z u) (Evaluation.evalMatrix z P)) (Evaluation.evalMatrix z v) =
    Evaluation.evalMatrix z cur

set_option genInjectivity false in
/-- Retained unimodular reduction state for a target polynomial matrix `P : PolyMatrix n`. -/
private structure StepState {n : Nat} (P : PolyMatrix n) where
  /-- Current reduced polynomial matrix. -/
  cur : PolyMatrix n
  /-- Left unimodular polynomial matrix `U(z)`. -/
  u : PolyMatrix n
  /-- Exact polynomial inverse `U(z)⁻¹`. -/
  uInv : PolyMatrix n
  /-- Right unimodular polynomial matrix `V(z)`. -/
  v : PolyMatrix n
  /-- Exact polynomial inverse `V(z)⁻¹`. -/
  vInv : PolyMatrix n
  /-- Normalization, unimodularity, and reduction invariant laws. -/
  laws : StepStateLaws P cur u uInv v vInv

/-- Every entry of `st.cur` is normalized. -/
private theorem StepState.cur_norm {n : Nat} {P : PolyMatrix n} (st : StepState P) (r c : Fin n) :
    (st.cur r c).normalize = st.cur r c :=
  st.laws.cur_norm r c

/-- Pointwise right inverse `U(z) U(z)⁻¹ = I_n`. -/
private theorem StepState.u_mul_uInv {n : Nat} {P : PolyMatrix n} (st : StepState P) (z : Canonical) :
    mul (Evaluation.evalMatrix z st.u) (Evaluation.evalMatrix z st.uInv) = identity :=
  st.laws.u_mul_uInv z

/-- Pointwise left inverse `U(z)⁻¹ U(z) = I_n`. -/
private theorem StepState.uInv_mul_u {n : Nat} {P : PolyMatrix n} (st : StepState P) (z : Canonical) :
    mul (Evaluation.evalMatrix z st.uInv) (Evaluation.evalMatrix z st.u) = identity :=
  st.laws.uInv_mul_u z

/-- Pointwise right inverse `V(z) V(z)⁻¹ = I_n`. -/
private theorem StepState.v_mul_vInv {n : Nat} {P : PolyMatrix n} (st : StepState P) (z : Canonical) :
    mul (Evaluation.evalMatrix z st.v) (Evaluation.evalMatrix z st.vInv) = identity :=
  st.laws.v_mul_vInv z

/-- Pointwise left inverse `V(z)⁻¹ V(z) = I_n`. -/
private theorem StepState.vInv_mul_v {n : Nat} {P : PolyMatrix n} (st : StepState P) (z : Canonical) :
    mul (Evaluation.evalMatrix z st.vInv) (Evaluation.evalMatrix z st.v) = identity :=
  st.laws.vInv_mul_v z

/-- Pointwise reduction invariant `U(z) P(z) V(z) = cur(z)`. -/
private theorem StepState.inv_eq {n : Nat} {P : PolyMatrix n} (st : StepState P) (z : Canonical) :
    mul (mul (Evaluation.evalMatrix z st.u) (Evaluation.evalMatrix z P)) (Evaluation.evalMatrix z st.v) =
      Evaluation.evalMatrix z st.cur :=
  st.laws.inv_eq z

/-- Initial reduction state `I * P * I = P.normalize`. -/
private def StepState.init {n : Nat} (P : PolyMatrix n) : StepState P where
  cur := matrixOfFn fun r c => (P r c).normalize
  u := polyIdentity n
  uInv := polyIdentity n
  v := polyIdentity n
  vInv := polyIdentity n
  laws :=
    { cur_norm := fun r c => by rw [matrixOfFn_apply]; exact DensePolynomial.normalize_normalize _
      u_mul_uInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      uInv_mul_u := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      inv_eq := fun z => by
        rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul, MatrixLaurent.scalar_mul_identity]
        apply SquareMatrix.matrix_ext; intro r c
        rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, matrixOfFn_apply,
          DensePolynomial.eval_normalize] }

/-- Swap index map `i ↔ j` on `Fin n`. -/
@[expose] def swapIdx {n : Nat} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

/-- `swapIdx i j` is an involution. -/
theorem swapIdx_involutive {n : Nat} (i j k : Fin n) : swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases h1 : k = i
  · subst h1
    by_cases hEq : j = k
    · subst hEq; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_left rfl, ite_eq_right hEq, ite_eq_left rfl]
  · rw [ite_eq_right h1]
    by_cases h2 : k = j
    · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- Permutation matrix swapping rows/columns `i` and `j`. -/
private def swapScalar {n : Nat} (i j : Fin n) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => if c = swapIdx i j r then 1 else 0

/-- Left-multiplying a scalar matrix `M` by `swapScalar i j` swaps rows `i` and `j`. -/
private theorem mul_swapScalar_left {n : Nat} (i j : Fin n) (M : SquareMatrix Canonical n) :
    mul (swapScalar i j) M = matrixOfFn fun r c => M (swapIdx i j r) c := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
  have hIf : sumFin (fun k : Fin n => swapScalar i j r k * M k c) =
      sumFin (fun k : Fin n => if k = swapIdx i j r then M (swapIdx i j r) c else 0) := by
    apply sumFin_congr; intro k
    unfold swapScalar; rw [matrixOfFn_apply]
    by_cases h : k = swapIdx i j r
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [hIf, sumFin_ite_eq]

/-- Right-multiplying a scalar matrix `M` by `swapScalar i j` swaps columns `i` and `j`. -/
private theorem mul_swapScalar_right {n : Nat} (i j : Fin n) (M : SquareMatrix Canonical n) :
    mul M (swapScalar i j) = matrixOfFn fun r c => M r (swapIdx i j c) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
  have hIf : sumFin (fun k : Fin n => M r k * swapScalar i j k c) =
      sumFin (fun k : Fin n => if k = swapIdx i j c then M r (swapIdx i j c) else 0) := by
    apply sumFin_congr; intro k
    unfold swapScalar; rw [matrixOfFn_apply]
    by_cases h : k = swapIdx i j c
    · subst h
      rw [swapIdx_involutive, ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · have hNe : c ≠ swapIdx i j k := fun heq => h (by rw [heq, swapIdx_involutive])
      rw [ite_eq_right hNe, ite_eq_right h, mul_zero]
  rw [hIf, sumFin_ite_eq]

/-- `swapScalar i j` is self-inverse. -/
private theorem swapScalar_mul_self {n : Nat} (i j : Fin n) :
    mul (swapScalar i j) (swapScalar i j) = identity := by
  rw [mul_swapScalar_left]
  apply SquareMatrix.matrix_ext; intro r c
  unfold swapScalar identity; rw [matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply, swapIdx_involutive]
  by_cases h : r = c
  · subst h; rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Unimodular row swap `i ↔ j` on a `StepState P`. -/
private def StepState.swapRows {n : Nat} {P : PolyMatrix n} (i j : Fin n) (st : StepState P) : StepState P where
  cur := matrixOfFn fun r c => st.cur (swapIdx i j r) c
  u := matrixOfFn fun r c => st.u (swapIdx i j r) c
  uInv := matrixOfFn fun r c => st.uInv r (swapIdx i j c)
  v := st.v
  vInv := st.vInv
  laws :=
    { cur_norm := fun r c => by rw [matrixOfFn_apply]; exact st.cur_norm (swapIdx i j r) c
      u_mul_uInv := fun z => by
        have hU : Evaluation.evalMatrix z (matrixOfFn fun r c => st.u (swapIdx i j r) c) =
            mul (swapScalar i j) (Evaluation.evalMatrix z st.u) := by
          rw [mul_swapScalar_left]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        have hUI : Evaluation.evalMatrix z (matrixOfFn fun r c => st.uInv r (swapIdx i j c)) =
            mul (Evaluation.evalMatrix z st.uInv) (swapScalar i j) := by
          rw [mul_swapScalar_right]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        rw [hU, hUI, SquareMatrix.Multiplication.mul_assoc,
          ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z st.u),
          st.u_mul_uInv z, MatrixLaurent.scalar_identity_mul, swapScalar_mul_self]
      uInv_mul_u := fun z => by
        have hU : Evaluation.evalMatrix z (matrixOfFn fun r c => st.u (swapIdx i j r) c) =
            mul (swapScalar i j) (Evaluation.evalMatrix z st.u) := by
          rw [mul_swapScalar_left]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        have hUI : Evaluation.evalMatrix z (matrixOfFn fun r c => st.uInv r (swapIdx i j c)) =
            mul (Evaluation.evalMatrix z st.uInv) (swapScalar i j) := by
          rw [mul_swapScalar_right]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        rw [hU, hUI, SquareMatrix.Multiplication.mul_assoc, ← SquareMatrix.Multiplication.mul_assoc (swapScalar i j),
          swapScalar_mul_self, MatrixLaurent.scalar_identity_mul, st.uInv_mul_u z]
      v_mul_vInv := st.v_mul_vInv
      vInv_mul_v := st.vInv_mul_v
      inv_eq := fun z => by
        have hU : Evaluation.evalMatrix z (matrixOfFn fun r c => st.u (swapIdx i j r) c) =
            mul (swapScalar i j) (Evaluation.evalMatrix z st.u) := by
          rw [mul_swapScalar_left]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        have hC : Evaluation.evalMatrix z (matrixOfFn fun r c => st.cur (swapIdx i j r) c) =
            mul (swapScalar i j) (Evaluation.evalMatrix z st.cur) := by
          rw [mul_swapScalar_left]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        rw [hU, hC, SquareMatrix.Multiplication.mul_assoc, SquareMatrix.Multiplication.mul_assoc,
          ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z st.u), st.inv_eq z] }

/-- Unimodular column swap `i ↔ j` on a `StepState P`. -/
private def StepState.swapCols {n : Nat} {P : PolyMatrix n} (i j : Fin n) (st : StepState P) : StepState P where
  cur := matrixOfFn fun r c => st.cur r (swapIdx i j c)
  u := st.u
  uInv := st.uInv
  v := matrixOfFn fun r c => st.v r (swapIdx i j c)
  vInv := matrixOfFn fun r c => st.vInv (swapIdx i j r) c
  laws :=
    { cur_norm := fun r c => by rw [matrixOfFn_apply]; exact st.cur_norm r (swapIdx i j c)
      u_mul_uInv := st.u_mul_uInv
      uInv_mul_u := st.uInv_mul_u
      v_mul_vInv := fun z => by
        have hV : Evaluation.evalMatrix z (matrixOfFn fun r c => st.v r (swapIdx i j c)) =
            mul (Evaluation.evalMatrix z st.v) (swapScalar i j) := by
          rw [mul_swapScalar_right]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        have hVI : Evaluation.evalMatrix z (matrixOfFn fun r c => st.vInv (swapIdx i j r) c) =
            mul (swapScalar i j) (Evaluation.evalMatrix z st.vInv) := by
          rw [mul_swapScalar_left]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        rw [hV, hVI, SquareMatrix.Multiplication.mul_assoc, ← SquareMatrix.Multiplication.mul_assoc (swapScalar i j),
          swapScalar_mul_self, MatrixLaurent.scalar_identity_mul, st.v_mul_vInv z]
      vInv_mul_v := fun z => by
        have hV : Evaluation.evalMatrix z (matrixOfFn fun r c => st.v r (swapIdx i j c)) =
            mul (Evaluation.evalMatrix z st.v) (swapScalar i j) := by
          rw [mul_swapScalar_right]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        have hVI : Evaluation.evalMatrix z (matrixOfFn fun r c => st.vInv (swapIdx i j r) c) =
            mul (swapScalar i j) (Evaluation.evalMatrix z st.vInv) := by
          rw [mul_swapScalar_left]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        rw [hV, hVI, SquareMatrix.Multiplication.mul_assoc,
          ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z st.vInv),
          st.vInv_mul_v z, MatrixLaurent.scalar_identity_mul, swapScalar_mul_self]
      inv_eq := fun z => by
        have hV : Evaluation.evalMatrix z (matrixOfFn fun r c => st.v r (swapIdx i j c)) =
            mul (Evaluation.evalMatrix z st.v) (swapScalar i j) := by
          rw [mul_swapScalar_right]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        have hC : Evaluation.evalMatrix z (matrixOfFn fun r c => st.cur r (swapIdx i j c)) =
            mul (Evaluation.evalMatrix z st.cur) (swapScalar i j) := by
          rw [mul_swapScalar_right]; apply SquareMatrix.matrix_ext; intro r c
          rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply, Evaluation.evalMatrix_apply]
        rw [hV, hC, ← SquareMatrix.Multiplication.mul_assoc, st.inv_eq z] }

/-- Elementary shear scalar matrix `E_{i, j}(a) = I + a * e_{i, j}` (`i ≠ j`). -/
private def shearScalar {n : Nat} (i j : Fin n) (a : Canonical) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => (if r = c then 1 else 0) + (if r = i ∧ c = j then a else 0)

/-- Left-multiplying `M` by `shearScalar i j a` adds `a * row j` to `row i`. -/
private theorem mul_shearScalar_left {n : Nat} (i j : Fin n) (a : Canonical) (M : SquareMatrix Canonical n) :
    mul (shearScalar i j a) M =
      matrixOfFn fun r c => if r = i then M i c + a * M j c else M r c := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
  have hSplit : sumFin (fun k : Fin n => shearScalar i j a r k * M k c) =
      sumFin (fun k : Fin n => if k = r then M r c else 0) +
      sumFin (fun k : Fin n => if k = j then (if r = i then a * M j c else 0) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro k
    unfold shearScalar; rw [matrixOfFn_apply, add_mul]
    congr 1
    · by_cases h : k = r
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
    · by_cases hj : k = j
      · subst hj
        rw [ite_eq_left rfl]
        by_cases hi : r = i
        · subst hi; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
        · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi, zero_mul]
      · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2), zero_mul]
  rw [hSplit, sumFin_ite_eq, sumFin_ite_eq]
  by_cases hi : r = i
  · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hi, ite_eq_right hi, add_zero]

/-- Right-multiplying `M` by `shearScalar i j a` adds `a * col i` to `col j`. -/
private theorem mul_shearScalar_right {n : Nat} (i j : Fin n) (a : Canonical) (M : SquareMatrix Canonical n) :
    mul M (shearScalar i j a) =
      matrixOfFn fun r c => if c = j then M r j + a * M r i else M r c := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
  have hSplit : sumFin (fun k : Fin n => M r k * shearScalar i j a k c) =
      sumFin (fun k : Fin n => if k = c then M r c else 0) +
      sumFin (fun k : Fin n => if k = i then (if c = j then a * M r i else 0) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro k
    unfold shearScalar; rw [matrixOfFn_apply, mul_add]
    congr 1
    · by_cases h : k = c
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    · by_cases hi : k = i
      · subst hi
        rw [ite_eq_left rfl]
        by_cases hj : c = j
        · subst hj; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]; ring1
        · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, mul_zero]
      · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), mul_zero]
  rw [hSplit, sumFin_ite_eq, sumFin_ite_eq]
  by_cases hj : c = j
  · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hj, ite_eq_right hj, add_zero]

/-- `shearScalar i j (-a)` is the two-sided inverse of `shearScalar i j a` whenever `i ≠ j`. -/
private theorem shearScalar_mul_neg {n : Nat} {i j : Fin n} (hNe : i ≠ j) (a : Canonical) :
    mul (shearScalar i j (-a)) (shearScalar i j a) = identity := by
  rw [mul_shearScalar_left]
  apply SquareMatrix.matrix_ext; intro r c
  unfold shearScalar identity; rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases hr : r = i
  · subst hr
    rw [ite_eq_left rfl, matrixOfFn_apply, matrixOfFn_apply]
    by_cases hc : c = j
    · subst hc
      rw [ite_eq_right hNe, ite_eq_left (⟨rfl, rfl⟩ : r = r ∧ c = c), ite_eq_left (rfl : c = c),
        ite_eq_right (fun h : c = r ∧ c = c => hNe h.1.symm)]
      ring1
    · rw [ite_eq_right (fun h : r = r ∧ c = j => hc h.2),
        ite_eq_right (fun h : j = r ∧ c = j => hc h.2),
        ite_eq_right (fun h : j = c => hc h.symm)]
      ring1
  · rw [ite_eq_right hr, matrixOfFn_apply, ite_eq_right (fun h : r = i ∧ c = j => hr h.1), add_zero, matrixOfFn_apply]

/-- Elementary row shear on `StepState P` using `divMod` at pivot `(0, 0)` on row `i` (`i ≠ 0`):
replaces `(i, 0)` by the exact remainder `rem.normalize` and row `i` by `row i - q * row 0`. -/
private def StepState.elimRow0 {m : Nat} {P : PolyMatrix (m + 1)} (i : Fin m)
    (st : StepState P) : StepState P :=
  let divRes := (st.cur i.succ 0).divMod (st.cur 0 0)
  let q := divRes.quotient
  let rem := divRes.remainder.normalize
  have hNe : i.succ ≠ (0 : Fin (m + 1)) := fun h => by
    have := congrArg Fin.val h; change i.val + 1 = 0 at this; omega0
  { cur := matrixOfFn fun r c =>
      if r = i.succ then
        if c = 0 then rem
        else (st.cur i.succ c - q * st.cur 0 c).normalize
      else st.cur r c
    u := matrixOfFn fun r c =>
      if r = i.succ then (st.u i.succ c - q * st.u 0 c).normalize else st.u r c
    uInv := matrixOfFn fun r c =>
      if c = 0 then (st.uInv r 0 + q * st.uInv r i.succ).normalize else st.uInv r c
    v := st.v
    vInv := st.vInv
    laws :=
      { cur_norm := fun r c => by
          rw [matrixOfFn_apply]
          by_cases hr : r = i.succ
          · rw [ite_eq_left hr]
            by_cases hc : c = 0
            · rw [ite_eq_left hc]; exact DensePolynomial.normalize_normalize _
            · rw [ite_eq_right hc]; exact DensePolynomial.normalize_normalize _
          · rw [ite_eq_right hr]; exact st.cur_norm r c
        u_mul_uInv := fun z => by
          have hU : Evaluation.evalMatrix z
                (matrixOfFn fun r c => if r = i.succ then (st.u i.succ c - q * st.u 0 c).normalize else st.u r c) =
              mul (shearScalar i.succ 0 (-(q.eval z))) (Evaluation.evalMatrix z st.u) := by
            rw [mul_shearScalar_left]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hr : r = i.succ
            · subst hr
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              ring1
            · rw [ite_eq_right hr, ite_eq_right hr, Evaluation.evalMatrix_apply]
          have hUI : Evaluation.evalMatrix z
                (matrixOfFn fun r c =>
                  if c = 0 then (st.uInv r 0 + q * st.uInv r i.succ).normalize else st.uInv r c) =
              mul (Evaluation.evalMatrix z st.uInv) (shearScalar i.succ 0 (q.eval z)) := by
            rw [mul_shearScalar_right]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hc : c = 0
            · subst hc
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_add,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
            · rw [ite_eq_right hc, ite_eq_right hc, Evaluation.evalMatrix_apply]
          rw [hU, hUI, SquareMatrix.Multiplication.mul_assoc,
            ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z st.u),
            st.u_mul_uInv z, MatrixLaurent.scalar_identity_mul, shearScalar_mul_neg hNe (q.eval z)]
        uInv_mul_u := fun z => by
          have hU : Evaluation.evalMatrix z
                (matrixOfFn fun r c => if r = i.succ then (st.u i.succ c - q * st.u 0 c).normalize else st.u r c) =
              mul (shearScalar i.succ 0 (-(q.eval z))) (Evaluation.evalMatrix z st.u) := by
            rw [mul_shearScalar_left]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hr : r = i.succ
            · subst hr
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              ring1
            · rw [ite_eq_right hr, ite_eq_right hr, Evaluation.evalMatrix_apply]
          have hUI : Evaluation.evalMatrix z
                (matrixOfFn fun r c =>
                  if c = 0 then (st.uInv r 0 + q * st.uInv r i.succ).normalize else st.uInv r c) =
              mul (Evaluation.evalMatrix z st.uInv) (shearScalar i.succ 0 (q.eval z)) := by
            rw [mul_shearScalar_right]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hc : c = 0
            · subst hc
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_add,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
            · rw [ite_eq_right hc, ite_eq_right hc, Evaluation.evalMatrix_apply]
          have hInv := shearScalar_mul_neg hNe (-(q.eval z))
          have hNegNeg : -(-(q.eval z)) = q.eval z := by ring1
          rw [hNegNeg] at hInv
          rw [hU, hUI, SquareMatrix.Multiplication.mul_assoc,
            ← SquareMatrix.Multiplication.mul_assoc (shearScalar i.succ 0 (q.eval z)),
            hInv, MatrixLaurent.scalar_identity_mul, st.uInv_mul_u z]
        v_mul_vInv := st.v_mul_vInv
        vInv_mul_v := st.vInv_mul_v
        inv_eq := fun z => by
          have hU : Evaluation.evalMatrix z
                (matrixOfFn fun r c => if r = i.succ then (st.u i.succ c - q * st.u 0 c).normalize else st.u r c) =
              mul (shearScalar i.succ 0 (-(q.eval z))) (Evaluation.evalMatrix z st.u) := by
            rw [mul_shearScalar_left]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hr : r = i.succ
            · subst hr
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              ring1
            · rw [ite_eq_right hr, ite_eq_right hr, Evaluation.evalMatrix_apply]
          have hC : Evaluation.evalMatrix z
                (matrixOfFn fun r c =>
                  if r = i.succ then
                    if c = 0 then rem else (st.cur i.succ c - q * st.cur 0 c).normalize
                  else st.cur r c) =
              mul (shearScalar i.succ 0 (-(q.eval z))) (Evaluation.evalMatrix z st.cur) := by
            rw [mul_shearScalar_left]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hr : r = i.succ
            · subst hr
              rw [ite_eq_left rfl, ite_eq_left rfl, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              by_cases hc : c = 0
              · subst hc
                rw [ite_eq_left rfl]
                dsimp only [rem, q, divRes]
                rw [DensePolynomial.eval_normalize]
                have hDiv := DensePolynomial.divMod_eval_equation (st.cur i.succ 0) (st.cur 0 0) z
                rw [← hDiv]; ring1
              · rw [ite_eq_right hc, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                  DensePolynomial.eval_mul]
                ring1
            · rw [ite_eq_right hr, ite_eq_right hr, Evaluation.evalMatrix_apply]
          rw [hU, hC, SquareMatrix.Multiplication.mul_assoc, SquareMatrix.Multiplication.mul_assoc,
            ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z st.u), st.inv_eq z] } }

/-- Elementary column shear on `StepState P` using `divMod` at pivot `(0, 0)` on col `j` (`j ≠ 0`):
replaces `(0, j)` by the exact remainder `rem.normalize` and col `j` by `col j - q * col 0`. -/
private def StepState.elimCol0 {m : Nat} {P : PolyMatrix (m + 1)} (j : Fin m)
    (st : StepState P) : StepState P :=
  let divRes := (st.cur 0 j.succ).divMod (st.cur 0 0)
  let q := divRes.quotient
  let rem := divRes.remainder.normalize
  have hNe : (0 : Fin (m + 1)) ≠ j.succ := fun h => by
    have := congrArg Fin.val h; change 0 = j.val + 1 at this; omega0
  { cur := matrixOfFn fun r c =>
      if c = j.succ then
        if r = 0 then rem
        else (st.cur r j.succ - q * st.cur r 0).normalize
      else st.cur r c
    u := st.u
    uInv := st.uInv
    v := matrixOfFn fun r c =>
      if c = j.succ then (st.v r j.succ - q * st.v r 0).normalize else st.v r c
    vInv := matrixOfFn fun r c =>
      if r = 0 then (st.vInv 0 c + q * st.vInv j.succ c).normalize else st.vInv r c
    laws :=
      { cur_norm := fun r c => by
          rw [matrixOfFn_apply]
          by_cases hc : c = j.succ
          · rw [ite_eq_left hc]
            by_cases hr : r = 0
            · rw [ite_eq_left hr]; exact DensePolynomial.normalize_normalize _
            · rw [ite_eq_right hr]; exact DensePolynomial.normalize_normalize _
          · rw [ite_eq_right hc]; exact st.cur_norm r c
        u_mul_uInv := st.u_mul_uInv
        uInv_mul_u := st.uInv_mul_u
        v_mul_vInv := fun z => by
          have hV : Evaluation.evalMatrix z
                (matrixOfFn fun r c => if c = j.succ then (st.v r j.succ - q * st.v r 0).normalize else st.v r c) =
              mul (Evaluation.evalMatrix z st.v) (shearScalar 0 j.succ (-(q.eval z))) := by
            rw [mul_shearScalar_right]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hc : c = j.succ
            · subst hc
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              ring1
            · rw [ite_eq_right hc, ite_eq_right hc, Evaluation.evalMatrix_apply]
          have hVI : Evaluation.evalMatrix z
                (matrixOfFn fun r c =>
                  if r = 0 then (st.vInv 0 c + q * st.vInv j.succ c).normalize else st.vInv r c) =
              mul (shearScalar 0 j.succ (q.eval z)) (Evaluation.evalMatrix z st.vInv) := by
            rw [mul_shearScalar_left]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hr : r = 0
            · subst hr
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_add,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
            · rw [ite_eq_right hr, ite_eq_right hr, Evaluation.evalMatrix_apply]
          have hInv := shearScalar_mul_neg hNe (q.eval z)
          rw [hV, hVI, SquareMatrix.Multiplication.mul_assoc,
            ← SquareMatrix.Multiplication.mul_assoc (shearScalar 0 j.succ (-(q.eval z))),
            hInv, MatrixLaurent.scalar_identity_mul, st.v_mul_vInv z]
        vInv_mul_v := fun z => by
          have hV : Evaluation.evalMatrix z
                (matrixOfFn fun r c => if c = j.succ then (st.v r j.succ - q * st.v r 0).normalize else st.v r c) =
              mul (Evaluation.evalMatrix z st.v) (shearScalar 0 j.succ (-(q.eval z))) := by
            rw [mul_shearScalar_right]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hc : c = j.succ
            · subst hc
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              ring1
            · rw [ite_eq_right hc, ite_eq_right hc, Evaluation.evalMatrix_apply]
          have hVI : Evaluation.evalMatrix z
                (matrixOfFn fun r c =>
                  if r = 0 then (st.vInv 0 c + q * st.vInv j.succ c).normalize else st.vInv r c) =
              mul (shearScalar 0 j.succ (q.eval z)) (Evaluation.evalMatrix z st.vInv) := by
            rw [mul_shearScalar_left]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hr : r = 0
            · subst hr
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_add,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
            · rw [ite_eq_right hr, ite_eq_right hr, Evaluation.evalMatrix_apply]
          have hInv := shearScalar_mul_neg hNe (-(q.eval z))
          have hNegNeg : -(-(q.eval z)) = q.eval z := by ring1
          rw [hNegNeg] at hInv
          rw [hV, hVI, SquareMatrix.Multiplication.mul_assoc,
            ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z st.vInv),
            st.vInv_mul_v z, MatrixLaurent.scalar_identity_mul, hInv]
        inv_eq := fun z => by
          have hV : Evaluation.evalMatrix z
                (matrixOfFn fun r c => if c = j.succ then (st.v r j.succ - q * st.v r 0).normalize else st.v r c) =
              mul (Evaluation.evalMatrix z st.v) (shearScalar 0 j.succ (-(q.eval z))) := by
            rw [mul_shearScalar_right]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hc : c = j.succ
            · subst hc
              rw [ite_eq_left rfl, ite_eq_left rfl, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              ring1
            · rw [ite_eq_right hc, ite_eq_right hc, Evaluation.evalMatrix_apply]
          have hC : Evaluation.evalMatrix z
                (matrixOfFn fun r c =>
                  if c = j.succ then
                    if r = 0 then rem else (st.cur r j.succ - q * st.cur r 0).normalize
                  else st.cur r c) =
              mul (Evaluation.evalMatrix z st.cur) (shearScalar 0 j.succ (-(q.eval z))) := by
            rw [mul_shearScalar_right]; apply SquareMatrix.matrix_ext; intro r c
            rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, matrixOfFn_apply]
            by_cases hc : c = j.succ
            · subst hc
              rw [ite_eq_left rfl, ite_eq_left rfl, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
              by_cases hr : r = 0
              · subst hr
                rw [ite_eq_left rfl]
                dsimp only [rem, q, divRes]
                rw [DensePolynomial.eval_normalize]
                have hDiv := DensePolynomial.divMod_eval_equation (st.cur 0 j.succ) (st.cur 0 0) z
                rw [← hDiv]; ring1
              · rw [ite_eq_right hr, DensePolynomial.eval_normalize, DensePolynomial.eval_sub,
                  DensePolynomial.eval_mul]
                ring1
            · rw [ite_eq_right hc, ite_eq_right hc, Evaluation.evalMatrix_apply]
          rw [hV, hC, ← SquareMatrix.Multiplication.mul_assoc, st.inv_eq z] } }

/-! ## Structural pivot clearing with exact measure decrease -/

/-- Find the first index `i : Fin k` satisfying a boolean predicate `p`. -/
private def findFin : {k : Nat} → (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | _ + 1, p =>
      if p 0 then some 0
      else match findFin (fun i => p i.succ) with
      | none => none
      | some j => some j.succ

private theorem findFin_some : {k : Nat} → {p : Fin k → Bool} → {i : Fin k} →
    findFin p = some i → p i = true
  | 0, _, _, h => by cases h
  | _ + 1, p, i, h => by
      unfold findFin at h
      by_cases h0 : p 0 = true
      · rw [ite_eq_left h0] at h
        have hi : i = 0 := Option.some.inj h.symm
        rw [hi]; exact h0
      · rw [ite_eq_right h0] at h
        cases hSub : findFin (fun j => p j.succ) with
        | none => rw [hSub] at h; cases h
        | some j =>
            rw [hSub] at h
            have hi : i = j.succ := Option.some.inj h.symm
            rw [hi]; exact findFin_some (p := fun j => p j.succ) hSub

private theorem findFin_none : {k : Nat} → {p : Fin k → Bool} →
    findFin p = none → ∀ i : Fin k, p i = false
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, p, h, i => by
      unfold findFin at h
      by_cases h0 : p 0 = true
      · rw [ite_eq_left h0] at h; cases h
      · have h0f : p 0 = false := by cases hP : p 0; rfl; exact (h0 hP).elim
        rw [ite_eq_right h0] at h
        cases hSub : findFin (fun j => p j.succ) with
        | none =>
            refine Fin.cases_induction ?_ (fun j => ?_) i
            · exact h0f
            · exact findFin_none hSub j
        | some j => rw [hSub] at h; cases h

/-- Count indices `i : Fin k` satisfying a boolean predicate `p`. -/
private def countFin : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p 0 then 1 else 0) + countFin fun i => p i.succ

private theorem countFin_le : {k : Nat} → (p : Fin k → Bool) → countFin p ≤ k
  | 0, _ => Nat.le_refl 0
  | m + 1, p => by
      unfold countFin
      have ih := countFin_le (fun i : Fin m => p i.succ)
      by_cases h0 : p 0 = true
      · rw [ite_eq_left h0]; omega0
      · rw [ite_eq_right h0]; omega0

private theorem countFin_congr : {k : Nat} → {p q : Fin k → Bool} →
    (∀ i, p i = q i) → countFin p = countFin q
  | 0, _, _, _ => rfl
  | _ + 1, p, q, h => by
      unfold countFin
      rw [h 0, countFin_congr (fun i => h i.succ)]

private theorem countFin_clear_at : {k : Nat} → (p q : Fin k → Bool) → (idx : Fin k) →
    p idx = true → q idx = false → (∀ i, i ≠ idx → q i = p i) →
    countFin q + 1 = countFin p
  | 0, _, _, idx, _, _, _ => Fin.elim0 idx
  | _ + 1, p, q, idx, hp, hq, hRest => by
      refine Fin.cases_induction ?_ (fun j => ?_) idx hp hq hRest
      · intro hp0 hq0 hR
        unfold countFin
        have hTail : countFin (fun i => q i.succ) = countFin (fun i => p i.succ) :=
          countFin_congr fun i => hR i.succ (fun h => by
            have := congrArg Fin.val h; change i.val + 1 = 0 at this; omega0)
        change p 0 = true at hp0; change q 0 = false at hq0
        rw [ite_eq_left hp0, ite_eq_right (by rw [hq0]; decide), hTail]; omega0
      · intro hpj hqj hR
        unfold countFin
        have h0 : q 0 = p 0 := hR 0 (fun h => by
          have := congrArg Fin.val h; change 0 = j.val + 1 at this; omega0)
        have hTail := countFin_clear_at (fun i => p i.succ) (fun i => q i.succ) j hpj hqj
          (fun i hi => hR i.succ (fun h => hi (Fin.ext (by
            have := congrArg Fin.val h; change i.val + 1 = j.val + 1 at this; omega0))))
        rw [h0]; omega0

/-- Axiom-free monotonicity `a + 1 ≤ b → a * k + k ≤ b * k`. -/
private theorem nat_mul_add_le {a b : Nat} (h : a + 1 ≤ b) : ∀ k : Nat, a * k + k ≤ b * k
  | 0 => by omega0
  | k + 1 => by
      have ih := nat_mul_add_le h k
      change a * k + a + (k + 1) ≤ b * k + b
      omega0

/-- Natural termination measure for clearing row `0` and column `0` of an `(m+1) × (m+1)` polynomial matrix. -/
private def pivotMeasure {m : Nat} (M : PolyMatrix (m + 1)) : Nat :=
  (M 0 0).degreeCount * (2 * m + 1) +
    countFin (fun i : Fin m => !(M i.succ 0).isZero) +
    countFin (fun j : Fin m => !(M 0 j.succ).isZero)

/-- Fuel-bounded Euclidean loop clearing all off-diagonal entries in row `0` and column `0`. -/
private def clearFirstCross {m : Nat} {P : PolyMatrix (m + 1)} :
    Nat → StepState P → StepState P
  | 0, st => st
  | fuel + 1, st =>
      match findFin (fun i : Fin m => !(st.cur i.succ 0).isZero) with
      | some i =>
          let st1 := st.elimRow0 i
          if (st1.cur i.succ 0).isZero then
            clearFirstCross fuel st1
          else
            clearFirstCross fuel (st1.swapRows 0 i.succ)
      | none =>
          match findFin (fun j : Fin m => !(st.cur 0 j.succ).isZero) with
          | some j =>
              let st1 := st.elimCol0 j
              if (st1.cur 0 j.succ).isZero then
                clearFirstCross fuel st1
              else
                clearFirstCross fuel (st1.swapCols 0 j.succ)
          | none => st

/-- With `fuel > pivotMeasure st.cur` and nonzero `(0, 0)` pivot, `clearFirstCross` clears row `0` and col `0`. -/
private theorem clearFirstCross_cleared {m : Nat} {P : PolyMatrix (m + 1)} :
    ∀ (fuel : Nat) (st : StepState P),
      (st.cur 0 0).isZero = false → pivotMeasure st.cur < fuel →
      (∀ i : Fin m, ((clearFirstCross fuel st).cur i.succ 0).isZero = true) ∧
      (∀ j : Fin m, ((clearFirstCross fuel st).cur 0 j.succ).isZero = true)
  | 0, st, _, hFuel => (Nat.not_lt_zero _ hFuel).elim
  | fuel + 1, st, hPiv, hFuel => by
      cases hCol : findFin (fun i : Fin m => !(st.cur i.succ 0).isZero) with
      | some i =>
          have hiNz : (st.cur i.succ 0).isZero = false := by
            have h := findFin_some hCol
            cases hz : (st.cur i.succ 0).isZero
            · rfl
            · rw [hz] at h; cases h
          let st1 := st.elimRow0 i
          have hPiv1 : st1.cur 0 0 = st.cur 0 0 := by
            unfold st1 StepState.elimRow0; dsimp only; rw [matrixOfFn_apply]
            have hNe : (0 : Fin (m + 1)) ≠ i.succ := fun h => by
              have := congrArg Fin.val h; change 0 = i.val + 1 at this; omega0
            rw [ite_eq_right hNe]
          have hRemEq : st1.cur i.succ 0 = ((st.cur i.succ 0).divMod (st.cur 0 0)).remainder.normalize := by
            unfold st1 StepState.elimRow0; dsimp only; rw [matrixOfFn_apply, ite_eq_left rfl, ite_eq_left rfl]
          have hRemDeg : (st1.cur i.succ 0).degreeCount < (st.cur 0 0).degreeCount := by
            rw [hRemEq, DensePolynomial.degreeCount_normalize]
            exact DensePolynomial.divMod_remainder_degreeCount_lt (st.cur i.succ 0) (st.cur 0 0) hPiv
          by_cases hRemZ : (st1.cur i.succ 0).isZero = true
          · have hStep : clearFirstCross (fuel + 1) st = clearFirstCross fuel st1 := by
              conv => lhs; unfold clearFirstCross
              rw [hCol]; dsimp only; exact ite_eq_left hRemZ
            have hMeas : pivotMeasure st1.cur < fuel := by
              have hRowSame : countFin (fun j : Fin m => !(st1.cur 0 j.succ).isZero) =
                  countFin (fun j : Fin m => !(st.cur 0 j.succ).isZero) := by
                apply countFin_congr; intro j
                have hNe : (0 : Fin (m + 1)) ≠ i.succ := fun h => by
                  have := congrArg Fin.val h; change 0 = i.val + 1 at this; omega0
                unfold st1 StepState.elimRow0; dsimp only; rw [matrixOfFn_apply, ite_eq_right hNe]
              have hColDrop : countFin (fun k : Fin m => !(st1.cur k.succ 0).isZero) + 1 =
                  countFin (fun k : Fin m => !(st.cur k.succ 0).isZero) := by
                apply countFin_clear_at (fun k => !(st.cur k.succ 0).isZero) (fun k => !(st1.cur k.succ 0).isZero) i
                · rw [hiNz]; rfl
                · rw [hRemZ]; rfl
                · intro k hk
                  have hNe : k.succ ≠ i.succ := fun h => hk (Fin.ext (by
                    have := congrArg Fin.val h; change k.val + 1 = i.val + 1 at this; omega0))
                  unfold st1 StepState.elimRow0; dsimp only; rw [matrixOfFn_apply, ite_eq_right hNe]
              unfold pivotMeasure at hFuel ⊢
              rw [hPiv1, hRowSame]; omega0
            have hRec := clearFirstCross_cleared fuel st1 (by rw [hPiv1]; exact hPiv) hMeas
            exact hStep.symm ▸ hRec
          · have hRemNz : (st1.cur i.succ 0).isZero = false := by
              cases hz : (st1.cur i.succ 0).isZero; rfl; exact (hRemZ hz).elim
            let st2 := st1.swapRows 0 i.succ
            have hStep : clearFirstCross (fuel + 1) st = clearFirstCross fuel st2 := by
              conv => lhs; unfold clearFirstCross
              rw [hCol]; dsimp only; exact ite_eq_right hRemZ
            have hPiv2Eq : st2.cur 0 0 = st1.cur i.succ 0 := by
              change st1.cur (swapIdx 0 i.succ 0) 0 = _
              unfold swapIdx; rw [ite_eq_left rfl]
            have hMeas : pivotMeasure st2.cur < fuel := by
              have hC2 := countFin_le (fun k : Fin m => !(st2.cur k.succ 0).isZero)
              have hR2 := countFin_le (fun j : Fin m => !(st2.cur 0 j.succ).isZero)
              unfold pivotMeasure at hFuel ⊢
              rw [hPiv2Eq]
              have hMul : (st1.cur i.succ 0).degreeCount * (2 * m + 1) + (2 * m + 1) ≤
                  (st.cur 0 0).degreeCount * (2 * m + 1) :=
                nat_mul_add_le hRemDeg (2 * m + 1)
              omega0
            have hRec := clearFirstCross_cleared fuel st2 (by rw [hPiv2Eq]; exact hRemNz) hMeas
            exact hStep.symm ▸ hRec
      | none =>
          have hColAll : ∀ i : Fin m, (st.cur i.succ 0).isZero = true := fun i => by
            have h := findFin_none hCol i
            cases hz : (st.cur i.succ 0).isZero
            · rw [hz] at h; cases h
            · rfl
          cases hRow : findFin (fun j : Fin m => !(st.cur 0 j.succ).isZero) with
          | some j =>
              have hjNz : (st.cur 0 j.succ).isZero = false := by
                have h := findFin_some hRow
                cases hz : (st.cur 0 j.succ).isZero
                · rfl
                · rw [hz] at h; cases h
              let st1 := st.elimCol0 j
              have hPiv1 : st1.cur 0 0 = st.cur 0 0 := by
                unfold st1 StepState.elimCol0; dsimp only; rw [matrixOfFn_apply]
                have hNe : (0 : Fin (m + 1)) ≠ j.succ := fun h => by
                  have := congrArg Fin.val h; change 0 = j.val + 1 at this; omega0
                rw [ite_eq_right hNe]
              have hRemEq : st1.cur 0 j.succ = ((st.cur 0 j.succ).divMod (st.cur 0 0)).remainder.normalize := by
                unfold st1 StepState.elimCol0; dsimp only; rw [matrixOfFn_apply, ite_eq_left rfl, ite_eq_left rfl]
              have hRemDeg : (st1.cur 0 j.succ).degreeCount < (st.cur 0 0).degreeCount := by
                rw [hRemEq, DensePolynomial.degreeCount_normalize]
                exact DensePolynomial.divMod_remainder_degreeCount_lt (st.cur 0 j.succ) (st.cur 0 0) hPiv
              by_cases hRemZ : (st1.cur 0 j.succ).isZero = true
              · have hStep : clearFirstCross (fuel + 1) st = clearFirstCross fuel st1 := by
                  conv => lhs; unfold clearFirstCross
                  rw [hCol]; dsimp only; rw [hRow]; dsimp only; exact ite_eq_left hRemZ
                have hMeas : pivotMeasure st1.cur < fuel := by
                  have hColSame : countFin (fun k : Fin m => !(st1.cur k.succ 0).isZero) =
                      countFin (fun k : Fin m => !(st.cur k.succ 0).isZero) := by
                    apply countFin_congr; intro k
                    have hNe : (0 : Fin (m + 1)) ≠ j.succ := fun h => by
                      have := congrArg Fin.val h; change 0 = j.val + 1 at this; omega0
                    unfold st1 StepState.elimCol0; dsimp only; rw [matrixOfFn_apply, ite_eq_right hNe]
                  have hRowDrop : countFin (fun k : Fin m => !(st1.cur 0 k.succ).isZero) + 1 =
                      countFin (fun k : Fin m => !(st.cur 0 k.succ).isZero) := by
                    apply countFin_clear_at (fun k => !(st.cur 0 k.succ).isZero) (fun k => !(st1.cur 0 k.succ).isZero) j
                    · rw [hjNz]; rfl
                    · rw [hRemZ]; rfl
                    · intro k hk
                      have hNe : k.succ ≠ j.succ := fun h => hk (Fin.ext (by
                        have := congrArg Fin.val h; change k.val + 1 = j.val + 1 at this; omega0))
                      unfold st1 StepState.elimCol0; dsimp only; rw [matrixOfFn_apply, ite_eq_right hNe]
                  unfold pivotMeasure at hFuel ⊢
                  rw [hPiv1, hColSame]; omega0
                have hRec := clearFirstCross_cleared fuel st1 (by rw [hPiv1]; exact hPiv) hMeas
                exact hStep.symm ▸ hRec
              · have hRemNz : (st1.cur 0 j.succ).isZero = false := by
                  cases hz : (st1.cur 0 j.succ).isZero; rfl; exact (hRemZ hz).elim
                let st2 := st1.swapCols 0 j.succ
                have hStep : clearFirstCross (fuel + 1) st = clearFirstCross fuel st2 := by
                  conv => lhs; unfold clearFirstCross
                  rw [hCol]; dsimp only; rw [hRow]; dsimp only; exact ite_eq_right hRemZ
                have hPiv2Eq : st2.cur 0 0 = st1.cur 0 j.succ := by
                  change st1.cur 0 (swapIdx 0 j.succ 0) = _
                  unfold swapIdx; rw [ite_eq_left rfl]
                have hMeas : pivotMeasure st2.cur < fuel := by
                  have hC2 := countFin_le (fun k : Fin m => !(st2.cur k.succ 0).isZero)
                  have hR2 := countFin_le (fun k : Fin m => !(st2.cur 0 k.succ).isZero)
                  unfold pivotMeasure at hFuel ⊢
                  rw [hPiv2Eq]
                  have hMul : (st1.cur 0 j.succ).degreeCount * (2 * m + 1) + (2 * m + 1) ≤
                      (st.cur 0 0).degreeCount * (2 * m + 1) :=
                    nat_mul_add_le hRemDeg (2 * m + 1)
                  omega0
                have hRec := clearFirstCross_cleared fuel st2 (by rw [hPiv2Eq]; exact hRemNz) hMeas
                exact hStep.symm ▸ hRec
          | none =>
              have hStep : clearFirstCross (fuel + 1) st = st := by
                unfold clearFirstCross; rw [hCol]; dsimp only; rw [hRow]
              have hDone : (∀ i : Fin m, (st.cur i.succ 0).isZero = true) ∧
                  (∀ j : Fin m, (st.cur 0 j.succ).isZero = true) :=
                ⟨hColAll, fun j => by
                  have h := findFin_none hRow j
                  cases hz : (st.cur 0 j.succ).isZero
                  · rw [hz] at h; cases h
                  · rfl⟩
              exact hStep.symm ▸ hDone

/-- Find any nonzero entry `(r, c)` in an `n × n` polynomial matrix. -/
private def findAnyNonzero {n : Nat} (M : PolyMatrix n) : Option (Fin n × Fin n) :=
  match findFin (fun r : Fin n => (findFin (fun c : Fin n => !(M r c).isZero)).isSome) with
  | none => none
  | some r =>
      match findFin (fun c : Fin n => !(M r c).isZero) with
      | none => none
      | some c => some (r, c)

private theorem findAnyNonzero_some {n : Nat} {M : PolyMatrix n} {r c : Fin n}
    (h : findAnyNonzero M = some (r, c)) : (M r c).isZero = false := by
  unfold findAnyNonzero at h
  cases hR : findFin (fun i : Fin n => (findFin (fun j : Fin n => !(M i j).isZero)).isSome) with
  | none => rw [hR] at h; cases h
  | some r0 =>
      rw [hR] at h; dsimp only at h
      cases hC : findFin (fun j : Fin n => !(M r0 j).isZero) with
      | none => rw [hC] at h; cases h
      | some c0 =>
          rw [hC] at h; dsimp only at h
          have hPair := Option.some.inj h
          have hr : r = r0 := (congrArg Prod.fst hPair).symm
          have hc : c = c0 := (congrArg Prod.snd hPair).symm
          rw [hr, hc]
          have hT := findFin_some hC
          cases hz : (M r0 c0).isZero
          · rfl
          · rw [hz] at hT; cases hT

private theorem findAnyNonzero_none {n : Nat} {M : PolyMatrix n}
    (h : findAnyNonzero M = none) (r c : Fin n) : (M r c).isZero = true := by
  unfold findAnyNonzero at h
  cases hR : findFin (fun i : Fin n => (findFin (fun j : Fin n => !(M i j).isZero)).isSome) with
  | none =>
      have hRf := findFin_none hR r
      cases hC : findFin (fun j : Fin n => !(M r j).isZero) with
      | none =>
          have hCf := findFin_none hC c
          cases hz : (M r c).isZero
          · rw [hz] at hCf; cases hCf
          · rfl
      | some c0 => rw [hC] at hRf; cases hRf
  | some r0 =>
      have hRt := findFin_some hR
      rw [hR] at h; dsimp only at h
      cases hC : findFin (fun j : Fin n => !(M r0 j).isZero) with
      | none => rw [hC] at hRt; cases hRt
      | some c0 => rw [hC] at h; cases h

/-- Lift an `m × m` polynomial matrix `A` to `(m + 1) × (m + 1)` as `1 ⊕ A`. -/
private def liftOnePlus {m : Nat} (A : PolyMatrix m) : PolyMatrix (m + 1) :=
  matrixOfFn fun r c =>
    Fin.cases (Fin.cases (DensePolynomial.constant 1) (fun _ => 0) c)
      (fun r' => Fin.cases 0 (fun c' => A r' c') c) r

/-- Lift an `m × m` scalar matrix `A` with top-left scalar `a` to `(m + 1) × (m + 1)` as `diag(a) ⊕ A`. -/
private def liftDiagScalar {m : Nat} (a : Canonical) (A : SquareMatrix Canonical m) :
    SquareMatrix Canonical (m + 1) :=
  matrixOfFn fun r c =>
    Fin.cases (motive := fun _ => Canonical)
      (Fin.cases (motive := fun _ => Canonical) a (fun _ => 0) c)
      (fun r' => Fin.cases (motive := fun _ => Canonical) 0 (fun c' => A r' c') c) r

private theorem liftDiagScalar_zero_zero {m : Nat} (a : Canonical) (A : SquareMatrix Canonical m) :
    liftDiagScalar a A 0 0 = a := by
  unfold liftDiagScalar; rw [matrixOfFn_apply]; rfl

private theorem liftDiagScalar_zero_succ {m : Nat} (a : Canonical) (A : SquareMatrix Canonical m) (c' : Fin m) :
    liftDiagScalar a A 0 c'.succ = 0 := by
  unfold liftDiagScalar; rw [matrixOfFn_apply]; rfl

private theorem liftDiagScalar_succ_zero {m : Nat} (a : Canonical) (A : SquareMatrix Canonical m) (r' : Fin m) :
    liftDiagScalar a A r'.succ 0 = 0 := by
  unfold liftDiagScalar; rw [matrixOfFn_apply]; rfl

private theorem liftDiagScalar_succ_succ {m : Nat} (a : Canonical) (A : SquareMatrix Canonical m) (r' c' : Fin m) :
    liftDiagScalar a A r'.succ c'.succ = A r' c' := by
  unfold liftDiagScalar; rw [matrixOfFn_apply]; rfl

/-- Evaluating `liftOnePlus A` yields `liftDiagScalar 1 (evalMatrix z A)`. -/
private theorem eval_liftOnePlus {m : Nat} (A : PolyMatrix m) (z : Canonical) :
    Evaluation.evalMatrix z (liftOnePlus A) = liftDiagScalar 1 (Evaluation.evalMatrix z A) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [Evaluation.evalMatrix_apply]; unfold liftOnePlus; rw [matrixOfFn_apply]
  refine Fin.cases_induction ?_ (fun r' => ?_) r
  · refine Fin.cases_induction ?_ (fun c' => ?_) c
    · exact (DensePolynomial.eval_constant 1 z).trans (liftDiagScalar_zero_zero 1 _).symm
    · exact (DensePolynomial.eval_zero z).trans (liftDiagScalar_zero_succ 1 _ c').symm
  · refine Fin.cases_induction ?_ (fun c' => ?_) c
    · exact (DensePolynomial.eval_zero z).trans (liftDiagScalar_succ_zero 1 _ r').symm
    · exact (Evaluation.evalMatrix_apply z A r' c').symm.trans (liftDiagScalar_succ_succ 1 _ r' c').symm

/-- Multiplying two block-diagonal matrices `diag(a) ⊕ A` and `diag(b) ⊕ B` yields `diag(a * b) ⊕ (A * B)`. -/
private theorem mul_liftDiagScalar {m : Nat} (a b : Canonical) (A B : SquareMatrix Canonical m) :
    mul (liftDiagScalar a A) (liftDiagScalar b B) = liftDiagScalar (a * b) (mul A B) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply, sumFin_succ]
  refine Fin.cases_induction ?_ (fun r' => ?_) r
  · refine Fin.cases_induction ?_ (fun c' => ?_) c
    · change liftDiagScalar a A 0 0 * liftDiagScalar b B 0 0 +
          sumFin (fun k : Fin m => liftDiagScalar a A 0 k.succ * liftDiagScalar b B k.succ 0) =
          liftDiagScalar (a * b) (mul A B) 0 0
      rw [liftDiagScalar_zero_zero, liftDiagScalar_zero_zero, liftDiagScalar_zero_zero]
      have hZ : sumFin (fun k : Fin m => liftDiagScalar a A 0 k.succ * liftDiagScalar b B k.succ 0) = 0 :=
        (sumFin_congr (fun k => by rw [liftDiagScalar_zero_succ, zero_mul])).trans sumFin_zero
      rw [hZ, add_zero]
    · change liftDiagScalar a A 0 0 * liftDiagScalar b B 0 c'.succ +
          sumFin (fun k : Fin m => liftDiagScalar a A 0 k.succ * liftDiagScalar b B k.succ c'.succ) =
          liftDiagScalar (a * b) (mul A B) 0 c'.succ
      rw [liftDiagScalar_zero_zero, liftDiagScalar_zero_succ, liftDiagScalar_zero_succ, mul_zero, zero_add]
      exact (sumFin_congr (fun k => by rw [liftDiagScalar_zero_succ, zero_mul])).trans sumFin_zero
  · refine Fin.cases_induction ?_ (fun c' => ?_) c
    · change liftDiagScalar a A r'.succ 0 * liftDiagScalar b B 0 0 +
          sumFin (fun k : Fin m => liftDiagScalar a A r'.succ k.succ * liftDiagScalar b B k.succ 0) =
          liftDiagScalar (a * b) (mul A B) r'.succ 0
      rw [liftDiagScalar_succ_zero, liftDiagScalar_succ_zero, zero_mul, zero_add]
      exact (sumFin_congr (fun k => by rw [liftDiagScalar_succ_zero, mul_zero])).trans sumFin_zero
    · change liftDiagScalar a A r'.succ 0 * liftDiagScalar b B 0 c'.succ +
          sumFin (fun k : Fin m => liftDiagScalar a A r'.succ k.succ * liftDiagScalar b B k.succ c'.succ) =
          liftDiagScalar (a * b) (mul A B) r'.succ c'.succ
      rw [liftDiagScalar_succ_zero, liftDiagScalar_zero_succ, liftDiagScalar_succ_succ, mul_zero, zero_add,
        SquareMatrix.Multiplication.mul_apply]
      apply sumFin_congr; intro k
      rw [liftDiagScalar_succ_succ, liftDiagScalar_succ_succ]

/-- `liftDiagScalar 1 identity = identity`. -/
private theorem liftDiagScalar_identity (m : Nat) :
    liftDiagScalar 1 (identity : SquareMatrix Canonical m) = identity := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold identity; rw [matrixOfFn_apply]
  refine Fin.cases_induction ?_ (fun r' => ?_) r
  · refine Fin.cases_induction ?_ (fun c' => ?_) c
    · rw [ite_eq_left rfl]; exact liftDiagScalar_zero_zero 1 _
    · rw [ite_eq_right (fun h => by have := congrArg Fin.val h; change 0 = c'.val + 1 at this; omega0)]
      exact liftDiagScalar_zero_succ 1 _ c'
  · refine Fin.cases_induction ?_ (fun c' => ?_) c
    · rw [ite_eq_right (fun h => by have := congrArg Fin.val h; change r'.val + 1 = 0 at this; omega0)]
      exact liftDiagScalar_succ_zero 1 _ r'
    · rw [liftDiagScalar_succ_succ, matrixOfFn_apply]
      by_cases h : r' = c'
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (fun heq => h (Fin.ext (by
          have := congrArg Fin.val heq; change r'.val + 1 = c'.val + 1 at this; omega0)))]

/-! ## Public constructive unimodular polynomial diagonalization `PolyDiag` -/

set_option genInjectivity false in
/-- Normalization, unimodularity, and pointwise factorization laws for a `PolyDiag`. -/
structure PolyDiagLaws {n : Nat} (P u uInv v vInv : PolyMatrix n)
    (diag : Fin n → DensePolynomial Canonical) : Prop where
  /-- Every diagonal polynomial entry is normalized. -/
  diag_norm : ∀ i, (diag i).normalize = diag i
  /-- Pointwise right inverse `U(z) U(z)⁻¹ = I_n`. -/
  u_mul_uInv : ∀ z, mul (Evaluation.evalMatrix z u) (Evaluation.evalMatrix z uInv) = identity
  /-- Pointwise left inverse `U(z)⁻¹ U(z) = I_n`. -/
  uInv_mul_u : ∀ z, mul (Evaluation.evalMatrix z uInv) (Evaluation.evalMatrix z u) = identity
  /-- Pointwise right inverse `V(z) V(z)⁻¹ = I_n`. -/
  v_mul_vInv : ∀ z, mul (Evaluation.evalMatrix z v) (Evaluation.evalMatrix z vInv) = identity
  /-- Pointwise left inverse `V(z)⁻¹ V(z) = I_n`. -/
  vInv_mul_v : ∀ z, mul (Evaluation.evalMatrix z vInv) (Evaluation.evalMatrix z v) = identity
  /-- Pointwise diagonalization identity `U(z) P(z) V(z) = diag(d₀(z), …, d_{n-1}(z))`. -/
  factor_eq : ∀ z,
    mul (mul (Evaluation.evalMatrix z u) (Evaluation.evalMatrix z P)) (Evaluation.evalMatrix z v) =
      scalarDiag fun i => (diag i).eval z

set_option genInjectivity false in
/-- Complete constructive unimodular diagonalization `U(z) P(z) V(z) = diag(d₀(z), …, d_{n-1}(z))`
of an `n × n` polynomial matrix `P` over `DensePolynomial Canonical`. -/
structure PolyDiag {n : Nat} (P : PolyMatrix n) where
  /-- Left unimodular polynomial matrix `U(z)`. -/
  u : PolyMatrix n
  /-- Exact polynomial inverse `U(z)⁻¹`. -/
  uInv : PolyMatrix n
  /-- Right unimodular polynomial matrix `V(z)`. -/
  v : PolyMatrix n
  /-- Exact polynomial inverse `V(z)⁻¹`. -/
  vInv : PolyMatrix n
  /-- Normalized diagonal polynomial entries `d₀(z), …, d_{n-1}(z)`. -/
  diag : Fin n → DensePolynomial Canonical
  /-- Normalization, unimodularity, and pointwise factorization laws. -/
  laws : PolyDiagLaws P u uInv v vInv diag

constructive_injectivity PolyDiag

namespace PolyDiag

/-- Every diagonal polynomial entry is normalized. -/
theorem diag_norm {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (i : Fin n) :
    (d.diag i).normalize = d.diag i :=
  d.laws.diag_norm i

/-- Pointwise right inverse `U(z) U(z)⁻¹ = I_n`. -/
theorem u_mul_uInv {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    mul (Evaluation.evalMatrix z d.u) (Evaluation.evalMatrix z d.uInv) = identity :=
  d.laws.u_mul_uInv z

/-- Pointwise left inverse `U(z)⁻¹ U(z) = I_n`. -/
theorem uInv_mul_u {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    mul (Evaluation.evalMatrix z d.uInv) (Evaluation.evalMatrix z d.u) = identity :=
  d.laws.uInv_mul_u z

/-- Pointwise right inverse `V(z) V(z)⁻¹ = I_n`. -/
theorem v_mul_vInv {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    mul (Evaluation.evalMatrix z d.v) (Evaluation.evalMatrix z d.vInv) = identity :=
  d.laws.v_mul_vInv z

/-- Pointwise left inverse `V(z)⁻¹ V(z) = I_n`. -/
theorem vInv_mul_v {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    mul (Evaluation.evalMatrix z d.vInv) (Evaluation.evalMatrix z d.v) = identity :=
  d.laws.vInv_mul_v z

/-- Pointwise diagonalization identity `U(z) P(z) V(z) = diag(d₀(z), …, d_{n-1}(z))`. -/
theorem factor_eq {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    mul (mul (Evaluation.evalMatrix z d.u) (Evaluation.evalMatrix z P)) (Evaluation.evalMatrix z d.v) =
      scalarDiag fun i => (d.diag i).eval z :=
  d.laws.factor_eq z

/-- Constructive Euclidean diagonalization of any `n × n` polynomial matrix `P : PolyMatrix n`. -/
def compute : {n : Nat} → (P : PolyMatrix n) → PolyDiag P
  | 0, _ =>
      { u := polyIdentity 0
        uInv := polyIdentity 0
        v := polyIdentity 0
        vInv := polyIdentity 0
        diag := fun i => Fin.elim0 i
        laws :=
          { diag_norm := fun i => Fin.elim0 i
            u_mul_uInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
            uInv_mul_u := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
            v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
            vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
            factor_eq := fun _ => SquareMatrix.matrix_ext fun r => Fin.elim0 r } }
  | m + 1, P =>
      let st0 := StepState.init P
      match hAny : findAnyNonzero st0.cur with
      | none =>
          { u := polyIdentity (m + 1)
            uInv := polyIdentity (m + 1)
            v := polyIdentity (m + 1)
            vInv := polyIdentity (m + 1)
            diag := fun _ => 0
            laws :=
              { diag_norm := fun _ => DensePolynomial.normalize_zero
                u_mul_uInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
                uInv_mul_u := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
                v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
                vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
                factor_eq := fun z => by
                  rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul, MatrixLaurent.scalar_mul_identity]
                  apply SquareMatrix.matrix_ext; intro r c
                  rw [Evaluation.evalMatrix_apply]; unfold scalarDiag; rw [matrixOfFn_apply]
                  have hZ := findAnyNonzero_none hAny r c
                  have hEv : (P r c).eval z = 0 := by
                    have hNorm : ((P r c).normalize).isZero = true := by
                      unfold st0 StepState.init at hZ; dsimp only at hZ; rw [matrixOfFn_apply] at hZ; exact hZ
                    rw [← DensePolynomial.eval_normalize]
                    exact DensePolynomial.eval_eq_zero_of_isZero hNorm z
                  rw [hEv]
                  by_cases h : r = c
                  · rw [ite_eq_left h, DensePolynomial.eval_zero]
                  · rw [ite_eq_right h] } }
      | some (r0, c0) =>
          let stSwapped := (st0.swapRows 0 r0).swapCols 0 c0
          have hPivNz : (stSwapped.cur 0 0).isZero = false := by
            have h0 := findAnyNonzero_some hAny
            have hEq : stSwapped.cur 0 0 = st0.cur r0 c0 := by
              unfold stSwapped StepState.swapCols StepState.swapRows; dsimp only
              rw [matrixOfFn_apply, matrixOfFn_apply]; unfold swapIdx; rw [ite_eq_left rfl, ite_eq_left rfl]
            rw [hEq]; exact h0
          let stCross := clearFirstCross (pivotMeasure stSwapped.cur + 1) stSwapped
          have hCleared := clearFirstCross_cleared (pivotMeasure stSwapped.cur + 1) stSwapped hPivNz
            (Nat.lt_succ_self _)
          let subP : PolyMatrix m := matrixOfFn fun r c => stCross.cur r.succ c.succ
          let subD := compute subP
          let uLift := liftOnePlus subD.u
          let uLiftInv := liftOnePlus subD.uInv
          let vLift := liftOnePlus subD.v
          let vLiftInv := liftOnePlus subD.vInv
          { u := polyMatMul uLift stCross.u
            uInv := polyMatMul stCross.uInv uLiftInv
            v := polyMatMul stCross.v vLift
            vInv := polyMatMul vLiftInv stCross.vInv
            diag := Fin.cases (stCross.cur 0 0) subD.diag
            laws :=
              { diag_norm := fun i => by
                  refine Fin.cases_induction ?_ (fun j => ?_) i
                  · exact stCross.cur_norm 0 0
                  · exact subD.diag_norm j
                u_mul_uInv := fun z => by
                  rw [eval_polyMatMul, eval_polyMatMul, SquareMatrix.Multiplication.mul_assoc,
                    ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z stCross.u),
                    stCross.u_mul_uInv z, MatrixLaurent.scalar_identity_mul,
                    eval_liftOnePlus, eval_liftOnePlus, mul_liftDiagScalar, one_mul,
                    subD.u_mul_uInv z, liftDiagScalar_identity]
                uInv_mul_u := fun z => by
                  rw [eval_polyMatMul, eval_polyMatMul, SquareMatrix.Multiplication.mul_assoc,
                    ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z uLiftInv),
                    eval_liftOnePlus, eval_liftOnePlus, mul_liftDiagScalar, one_mul,
                    subD.uInv_mul_u z, liftDiagScalar_identity,
                    MatrixLaurent.scalar_identity_mul, stCross.uInv_mul_u z]
                v_mul_vInv := fun z => by
                  rw [eval_polyMatMul, eval_polyMatMul, SquareMatrix.Multiplication.mul_assoc,
                    ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z vLift),
                    eval_liftOnePlus, eval_liftOnePlus, mul_liftDiagScalar, one_mul,
                    subD.v_mul_vInv z, liftDiagScalar_identity,
                    MatrixLaurent.scalar_identity_mul, stCross.v_mul_vInv z]
                vInv_mul_v := fun z => by
                  rw [eval_polyMatMul, eval_polyMatMul, SquareMatrix.Multiplication.mul_assoc,
                    ← SquareMatrix.Multiplication.mul_assoc (Evaluation.evalMatrix z stCross.vInv),
                    stCross.vInv_mul_v z, MatrixLaurent.scalar_identity_mul,
                    eval_liftOnePlus, eval_liftOnePlus, mul_liftDiagScalar, one_mul,
                    subD.vInv_mul_v z, liftDiagScalar_identity]
                factor_eq := fun z => by
                  have hCrossEv : Evaluation.evalMatrix z stCross.cur =
                      liftDiagScalar ((stCross.cur 0 0).eval z) (Evaluation.evalMatrix z subP) := by
                    apply SquareMatrix.matrix_ext; intro r c
                    rw [Evaluation.evalMatrix_apply]
                    refine Fin.cases_induction ?_ (fun r' => ?_) r
                    · refine Fin.cases_induction ?_ (fun c' => ?_) c
                      · exact (liftDiagScalar_zero_zero _ _).symm
                      · exact (DensePolynomial.eval_eq_zero_of_isZero (hCleared.2 c') z).trans
                          (liftDiagScalar_zero_succ _ _ c').symm
                    · refine Fin.cases_induction ?_ (fun c' => ?_) c
                      · exact (DensePolynomial.eval_eq_zero_of_isZero (hCleared.1 r') z).trans
                          (liftDiagScalar_succ_zero _ _ r').symm
                      · rw [liftDiagScalar_succ_succ, Evaluation.evalMatrix_apply]
                        unfold subP; rw [matrixOfFn_apply]
                  rw [eval_polyMatMul, eval_polyMatMul]
                  have hAssoc : mul (mul (mul (Evaluation.evalMatrix z uLift) (Evaluation.evalMatrix z stCross.u))
                        (Evaluation.evalMatrix z P))
                      (mul (Evaluation.evalMatrix z stCross.v) (Evaluation.evalMatrix z vLift)) =
                      mul (mul (Evaluation.evalMatrix z uLift) (Evaluation.evalMatrix z stCross.cur))
                        (Evaluation.evalMatrix z vLift) := by
                    rw [← stCross.inv_eq z]
                    rw [SquareMatrix.Multiplication.mul_assoc, SquareMatrix.Multiplication.mul_assoc,
                      SquareMatrix.Multiplication.mul_assoc, SquareMatrix.Multiplication.mul_assoc,
                      SquareMatrix.Multiplication.mul_assoc]
                  rw [hAssoc, eval_liftOnePlus, eval_liftOnePlus, hCrossEv,
                    mul_liftDiagScalar, mul_liftDiagScalar, one_mul, mul_one, subD.factor_eq z]
                  apply SquareMatrix.matrix_ext; intro r c
                  unfold scalarDiag; rw [matrixOfFn_apply]
                  refine Fin.cases_induction ?_ (fun r' => ?_) r
                  · refine Fin.cases_induction ?_ (fun c' => ?_) c
                    · rw [ite_eq_left rfl]; exact liftDiagScalar_zero_zero _ _
                    · rw [ite_eq_right (fun h => by
                        have := congrArg Fin.val h; change 0 = c'.val + 1 at this; omega0)]
                      exact liftDiagScalar_zero_succ _ _ c'
                  · refine Fin.cases_induction ?_ (fun c' => ?_) c
                    · rw [ite_eq_right (fun h => by
                        have := congrArg Fin.val h; change r'.val + 1 = 0 at this; omega0)]
                      exact liftDiagScalar_succ_zero _ _ r'
                    · rw [liftDiagScalar_succ_succ, matrixOfFn_apply]
                      by_cases h : r' = c'
                      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
                      · rw [ite_eq_right h, ite_eq_right (fun heq => h (Fin.ext (by
                          have := congrArg Fin.val heq; change r'.val + 1 = c'.val + 1 at this; omega0)))] } }

/-- Determinant product identity for any `PolyDiag P`:
`det(U(z)) * det(P(z)) * det(V(z)) = ∏_i d_i(z)`. -/
theorem det_factor_eq {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    scalarDeterminant n (Evaluation.evalMatrix z d.u) *
      scalarDeterminant n (Evaluation.evalMatrix z P) *
      scalarDeterminant n (Evaluation.evalMatrix z d.v) =
      prodFin fun i => (d.diag i).eval z := by
  rw [← scalarDeterminant_mul, ← scalarDeterminant_mul, d.factor_eq z, scalarDeterminant_scalarDiag]

/-- `det(U(z)) * det(U(z)⁻¹) = 1` at every `z : Canonical`. -/
theorem det_u_mul_uInv {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    scalarDeterminant n (Evaluation.evalMatrix z d.u) *
      scalarDeterminant n (Evaluation.evalMatrix z d.uInv) = 1 := by
  rw [← scalarDeterminant_mul, d.u_mul_uInv z, scalarDeterminant_identity]

/-- `det(V(z)) * det(V(z)⁻¹) = 1` at every `z : Canonical`. -/
theorem det_v_mul_vInv {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical) :
    scalarDeterminant n (Evaluation.evalMatrix z d.v) *
      scalarDeterminant n (Evaluation.evalMatrix z d.vInv) = 1 := by
  rw [← scalarDeterminant_mul, d.v_mul_vInv z, scalarDeterminant_identity]

/-- If `det(P(z)) ≠ 0`, then every diagonal entry `d_i(z)` is nonzero at `z`. -/
theorem diag_eval_ne_zero_of_det_ne_zero {n : Nat} {P : PolyMatrix n} (d : PolyDiag P) (z : Canonical)
    (hDet : scalarDeterminant n (Evaluation.evalMatrix z P) ≠ 0) (i : Fin n) :
    (d.diag i).eval z ≠ 0 := by
  intro hZero
  have hProdZero : prodFin (fun j => (d.diag j).eval z) = 0 := by
    have aux : ∀ {k : Nat} (f : Fin k → Canonical) (idx : Fin k), f idx = 0 → prodFin f = 0 := by
      intro k f idx hf
      induction k with
      | zero => exact Fin.elim0 idx
      | succ m ih =>
          refine Fin.cases_induction ?_ (fun j => ?_) idx hf
          · intro h0; change f 0 = 0 at h0; change f 0 * _ = 0; rw [h0, zero_mul]
          · intro hj; change f 0 * prodFin _ = 0; rw [ih (fun a => f a.succ) j hj, mul_zero]
    exact aux (fun j => (d.diag j).eval z) i hZero
  have hEq := d.det_factor_eq z
  rw [hProdZero] at hEq
  have hDetU : scalarDeterminant n (Evaluation.evalMatrix z d.u) ≠ 0 := by
    intro h0; have h1 := d.det_u_mul_uInv z; rw [h0, zero_mul] at h1
    exact (by decide : (0 : Canonical) ≠ 1) h1
  have hDetV : scalarDeterminant n (Evaluation.evalMatrix z d.v) ≠ 0 := by
    intro h0; have h1 := d.det_v_mul_vInv z; rw [h0, zero_mul] at h1
    exact (by decide : (0 : Canonical) ≠ 1) h1
  have hMul1 : scalarDeterminant n (Evaluation.evalMatrix z d.u) *
      scalarDeterminant n (Evaluation.evalMatrix z P) = 0 := by
    have hInvV := congrArg (· * scalarDeterminant n (Evaluation.evalMatrix z d.vInv)) hEq
    rw [zero_mul, mul_assoc, d.det_v_mul_vInv z, mul_one] at hInvV
    exact hInvV
  have hDet0 : scalarDeterminant n (Evaluation.evalMatrix z P) = 0 := by
    have hInvU := congrArg (scalarDeterminant n (Evaluation.evalMatrix z d.uInv) * ·) hMul1
    rw [mul_zero, ← mul_assoc, mul_comm (scalarDeterminant n (Evaluation.evalMatrix z d.uInv)),
      d.det_u_mul_uInv z, one_mul] at hInvU
    exact hInvU
  exact hDet hDet0

end PolyDiag

end Purelib.Polynomial.Laurent.Matrix
