module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.EigenvalueOrder
public import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.Filter
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.CountWhere
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-! Constructive Courant–Fischer min–max and max–min variational characterizations of Hermitian
eigenvalues over injective finite Gaussian subspaces, plus extremal Rayleigh-quotient bounds. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_zero)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (matrixVector)
open Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Injective subspace predicate and index-filtered coordinate maps -/

/-- A rectangular matrix `V : K^{n × d}` parameterizes an explicit `d`-dimensional subspace of `K^n`
when its linear action is injective. -/
@[expose] def IsInjectiveMap {n d : Nat} (V : Rectangular Canonical n d) : Prop :=
  ∀ u v : Data.Vector Canonical d, Rectangular.apply V u = Rectangular.apply V v → u = v

private def filteredIndices {n : Nat} (pred : Fin n → Bool) : List (Fin n) :=
  (List.ofFn fun i : Fin n => i).filter pred

private theorem mem_filteredIndices {n : Nat} (pred : Fin n → Bool) (i : Fin n) :
    i ∈ filteredIndices pred ↔ pred i = true := by
  unfold filteredIndices
  exact ⟨fun m => (Purelib.Data.List.Filter.mem_filter.mp m).2,
    fun hp => Purelib.Data.List.Filter.mem_filter.mpr
      ⟨Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩⟩

private theorem filteredIndices_nodup {n : Nat} (pred : Fin n → Bool) :
    (filteredIndices pred).Nodup :=
  Purelib.Data.List.Filter.pairwise_filter _
    (Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective fun _ _ h => h)

private def filteredEmbedding {n d : Nat} (pred : Fin n → Bool)
    (hLen : d ≤ (filteredIndices pred).length) : Rectangular Canonical n d :=
  Rectangular.ofFn fun row col =>
    if row = (filteredIndices pred)[col.val]'(Nat.lt_of_lt_of_le col.isLt hLen) then 1 else 0

private theorem filteredEmbedding_readback {n d : Nat} (pred : Fin n → Bool)
    (hLen : d ≤ (filteredIndices pred).length) (u : Data.Vector Canonical d) (pos : Fin d) :
    Rectangular.apply (filteredEmbedding pred hLen) u
      ((filteredIndices pred)[pos.val]'(Nat.lt_of_lt_of_le pos.isLt hLen)) = u pos := by
  rw [Rectangular.apply_at]
  calc
    sumFin (fun col => filteredEmbedding pred hLen _ col * u col) =
        sumFin (fun col => if col = pos then u col else 0) := by
      apply sumFin_congr; intro col
      rw [filteredEmbedding, Rectangular.ofFn_apply]
      by_cases same : col = pos
      · subst same; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · have diff : (filteredIndices pred)[pos.val]'(Nat.lt_of_lt_of_le pos.isLt hLen) ≠
            (filteredIndices pred)[col.val]'(Nat.lt_of_lt_of_le col.isLt hLen) := fun eq =>
          same (Fin.ext (Purelib.Data.List.Nodup.getElem_index_injective
            (filteredIndices_nodup pred) _ _ eq).symm)
        rw [ite_eq_right diff, ite_eq_right same, zero_mul]
    _ = u pos := sumFin_ite_eq pos _

private theorem filteredEmbedding_injective {n d : Nat} (pred : Fin n → Bool)
    (hLen : d ≤ (filteredIndices pred).length) :
    IsInjectiveMap (filteredEmbedding pred hLen) := by
  intro u v hEq
  apply vector_ext; intro pos
  have h := congrArg (fun vec => vec ((filteredIndices pred)[pos.val]'(Nat.lt_of_lt_of_le pos.isLt hLen))) hEq
  rw [filteredEmbedding_readback, filteredEmbedding_readback] at h
  exact h

private theorem filteredEmbedding_support {n d : Nat} (pred : Fin n → Bool)
    (hLen : d ≤ (filteredIndices pred).length) (u : Data.Vector Canonical d) (i : Fin n) :
    pred i = true ∨ Rectangular.apply (filteredEmbedding pred hLen) u i = 0 := by
  cases hp : pred i with
  | true => exact .inl rfl
  | false =>
    right; rw [Rectangular.apply_at]
    exact (sumFin_congr fun col => by
      rw [filteredEmbedding, Rectangular.ofFn_apply]
      have diff : i ≠ (filteredIndices pred)[col.val]'(Nat.lt_of_lt_of_le col.isLt hLen) := fun eq => by
        have ht := (mem_filteredIndices pred i).mp (eq ▸ List.getElem_mem _)
        rw [hp] at ht; cases ht
      rw [ite_eq_right diff, zero_mul]).trans sumFin_zero

private def filteredProjection {n : Nat} (pred : Fin n → Bool) :
    Rectangular Canonical (filteredIndices pred).length n :=
  Rectangular.ofFn fun row col =>
    if col = (filteredIndices pred)[row.val]'row.isLt then 1 else 0

private theorem filteredProjection_readback {n : Nat} (pred : Fin n → Bool)
    (v : Data.Vector Canonical n) (pos : Fin (filteredIndices pred).length) :
    Rectangular.apply (filteredProjection pred) v pos = v ((filteredIndices pred)[pos.val]'pos.isLt) := by
  rw [Rectangular.apply_at]
  calc
    sumFin (fun col => filteredProjection pred pos col * v col) =
        sumFin (fun col => if col = (filteredIndices pred)[pos.val]'pos.isLt then v col else 0) := by
      apply sumFin_congr; intro col
      rw [filteredProjection, Rectangular.ofFn_apply]
      by_cases same : col = (filteredIndices pred)[pos.val]'pos.isLt
      · rw [ite_eq_left same, ite_eq_left same, one_mul]
      · rw [ite_eq_right same, ite_eq_right same, zero_mul]
    _ = v ((filteredIndices pred)[pos.val]'pos.isLt) := sumFin_ite_eq _ _

private theorem filteredProjection_kernel_support {n : Nat} (pred : Fin n → Bool)
    (v : Data.Vector Canonical n)
    (hKer : Rectangular.apply (filteredProjection pred) v = vectorOfFn (fun _ => 0)) (i : Fin n) :
    pred i = false ∨ v i = 0 := by
  cases hp : pred i with
  | false => exact .inl rfl
  | true =>
    right
    have hm : i ∈ filteredIndices pred := (mem_filteredIndices pred i).mpr hp
    have hTab : i ∈ List.ofFn (fun pos : Fin (filteredIndices pred).length =>
        (filteredIndices pred)[pos.val]'pos.isLt) := by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_getElem]; exact hm
    rcases Purelib.Data.List.OfFn.Basic.mem_ofFn.mp hTab with ⟨pos, hPos⟩
    have h := congrArg (fun vec => vec pos) hKer
    rw [filteredProjection_readback, vectorOfFn_apply, hPos] at h
    exact h

private theorem filteredIndices_length_step {n : Nat} (pred : Fin (n + 1) → Bool) :
    (filteredIndices pred).length =
      (filteredIndices (fun j : Fin n => pred j.succ)).length + (if pred 0 = true then 1 else 0) := by
  unfold filteredIndices
  rw [Purelib.Data.List.OfFn.Basic.ofFn_succ, Purelib.Data.List.Filter.filter_cons]
  have hTail : ((List.ofFn fun i : Fin n => i.succ).filter pred).length =
      ((List.ofFn fun j : Fin n => j).filter (fun j => pred j.succ)).length := by
    change Purelib.Data.List.CountWhere.listCountWhere (List.ofFn fun i : Fin n => i.succ) pred = _
    have hMap : List.ofFn (fun i : Fin n => i.succ) = (List.ofFn fun j : Fin n => j).map Fin.succ := by
      change List.ofFn (Fin.succ ∘ fun j : Fin n => j) = _
      exact (Purelib.Data.List.OfFn.Basic.map_ofFn (function := fun j : Fin n => j) (transform := Fin.succ)).symm
    rw [hMap]
    exact Purelib.Data.List.CountWhere.listCountWhere_map _ _ _
  cases h0 : pred 0 with
  | true =>
    change ((List.ofFn fun i : Fin n => i.succ).filter pred).length + 1 =
      ((List.ofFn fun j : Fin n => j).filter (fun j => pred j.succ)).length + (if true = true then 1 else 0)
    rw [hTail, ite_eq_left rfl]
  | false =>
    change ((List.ofFn fun i : Fin n => i.succ).filter pred).length =
      ((List.ofFn fun j : Fin n => j).filter (fun j => pred j.succ)).length + (if false = true then 1 else 0)
    rw [hTail, ite_eq_right (by decide), Nat.add_zero]

private theorem filteredIndices_neg_length {n : Nat} (f : Fin n → Rational) :
    (filteredIndices fun i => decide (f i < 0)).length = (SignCounts.ofFamily f).negative := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [filteredIndices_length_step, ih (fun j => f j.succ)]
    change _ = (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative
    by_cases hNeg : f 0 < 0
    · rw [decide_eq_true hNeg, ite_eq_left rfl, ite_eq_left hNeg]
    · rw [decide_eq_false hNeg, ite_eq_right (by decide), Nat.add_zero, ite_eq_right hNeg]
      by_cases hPos : 0 < f 0
      · rw [ite_eq_left hPos]
      · rw [ite_eq_right hPos]

private theorem filteredIndices_nonpos_length {n : Nat} (f : Fin n → Rational) :
    (filteredIndices fun i => decide (f i ≤ 0)).length =
      (SignCounts.ofFamily f).negative + (SignCounts.ofFamily f).zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [filteredIndices_length_step, ih (fun j => f j.succ)]
    change _ = (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative +
      (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).zero
    by_cases hNeg : f 0 < 0
    · rw [decide_eq_true hNeg.le, ite_eq_left rfl, ite_eq_left hNeg]; dsimp only; omega0
    · rw [ite_eq_right hNeg]
      by_cases hPos : 0 < f 0
      · rw [decide_eq_false (not_le_of_gt hPos), ite_eq_right (by decide), ite_eq_left hPos]; dsimp only; omega0
      · rw [decide_eq_true (by rw [SignCounts.eq_zero_of_neither (f 0) hNeg hPos]),
          ite_eq_left rfl, ite_eq_right hPos]
        dsimp only; omega0

private theorem matrixVector_id {n : Nat} (v : Data.Vector Canonical n) :
    matrixVector (Multiplication.scaleIdentity (n := n) 1) v = v := by
  rw [Multiplication.matrixVector_scaleIdentity]
  exact vector_ext fun i => by rw [vectorOfFn_apply, one_mul]

private theorem basis_mul_injective {n d : Nat} {A : SquareMatrix Canonical n}
    (diag : Diagonalization A) {E : Rectangular Canonical n d} (hE : IsInjectiveMap E) :
    IsInjectiveMap (Rectangular.mul diag.basis E) := by
  intro u v hEq
  apply hE
  have h1 := congrArg (matrixVector diag.basisInverse.inverse) hEq
  rw [Rectangular.apply_mul, Rectangular.apply_mul,
    ← matrixVector_eq_rectangular diag.basis, ← matrixVector_eq_rectangular diag.basis,
    ← Multiplication.matrixVector_mul, ← Multiplication.matrixVector_mul,
    diag.basisInverse.left_identity, diag.basisInverse_scalar,
    matrixVector_id, matrixVector_id] at h1
  exact h1

private theorem wideKernel_diag_witness {n d : Nat} {A : SquareMatrix Canonical n}
    (diag : Diagonalization A) (pred : Fin n → Bool) {V : Rectangular Canonical n d}
    (hWide : (filteredIndices pred).length < d) :
    ∃ u : Data.Vector Canonical d,
      u ≠ vectorOfFn (fun _ => 0) ∧
      let v := Rectangular.apply V u
      let w := matrixVector diag.basisInverse.inverse v
      quadraticForm A v = quadraticForm diag.diagonal w ∧
      ∀ i : Fin n, pred i = false ∨ w i = 0 := by
  let comp := Rectangular.mul (Rectangular.mul (filteredProjection pred) diag.basisInverse.inverse) V
  let u := NormalForm.computeWideKernel comp hWide
  refine ⟨u, NormalForm.computeWideKernel_ne_zero comp hWide (by decide +kernel), ?_, ?_⟩
  · conv_lhs => rw [← diag.inverse_congruence]
    exact quadraticForm_congruence diag.diagonal diag.basisInverse.inverse _
  · have hk := NormalForm.matrix_computeWideKernel comp hWide
    change Rectangular.apply (Rectangular.mul (Rectangular.mul (filteredProjection pred)
      diag.basisInverse.inverse) V) u = _ at hk
    rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hk
    exact filteredProjection_kernel_support pred _ hk

/-! ## 2. Courant–Fischer min–max and max–min theorems -/

/-- **Courant–Fischer strict min–max (`λ_k(H) < t`):**
`λ_k(H) < t` holds if and only if there exists an explicit injective `(k + 1)`-dimensional subspace
on which the Rayleigh form is strictly below `t` on every nonzero vector. -/
theorem courantFischer_lt_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t = .lt ↔
      ∃ V : Rectangular Canonical n (k.val + 1), IsInjectiveMap V ∧
        ∀ u : Data.Vector Canonical (k.val + 1), u ≠ vectorOfFn (fun _ => 0) →
          (quadraticForm H (Rectangular.apply V u)).re < t * Norm.vector (Rectangular.apply V u) := by
  let A := shiftHermitian H t
  have hA := isHermitian_shiftHermitian h t
  let d := Diagonalization.build A hA
  let f := fun i => (d.diagonal i i).re
  constructor
  · intro hLt
    have hLen : k.val + 1 ≤ (filteredIndices fun i => decide (f i < 0)).length := by
      rw [filteredIndices_neg_length f]; exact (eigenvalueCuts_lt_rat_iff H h k t).mp hLt
    let E := filteredEmbedding (fun i => decide (f i < 0)) hLen
    refine ⟨Rectangular.mul d.basis E, basis_mul_injective d (filteredEmbedding_injective _ hLen), ?_⟩
    intro u huNz
    let w := Rectangular.apply E u
    have hwNz : w ≠ vectorOfFn (fun _ => 0) := fun hz =>
      huNz (filteredEmbedding_injective _ hLen u (vectorOfFn (fun _ => 0)) (hz.trans (Rectangular.apply_zero E).symm))
    have hQuad : quadraticForm A (Rectangular.apply (Rectangular.mul d.basis E) u) =
        quadraticForm d.diagonal w := by
      rw [Rectangular.apply_mul, ← matrixVector_eq_rectangular d.basis, ← quadraticForm_congruence, d.congruence]
    have hSupp : ∀ i, f i ≤ 0 ∨ w i = 0 := fun i =>
      match filteredEmbedding_support (fun i => decide (f i < 0)) hLen u i with
      | .inl hDec => .inl (of_decide_eq_true hDec).le
      | .inr hz => .inr hz
    cases Matrix.Pivot.scanRow (fun i => w i) with
    | zero allZero => exact (hwNz (vector_ext fun i => by rw [vectorOfFn_apply]; exact allZero i)).elim
    | found idx hIdxNz =>
      have hNegIdx : f idx < 0 :=
        match filteredEmbedding_support (fun i => decide (f i < 0)) hLen u idx with
        | .inl hDec => of_decide_eq_true hDec
        | .inr hz => (hIdxNz hz).elim
      have hNegQ : (quadraticForm A (Rectangular.apply (Rectangular.mul d.basis E) u)).re < 0 := by
        rw [hQuad]
        exact quadraticForm_diagonal_neg_support d.diagonal_valid (d.diagonal_entry_im_zero hA) w hSupp
          idx hNegIdx hIdxNz
      rw [quadraticForm_shiftHermitian_re] at hNegQ
      exact lt_of_sub_neg_direct hNegQ
  · rintro ⟨V, _, hRay⟩
    apply (eigenvalueCuts_lt_rat_iff H h k t).mpr
    change k.val < d.signCounts.negative
    by_cases hBound : k.val < d.signCounts.negative
    · exact hBound
    · exfalso
      have hWide : (filteredIndices fun i => decide (f i < 0)).length < k.val + 1 := by
        rw [filteredIndices_neg_length f]; change d.signCounts.negative < k.val + 1; omega0
      obtain ⟨u, huNz, hQuad, hKerSupp⟩ := wideKernel_diag_witness d (fun i => decide (f i < 0)) (V := V) hWide
      have wSupp : ∀ i, 0 ≤ f i ∨ matrixVector d.basisInverse.inverse (Rectangular.apply V u) i = 0 := fun i =>
        match hKerSupp i with
        | .inl hFalse => .inl (le_of_not_gt (of_decide_eq_false hFalse))
        | .inr hz => .inr hz
      have hNonneg : 0 ≤ (quadraticForm A (Rectangular.apply V u)).re := by
        rw [hQuad]
        exact quadraticForm_diagonal_nonneg_support d.diagonal_valid (d.diagonal_entry_im_zero hA) _ wSupp
      rw [quadraticForm_shiftHermitian_re] at hNonneg
      exact not_lt_of_ge (le_of_sub_nonneg_direct hNonneg) (hRay u huNz)

/-- **Courant–Fischer non-strict min–max (`λ_k(H) ≤ t`):**
`λ_k(H) ≤ t` holds if and only if there exists an explicit injective `(k + 1)`-dimensional subspace
on which the Rayleigh form is at most `t` everywhere. -/
theorem courantFischer_le_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t ≠ .gt ↔
      ∃ V : Rectangular Canonical n (k.val + 1), IsInjectiveMap V ∧
        ∀ u : Data.Vector Canonical (k.val + 1),
          (quadraticForm H (Rectangular.apply V u)).re ≤ t * Norm.vector (Rectangular.apply V u) := by
  let A := shiftHermitian H t
  have hA := isHermitian_shiftHermitian h t
  let d := Diagonalization.build A hA
  let f := fun i => (d.diagonal i i).re
  constructor
  · intro hLe
    have hLen : k.val + 1 ≤ (filteredIndices fun i => decide (f i ≤ 0)).length := by
      rw [filteredIndices_nonpos_length f]; exact (eigenvalueCuts_le_rat_iff H h k t).mp hLe
    let E := filteredEmbedding (fun i => decide (f i ≤ 0)) hLen
    refine ⟨Rectangular.mul d.basis E, basis_mul_injective d (filteredEmbedding_injective _ hLen), ?_⟩
    intro u
    let w := Rectangular.apply E u
    have hQuad : quadraticForm A (Rectangular.apply (Rectangular.mul d.basis E) u) =
        quadraticForm d.diagonal w := by
      rw [Rectangular.apply_mul, ← matrixVector_eq_rectangular d.basis, ← quadraticForm_congruence, d.congruence]
    have hSupp : ∀ i, f i ≤ 0 ∨ w i = 0 := fun i =>
      match filteredEmbedding_support (fun i => decide (f i ≤ 0)) hLen u i with
      | .inl hDec => .inl (of_decide_eq_true hDec)
      | .inr hz => .inr hz
    have hNonpos : (quadraticForm A (Rectangular.apply (Rectangular.mul d.basis E) u)).re ≤ 0 := by
      rw [hQuad]
      exact quadraticForm_diagonal_nonpos_support d.diagonal_valid (d.diagonal_entry_im_zero hA) w hSupp
    rw [quadraticForm_shiftHermitian_re] at hNonpos
    have hAdd := add_le_add_right_direct hNonpos (t * Norm.vector (Rectangular.apply (Rectangular.mul d.basis E) u))
    rwa [sub_add_cancel, zero_add] at hAdd
  · rintro ⟨V, hInj, hRay⟩
    apply (eigenvalueCuts_le_rat_iff H h k t).mpr
    change k.val < d.signCounts.negative + d.signCounts.zero
    by_cases hBound : k.val < d.signCounts.negative + d.signCounts.zero
    · exact hBound
    · exfalso
      have hWide : (filteredIndices fun i => decide (f i ≤ 0)).length < k.val + 1 := by
        rw [filteredIndices_nonpos_length f]; change d.signCounts.negative + d.signCounts.zero < k.val + 1; omega0
      obtain ⟨u, huNz, hQuad, hKerSupp⟩ := wideKernel_diag_witness d (fun i => decide (f i ≤ 0)) (V := V) hWide
      let v := Rectangular.apply V u
      let w := matrixVector d.basisInverse.inverse v
      have hvNz : v ≠ vectorOfFn (fun _ => 0) := fun hz =>
        huNz (hInj u (vectorOfFn (fun _ => 0)) (hz.trans (Rectangular.apply_zero V).symm))
      have hwNz : w ≠ vectorOfFn (fun _ => 0) := fun hz => by
        apply hvNz
        have h1 := congrArg (matrixVector d.basis) hz
        dsimp only [w] at h1
        rw [← Multiplication.matrixVector_mul, d.basisInverse.right_identity, d.basisInverse_scalar,
          matrixVector_id] at h1
        exact h1.trans (vector_ext fun i => by
          rw [Multiplication.matrixVector_apply, vectorOfFn_apply]
          exact (sumFin_congr fun j => by rw [vectorOfFn_apply, mul_zero]).trans sumFin_zero)
      have wSuppPos : ∀ i, 0 < f i ∨ w i = 0 := fun i =>
        match hKerSupp i with
        | .inl hFalse => .inl (lt_of_not_ge (of_decide_eq_false hFalse))
        | .inr hz => .inr hz
      cases Matrix.Pivot.scanRow (fun i => w i) with
      | zero allZero => exact hwNz (vector_ext fun i => by rw [vectorOfFn_apply]; exact allZero i)
      | found idx hIdxNz =>
        have hPosIdx : 0 < f idx :=
          match wSuppPos idx with
          | .inl hp => hp
          | .inr hz => (hIdxNz hz).elim
        have wSupp : ∀ i, 0 ≤ f i ∨ w i = 0 := fun i =>
          match wSuppPos i with
          | .inl hp => .inl hp.le
          | .inr hz => .inr hz
        have hPosQ : 0 < (quadraticForm A v).re := by
          rw [hQuad]
          exact quadraticForm_diagonal_pos_support d.diagonal_valid (d.diagonal_entry_im_zero hA) w wSupp
            idx hPosIdx hIdxNz
        rw [quadraticForm_shiftHermitian_re] at hPosQ
        exact not_lt_of_ge (hRay u) (lt_of_sub_pos_direct hPosQ)

private theorem exists_subspace_nz_congr {n d₁ d₂ : Nat} (hd : d₁ = d₂)
    (P : Data.Vector Canonical n → Prop) :
    (∃ V : Rectangular Canonical n d₁, IsInjectiveMap V ∧
      ∀ u : Data.Vector Canonical d₁, u ≠ vectorOfFn (fun _ => 0) → P (Rectangular.apply V u)) ↔
    (∃ V : Rectangular Canonical n d₂, IsInjectiveMap V ∧
      ∀ u : Data.Vector Canonical d₂, u ≠ vectorOfFn (fun _ => 0) → P (Rectangular.apply V u)) := by
  subst hd; exact Iff.rfl

private theorem exists_subspace_all_congr {n d₁ d₂ : Nat} (hd : d₁ = d₂)
    (P : Data.Vector Canonical n → Prop) :
    (∃ V : Rectangular Canonical n d₁, IsInjectiveMap V ∧
      ∀ u : Data.Vector Canonical d₁, P (Rectangular.apply V u)) ↔
    (∃ V : Rectangular Canonical n d₂, IsInjectiveMap V ∧
      ∀ u : Data.Vector Canonical d₂, P (Rectangular.apply V u)) := by
  subst hd; exact Iff.rfl

/-- **Courant–Fischer strict max–min (`λ_k(H) > t`):**
`λ_k(H) > t` holds if and only if there exists an explicit injective `(n - k)`-dimensional subspace
on which the Rayleigh form is strictly above `t` on every nonzero vector. -/
theorem courantFischer_gt_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t = .gt ↔
      ∃ V : Rectangular Canonical n (n - k.val), IsInjectiveMap V ∧
        ∀ u : Data.Vector Canonical (n - k.val), u ≠ vectorOfFn (fun _ => 0) →
          t * Norm.vector (Rectangular.apply V u) < (quadraticForm H (Rectangular.apply V u)).re := by
  have hRevRev : k.rev.rev = k := Fin.rev_rev k
  have hCmp : (eigenvalueCuts H h k).compareRat t = .gt ↔
      (eigenvalueCuts (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) k.rev).compareRat (-t) = .lt := by
    have hNeg := eigenvalueCuts_neg_compareRat H h k.rev (-t)
    rw [hRevRev, neg_neg] at hNeg
    rw [hNeg]
    cases (eigenvalueCuts H h k).compareRat t <;> decide
  have hDim : k.rev.val + 1 = n - k.val := by change n - (k.val + 1) + 1 = n - k.val; have := k.isLt; omega0
  have hForm (v : Data.Vector Canonical n) :
      (quadraticForm (SquareMatrix.Arithmetic.neg H) v).re < (-t) * Norm.vector v ↔
      t * Norm.vector v < (quadraticForm H v).re := by
    rw [quadraticForm_neg, Gaussian.Basic.neg_re, neg_mul]
    exact ⟨fun h1 => by have h2 := neg_lt_neg_direct h1; rwa [neg_neg, neg_neg] at h2,
      fun h1 => neg_lt_neg_direct h1⟩
  refine hCmp.trans ((courantFischer_lt_iff (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) k.rev (-t)).trans ?_)
  refine (exists_subspace_nz_congr hDim
    (fun v => (quadraticForm (SquareMatrix.Arithmetic.neg H) v).re < (-t) * Norm.vector v)).trans ?_
  exact ⟨fun ⟨V, hI, hR⟩ => ⟨V, hI, fun u hu => (hForm _).mp (hR u hu)⟩,
    fun ⟨V, hI, hR⟩ => ⟨V, hI, fun u hu => (hForm _).mpr (hR u hu)⟩⟩

/-- **Courant–Fischer non-strict max–min (`λ_k(H) ≥ t`):**
`λ_k(H) ≥ t` holds if and only if there exists an explicit injective `(n - k)`-dimensional subspace
on which the Rayleigh form is at least `t` everywhere. -/
theorem courantFischer_ge_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t ≠ .lt ↔
      ∃ V : Rectangular Canonical n (n - k.val), IsInjectiveMap V ∧
        ∀ u : Data.Vector Canonical (n - k.val),
          t * Norm.vector (Rectangular.apply V u) ≤ (quadraticForm H (Rectangular.apply V u)).re := by
  have hRevRev : k.rev.rev = k := Fin.rev_rev k
  have hCmp : (eigenvalueCuts H h k).compareRat t ≠ .lt ↔
      (eigenvalueCuts (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) k.rev).compareRat (-t) ≠ .gt := by
    have hNeg := eigenvalueCuts_neg_compareRat H h k.rev (-t)
    rw [hRevRev, neg_neg] at hNeg
    rw [hNeg]
    cases (eigenvalueCuts H h k).compareRat t <;> decide
  have hDim : k.rev.val + 1 = n - k.val := by change n - (k.val + 1) + 1 = n - k.val; have := k.isLt; omega0
  have hForm (v : Data.Vector Canonical n) :
      (quadraticForm (SquareMatrix.Arithmetic.neg H) v).re ≤ (-t) * Norm.vector v ↔
      t * Norm.vector v ≤ (quadraticForm H v).re := by
    rw [quadraticForm_neg, Gaussian.Basic.neg_re, neg_mul]
    exact ⟨fun h1 => by have h2 := neg_le_neg_direct h1; rwa [neg_neg, neg_neg] at h2,
      fun h1 => neg_le_neg_direct h1⟩
  refine hCmp.trans ((courantFischer_le_iff (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) k.rev (-t)).trans ?_)
  refine (exists_subspace_all_congr hDim
    (fun v => (quadraticForm (SquareMatrix.Arithmetic.neg H) v).re ≤ (-t) * Norm.vector v)).trans ?_
  exact ⟨fun ⟨V, hI, hR⟩ => ⟨V, hI, fun u => (hForm _).mp (hR u)⟩,
    fun ⟨V, hI, hR⟩ => ⟨V, hI, fun u => (hForm _).mpr (hR u)⟩⟩

/-! ## 3. Extremal Rayleigh-quotient characterizations -/

/-- Minimum eigenvalue Rayleigh-quotient characterization:
`λ_0(H) ≥ t` iff `t * ‖v‖² ≤ ⟨v, H v⟩` for all vectors `v`. -/
theorem rayleigh_ge_iff_min_eigenvalue_ge {n : Nat} (hn : 0 < n) (H : SquareMatrix Canonical n)
    (h : IsHermitian H) (t : Rational) :
    (eigenvalueCuts H h ⟨0, hn⟩).compareRat t ≠ .lt ↔
      ∀ v : Data.Vector Canonical n, t * Norm.vector v ≤ (quadraticForm H v).re := by
  have hIdHerm : IsHermitian (Multiplication.scaleIdentity (n := n) ⟨t, 0⟩) := fun r c => by
    rw [Multiplication.scaleIdentity_apply, Multiplication.scaleIdentity_apply]
    by_cases eq : r = c
    · subst eq; rw [ite_eq_left rfl]; exact Gaussian.Basic.ext rfl neg_zero.symm
    · rw [ite_eq_right eq, ite_eq_right (fun h => eq h.symm), Gaussian.Basic.conj_zero]
  have h1 : (eigenvalueCuts H h ⟨0, hn⟩).compareRat t ≠ .lt ↔ negInertiaAt H h t = 0 := by
    refine (eigenvalueCuts_ge_rat_iff H h ⟨0, hn⟩ t).trans ?_
    exact ⟨fun hLe => by dsimp only at hLe; omega0, fun hEq => by dsimp only; omega0⟩
  have h2 : negInertiaAt H h t = 0 ↔ LoewnerLe (Multiplication.scaleIdentity (n := n) ⟨t, 0⟩) H :=
    (loewnerLe_iff_negInertia_zero hIdHerm h).symm
  have h3 : LoewnerLe (Multiplication.scaleIdentity (n := n) ⟨t, 0⟩) H ↔
      ∀ v : Data.Vector Canonical n, t * Norm.vector v ≤ (quadraticForm H v).re := by
    refine (loewnerLe_iff_quadraticForm_le _ _).trans ?_
    exact ⟨fun hQ v => by simpa only [quadraticForm_scaleIdentity_re] using hQ v,
      fun hQ v => by rw [quadraticForm_scaleIdentity_re]; exact hQ v⟩
  exact h1.trans (h2.trans h3)

/-- Maximum eigenvalue Rayleigh-quotient characterization:
`λ_{n-1}(H) ≤ t` iff `⟨v, H v⟩ ≤ t * ‖v‖²` for all vectors `v`. -/
theorem rayleigh_le_iff_max_eigenvalue_le {n : Nat} (hn : 0 < n) (H : SquareMatrix Canonical n)
    (h : IsHermitian H) (t : Rational) :
    (eigenvalueCuts H h ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).compareRat t ≠ .gt ↔
      ∀ v : Data.Vector Canonical n, (quadraticForm H v).re ≤ t * Norm.vector v := by
  have hRev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    apply Fin.ext; change n - (0 + 1) = n - 1; rfl
  have hCmp : (eigenvalueCuts H h ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).compareRat t ≠ .gt ↔
      (eigenvalueCuts (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) ⟨0, hn⟩).compareRat (-t) ≠ .lt := by
    have hNeg := eigenvalueCuts_neg_compareRat H h ⟨0, hn⟩ (-t)
    rw [hRev, neg_neg] at hNeg
    rw [hNeg]
    cases (eigenvalueCuts H h ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).compareRat t <;> decide
  refine hCmp.trans ((rayleigh_ge_iff_min_eigenvalue_ge hn (SquareMatrix.Arithmetic.neg H)
    (isHermitian_neg h) (-t)).trans ?_)
  constructor
  · intro hAll v
    have hv := hAll v
    rw [quadraticForm_neg, Gaussian.Basic.neg_re, neg_mul] at hv
    have hFlip := neg_le_neg_direct hv
    rwa [neg_neg, neg_neg] at hFlip
  · intro hAll v
    rw [quadraticForm_neg, Gaussian.Basic.neg_re, neg_mul]
    exact neg_le_neg_direct (hAll v)

/-- Strict minimum eigenvalue Rayleigh-quotient characterization:
`λ_0(H) > t` iff `t * ‖v‖² < ⟨v, H v⟩` for every nonzero vector `v`. -/
theorem rayleigh_gt_iff_min_eigenvalue_gt {n : Nat} (hn : 0 < n) (H : SquareMatrix Canonical n)
    (h : IsHermitian H) (t : Rational) :
    (eigenvalueCuts H h ⟨0, hn⟩).compareRat t = .gt ↔
      ∀ v : Data.Vector Canonical n, v ≠ vectorOfFn (fun _ => 0) →
        t * Norm.vector v < (quadraticForm H v).re := by
  constructor
  · intro hGt v hvNz
    let A := shiftHermitian H t
    have hA := isHermitian_shiftHermitian h t
    let d := Diagonalization.build A hA
    let f := fun i => (d.diagonal i i).re
    have hLe0 : d.signCounts.negative + d.signCounts.zero ≤ 0 :=
      (eigenvalueCuts_gt_rat_iff H h ⟨0, hn⟩ t).mp hGt
    have hEmpty : (filteredIndices fun i => decide (f i ≤ 0)).length = 0 := by
      rw [filteredIndices_nonpos_length f]
      change d.signCounts.negative + d.signCounts.zero = 0
      omega0
    have hAllPos : ∀ i : Fin n, 0 < f i := fun i => by
      by_cases hp : 0 < f i
      · exact hp
      · exfalso
        have hMem : i ∈ filteredIndices fun j => decide (f j ≤ 0) :=
          (mem_filteredIndices _ i).mpr (decide_eq_true (le_of_not_gt hp))
        cases hList : filteredIndices (fun j => decide (f j ≤ 0)) with
        | nil => rw [hList] at hMem; cases hMem
        | cons _ _ => rw [hList, List.length_cons] at hEmpty; omega0
    let w := matrixVector d.basisInverse.inverse v
    have hwNz : w ≠ vectorOfFn (fun _ => 0) := fun hz => by
      apply hvNz
      have h1 := congrArg (matrixVector d.basis) hz
      dsimp only [w] at h1
      rw [← Multiplication.matrixVector_mul, d.basisInverse.right_identity, d.basisInverse_scalar,
        matrixVector_id] at h1
      exact h1.trans (vector_ext fun i => by
        rw [Multiplication.matrixVector_apply, vectorOfFn_apply]
        exact (sumFin_congr fun j => by rw [vectorOfFn_apply, mul_zero]).trans sumFin_zero)
    have hQuad : quadraticForm A v = quadraticForm d.diagonal w := by
      conv_lhs => rw [← d.inverse_congruence]
      exact quadraticForm_congruence d.diagonal d.basisInverse.inverse v
    cases Matrix.Pivot.scanRow (fun i => w i) with
    | zero allZero => exact (hwNz (vector_ext fun i => by rw [vectorOfFn_apply]; exact allZero i)).elim
    | found idx hIdxNz =>
      have hPosQ : 0 < (quadraticForm A v).re := by
        rw [hQuad]
        exact quadraticForm_diagonal_pos_support d.diagonal_valid (d.diagonal_entry_im_zero hA) w
          (fun i => .inl (hAllPos i).le) idx (hAllPos idx) hIdxNz
      rw [quadraticForm_shiftHermitian_re] at hPosQ
      exact lt_of_sub_pos_direct hPosQ
  · intro hAll
    apply (courantFischer_gt_iff H h ⟨0, hn⟩ t).mpr
    let I : Rectangular Canonical n (n - 0) := Multiplication.scaleIdentity (n := n) 1
    have hAct : ∀ u : Data.Vector Canonical (n - 0), Rectangular.apply I u = u := fun u => by
      change Rectangular.apply (Multiplication.scaleIdentity (n := n) 1) u = u
      rw [← matrixVector_eq_rectangular, matrixVector_id]
    refine ⟨I, fun u v hEq => by rwa [hAct, hAct] at hEq, fun u hu => ?_⟩
    rw [hAct]
    exact hAll u hu

/-- Strict maximum eigenvalue Rayleigh-quotient characterization:
`λ_{n-1}(H) < t` iff `⟨v, H v⟩ < t * ‖v‖²` for every nonzero vector `v`. -/
theorem rayleigh_lt_iff_max_eigenvalue_lt {n : Nat} (hn : 0 < n) (H : SquareMatrix Canonical n)
    (h : IsHermitian H) (t : Rational) :
    (eigenvalueCuts H h ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).compareRat t = .lt ↔
      ∀ v : Data.Vector Canonical n, v ≠ vectorOfFn (fun _ => 0) →
        (quadraticForm H v).re < t * Norm.vector v := by
  have hRev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    apply Fin.ext; change n - (0 + 1) = n - 1; rfl
  have hCmp : (eigenvalueCuts H h ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).compareRat t = .lt ↔
      (eigenvalueCuts (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) ⟨0, hn⟩).compareRat (-t) = .gt := by
    have hNeg := eigenvalueCuts_neg_compareRat H h ⟨0, hn⟩ (-t)
    rw [hRev, neg_neg] at hNeg
    rw [hNeg]
    cases (eigenvalueCuts H h ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).compareRat t <;> decide
  refine hCmp.trans ((rayleigh_gt_iff_min_eigenvalue_gt hn (SquareMatrix.Arithmetic.neg H)
    (isHermitian_neg h) (-t)).trans ?_)
  constructor
  · intro hAll v hv
    have hv' := hAll v hv
    rw [quadraticForm_neg, Gaussian.Basic.neg_re, neg_mul] at hv'
    have hFlip := neg_lt_neg_direct hv'
    rwa [neg_neg, neg_neg] at hFlip
  · intro hAll v hv
    rw [quadraticForm_neg, Gaussian.Basic.neg_re, neg_mul]
    exact neg_lt_neg_direct (hAll v hv)

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
