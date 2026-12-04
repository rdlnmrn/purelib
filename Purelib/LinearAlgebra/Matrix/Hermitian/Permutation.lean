module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
public import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Filter
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! General finite index-bijection permutations of Hermitian matrices and principal subset splits. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Purelib.Data.List
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Multiplication (mul scaleIdentity scaleIdentity_apply)
open Inverse.Scaled.Basic (ScaledInverse)
open Data.Fin (Bijection addCases addCases_split addCases_left addCases_right)

/-- Reverse the direction of a finite bijection while keeping both original maps. -/
@[expose] def reverseBijection {m n : Nat} (bijection : Bijection m n) : Bijection n m where
  forward := bijection.backward
  backward := bijection.forward
  backward_forward := bijection.forward_backward
  forward_backward := bijection.backward_forward

/-- Reindex both rows and columns of a square matrix along a finite bijection. -/
@[expose] def permuteMatrix {m n : Nat} (bijection : Bijection m n)
    (matrix : SquareMatrix Canonical n) : SquareMatrix Canonical m :=
  SquareMatrix.matrixOfFn fun row column => matrix (bijection.forward row) (bijection.forward column)

/-- Reading a permuted matrix evaluates the original matrix at the transported indices. -/
theorem permuteMatrix_apply {m n : Nat} (bijection : Bijection m n)
    (matrix : SquareMatrix Canonical n) (row column : Fin m) :
    permuteMatrix bijection matrix row column = matrix (bijection.forward row) (bijection.forward column) :=
  SquareMatrix.matrixOfFn_apply _ _ _

/-- Simultaneously permuting rows and columns preserves Hermitian symmetry. -/
theorem permuteMatrix_hermitian {m n : Nat} (bijection : Bijection m n)
    {matrix : SquareMatrix Canonical n} (hermitian : IsHermitian matrix) :
    IsHermitian (permuteMatrix bijection matrix) := by
  intro row column
  rw [permuteMatrix_apply, permuteMatrix_apply]
  exact hermitian (bijection.forward row) (bijection.forward column)

/-- The finite permutation matrix representing a bijection on `Fin n`. -/
@[expose] def bijectionMatrix {n : Nat} (bijection : Bijection n n) : SquareMatrix Canonical n :=
  SquareMatrix.matrixOfFn fun row column => if row = bijection.forward column then 1 else 0

/-- The adjoint of a bijection matrix is the matrix of the reversed bijection. -/
theorem adjoint_bijectionMatrix {n : Nat} (bijection : Bijection n n) :
    adjoint (bijectionMatrix bijection) = bijectionMatrix (reverseBijection bijection) := by
  apply matrix_ext
  intro row column
  rw [adjoint_apply, bijectionMatrix, bijectionMatrix, SquareMatrix.matrixOfFn_apply,
    SquareMatrix.matrixOfFn_apply]
  by_cases h : column = bijection.forward row
  · have inv : row = (reverseBijection bijection).forward column := by
      change row = bijection.backward column
      rw [h, bijection.backward_forward]
    rw [ite_eq_left h, ite_eq_left inv]
    apply Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  · have inv : row ≠ (reverseBijection bijection).forward column := by
      change row ≠ bijection.backward column
      intro eq
      apply h
      rw [eq, bijection.forward_backward]
    rw [ite_eq_right h, ite_eq_right inv, Gaussian.Basic.conj_zero]

/-- Multiplying two bijection matrices gives the identity when the bijections are inverses. -/
theorem bijectionMatrix_inverse_left {n : Nat} (bijection : Bijection n n) :
    mul (bijectionMatrix (reverseBijection bijection)) (bijectionMatrix bijection) = scaleIdentity 1 := by
  apply matrix_ext
  intro row column
  rw [Multiplication.mul_apply, scaleIdentity_apply]
  calc
    sumFin (fun middle =>
        bijectionMatrix (reverseBijection bijection) row middle * bijectionMatrix bijection middle column) =
        sumFin (fun middle => if middle = bijection.forward column then
          if row = column then 1 else 0 else 0) := by
      apply sumFin_congr
      intro middle
      rw [bijectionMatrix, bijectionMatrix, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
      by_cases hm : middle = bijection.forward column
      · rw [ite_eq_left hm, ite_eq_left hm, mul_one]
        by_cases hr : row = column
        · subst hr
          have h1 : row = (reverseBijection bijection).forward middle := by
            change row = bijection.backward middle
            rw [hm, bijection.backward_forward]
          rw [ite_eq_left h1, ite_eq_left rfl]
        · have h1 : row ≠ (reverseBijection bijection).forward middle := by
            change row ≠ bijection.backward middle
            intro eq; apply hr; rw [eq, hm, bijection.backward_forward]
          rw [ite_eq_right h1, ite_eq_right hr]
      · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]
    _ = if row = column then 1 else 0 := sumFin_ite_eq _ _

/-- Multiplying a bijection matrix by its inverse on the right gives the identity. -/
theorem bijectionMatrix_inverse_right {n : Nat} (bijection : Bijection n n) :
    mul (bijectionMatrix bijection) (bijectionMatrix (reverseBijection bijection)) = scaleIdentity 1 :=
  bijectionMatrix_inverse_left (reverseBijection bijection)

/-- Unit-scaled inverse certificate for a bijection matrix. -/
@[expose] def bijectionMatrixInverse {n : Nat} (bijection : Bijection n n) :
    ScaledInverse (bijectionMatrix bijection) where
  scalar := 1
  inverse := bijectionMatrix (reverseBijection bijection)
  left_identity := bijectionMatrix_inverse_left bijection
  right_identity := bijectionMatrix_inverse_right bijection

/-- Simultaneous reindexing by an endobijection is congruence by its permutation matrix. -/
theorem permuteMatrix_congruence {n : Nat} (bijection : Bijection n n)
    (matrix : SquareMatrix Canonical n) :
    mul (mul (adjoint (bijectionMatrix bijection)) matrix) (bijectionMatrix bijection) =
      permuteMatrix bijection matrix := by
  apply matrix_ext
  intro row column
  rw [Multiplication.mul_apply, permuteMatrix_apply]
  calc
    sumFin (fun k => mul (adjoint (bijectionMatrix bijection)) matrix row k *
        bijectionMatrix bijection k column) =
        sumFin (fun k => if k = bijection.forward column then
          mul (adjoint (bijectionMatrix bijection)) matrix row k else 0) := by
      apply sumFin_congr; intro k
      rw [bijectionMatrix, SquareMatrix.matrixOfFn_apply]
      by_cases hk : k = bijection.forward column
      · rw [ite_eq_left hk, ite_eq_left hk, mul_one]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    _ = mul (adjoint (bijectionMatrix bijection)) matrix row (bijection.forward column) :=
      sumFin_ite_eq _ _
    _ = sumFin (fun j => if j = bijection.forward row then
          matrix j (bijection.forward column) else 0) := by
      rw [Multiplication.mul_apply, adjoint_bijectionMatrix]
      apply sumFin_congr; intro j
      rw [bijectionMatrix, SquareMatrix.matrixOfFn_apply]
      by_cases hj : j = bijection.forward row
      · have hr : row = (reverseBijection bijection).forward j := by
          change row = bijection.backward j
          rw [hj, bijection.backward_forward]
        rw [ite_eq_left hr, ite_eq_left hj, one_mul]
      · have hr : row ≠ (reverseBijection bijection).forward j := by
          change row ≠ bijection.backward j
          intro eq; apply hj; rw [eq, bijection.forward_backward]
        rw [ite_eq_right hr, ite_eq_right hj, zero_mul]
    _ = matrix (bijection.forward row) (bijection.forward column) := sumFin_ite_eq _ _

private theorem signCounts_transport {k : Nat} {A B : SquareMatrix Canonical k} (eq : A = B)
    (d : Diagonalization A) : (eq ▸ d).signCounts = d.signCounts := by
  cases eq; rfl

/-- Permuting a Hermitian matrix preserves its inertia counts. -/
theorem Diagonalization.signCounts_permute {m n : Nat} (bijection : Bijection m n)
    (dimEq : m = n) {matrix : SquareMatrix Canonical n} (hermitian : IsHermitian matrix)
    (source : Diagonalization matrix)
    (target : Diagonalization (permuteMatrix bijection matrix)) :
    target.signCounts = source.signCounts := by
  cases dimEq
  have cong := permuteMatrix_congruence bijection matrix
  have same := Diagonalization.signCounts_congruence hermitian (bijectionMatrixInverse bijection) rfl
    source (cong.symm ▸ target)
  rw [signCounts_transport cong.symm target] at same
  exact same.symm

/-- Simultaneously permuting rows and columns preserves the Laplace determinant. -/
theorem scalarDeterminant_permute {m n : Nat} (bijection : Bijection m n) (dimEq : m = n)
    (matrix : SquareMatrix Canonical n) :
    Determinant.Laplace.scalarDeterminant m (permuteMatrix bijection matrix) =
      Determinant.Laplace.scalarDeterminant n matrix := by
  cases dimEq
  rw [← permuteMatrix_congruence, Determinant.Laplace.scalarDeterminant_congruence]
  have detMul : Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection) *
      Determinant.Laplace.scalarDeterminant m (bijectionMatrix (reverseBijection bijection)) = 1 := by
    rw [← Determinant.Laplace.scalarDeterminant_mul, bijectionMatrix_inverse_right]
    exact Determinant.Laplace.scalarDeterminant_identity m
  have detAdj : Determinant.Laplace.scalarDeterminant m (adjoint (bijectionMatrix bijection)) =
      conj (Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection)) := by
    rw [Determinant.Laplace.scalarDeterminant_adjoint]
  have detUnit : conj (Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection)) *
      Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection) = 1 := by
    rw [← detAdj, adjoint_bijectionMatrix, _root_.mul_comm]
    exact detMul
  calc
    conj (Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection)) *
        Determinant.Laplace.scalarDeterminant m matrix *
        Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection) =
        (conj (Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection)) *
          Determinant.Laplace.scalarDeterminant m (bijectionMatrix bijection)) *
          Determinant.Laplace.scalarDeterminant m matrix := by ring1
    _ = Determinant.Laplace.scalarDeterminant m matrix := by rw [detUnit, one_mul]

private def findListPos {n : Nat} : (xs : List (Fin n)) → (target : Fin n) → target ∈ xs →
    {p : Fin xs.length // xs[p.val]'p.isLt = target}
  | [], _, mem => nomatch mem
  | head :: tail, target, mem =>
      if eq : head = target then
        ⟨⟨0, Nat.zero_lt_succ _⟩, eq⟩
      else
        have tailMem : target ∈ tail := by
          cases mem with
          | head => exact (eq rfl).elim
          | tail _ h => exact h
        let recRes := findListPos tail target tailMem
        ⟨⟨recRes.val.val + 1, Nat.succ_lt_succ recRes.val.isLt⟩, recRes.property⟩

/-- Split a finite index set along a Boolean predicate into an explicit block bijection. -/
def subsetSplit {n : Nat} (selected : Fin n → Bool) :
    (k : Nat) × (d : Nat) ×' (k + d = n) ×' Bijection (k + d) n := by
  let all := List.ofFn fun i : Fin n => i
  let yes := all.filter fun i => selected i
  let no := all.filter fun i => !(selected i)
  have allNodup : all.Nodup :=
    OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h)
  have yesNodup : yes.Nodup := Filter.pairwise_filter _ allNodup
  have noNodup : no.Nodup := Filter.pairwise_filter _ allNodup
  have totalLen : yes.length + no.length = n := by
    have splitLen : ∀ (xs : List (Fin n)),
        (xs.filter fun i => selected i).length + (xs.filter fun i => !(selected i)).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons head tail ih =>
          rw [Filter.filter_cons, Filter.filter_cons]
          cases selected head
          · change (tail.filter fun i => selected i).length +
              (head :: tail.filter fun i => !(selected i)).length = tail.length + 1
            change (tail.filter fun i => selected i).length +
              ((tail.filter fun i => !(selected i)).length + 1) = tail.length + 1
            omega0
          · change (head :: tail.filter fun i => selected i).length +
              (tail.filter fun i => !(selected i)).length = tail.length + 1
            change ((tail.filter fun i => selected i).length + 1) +
              (tail.filter fun i => !(selected i)).length = tail.length + 1
            omega0
    have h := splitLen all
    rw [OfFn.Basic.length_ofFn] at h
    exact h
  let fwd : Fin (yes.length + no.length) → Fin n :=
    addCases (fun i => yes[i.val]'i.isLt) (fun j => no[j.val]'j.isLt)
  let bwd : Fin n → Fin (yes.length + no.length) := fun x =>
    if hs : selected x = true then
      have mem : x ∈ yes := Filter.mem_filter.mpr
        ⟨OfFn.Basic.mem_ofFn.mpr ⟨x, rfl⟩, hs⟩
      let found := findListPos yes x mem
      Fin.castAdd no.length found.val
    else
      have negTrue : (!selected x) = true := by
        cases h : selected x
        · rfl
        · exact (hs h).elim
      have mem : x ∈ no := Filter.mem_filter.mpr
        ⟨OfFn.Basic.mem_ofFn.mpr ⟨x, rfl⟩, negTrue⟩
      let found := findListPos no x mem
      Fin.natAdd yes.length found.val
  have fwd_bwd : ∀ x : Fin n, fwd (bwd x) = x := by
    intro x
    dsimp only [bwd, fwd]
    by_cases hs : selected x = true
    · rw [dite_eq_left hs, addCases_left]
      exact (findListPos yes x _).property
    · rw [dite_eq_right hs, addCases_right]
      exact (findListPos no x _).property
  have bwd_fwd : ∀ idx : Fin (yes.length + no.length), bwd (fwd idx) = idx := by
    intro idx
    rcases addCases_split idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · dsimp only [fwd]
      rw [addCases_left]
      have mem : yes[i.val]'i.isLt ∈ yes := List.getElem_mem _
      have hs : selected (yes[i.val]'i.isLt) = true := (Filter.mem_filter.mp mem).2
      dsimp only [bwd]
      rw [dite_eq_left hs]
      let x := yes[i.val]'i.isLt
      have xMem : x ∈ yes := Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨x, rfl⟩, hs⟩
      let found := findListPos yes x xMem
      have eqPos : found.val.val = i.val :=
        Nodup.getElem_index_injective yesNodup found.val.isLt i.isLt found.property
      apply Fin.ext
      exact eqPos
    · dsimp only [fwd]
      rw [addCases_right]
      have mem : no[j.val]'j.isLt ∈ no := List.getElem_mem _
      have hNeg : (!selected (no[j.val]'j.isLt)) = true := (Filter.mem_filter.mp mem).2
      have hs : selected (no[j.val]'j.isLt) ≠ true := by
        intro eq; rw [eq] at hNeg; cases hNeg
      dsimp only [bwd]
      rw [dite_eq_right hs]
      let x := no[j.val]'j.isLt
      have xMem : x ∈ no := Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨x, rfl⟩, hNeg⟩
      let found := findListPos no x xMem
      have eqPos : found.val.val = j.val :=
        Nodup.getElem_index_injective noNodup found.val.isLt j.isLt found.property
      apply Fin.ext
      exact congrArg (yes.length + ·) eqPos
  exact ⟨yes.length, no.length, totalLen, ⟨fwd, bwd, bwd_fwd, fwd_bwd⟩⟩

end Purelib.LinearAlgebra.Matrix.Hermitian
