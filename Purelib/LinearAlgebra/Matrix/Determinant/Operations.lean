module

public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Data.Fin.Skip
public import Purelib.Data.Fin.Bijection.Factorization
public import Purelib.Data.Fin.Bijection.Search
import Purelib.LinearAlgebra.Matrix.Minor.Composition
import Purelib.Algebra.FiniteSum.Skip
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! First-column linearity for the original finite Laplace determinant. -/

open Purelib.Algebra.Field
open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid
attribute [local instance high] SubNegMonoid.toNeg

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_add sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_succ sumFin_zero
    sumFin_skip_skew_zero)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Multiplication (mul)
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Transposition (swapIndices swapIndices_left swapIndices_right swapIndices_of_ne)

variable {K : Type*} [ExplicitField K] [DecidableEq K]

omit [DecidableEq K] in
/-- The two orders of deleting distinct rows have opposite Laplace signs.

Both signs use the original first row and the actual skip and compression
indices of the second row; no arbitrary permutation sign is supplied. -/
theorem firstColumnMinor_sign {n : Nat} (first : Fin (n + 2)) (second : Fin (n + 1)) :
    (-1 : K) ^ first.val * (-1 : K) ^ second.val =
      -((-1 : K) ^ (Data.Fin.skipIndex first second).val *
        (-1 : K) ^ (Data.Fin.Remove.removeFinIndex (Data.Fin.skipIndex first second) first
          (Ne.symm (Data.Fin.skipIndex_ne first second))).val) := by
  rw [← pow_add, ← pow_add]
  rcases Data.Fin.skip_remove_rank_sum first second with earlier | later
  · have signs := congrArg (fun exponent => (-1 : K) ^ exponent) earlier
    rw [pow_succ] at signs
    rw [← signs]
    ring1
  · rw [later, pow_succ]
    ring1

omit [DecidableEq K] in
/-- The paired double-Laplace terms of a repeated first column cancel.

The two entries and nested minors are read from the same original matrix.
The second term deletes the same original rows in reverse order, with their
actual compressed indices and opposite Laplace signs. -/
theorem firstColumnMinor_pair {n : Nat} (matrix : SquareMatrix K (n + 2))
    (first : Fin (n + 2)) (second : Fin (n + 1)) :
    (-1 : K) ^ first.val * (-1 : K) ^ second.val *
        (matrix first 0 * matrix (Data.Fin.skipIndex first second) 0) *
          scalarDeterminant n (Minor.scalarFirstColumnMinor
            (Minor.scalarFirstColumnMinor matrix first) second) =
      -((-1 : K) ^ (Data.Fin.skipIndex first second).val *
        (-1 : K) ^ (Data.Fin.Remove.removeFinIndex (Data.Fin.skipIndex first second) first
          (Ne.symm (Data.Fin.skipIndex_ne first second))).val *
        (matrix (Data.Fin.skipIndex first second) 0 * matrix first 0) *
        scalarDeterminant n (Minor.scalarFirstColumnMinor
          (Minor.scalarFirstColumnMinor matrix (Data.Fin.skipIndex first second))
          (Data.Fin.Remove.removeFinIndex (Data.Fin.skipIndex first second) first
            (Ne.symm (Data.Fin.skipIndex_ne first second))))) := by
  rw [Minor.firstColumnMinor_comm matrix first second, firstColumnMinor_sign first second]
  ring1

omit [DecidableEq K] in
/-- The first two repeated columns force the original Laplace determinant to vanish.

The double expansion uses the actual nested first-column minors and original
skipped rows. Reversed row pairs cancel in a finite sum without dividing by two. -/
theorem firstTwoColumns_zero {n : Nat} (matrix : SquareMatrix K (n + 2))
    (same : ∀ row, matrix row 0 = matrix row (0 : Fin (n + 1)).succ) :
    scalarDeterminant (n + 2) matrix = 0 := by
  let terms := fun (first : Fin (n + 2)) (second : Fin (n + 1)) =>
    (-1 : K) ^ first.val * (-1 : K) ^ second.val *
      (matrix first 0 * matrix (Data.Fin.skipIndex first second) 0) *
      scalarDeterminant n (Minor.scalarFirstColumnMinor (Minor.scalarFirstColumnMinor matrix first) second)
  have cancel : sumFin (fun first => sumFin (terms first)) = 0 := by
    apply sumFin_skip_skew_zero terms
    intro first second
    dsimp only [terms]
    rw [Data.Fin.skip_remove]
    exact firstColumnMinor_pair matrix first second
  calc
    scalarDeterminant (n + 2) matrix = sumFin (fun first => sumFin (terms first)) := by
      change sumFin (fun first : Fin (n + 2) => (-1 : K) ^ first.val * matrix first 0 *
        scalarDeterminant (n + 1) (Minor.scalarFirstColumnMinor matrix first)) = _
      apply sumFin_congr
      intro first
      change (-1 : K) ^ first.val * matrix first 0 *
        sumFin (fun second : Fin (n + 1) => (-1 : K) ^ second.val *
          Minor.scalarFirstColumnMinor matrix first second 0 *
          scalarDeterminant n (Minor.scalarFirstColumnMinor (Minor.scalarFirstColumnMinor matrix first) second)) = _
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro second
      dsimp only [terms]
      rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, ← same (Data.Fin.skipIndex first second)]
      ring1
    _ = 0 := cancel

omit [DecidableEq K] in
/-- A Laplace determinant vanishes when two adjacent original columns agree.

The displayed index identifies both adjacent columns. Leading columns use
the double-Laplace cancellation; later columns descend through each original
first-column minor and retain their original skipped-row readings. -/
theorem adjacentColumns_zero : ∀ {n : Nat} (matrix : SquareMatrix K (n + 2))
    (column : Fin (n + 1)),
    (∀ row, matrix row column.castSucc = matrix row column.succ) →
      scalarDeterminant (n + 2) matrix = 0
  | 0, matrix, column, same => by
      have columnZero : column = 0 := by
        apply Fin.ext
        have bound := column.isLt
        omega0
      subst column
      exact firstTwoColumns_zero matrix same
  | n + 1, matrix, column, same => by
      rcases column with ⟨position, bound⟩
      cases position with
      | zero =>
          exact firstTwoColumns_zero matrix same
      | succ position =>
          let previous : Fin (n + 1) := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          have retained : ∀ row, matrix row previous.castSucc.succ = matrix row previous.succ.succ := same
          change sumFin (fun row : Fin (n + 3) => (-1 : K) ^ row.val * matrix row 0 *
            scalarDeterminant (n + 2) (Minor.scalarFirstColumnMinor matrix row)) = 0
          calc
            _ = sumFin (fun _ : Fin (n + 3) => (0 : K)) := by
              apply sumFin_congr
              intro row
              have minorZero : scalarDeterminant (n + 2) (Minor.scalarFirstColumnMinor matrix row) = 0 := by
                apply adjacentColumns_zero (Minor.scalarFirstColumnMinor matrix row) previous
                intro minorRow
                rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply]
                exact retained (Data.Fin.skipIndex row minorRow)
              rw [minorZero, mul_zero]
            _ = 0 := sumFin_zero

omit [DecidableEq K] in
/-- The original Laplace determinant is additive in its first column.

The three matrices retain identical successor columns, while the third first
column is the pointwise sum of the first two. Every recursive determinant is
read from the original first-column minor and its original skipped row. -/
theorem firstColumn_add {n : Nat} (left right result : SquareMatrix K (n + 1))
    (leftTail : ∀ row (column : Fin n), result row column.succ = left row column.succ)
    (rightTail : ∀ row (column : Fin n), result row column.succ = right row column.succ)
    (first : ∀ row, result row 0 = left row 0 + right row 0) :
    scalarDeterminant (n + 1) result =
      scalarDeterminant (n + 1) left + scalarDeterminant (n + 1) right := by
  have leftMinor (row : Fin (n + 1)) :
      scalarDeterminant n (Minor.scalarFirstColumnMinor result row) =
        scalarDeterminant n (Minor.scalarFirstColumnMinor left row) := by
    apply scalarDeterminant_congr
    intro minorRow column
    rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
    exact leftTail _ _
  have rightMinor (row : Fin (n + 1)) :
      scalarDeterminant n (Minor.scalarFirstColumnMinor result row) =
        scalarDeterminant n (Minor.scalarFirstColumnMinor right row) := by
    apply scalarDeterminant_congr
    intro minorRow column
    rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
    exact rightTail _ _
  change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * result row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor result row)) =
    sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * left row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor left row)) +
    sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * right row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor right row))
  rw [← sumFin_add]
  apply sumFin_congr
  intro row
  rw [first row, ← leftMinor row, ← rightMinor row]
  ring1

omit [DecidableEq K] in
/-- The original Laplace determinant is additive in any displayed column.

The result and both input matrices agree outside the same retained column.
For a later column, each original first-column minor carries the corresponding
compressed column and skipped original row through the recursion. -/
theorem column_add : ∀ {n : Nat} (left right result : SquareMatrix K n) (column : Fin n),
    (∀ row other, other ≠ column → result row other = left row other) →
    (∀ row other, other ≠ column → result row other = right row other) →
    (∀ row, result row column = left row column + right row column) →
    scalarDeterminant n result = scalarDeterminant n left + scalarDeterminant n right
  | 0, left, right, result, column, _, _, _ => Fin.elim0 column
  | n + 1, left, right, result, column, leftOther, rightOther, selected => by
      rcases column with ⟨position, bound⟩
      cases position with
      | zero =>
          apply firstColumn_add left right result
          · intro row other
            exact leftOther row other.succ (Fin.succ_ne_zero other)
          · intro row other
            exact rightOther row other.succ (Fin.succ_ne_zero other)
          · exact selected
      | succ position =>
          let previous : Fin n := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          have firstDifferent : (0 : Fin (n + 1)) ≠ previous.succ :=
            Ne.symm (Fin.succ_ne_zero previous)
          have minorAdd (row : Fin (n + 1)) :
              scalarDeterminant n (Minor.scalarFirstColumnMinor result row) =
                scalarDeterminant n (Minor.scalarFirstColumnMinor left row) +
                  scalarDeterminant n (Minor.scalarFirstColumnMinor right row) := by
            apply column_add (Minor.scalarFirstColumnMinor left row)
              (Minor.scalarFirstColumnMinor right row) (Minor.scalarFirstColumnMinor result row) previous
            · intro minorRow other different
              rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
              apply leftOther
              intro equal
              apply different
              apply Fin.ext
              exact Nat.succ.inj (congrArg Fin.val equal)
            · intro minorRow other different
              rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
              apply rightOther
              intro equal
              apply different
              apply Fin.ext
              exact Nat.succ.inj (congrArg Fin.val equal)
            · intro minorRow
              rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor,
                matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
              exact selected (Data.Fin.skipIndex row minorRow)
          change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ row.val * result row 0 *
              scalarDeterminant n (Minor.scalarFirstColumnMinor result row)) =
            sumFin (fun row : Fin (n + 1) => (-1 : K) ^ row.val * left row 0 *
              scalarDeterminant n (Minor.scalarFirstColumnMinor left row)) +
            sumFin (fun row : Fin (n + 1) => (-1 : K) ^ row.val * right row 0 *
              scalarDeterminant n (Minor.scalarFirstColumnMinor right row))
          rw [← sumFin_add]
          apply sumFin_congr
          intro row
          have heads : left row 0 = right row 0 :=
            (leftOther row 0 firstDifferent).symm.trans (rightOther row 0 firstDifferent)
          rw [leftOther row 0 firstDifferent, heads, minorAdd row]
          ring1

omit [ExplicitField K] [DecidableEq K] in
/-- Replace one retained column by the supplied entry family. -/
private def replaceColumn {n : Nat} (matrix : SquareMatrix K n) (column : Fin n)
    (entries : Fin n → K) : SquareMatrix K n :=
  matrixOfFn fun row other => if other = column then entries row else matrix row other

omit [ExplicitField K] [DecidableEq K] in
/-- Read the replaced column at its original index. -/
private theorem replaceColumn_same {n : Nat} (matrix : SquareMatrix K n) (column : Fin n)
    (entries : Fin n → K) (row : Fin n) : replaceColumn matrix column entries row column = entries row := by
  rw [replaceColumn, matrixOfFn_apply, ite_eq_left rfl]

omit [ExplicitField K] [DecidableEq K] in
/-- Read an unchanged column at an index distinct from the replaced column. -/
private theorem replaceColumn_other {n : Nat} (matrix : SquareMatrix K n) (column : Fin n)
    (entries : Fin n → K) (row other : Fin n) (different : other ≠ column) :
    replaceColumn matrix column entries row other = matrix row other := by
  rw [replaceColumn, matrixOfFn_apply, ite_eq_right different]

omit [DecidableEq K] in
/-- Polarization converts repeated-column cancellation into a transposition sign. -/
private theorem columns_swap_of_repeated {n : Nat} (matrix swapped : SquareMatrix K n)
    (a b : Fin n) (different : a ≠ b)
    (cancel : ∀ value : SquareMatrix K n, (∀ row, value row a = value row b) →
      scalarDeterminant n value = 0)
    (first : ∀ row, swapped row a = matrix row b)
    (second : ∀ row, swapped row b = matrix row a)
    (other : ∀ row index, index ≠ a → index ≠ b → swapped row index = matrix row index) :
    scalarDeterminant n swapped = -scalarDeterminant n matrix := by
  let entries := fun row => matrix row a + matrix row b
  let aa := replaceColumn matrix b (fun row => matrix row a)
  let bb := replaceColumn matrix a (fun row => matrix row b)
  let ba := replaceColumn aa a (fun row => matrix row b)
  let mix := replaceColumn matrix a entries
  let left := replaceColumn mix b (fun row => matrix row a)
  let right := replaceColumn mix b (fun row => matrix row b)
  let both := replaceColumn mix b entries
  have bothZero : scalarDeterminant n both = 0 := by
    apply cancel both
    intro row
    change replaceColumn mix b entries row a = replaceColumn mix b entries row b
    rw [replaceColumn_other mix b entries row a different,
      replaceColumn_same matrix a entries row, replaceColumn_same mix b entries row]
  have aaZero : scalarDeterminant n aa = 0 := by
    apply cancel aa
    intro row
    change replaceColumn matrix b (fun row => matrix row a) row a =
      replaceColumn matrix b (fun row => matrix row a) row b
    rw [replaceColumn_other matrix b _ row a different, replaceColumn_same]
  have bbZero : scalarDeterminant n bb = 0 := by
    apply cancel bb
    intro row
    change replaceColumn matrix a (fun row => matrix row b) row a =
      replaceColumn matrix a (fun row => matrix row b) row b
    rw [replaceColumn_same, replaceColumn_other matrix a _ row b (Ne.symm different)]
  have baEq : scalarDeterminant n ba = scalarDeterminant n swapped := by
    apply scalarDeterminant_congr
    intro row index
    by_cases isA : index = a
    · subst index
      change replaceColumn aa a (fun row => matrix row b) row a = swapped row a
      rw [replaceColumn_same]
      exact (first row).symm
    · by_cases isB : index = b
      · subst index
        change replaceColumn aa a (fun row => matrix row b) row b = swapped row b
        rw [replaceColumn_other aa a _ row b (Ne.symm different)]
        change replaceColumn matrix b (fun row => matrix row a) row b = swapped row b
        rw [replaceColumn_same]
        exact (second row).symm
      · change replaceColumn aa a (fun row => matrix row b) row index = swapped row index
        rw [replaceColumn_other aa a _ row index isA]
        change replaceColumn matrix b (fun row => matrix row a) row index = swapped row index
        rw [replaceColumn_other matrix b _ row index isB]
        exact (other row index isA isB).symm
  have bothAdd : scalarDeterminant n both =
      scalarDeterminant n left + scalarDeterminant n right := by
    apply column_add left right both b
    · intro row index notB
      change replaceColumn mix b entries row index = replaceColumn mix b (fun row => matrix row a) row index
      rw [replaceColumn_other mix b entries row index notB, replaceColumn_other mix b _ row index notB]
    · intro row index notB
      change replaceColumn mix b entries row index = replaceColumn mix b (fun row => matrix row b) row index
      rw [replaceColumn_other mix b entries row index notB, replaceColumn_other mix b _ row index notB]
    · intro row
      change replaceColumn mix b entries row b =
        replaceColumn mix b (fun row => matrix row a) row b +
          replaceColumn mix b (fun row => matrix row b) row b
      rw [replaceColumn_same, replaceColumn_same, replaceColumn_same]
  have leftAdd : scalarDeterminant n left =
      scalarDeterminant n aa + scalarDeterminant n ba := by
    apply column_add aa ba left a
    · intro row index notA
      by_cases isB : index = b
      · subst index
        change replaceColumn mix b (fun row => matrix row a) row b =
          replaceColumn matrix b (fun row => matrix row a) row b
        rw [replaceColumn_same, replaceColumn_same]
      · change replaceColumn mix b (fun row => matrix row a) row index =
          replaceColumn matrix b (fun row => matrix row a) row index
        rw [replaceColumn_other mix b _ row index isB, replaceColumn_other matrix b _ row index isB]
        exact replaceColumn_other matrix a entries row index notA
    · intro row index notA
      change left row index = replaceColumn aa a (fun row => matrix row b) row index
      rw [replaceColumn_other aa a _ row index notA]
      by_cases isB : index = b
      · subst index
        change replaceColumn mix b (fun row => matrix row a) row b =
          replaceColumn matrix b (fun row => matrix row a) row b
        rw [replaceColumn_same, replaceColumn_same]
      · change replaceColumn mix b (fun row => matrix row a) row index =
          replaceColumn matrix b (fun row => matrix row a) row index
        rw [replaceColumn_other mix b _ row index isB, replaceColumn_other matrix b _ row index isB]
        exact replaceColumn_other matrix a entries row index notA
    · intro row
      change replaceColumn mix b (fun row => matrix row a) row a =
        replaceColumn matrix b (fun row => matrix row a) row a +
          replaceColumn aa a (fun row => matrix row b) row a
      rw [replaceColumn_other mix b _ row a different, replaceColumn_other matrix b _ row a different,
        replaceColumn_same]
      rw [replaceColumn_same]
  have rightAdd : scalarDeterminant n right =
      scalarDeterminant n matrix + scalarDeterminant n bb := by
    apply column_add matrix bb right a
    · intro row index notA
      by_cases isB : index = b
      · subst index
        change replaceColumn mix b (fun row => matrix row b) row b = matrix row b
        rw [replaceColumn_same]
      · change replaceColumn mix b (fun row => matrix row b) row index = matrix row index
        rw [replaceColumn_other mix b _ row index isB]
        exact replaceColumn_other matrix a entries row index notA
    · intro row index notA
      change right row index = replaceColumn matrix a (fun row => matrix row b) row index
      rw [replaceColumn_other matrix a _ row index notA]
      by_cases isB : index = b
      · subst index
        change replaceColumn mix b (fun row => matrix row b) row b = matrix row b
        rw [replaceColumn_same]
      · change replaceColumn mix b (fun row => matrix row b) row index = matrix row index
        rw [replaceColumn_other mix b _ row index isB]
        exact replaceColumn_other matrix a entries row index notA
    · intro row
      change replaceColumn mix b (fun row => matrix row b) row a =
        matrix row a + replaceColumn matrix a (fun row => matrix row b) row a
      rw [replaceColumn_other mix b _ row a different, replaceColumn_same]
      rw [replaceColumn_same]
  rw [leftAdd, rightAdd, aaZero, bbZero, baEq] at bothAdd
  rw [bothZero] at bothAdd
  have sumZero : scalarDeterminant n swapped + scalarDeterminant n matrix = 0 := by
    calc
      _ = 0 + scalarDeterminant n swapped + (scalarDeterminant n matrix + 0) := by ring1
      _ = 0 := bothAdd.symm
  calc
    _ = (scalarDeterminant n swapped + scalarDeterminant n matrix) -
        scalarDeterminant n matrix := by ring1
    _ = _ := by rw [sumZero]; ring1

omit [DecidableEq K] in
/-- Interchanging two adjacent columns negates the original Laplace determinant.

The displayed matrices retain the actual entries at both interchanged indices
and agree at every other original column. -/
theorem adjacentColumns_swap {n : Nat} (matrix swapped : SquareMatrix K (n + 2))
    (column : Fin (n + 1))
    (first : ∀ row, swapped row column.castSucc = matrix row column.succ)
    (second : ∀ row, swapped row column.succ = matrix row column.castSucc)
    (other : ∀ row index, index ≠ column.castSucc → index ≠ column.succ →
      swapped row index = matrix row index) :
    scalarDeterminant (n + 2) swapped = -scalarDeterminant (n + 2) matrix := by
  apply columns_swap_of_repeated matrix swapped column.castSucc column.succ
  · intro equal
    have values := congrArg Fin.val equal
    change column.val = column.val + 1 at values
    omega0
  · intro value same
    exact adjacentColumns_zero value column same
  · exact first
  · exact second
  · exact other

omit [DecidableEq K] in
/-- Equal ordered columns force a zero determinant, by decreasing their separation. -/
private theorem orderedColumns_zero {n : Nat} (distance : Nat) :
    ∀ (matrix : SquareMatrix K (n + 2)) (first second : Fin (n + 2)),
      first.val + distance + 1 = second.val →
      (∀ row, matrix row first = matrix row second) → scalarDeterminant (n + 2) matrix = 0 := by
  induction distance with
  | zero =>
      intro matrix first second separated same
      let pivot : Fin (n + 1) := ⟨first.val, by have bound := second.isLt; omega0⟩
      have firstEq : pivot.castSucc = first := Fin.ext rfl
      have secondEq : pivot.succ = second := by
        apply Fin.ext
        change first.val + 1 = second.val
        omega0
      apply adjacentColumns_zero matrix pivot
      intro row
      rw [firstEq, secondEq]
      exact same row
  | succ distance previous =>
      intro matrix first second separated same
      let pivot : Fin (n + 1) := ⟨second.val - 1, by have bound := second.isLt; omega0⟩
      have secondEq : pivot.succ = second := by
        apply Fin.ext
        change second.val - 1 + 1 = second.val
        omega0
      have firstNotA : first ≠ pivot.castSucc := by
        intro equal
        have values := congrArg Fin.val equal
        change first.val = second.val - 1 at values
        omega0
      have firstNotB : first ≠ pivot.succ := by
        intro equal
        have values := congrArg Fin.val equal
        have secondValues := congrArg Fin.val secondEq
        omega0
      have different : pivot.castSucc ≠ pivot.succ := by
        intro equal
        have values := congrArg Fin.val equal
        change pivot.val = pivot.val + 1 at values
        omega0
      let swapped := replaceColumn (replaceColumn matrix pivot.succ (fun row => matrix row pivot.castSucc))
        pivot.castSucc (fun row => matrix row pivot.succ)
      have swapEq : scalarDeterminant (n + 2) swapped = -scalarDeterminant (n + 2) matrix := by
        apply adjacentColumns_swap matrix swapped pivot
        · intro row
          change replaceColumn _ pivot.castSucc _ row pivot.castSucc = _
          rw [replaceColumn_same]
        · intro row
          change replaceColumn _ pivot.castSucc _ row pivot.succ = _
          rw [replaceColumn_other _ _ _ row pivot.succ (Ne.symm different), replaceColumn_same]
        · intro row index notA notB
          change replaceColumn _ pivot.castSucc _ row index = _
          rw [replaceColumn_other _ _ _ row index notA, replaceColumn_other _ _ _ row index notB]
      have newSame : ∀ row, swapped row first = swapped row pivot.castSucc := by
        intro row
        change replaceColumn _ pivot.castSucc _ row first = replaceColumn _ pivot.castSucc _ row pivot.castSucc
        rw [replaceColumn_other _ _ _ row first firstNotA, replaceColumn_other _ _ _ row first firstNotB,
          replaceColumn_same, secondEq]
        exact same row
      have newSeparated : first.val + distance + 1 = pivot.castSucc.val := by
        change first.val + distance + 1 = second.val - 1
        omega0
      have swappedZero := previous swapped first pivot.castSucc newSeparated newSame
      rw [swappedZero] at swapEq
      calc
        _ = -(-scalarDeterminant (n + 2) matrix) := (neg_neg _).symm
        _ = -0 := congrArg Neg.neg swapEq.symm
        _ = 0 := neg_zero

omit [DecidableEq K] in
/-- Equal distinct original columns force the original Laplace determinant to vanish.

The two bounded indices are ordered constructively. Adjacent interchanges
move one original column toward the other without replacing the determinant
or assuming a permutation sign. -/
theorem repeatedColumns_zero {n : Nat} (matrix : SquareMatrix K n) (first second : Fin n)
    (different : first ≠ second) (same : ∀ row, matrix row first = matrix row second) :
    scalarDeterminant n matrix = 0 := by
  cases n with
  | zero => exact Fin.elim0 first
  | succ n =>
      cases n with
      | zero =>
          have equal : first = second := by
            apply Fin.ext
            have firstBound := first.isLt
            have secondBound := second.isLt
            omega0
          exact False.elim (different equal)
      | succ n =>
          by_cases before : first.val < second.val
          · apply orderedColumns_zero (second.val - first.val - 1) matrix first second
            · omega0
            · exact same
          · have after : second.val < first.val := by
              have unequal : first.val ≠ second.val := fun equal => different (Fin.ext equal)
              omega0
            apply orderedColumns_zero (first.val - second.val - 1) matrix second first
            · omega0
            · intro row
              exact (same row).symm

omit [DecidableEq K] in
/-- Interchanging two distinct original columns negates the Laplace determinant.

The displayed matrices retain their original entries at all other indices.
Column additivity and cancellation prove the sign without choosing a permutation. -/
theorem columns_swap {n : Nat} (matrix swapped : SquareMatrix K n)
    (a b : Fin n) (different : a ≠ b)
    (first : ∀ row, swapped row a = matrix row b)
    (second : ∀ row, swapped row b = matrix row a)
    (other : ∀ row index, index ≠ a → index ≠ b → swapped row index = matrix row index) :
    scalarDeterminant n swapped = -scalarDeterminant n matrix := by
  apply columns_swap_of_repeated matrix swapped a b different
  · intro value same
    exact repeatedColumns_zero value a b different same
  · exact first
  · exact second
  · exact other

omit [DecidableEq K] in
/-- Read the determinant after the original finite-index transposition.

Coincident indices fix the matrix; distinct indices interchange the actual
columns and negate the original determinant. -/
theorem columns_swapIndices {n : Nat} (matrix : SquareMatrix K n) (a b : Fin n) :
    scalarDeterminant n (matrixOfFn fun row column =>
      matrix row (swapIndices a b column)) =
      (if a = b then (1 : K) else -1) * scalarDeterminant n matrix := by
  by_cases same : a = b
  · subst b
    rw [ite_eq_left rfl, one_mul]
    apply scalarDeterminant_congr
    intro row column
    rw [matrixOfFn_apply]
    by_cases atA : column = a
    · subst column
      rw [swapIndices_left]
    · rw [swapIndices_of_ne atA atA]
  · rw [ite_eq_right same]
    have swapped := columns_swap matrix
      (matrixOfFn fun row column => matrix row (swapIndices a b column))
      a b same
    have sign := swapped (by
      intro row
      rw [matrixOfFn_apply, swapIndices_left]) (by
      intro row
      rw [matrixOfFn_apply, swapIndices_right]) (by
      intro row column notA notB
      rw [matrixOfFn_apply, swapIndices_of_ne notA notB])
    calc
      _ = -scalarDeterminant n matrix := sign
      _ = (-1 : K) * scalarDeterminant n matrix := by ring1

omit [DecidableEq K] in
/-- Apply a finite ordered list of original column transpositions.

Each step uses the existing finite-index swap and retains the actual current
matrix as input to the remaining steps. -/
@[expose] def applyColumnSwaps {n : Nat} : SquareMatrix K n → List (Fin n × Fin n) → SquareMatrix K n
  | matrix, [] => matrix
  | matrix, (a, b) :: rest => applyColumnSwaps
      (matrixOfFn fun row column => matrix row (swapIndices a b column)) rest

omit [DecidableEq K] in
/-- Compute the product of signs of an ordered list of finite transpositions.

A coincident pair contributes one; a distinct pair contributes minus one.
This reading is computed directly from the supplied indices. -/
@[expose] def columnSwapsSign {n : Nat} : List (Fin n × Fin n) → K
  | [] => 1
  | (a, b) :: rest => (if a = b then 1 else -1) * columnSwapsSign rest

omit [DecidableEq K] in
/-- The actual finite sequence of column swaps has its computed determinant sign.

The proof consumes each original transposition and its current matrix in order;
it does not assume that every injective arrangement has a supplied history. -/
theorem applyColumnSwaps_determinant {n : Nat} :
    ∀ (swaps : List (Fin n × Fin n)) (matrix : SquareMatrix K n),
      scalarDeterminant n (applyColumnSwaps matrix swaps) =
        columnSwapsSign swaps * scalarDeterminant n matrix
  | [], matrix => by
      change scalarDeterminant n matrix = 1 * scalarDeterminant n matrix
      rw [one_mul]
  | (a, b) :: rest, matrix => by
      change scalarDeterminant n (applyColumnSwaps
        (matrixOfFn fun row column => matrix row (swapIndices a b column)) rest) =
        ((if a = b then (1 : K) else -1) * columnSwapsSign rest) * scalarDeterminant n matrix
      rw [applyColumnSwaps_determinant rest, columns_swapIndices]
      ring1

omit [DecidableEq K] [ExplicitField K] in
/-- The entries of the computed swap matrix read the original column action. -/
theorem applyColumnSwaps_apply {n : Nat} :
    ∀ (swaps : List (Fin n × Fin n)) (matrix : SquareMatrix K n) (row column : Fin n),
      applyColumnSwaps matrix swaps row column =
        matrix row (Factorization.action swaps column)
  | [], _, _, _ => rfl
  | (a, b) :: rest, matrix, row, column => by
      rw [applyColumnSwaps, applyColumnSwaps_apply, matrixOfFn_apply]
      rfl

omit [DecidableEq K] in
/-- A retained finite bijection has a computed column-swap determinant sign.

The history is constructed from the bijection's explicit inverse and every
original column index; no transposition history is supplied by the caller. -/
theorem columns_bijection {n : Nat} (matrix : SquareMatrix K n)
    (f : Data.Fin.Bijection n n) :
    scalarDeterminant n (matrixOfFn fun row column => matrix row (f.forward column)) =
      columnSwapsSign (Factorization.swaps
        (Factorization.indices n) f.reverse) * scalarDeterminant n matrix := by
  let history := Factorization.swaps
    (Factorization.indices n) f.reverse
  have readback (row column : Fin n) :
      applyColumnSwaps matrix history row column = matrix row (f.forward column) := by
    rw [applyColumnSwaps_apply]
    exact congrArg (matrix row) (Factorization.action_swaps_indices f.reverse column)
  calc
    _ = scalarDeterminant n (applyColumnSwaps matrix history) := by
      apply scalarDeterminant_congr
      intro row column
      rw [matrixOfFn_apply, readback]
    _ = _ := applyColumnSwaps_determinant history matrix

omit [DecidableEq K] in
/-- An injective arrangement has the determinant sign of its computed swaps.

The bounded preimage search builds the retained inverse from the supplied
original index map. The correction history is then computed from that inverse. -/
theorem columns_injective {n : Nat} (matrix : SquareMatrix K n)
    (map : Fin n → Fin n) (injective : Function.Injective map) :
    scalarDeterminant n (matrixOfFn fun row column => matrix row (map column)) =
      columnSwapsSign (Factorization.swaps
        (Factorization.indices n)
          (Data.Fin.Bijection.ofInjectiveEndomap map injective).reverse) * scalarDeterminant n matrix := by
  exact columns_bijection matrix (Data.Fin.Bijection.ofInjectiveEndomap map injective)

omit [DecidableEq K] in
/-- Scaling the first column scales the original Laplace determinant.

The remaining columns, and hence each original first-column minor, are
unchanged. The result applies in every positive dimension. -/
theorem firstColumn_scale {n : Nat} (matrix result : SquareMatrix K (n + 1)) (factor : K)
    (tail : ∀ row (column : Fin n), result row column.succ = matrix row column.succ)
    (first : ∀ row, result row 0 = factor * matrix row 0) :
    scalarDeterminant (n + 1) result = factor * scalarDeterminant (n + 1) matrix := by
  have minors (row : Fin (n + 1)) :
      scalarDeterminant n (Minor.scalarFirstColumnMinor result row) =
        scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row) := by
    apply scalarDeterminant_congr
    intro minorRow column
    rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
    exact tail _ _
  change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * result row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor result row)) =
    factor * sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * matrix row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row))
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro row
  rw [first row, minors row]
  ring1

omit [DecidableEq K] in
/-- Scaling any displayed column scales the original Laplace determinant.

The remaining original columns agree, and later columns are transported
through each first-column minor with the same skipped row. -/
theorem column_scale : ∀ {n : Nat} (matrix result : SquareMatrix K n) (column : Fin n) (factor : K),
    (∀ row other, other ≠ column → result row other = matrix row other) →
    (∀ row, result row column = factor * matrix row column) →
    scalarDeterminant n result = factor * scalarDeterminant n matrix
  | 0, matrix, result, column, factor, _, _ => Fin.elim0 column
  | n + 1, matrix, result, column, factor, other, selected => by
      rcases column with ⟨position, bound⟩
      cases position with
      | zero =>
          apply firstColumn_scale matrix result factor
          · intro row index
            exact other row index.succ (Fin.succ_ne_zero index)
          · exact selected
      | succ position =>
          let previous : Fin n := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          have firstDifferent : (0 : Fin (n + 1)) ≠ previous.succ :=
            Ne.symm (Fin.succ_ne_zero previous)
          have minorScale (row : Fin (n + 1)) :
              scalarDeterminant n (Minor.scalarFirstColumnMinor result row) =
                factor * scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row) := by
            apply column_scale (Minor.scalarFirstColumnMinor matrix row)
              (Minor.scalarFirstColumnMinor result row) previous factor
            · intro minorRow index different
              rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
              apply other
              intro equal
              apply different
              apply Fin.ext
              exact Nat.succ.inj (congrArg Fin.val equal)
            · intro minorRow
              rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
              exact selected (Data.Fin.skipIndex row minorRow)
          change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ row.val * result row 0 *
              scalarDeterminant n (Minor.scalarFirstColumnMinor result row)) =
            factor * sumFin (fun row : Fin (n + 1) => (-1 : K) ^ row.val * matrix row 0 *
              scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row))
          rw [← sumFin_mul_left]
          apply sumFin_congr
          intro row
          rw [other row 0 firstDifferent, minorScale row]
          ring1

omit [DecidableEq K] in
/-- Adding a multiple of a distinct column preserves the Laplace determinant.

The source and target are the original bounded column indices. The proof
uses column linearity and cancellation of the corresponding repeated columns. -/
theorem column_shear {n : Nat} (matrix result : SquareMatrix K n)
    (source target : Fin n) (factor : K) (different : target ≠ source)
    (other : ∀ row index, index ≠ target → result row index = matrix row index)
    (selected : ∀ row, result row target = matrix row target + factor * matrix row source) :
    scalarDeterminant n result = scalarDeterminant n matrix := by
  let copied := replaceColumn matrix target (fun row => matrix row source)
  let scaled := replaceColumn matrix target (fun row => factor * matrix row source)
  have copyZero : scalarDeterminant n copied = 0 := by
    apply repeatedColumns_zero copied target source different
    intro row
    change replaceColumn matrix target _ row target = replaceColumn matrix target _ row source
    rw [replaceColumn_same, replaceColumn_other matrix target _ row source (Ne.symm different)]
  have scaleEq : scalarDeterminant n scaled = factor * scalarDeterminant n copied := by
    apply column_scale copied scaled target factor
    · intro row index notTarget
      change replaceColumn matrix target _ row index = replaceColumn matrix target _ row index
      rw [replaceColumn_other matrix target _ row index notTarget,
        replaceColumn_other matrix target _ row index notTarget]
    · intro row
      change replaceColumn matrix target _ row target = factor * replaceColumn matrix target _ row target
      rw [replaceColumn_same, replaceColumn_same]
  have addEq : scalarDeterminant n result = scalarDeterminant n matrix + scalarDeterminant n scaled := by
    apply column_add matrix scaled result target
    · exact other
    · intro row index notTarget
      change result row index = replaceColumn matrix target _ row index
      rw [replaceColumn_other matrix target _ row index notTarget]
      exact other row index notTarget
    · intro row
      change result row target = matrix row target + replaceColumn matrix target _ row target
      rw [replaceColumn_same]
      exact selected row
  rw [scaleEq, copyZero, mul_zero, add_zero] at addEq
  exact addEq

omit [DecidableEq K] in
/-- The determinant is linear in a finite family of entries in one column.

All matrices agree outside the retained column; the selected column of the
result is the finite sum of the corresponding entries of the supplied family. -/
theorem column_sum {n : Nat} (column : Fin n) :
    ∀ (count : Nat) (matrices : Fin count → SquareMatrix K n) (result : SquareMatrix K n),
    (∀ index row other, other ≠ column → matrices index row other = result row other) →
    (∀ row, result row column = sumFin (fun index => matrices index row column)) →
    scalarDeterminant n result = sumFin (fun index => scalarDeterminant n (matrices index))
  | 0, matrices, result, _, selected => by
      have zero : scalarDeterminant n result = (0 : K) * scalarDeterminant n result := by
        apply column_scale result result column 0
        · intro row other different
          rfl
        · intro row
          have entryZero : result row column = 0 := by
            calc
              _ = sumFin (fun index : Fin 0 => matrices index row column) := selected row
              _ = 0 := rfl
          rw [entryZero, mul_zero]
      rw [zero_mul] at zero
      exact zero
  | count + 1, matrices, result, other, selected => by
      let head := replaceColumn result column (fun row => matrices 0 row column)
      let tail := replaceColumn result column (fun row =>
        sumFin (fun index : Fin count => matrices index.succ row column))
      have headEq : scalarDeterminant n head = scalarDeterminant n (matrices 0) := by
        apply scalarDeterminant_congr
        intro row index
        by_cases atColumn : index = column
        · subst index
          change replaceColumn result column _ row column = matrices 0 row column
          rw [replaceColumn_same]
        · change replaceColumn result column _ row index = matrices 0 row index
          rw [replaceColumn_other result column _ row index atColumn]
          exact (other 0 row index atColumn).symm
      have tailEq : scalarDeterminant n tail =
          sumFin (fun index : Fin count => scalarDeterminant n (matrices index.succ)) := by
        apply column_sum column count (fun index => matrices index.succ) tail
        · intro index row otherIndex different
          change matrices index.succ row otherIndex = replaceColumn result column _ row otherIndex
          rw [replaceColumn_other result column _ row otherIndex different]
          exact other index.succ row otherIndex different
        · intro row
          change replaceColumn result column _ row column = _
          rw [replaceColumn_same]
      have added : scalarDeterminant n result = scalarDeterminant n head + scalarDeterminant n tail := by
        apply column_add head tail result column
        · intro row index different
          change result row index = replaceColumn result column _ row index
          rw [replaceColumn_other result column _ row index different]
        · intro row index different
          change result row index = replaceColumn result column _ row index
          rw [replaceColumn_other result column _ row index different]
        · intro row
          change result row column = replaceColumn result column _ row column +
            replaceColumn result column _ row column
          rw [replaceColumn_same, replaceColumn_same, selected row,
            sumFin_succ]
      rw [added, headEq, tailEq, sumFin_succ]

omit [DecidableEq K] in
/-- Expand a column expressed as a linear combination of another matrix's columns.

The other columns of the original matrix remain unchanged in every term.
The coefficients and source columns use their actual bounded indices. -/
theorem column_combination {n : Nat} (source matrix : SquareMatrix K n)
    (column : Fin n) (coefficients : Fin n → K)
    (selected : ∀ row, matrix row column = sumFin (fun index => coefficients index * source row index)) :
    scalarDeterminant n matrix = sumFin (fun index : Fin n =>
      coefficients index * scalarDeterminant n
        (matrixOfFn fun row other => if other = column then source row index else matrix row other)) := by
  let unscaled := fun index : Fin n => replaceColumn matrix column (fun row => source row index)
  let scaled := fun index : Fin n => replaceColumn matrix column
    (fun row => coefficients index * source row index)
  have expanded : scalarDeterminant n matrix = sumFin (fun index => scalarDeterminant n (scaled index)) := by
    apply column_sum column n scaled matrix
    · intro index row other different
      change replaceColumn matrix column _ row other = matrix row other
      rw [replaceColumn_other matrix column _ row other different]
    · intro row
      rw [selected row]
      apply sumFin_congr
      intro index
      change coefficients index * source row index = replaceColumn matrix column _ row column
      rw [replaceColumn_same]
  rw [expanded]
  apply sumFin_congr
  intro index
  have scaledEq : scalarDeterminant n (scaled index) =
      coefficients index * scalarDeterminant n (unscaled index) := by
    apply column_scale (unscaled index) (scaled index) column (coefficients index)
    · intro row other different
      change replaceColumn matrix column _ row other = replaceColumn matrix column _ row other
      rw [replaceColumn_other matrix column _ row other different,
        replaceColumn_other matrix column _ row other different]
    · intro row
      change replaceColumn matrix column _ row column = coefficients index *
        replaceColumn matrix column _ row column
      rw [replaceColumn_same, replaceColumn_same]
  exact scaledEq

omit [DecidableEq K] in
/-- A substituted source column cancels if it already appears elsewhere.

The source index and both distinct original matrix-column indices are retained;
no assumption about the other source columns is required. -/
theorem column_combination_repeated {n : Nat} (source matrix : SquareMatrix K n)
    (column other sourceIndex : Fin n) (different : column ≠ other)
    (retained : ∀ row, matrix row other = source row sourceIndex) :
    scalarDeterminant n
      (matrixOfFn fun row index => if index = column then source row sourceIndex else matrix row index) = 0 := by
  let replaced := replaceColumn matrix column (fun row => source row sourceIndex)
  change scalarDeterminant n replaced = 0
  apply repeatedColumns_zero replaced column other different
  intro row
  change replaceColumn matrix column _ row column = replaceColumn matrix column _ row other
  rw [replaceColumn_same, replaceColumn_other matrix column _ row other (Ne.symm different)]
  exact (retained row).symm

omit [DecidableEq K] in
/-- Expand the specified original columns into ordered finite source choices.

Each step retains the current matrix, substitutes one source column, and
weights the recursively expanded tail by the corresponding coefficient. -/
@[expose] def columnExpansion {n : Nat} (source coefficients : SquareMatrix K n) :
    List (Fin n) → SquareMatrix K n → K
  | [], matrix => scalarDeterminant n matrix
  | column :: rest, matrix => sumFin (fun index : Fin n => coefficients index column *
      columnExpansion source coefficients rest
        (matrixOfFn fun row other => if other = column then source row index else matrix row other))

omit [DecidableEq K] in
/-- Ordered distinct column expansion equals the original determinant.

The displayed list retains the order of substitutions. Every selected column
must read the given source-column combination in the original matrix; distinct
indices guarantee that earlier substitutions leave later columns unchanged. -/
theorem columnExpansion_eq {n : Nat} (source coefficients : SquareMatrix K n) :
    ∀ (columns : List (Fin n)) (matrix : SquareMatrix K n), columns.Nodup →
      (∀ column, column ∈ columns → ∀ row,
        matrix row column = sumFin (fun index => coefficients index column * source row index)) →
      columnExpansion source coefficients columns matrix = scalarDeterminant n matrix
  | [], matrix, _, _ => rfl
  | column :: rest, matrix, distinct, selected => by
      have fresh := (List.pairwise_cons.mp distinct).1
      have remaining := (List.pairwise_cons.mp distinct).2
      change sumFin (fun index : Fin n => coefficients index column *
        columnExpansion source coefficients rest
          (matrixOfFn fun row other => if other = column then source row index else matrix row other)) = _
      calc
        _ = sumFin (fun index : Fin n => coefficients index column *
          scalarDeterminant n (matrixOfFn fun row other =>
            if other = column then source row index else matrix row other)) := by
          apply sumFin_congr
          intro index
          apply congrArg (fun value => coefficients index column * value)
          apply columnExpansion_eq source coefficients rest _ remaining
          intro other member row
          have different : other ≠ column := Ne.symm (fresh other member)
          rw [matrixOfFn_apply, ite_eq_right different]
          exact selected other (List.mem_cons_of_mem column member) row
        _ = scalarDeterminant n matrix := by
          apply Eq.symm
          apply column_combination source matrix column (fun index => coefficients index column)
          exact selected column List.mem_cons_self

omit [DecidableEq K] in
/-- Expand any ordered distinct columns of an actual matrix product.

The original product, factors and all selected bounded column indices are
retained throughout the finite ordered expansion. -/
theorem columnExpansion_mul {n : Nat} (left right : SquareMatrix K n)
    (columns : List (Fin n)) (distinct : columns.Nodup) :
    columnExpansion left right columns (mul left right) = scalarDeterminant n (mul left right) := by
  apply columnExpansion_eq left right columns (mul left right) distinct
  intro column _ row
  rw [Multiplication.mul_apply]
  apply sumFin_congr
  intro index
  exact mul_comm _ _

omit [DecidableEq K] in
/-- Expanding other columns preserves cancellation of two retained equal columns.

Neither original column may occur in the remaining ordered substitutions.
The equality is preserved at each leaf, where the original determinant vanishes. -/
theorem columnExpansion_repeated_zero {n : Nat} (source coefficients : SquareMatrix K n)
    (first second : Fin n) (different : first ≠ second) :
    ∀ (columns : List (Fin n)) (matrix : SquareMatrix K n),
      first ∉ columns → second ∉ columns → (∀ row, matrix row first = matrix row second) →
      columnExpansion source coefficients columns matrix = 0
  | [], matrix, _, _, same => repeatedColumns_zero matrix first second different same
  | column :: rest, matrix, firstAbsent, secondAbsent, same => by
      have firstDifferent : first ≠ column := by
        intro equal
        apply firstAbsent
        exact equal.symm ▸ List.mem_cons_self
      have secondDifferent : second ≠ column := by
        intro equal
        apply secondAbsent
        exact equal.symm ▸ List.mem_cons_self
      have firstTail : first ∉ rest := fun member => firstAbsent (List.mem_cons_of_mem column member)
      have secondTail : second ∉ rest := fun member => secondAbsent (List.mem_cons_of_mem column member)
      change sumFin (fun index : Fin n => coefficients index column * columnExpansion source coefficients rest
        (matrixOfFn fun row other => if other = column then source row index else matrix row other)) = 0
      calc
        _ = sumFin (fun _ : Fin n => (0 : K)) := by
          apply sumFin_congr
          intro index
          have tailZero : columnExpansion source coefficients rest
              (matrixOfFn fun row other => if other = column then source row index else matrix row other) = 0 := by
            apply columnExpansion_repeated_zero source coefficients first second different rest _ firstTail secondTail
            intro row
            rw [matrixOfFn_apply, matrixOfFn_apply, ite_eq_right firstDifferent, ite_eq_right secondDifferent]
            exact same row
          rw [tailZero, mul_zero]
        _ = 0 := sumFin_zero

omit [DecidableEq K] in
/-- A repeated source choice contributes zero throughout the remaining expansion.

The selected and retained columns are distinct and remain outside the tail,
so later substitutions cannot destroy their repeated original entries. -/
theorem columnExpansion_collision_zero {n : Nat} (source coefficients matrix : SquareMatrix K n)
    (column other sourceIndex : Fin n) (different : column ≠ other)
    (columns : List (Fin n)) (columnAbsent : column ∉ columns) (otherAbsent : other ∉ columns)
    (retained : ∀ row, matrix row other = source row sourceIndex) :
    columnExpansion source coefficients columns
      (matrixOfFn fun row index => if index = column then source row sourceIndex else matrix row index) = 0 := by
  apply columnExpansion_repeated_zero source coefficients column other different columns _ columnAbsent otherAbsent
  intro row
  rw [matrixOfFn_apply, matrixOfFn_apply, ite_eq_left rfl, ite_eq_right (Ne.symm different)]
  exact (retained row).symm

omit [DecidableEq K] in
/-- The original finite Laplace determinant of the identity matrix is one.

Deleting the first row and column preserves the smaller identity, and all
other terms in the first-column expansion vanish. -/
theorem scalarDeterminant_identity : ∀ n : Nat,
    scalarDeterminant n (Multiplication.identity : SquareMatrix K n) = 1
  | 0 => rfl
  | n + 1 => by
      have minorIdentity : scalarDeterminant n
          (Minor.scalarFirstColumnMinor (Multiplication.identity : SquareMatrix K (n + 1)) 0) =
          scalarDeterminant n (Multiplication.identity : SquareMatrix K n) := by
        apply scalarDeterminant_congr
        intro row column
        have skipZero : Data.Fin.skipIndex (0 : Fin (n + 1)) row = row.succ := by
          unfold Data.Fin.skipIndex
          split
          · rename_i before
            exact (Nat.not_lt_zero row.val before).elim
          · rfl
        rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, skipZero]
        unfold Multiplication.identity
        rw [matrixOfFn_apply, matrixOfFn_apply]
        by_cases equal : row = column
        · subst column
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · have unequal : row.succ ≠ column.succ := by
            intro same
            apply equal
            exact Fin.ext (Nat.succ.inj (congrArg Fin.val same))
          rw [ite_eq_right unequal, ite_eq_right equal]
      change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) *
        (Multiplication.identity : SquareMatrix K (n + 1)) row 0 *
        scalarDeterminant n (Minor.scalarFirstColumnMinor Multiplication.identity row)) = 1
      rw [sumFin_succ]
      have tailZero : sumFin (fun row : Fin n => (-1 : K) ^ (row.succ : Nat) *
          (Multiplication.identity : SquareMatrix K (n + 1)) row.succ 0 *
          scalarDeterminant n (Minor.scalarFirstColumnMinor Multiplication.identity row.succ)) = 0 := by
        calc
          _ = sumFin (fun _ : Fin n => (0 : K)) := by
            apply sumFin_congr
            intro row
            unfold Multiplication.identity
            rw [matrixOfFn_apply, ite_eq_right (Fin.succ_ne_zero row)]
            ring1
          _ = 0 := sumFin_zero
      rw [tailZero, add_zero]
      unfold Multiplication.identity
      rw [matrixOfFn_apply, ite_eq_left rfl]
      change (-1 : K) ^ (0 : Nat) * 1 * scalarDeterminant n
        (Minor.scalarFirstColumnMinor (Multiplication.identity : SquareMatrix K (n + 1)) 0) = 1
      rw [pow_zero, one_mul, one_mul, minorIdentity, scalarDeterminant_identity n]

/-- Decide an existential by structural enumeration of the original finite indices. -/
private def finExistsDecision : (n : Nat) → (P : Fin n → Prop) →
    (∀ index, Decidable (P index)) → Decidable (∃ index, P index)
  | 0, _, _ => isFalse (fun ⟨index, _⟩ => Fin.elim0 index)
  | n + 1, P, decision =>
      match decision 0 with
      | isTrue first => isTrue ⟨0, first⟩
      | isFalse notFirst =>
        match finExistsDecision n (fun index => P index.succ) (fun index => decision index.succ) with
        | isTrue witness => isTrue (by
            obtain ⟨index, proof⟩ := witness
            exact ⟨index.succ, proof⟩)
        | isFalse noTail => isFalse (by
            intro ⟨index, proof⟩
            cases index using Purelib.Data.Fin.cases_induction with
            | first => exact notFirst proof
            | following tail => exact noTail ⟨tail, proof⟩)

omit [DecidableEq K] in
/-- Substituting a finite column map factors the original determinant.

Repeated selected columns cancel on both sides; an injective map uses the
same computed finite swap sign for the original matrix and the identity. -/
theorem scalarDeterminant_columnMap {n : Nat} (matrix : SquareMatrix K n)
    (map : Fin n → Fin n) :
    scalarDeterminant n (matrixOfFn fun row column => matrix row (map column)) =
      scalarDeterminant n (matrixOfFn fun row column =>
        (Multiplication.identity : SquareMatrix K n) row (map column)) * scalarDeterminant n matrix := by
  let : Decidable (∃ a b : Fin n, a ≠ b ∧ map a = map b) :=
    finExistsDecision n _ (fun _ => finExistsDecision n _ (fun _ => inferInstance))
  by_cases collision : ∃ a b : Fin n, a ≠ b ∧ map a = map b
  · obtain ⟨a, b, different, equal⟩ := collision
    have zeroMatrix : scalarDeterminant n (matrixOfFn fun row column => matrix row (map column)) = 0 := by
      apply repeatedColumns_zero _ a b different
      intro row
      rw [matrixOfFn_apply, matrixOfFn_apply, equal]
    have zeroIdentity : scalarDeterminant n (matrixOfFn fun row column =>
        (Multiplication.identity : SquareMatrix K n) row (map column)) = 0 := by
      apply repeatedColumns_zero _ a b different
      intro row
      rw [matrixOfFn_apply, matrixOfFn_apply, equal]
    rw [zeroMatrix, zeroIdentity, zero_mul]
  · have injective : Function.Injective map := by
      intro a b equal
      by_cases same : a = b
      · exact same
      · exact (collision ⟨a, b, same, equal⟩).elim
    have matrixSign := columns_injective matrix map injective
    have identitySign := columns_injective (Multiplication.identity : SquareMatrix K n) map injective
    rw [scalarDeterminant_identity, mul_one] at identitySign
    rw [matrixSign, identitySign]

omit [DecidableEq K] in
/-- Compare ordered expansions after the same source selections.

Every column outside the remaining list reads the same selected source index
in both matrices, once from the original source and once from the identity. -/
private theorem columnExpansion_compare {n : Nat} (source coefficients : SquareMatrix K n) :
    ∀ (columns : List (Fin n)) (selection : Fin n → Fin n)
      (left right : SquareMatrix K n),
      (∀ column, column ∉ columns → ∀ row, left row column = source row (selection column)) →
      (∀ column, column ∉ columns → ∀ row,
        right row column = (Multiplication.identity : SquareMatrix K n) row (selection column)) →
      columnExpansion source coefficients columns left =
        columnExpansion Multiplication.identity coefficients columns right * scalarDeterminant n source
  | [], selection, left, right, leftSelected, rightSelected => by
      change scalarDeterminant n left = scalarDeterminant n right * scalarDeterminant n source
      have leftEqual : scalarDeterminant n left =
          scalarDeterminant n (matrixOfFn fun row column => source row (selection column)) := by
        apply scalarDeterminant_congr
        intro row column
        rw [matrixOfFn_apply]
        exact leftSelected column (by intro member; cases member) row
      have rightEqual : scalarDeterminant n right =
          scalarDeterminant n (matrixOfFn fun row column =>
            (Multiplication.identity : SquareMatrix K n) row (selection column)) := by
        apply scalarDeterminant_congr
        intro row column
        rw [matrixOfFn_apply]
        exact rightSelected column (by intro member; cases member) row
      rw [leftEqual, rightEqual]
      exact scalarDeterminant_columnMap source selection
  | column :: rest, selection, left, right, leftSelected, rightSelected => by
      change sumFin (fun index : Fin n => coefficients index column *
        columnExpansion source coefficients rest
          (matrixOfFn fun row other => if other = column then source row index else left row other)) =
        sumFin (fun index : Fin n => coefficients index column *
          columnExpansion Multiplication.identity coefficients rest
            (matrixOfFn fun row other => if other = column then
              (Multiplication.identity : SquareMatrix K n) row index else right row other)) *
            scalarDeterminant n source
      rw [← sumFin_mul_right]
      apply sumFin_congr
      intro index
      let next := fun other : Fin n => if other = column then index else selection other
      have leftNext (other : Fin n) (absent : other ∉ rest) (row : Fin n) :
          (matrixOfFn fun row other => if other = column then source row index else left row other) row other =
            source row (next other) := by
        rw [matrixOfFn_apply]
        by_cases same : other = column
        · rw [ite_eq_left same]
          change source row index = source row (if other = column then index else selection other)
          rw [ite_eq_left same]
        · rw [ite_eq_right same]
          change left row other = source row (if other = column then index else selection other)
          rw [ite_eq_right same]
          apply leftSelected other
          intro member
          cases member with
          | head => exact same rfl
          | tail _ later => exact absent later
      have rightNext (other : Fin n) (absent : other ∉ rest) (row : Fin n) :
          (matrixOfFn fun row other => if other = column then
            (Multiplication.identity : SquareMatrix K n) row index else right row other) row other =
              (Multiplication.identity : SquareMatrix K n) row (next other) := by
        rw [matrixOfFn_apply]
        by_cases same : other = column
        · rw [ite_eq_left same]
          change (Multiplication.identity : SquareMatrix K n) row index =
            (Multiplication.identity : SquareMatrix K n) row (if other = column then index else selection other)
          rw [ite_eq_left same]
        · rw [ite_eq_right same]
          change right row other =
            (Multiplication.identity : SquareMatrix K n) row (if other = column then index else selection other)
          rw [ite_eq_right same]
          apply rightSelected other
          intro member
          cases member with
          | head => exact same rfl
          | tail _ later => exact absent later
      rw [columnExpansion_compare source coefficients rest next _ _ leftNext rightNext]
      ring1

omit [DecidableEq K] in
/-- Expand every original column of a product in its finite index order. -/
theorem columnExpansion_all_mul {n : Nat} (left right : SquareMatrix K n) :
    columnExpansion left right (List.ofFn (fun index : Fin n => index)) (mul left right) =
      scalarDeterminant n (mul left right) := by
  apply columnExpansion_mul
  apply Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective
  intro first second equal
  exact equal

omit [DecidableEq K] in
/-- The determinant of an actual finite matrix product is the product of determinants.

The complete original-column expansions are compared against the identity
matrix. Colliding source choices vanish, and injective choices carry the same
computed swap sign in both expansions. -/
theorem scalarDeterminant_mul {n : Nat} (left right : SquareMatrix K n) :
    scalarDeterminant n (mul left right) = scalarDeterminant n left * scalarDeterminant n right := by
  let columns := List.ofFn (fun index : Fin n => index)
  have allPresent (column : Fin n) : column ∈ columns :=
    Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨column, rfl⟩
  have compared := columnExpansion_compare left right columns (fun index => index)
    (mul left right) (mul Multiplication.identity right)
    (fun column absent _ => (absent (allPresent column)).elim)
    (fun column absent _ => (absent (allPresent column)).elim)
  rw [columnExpansion_all_mul, columnExpansion_all_mul] at compared
  have identityMul : mul (Multiplication.identity : SquareMatrix K n) right = right := by
    exact Multiplication.unit_mul right
  rw [identityMul] at compared
  exact compared.trans (mul_comm _ _)

omit [DecidableEq K] in
/-- Expand any column of a matrix product in the original Laplace determinant.

Each summand keeps the product's other columns and substitutes an original
column of the left factor, weighted by the corresponding right-factor entry. -/
theorem column_mul {n : Nat} (left right : SquareMatrix K n) (column : Fin n) :
    let product := mul left right
    scalarDeterminant n product = sumFin (fun index : Fin n =>
      right index column * scalarDeterminant n
        (matrixOfFn fun row other => if other = column then left row index else product row other)) := by
  apply column_combination left (mul left right) column (fun index => right index column)
  intro row
  rw [Multiplication.mul_apply]
  apply sumFin_congr
  intro index
  exact mul_comm _ _

omit [DecidableEq K] in
/-- Expand the first column of an actual matrix product in the Laplace determinant.

Each summand keeps the original product's remaining columns and replaces its
first column by one original column of the left factor. Its coefficient is the
corresponding entry in the first column of the right factor. -/
theorem firstColumn_mul {n : Nat} (left right : SquareMatrix K (n + 1)) :
    let product := mul left right
    scalarDeterminant (n + 1) product = sumFin (fun index : Fin (n + 1) =>
      right index 0 * scalarDeterminant (n + 1)
        (matrixOfFn fun row column => if column = 0 then left row index else product row column)) := by
  let product := mul left right
  let replaced := fun index : Fin (n + 1) => matrixOfFn fun row column =>
    if column = 0 then left row index else product row column
  have first (index row : Fin (n + 1)) : replaced index row 0 = left row index := by
    dsimp only [replaced]
    rw [matrixOfFn_apply, ite_eq_left rfl]
  have minor (index row : Fin (n + 1)) :
      scalarDeterminant n (Minor.scalarFirstColumnMinor (replaced index) row) =
        scalarDeterminant n (Minor.scalarFirstColumnMinor product row) := by
    apply scalarDeterminant_congr
    intro minorRow column
    rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
    rw [matrixOfFn_apply, ite_eq_right (Fin.succ_ne_zero column)]
  change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * product row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor product row)) =
    sumFin (fun index : Fin (n + 1) => right index 0 * scalarDeterminant (n + 1) (replaced index))
  calc
    _ = sumFin (fun row : Fin (n + 1) => sumFin (fun index : Fin (n + 1) =>
        right index 0 * ((-1 : K) ^ (row : Nat) * left row index *
          scalarDeterminant n (Minor.scalarFirstColumnMinor product row)))) := by
      apply sumFin_congr
      intro row
      rw [show product row 0 = sumFin (fun index => left row index * right index 0) from
        Multiplication.mul_apply left right row 0]
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr
      intro index
      ring1
    _ = sumFin (fun index : Fin (n + 1) => sumFin (fun row : Fin (n + 1) =>
        right index 0 * ((-1 : K) ^ (row : Nat) * left row index *
          scalarDeterminant n (Minor.scalarFirstColumnMinor product row)))) := sumFin_swap _
    _ = sumFin (fun index : Fin (n + 1) => right index 0 *
        scalarDeterminant (n + 1) (replaced index)) := by
      apply sumFin_congr
      intro index
      rw [sumFin_mul_left]
      apply congrArg (fun value => right index 0 * value)
      change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * left row index *
          scalarDeterminant n (Minor.scalarFirstColumnMinor product row)) =
        sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * replaced index row 0 *
          scalarDeterminant n (Minor.scalarFirstColumnMinor (replaced index) row))
      apply sumFin_congr
      intro row
      rw [first index row, minor index row]

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace
