module

public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Row laws for the original first-column Laplace determinant

Deleting an original row preserves the bounded positions of the other rows.
This readback makes the defining Laplace recursion linear in one original
row. The coefficient family stays finite throughout.
-/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_swap
  sumFin_bijection sumFin_neg sumFin_ite_eq)
open Purelib.Data.Fin (skipIndex skipIndex_ne)
open Purelib.Data.Fin.Bijection.Transposition
open Purelib.LinearAlgebra renaming Matrix → Mat
open Purelib.LinearAlgebra.Matrix (matrix_ext matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Minor (scalarFirstColumnMinor)
open Purelib.LinearAlgebra.Matrix.Multiplication (vectorMatrix vectorMatrix_apply)

variable {K : Type*}

/-- Read the natural index after deleting one original slot. -/
private theorem skip_value {n : Nat} (removed : Fin (n + 1)) (row : Fin n) :
    (skipIndex removed row).val = if row.val < removed.val then row.val else row.val + 1 := by
  unfold skipIndex
  split <;> rfl

/-- The skip map keeps each retained position distinct. -/
private theorem skip_injective {n : Nat} (removed : Fin (n + 1)) (left right : Fin n)
    (same : skipIndex removed left = skipIndex removed right) : left = right := by
  have values := congrArg Fin.val same
  apply Fin.ext
  rewrite [skip_value removed left, skip_value removed right] at values
  split at values <;> split at values <;> omega0

/-- A row different from the removed row has an original retained preimage in the minor. -/
private theorem skip_preimage {n : Nat} (removed target : Fin (n + 1))
    (different : target ≠ removed) : ∃ row : Fin n, skipIndex removed row = target := by
  have removeBound := removed.isLt
  have targetBound := target.isLt
  by_cases before : target.val < removed.val
  · let row : Fin n := ⟨target.val, by omega0⟩
    refine ⟨row, Fin.ext ?_⟩
    have branch : row.val < removed.val := before
    unfold skipIndex
    rewrite [ite_eq_left branch]
    rfl
  · have unequal : target.val ≠ removed.val := fun equal => different (Fin.ext equal)
    let row : Fin n := ⟨target.val - 1, by omega0⟩
    refine ⟨row, Fin.ext ?_⟩
    have branch : ¬ row.val < removed.val := by
      change ¬ target.val - 1 < removed.val
      omega0
    unfold skipIndex
    rewrite [ite_eq_right branch]
    change (target.val - 1) + 1 = target.val
    omega0

/-- Replace one selected row and retain every other original entry. -/
private def replaceRow {n : Nat} (matrix : Mat K n) (position : Fin n) (entries : Fin n → K) : Mat K n :=
  matrixOfFn fun row column => if row = position then entries column else matrix row column

/-- Read the displayed replacement at exactly its selected row. -/
private theorem replaceRow_apply {n : Nat} (matrix : Mat K n) (position : Fin n) (entries : Fin n → K)
    (row column : Fin n) :
    replaceRow matrix position entries row column = if row = position then entries column else matrix row column :=
  matrixOfFn_apply _ _ _

/-- Read one minor entry at its original row and successor column. -/
private theorem minor_apply {n : Nat} (matrix : Mat K (n + 1)) (removed : Fin (n + 1)) (row column : Fin n) :
    scalarFirstColumnMinor matrix removed row column = matrix (skipIndex removed row) column.succ :=
  matrixOfFn_apply _ _ _

/-- Deleting the replacement row discards precisely that replacement. -/
private theorem minor_replace_self {n : Nat} (matrix : Mat K (n + 1)) (position : Fin (n + 1))
    (entries : Fin (n + 1) → K) :
    scalarFirstColumnMinor (replaceRow matrix position entries) position = scalarFirstColumnMinor matrix position := by
  apply matrix_ext
  intro row column
  rewrite [minor_apply, replaceRow_apply, ite_eq_right (skipIndex_ne position row), minor_apply]
  rfl

/-- A retained row replacement descends to its exact minor position. -/
private theorem minor_replace_away {n : Nat} (matrix : Mat K (n + 1)) (removed position : Fin (n + 1))
    (entries : Fin (n + 1) → K) (retained : Fin n) (same : skipIndex removed retained = position) :
    scalarFirstColumnMinor (replaceRow matrix position entries) removed =
      replaceRow (scalarFirstColumnMinor matrix removed) retained (fun column => entries column.succ) := by
  apply matrix_ext
  intro row column
  rewrite [minor_apply, replaceRow_apply, replaceRow_apply]
  by_cases selected : row = retained
  · rewrite [ite_eq_left selected, ite_eq_left ((congrArg (skipIndex removed) selected).trans same)]
    rfl
  · have original : skipIndex removed row ≠ position :=
      fun equal => selected (skip_injective removed row retained (equal.trans same.symm))
    rewrite [ite_eq_right selected, ite_eq_right original, minor_apply]
    rfl

/-- Swap two original rows with the existing finite transposition. -/
private def swapRows {n : Nat} (matrix : Mat K n) (left right : Fin n) : Mat K n :=
  matrixOfFn fun row column => matrix (swapIndices left right row) column

/-- Read the original matrix at its transposed row. -/
private theorem swapRows_apply {n : Nat} (matrix : Mat K n) (left right row column : Fin n) :
    swapRows matrix left right row column = matrix (swapIndices left right row) column :=
  matrixOfFn_apply _ _ _

/-- Deleting the lower of two adjacent positions and then swapping them deletes the upper position instead. -/
private theorem skip_swap_left {n : Nat} (left right : Fin (n + 1))
    (adjacent : right.val = left.val + 1) (row : Fin n) :
    swapIndices left right (skipIndex left row) = skipIndex right row := by
  by_cases before : row.val < left.val
  · have beforeRight : row.val < right.val := by omega0
    have notRight : skipIndex left row ≠ right := by
      intro equal
      have values := congrArg Fin.val equal
      rewrite [skip_value, ite_eq_left before] at values
      omega0
    rewrite [swapIndices_of_ne (skipIndex_ne left row) notRight]
    apply Fin.ext
    rewrite [skip_value left row, skip_value right row, ite_eq_left before, ite_eq_left beforeRight]
    rfl
  · by_cases centered : row.val = left.val
    · have atRight : skipIndex left row = right := by
        apply Fin.ext
        rewrite [skip_value, ite_eq_right before]
        exact (congrArg (· + 1) centered).trans adjacent.symm
      have beforeRight : row.val < right.val := by omega0
      rewrite [atRight, swapIndices_right left right]
      apply Fin.ext
      rewrite [skip_value, ite_eq_left beforeRight]
      exact centered.symm
    · have afterRight : ¬ row.val < right.val := by omega0
      have notRight : skipIndex left row ≠ right := by
        intro equal
        have values := congrArg Fin.val equal
        rewrite [skip_value, ite_eq_right before] at values
        omega0
      rewrite [swapIndices_of_ne (skipIndex_ne left row) notRight]
      apply Fin.ext
      rewrite [skip_value left row, skip_value right row, ite_eq_right before, ite_eq_right afterRight]
      rfl

/-- Deleting the upper of two adjacent positions and then swapping them deletes the lower position instead. -/
private theorem skip_swap_right {n : Nat} (left right : Fin (n + 1))
    (adjacent : right.val = left.val + 1) (row : Fin n) :
    swapIndices left right (skipIndex right row) = skipIndex left row := by
  have twice := congrArg (swapIndices left right) (skip_swap_left left right adjacent row)
  rewrite [swapIndices_involutive] at twice
  exact twice.symm

/-- Deleting a different row preserves adjacency of two retained adjacent rows. -/
private theorem skip_adjacent {n : Nat} (removed left right : Fin (n + 1))
    (adjacent : right.val = left.val + 1) (lower upper : Fin n)
    (lower_eq : skipIndex removed lower = left) (upper_eq : skipIndex removed upper = right) :
    upper.val = lower.val + 1 := by
  have first := congrArg Fin.val lower_eq
  have last := congrArg Fin.val upper_eq
  have lowerDistinct : left.val ≠ removed.val := fun equal =>
    skipIndex_ne removed lower (lower_eq.trans (Fin.ext equal))
  have upperDistinct : right.val ≠ removed.val := fun equal =>
    skipIndex_ne removed upper (upper_eq.trans (Fin.ext equal))
  rewrite [skip_value] at first last
  split at first <;> split at last <;> omega0

/-- Deleting a different row transports a transposition through the retained row preimages. -/
private theorem skip_swap {n : Nat} (removed left right : Fin (n + 1)) (lower upper row : Fin n)
    (lower_eq : skipIndex removed lower = left) (upper_eq : skipIndex removed upper = right) :
    swapIndices left right (skipIndex removed row) = skipIndex removed (swapIndices lower upper row) := by
  by_cases atLower : row = lower
  · rewrite [atLower, lower_eq, swapIndices_left, swapIndices_left, upper_eq]
    rfl
  · by_cases atUpper : row = upper
    · rewrite [atUpper, upper_eq, swapIndices_right left right, swapIndices_right lower upper, lower_eq]
      rfl
    · have notLeft : skipIndex removed row ≠ left := fun equal =>
        atLower (skip_injective removed row lower (equal.trans lower_eq.symm))
      have notRight : skipIndex removed row ≠ right := fun equal =>
        atUpper (skip_injective removed row upper (equal.trans upper_eq.symm))
      rewrite [swapIndices_of_ne notLeft notRight, swapIndices_of_ne atLower atUpper]
      rfl

variable [ExplicitField K]

/-- One original first-column summand, with its original sign and minor. -/
private def laplaceTerm {n : Nat} (matrix : Mat K (n + 1)) (row : Fin (n + 1)) : K :=
  (-1 : K) ^ row.val * matrix row 0 * scalarDeterminant n (scalarFirstColumnMinor matrix row)

/-- Read the original defining Laplace fold as an indexed finite sum. -/
private theorem determinant_succ_sum {n : Nat} (matrix : Mat K (n + 1)) :
    scalarDeterminant (n + 1) matrix = sumFin (laplaceTerm matrix) := rfl

/-- Replacing one row by a finite weighted row sum distributes the original determinant over that family.

The first-column term at the replaced row has the same minor. Every other
term descends through its retained row index in the minor. The empty family
is admitted and gives a zero replacement row.
-/
private theorem determinant_replace_sum {count : Nat} (weights : Fin count → K) :
    ∀ (n : Nat) (matrix : Mat K n) (position : Fin n) (family : Fin count → Fin n → K),
      scalarDeterminant n (replaceRow matrix position (fun column => sumFin (fun i => weights i * family i column))) =
        sumFin (fun i => weights i * scalarDeterminant n (replaceRow matrix position (family i)))
  | 0, _, position, _ => Fin.elim0 position
  | n + 1, matrix, position, family => by
      let combined := fun column => sumFin (fun i => weights i * family i column)
      have each (row : Fin (n + 1)) :
          laplaceTerm (replaceRow matrix position combined) row =
            sumFin (fun i => weights i * laplaceTerm (replaceRow matrix position (family i)) row) := by
        by_cases selected : row = position
        · subst row
          unfold laplaceTerm
          rewrite [minor_replace_self, replaceRow_apply, ite_eq_left rfl]
          unfold combined
          rewrite [← sumFin_mul_left, ← sumFin_mul_right]
          apply sumFin_congr
          intro index
          rewrite [minor_replace_self, replaceRow_apply, ite_eq_left rfl]
          ring1
        · obtain ⟨retained, same⟩ := skip_preimage row position (fun equal => selected equal.symm)
          unfold laplaceTerm
          rewrite [minor_replace_away matrix row position combined retained same, replaceRow_apply,
            ite_eq_right selected,
            determinant_replace_sum weights n (scalarFirstColumnMinor matrix row) retained
              (fun i column => family i column.succ), ← sumFin_mul_left]
          apply sumFin_congr
          intro index
          rewrite [minor_replace_away matrix row position (family index) retained same,
            replaceRow_apply, ite_eq_right selected]
          ring1
      calc
        _ = sumFin (fun row => sumFin (fun index => weights index *
            laplaceTerm (replaceRow matrix position (family index)) row)) :=
          (determinant_succ_sum _).trans (sumFin_congr each)
        _ = sumFin (fun index => sumFin (fun row => weights index *
            laplaceTerm (replaceRow matrix position (family index)) row)) := sumFin_swap _
        _ = _ := sumFin_congr (fun index =>
          (sumFin_mul_left _ _).trans
            (congrArg (fun value => weights index * value) (determinant_succ_sum _).symm))

/-- An adjacent row transposition negates the original first-column Laplace determinant.

The two exchanged summands have the same original minors and opposite
signs. Every other original minor retains an adjacent pair and uses the
same statement one dimension down.
-/
private theorem determinant_swap_adjacent :
    ∀ (n : Nat) (matrix : Mat K (n + 1)) (left right : Fin (n + 1)),
      right.val = left.val + 1 →
      scalarDeterminant (n + 1) (swapRows matrix left right) = -scalarDeterminant (n + 1) matrix
  | 0, _, left, right, adjacent => by
      have lower : 1 ≤ right.val := (Nat.succ_le_succ (Nat.zero_le left.val)).trans_eq adjacent.symm
      exact False.elim (Nat.not_lt_of_ge lower right.isLt)
  | n + 1, matrix, left, right, adjacent => by
      have each (removed : Fin (n + 2)) :
          laplaceTerm (swapRows matrix left right) removed = -laplaceTerm matrix (swapIndices left right removed) := by
        by_cases isLeft : removed = left
        · subst removed
          have minorEq : scalarFirstColumnMinor (swapRows matrix left right) left =
              scalarFirstColumnMinor matrix right := by
            apply matrix_ext
            intro row column
            rewrite [minor_apply, swapRows_apply, skip_swap_left left right adjacent, minor_apply]
            rfl
          unfold laplaceTerm
          rewrite [swapRows_apply, swapIndices_left, minorEq, adjacent, pow_succ]
          ring1
        · by_cases isRight : removed = right
          · subst removed
            have minorEq : scalarFirstColumnMinor (swapRows matrix left right) right =
                scalarFirstColumnMinor matrix left := by
              apply matrix_ext
              intro row column
              rewrite [minor_apply, swapRows_apply, skip_swap_right left right adjacent, minor_apply]
              rfl
            unfold laplaceTerm
            rewrite [swapRows_apply, swapIndices_right left right, minorEq, adjacent, pow_succ]
            ring1
          · obtain ⟨lower, lowerEq⟩ := skip_preimage removed left (fun equal => isLeft equal.symm)
            obtain ⟨upper, upperEq⟩ := skip_preimage removed right (fun equal => isRight equal.symm)
            have minorEq : scalarFirstColumnMinor (swapRows matrix left right) removed =
                swapRows (scalarFirstColumnMinor matrix removed) lower upper := by
              apply matrix_ext
              intro row column
              rewrite [minor_apply, swapRows_apply, swapRows_apply, minor_apply,
                skip_swap removed left right lower upper row lowerEq upperEq]
              rfl
            have retainedAdjacency := skip_adjacent removed left right adjacent lower upper lowerEq upperEq
            unfold laplaceTerm
            rewrite [swapRows_apply, swapIndices_of_ne isLeft isRight, minorEq,
              determinant_swap_adjacent n (scalarFirstColumnMinor matrix removed) lower upper retainedAdjacency]
            ring1
      calc
        _ = sumFin (fun row => -laplaceTerm matrix (swapIndices left right row)) :=
          (determinant_succ_sum _).trans (sumFin_congr each)
        _ = -sumFin (fun row => laplaceTerm matrix (swapIndices left right row)) := sumFin_neg _
        _ = -sumFin (laplaceTerm matrix) := congrArg Neg.neg
          (sumFin_bijection (transposition left right) (laplaceTerm matrix))
        _ = _ := congrArg Neg.neg (determinant_succ_sum matrix).symm

/-- Equal original rows make the determinant zero once their distance has been separated.

Moving the lower equal row one place toward the upper row reduces the
distance. An adjacent equal pair is fixed by its transposition, while the
Laplace determinant changes sign.
-/
private theorem determinant_eq_zero_of_rows_eq_ordered (twoNonzero : (2 : K) ≠ 0) :
    ∀ (gap n : Nat) (matrix : Mat K (n + 1)) (left right : Fin (n + 1)),
      right.val = left.val + 1 + gap →
      (∀ column, matrix left column = matrix right column) →
      scalarDeterminant (n + 1) matrix = 0
  | 0, n, matrix, left, right, distance, same => by
      have adjacent : right.val = left.val + 1 := by omega0
      have fixed : swapRows matrix left right = matrix := by
        apply matrix_ext
        intro row column
        by_cases atLeft : row = left
        · subst row
          rewrite [swapRows_apply, swapIndices_left]
          exact (same column).symm
        · by_cases atRight : row = right
          · subst row
            rewrite [swapRows_apply, swapIndices_right]
            exact same column
          · rewrite [swapRows_apply, swapIndices_of_ne atLeft atRight]
            rfl
      have changed := determinant_swap_adjacent n matrix left right adjacent
      rewrite [fixed] at changed
      apply ExplicitField.eq_of_mul_eq_mul_right twoNonzero
      calc
        _ = scalarDeterminant (n + 1) matrix + scalarDeterminant (n + 1) matrix := by ring1
        _ = scalarDeterminant (n + 1) matrix + -scalarDeterminant (n + 1) matrix :=
          congrArg (fun value => scalarDeterminant (n + 1) matrix + value) changed
        _ = _ := by ring1
  | gap + 1, n, matrix, left, right, distance, same => by
      have rightBound := right.isLt
      let middle : Fin (n + 1) := ⟨left.val + 1, by omega0⟩
      have rightNotLeft : right ≠ left := by
        intro equal
        have values := congrArg Fin.val equal
        omega0
      have rightNotMiddle : right ≠ middle := by
        intro equal
        have values := congrArg Fin.val equal
        change right.val = left.val + 1 at values
        omega0
      have nearer : right.val = middle.val + 1 + gap := by
        change right.val = left.val + 1 + 1 + gap
        omega0
      let moved := swapRows matrix left middle
      have stillSame (column : Fin (n + 1)) : moved middle column = moved right column := by
        unfold moved
        rewrite [swapRows_apply, swapIndices_right, swapRows_apply,
          swapIndices_of_ne rightNotLeft rightNotMiddle]
        exact same column
      have zero := determinant_eq_zero_of_rows_eq_ordered twoNonzero gap n moved middle right nearer stillSame
      have oppositeZero := (determinant_swap_adjacent n matrix left middle rfl).symm.trans zero
      calc
        _ = -(-scalarDeterminant (n + 1) matrix) := by ring1
        _ = _ := by rewrite [oppositeZero]; ring1

/-- A pair of distinct equal rows makes the original determinant zero. -/
private theorem determinant_eq_zero_of_rows_eq {n : Nat} (twoNonzero : (2 : K) ≠ 0)
    (matrix : Mat K (n + 1)) (left right : Fin (n + 1)) (distinct : left ≠ right)
    (same : ∀ column, matrix left column = matrix right column) : scalarDeterminant (n + 1) matrix = 0 := by
  by_cases ordered : left.val < right.val
  · let gap := right.val - (left.val + 1)
    have distance : right.val = left.val + 1 + gap := by unfold gap; omega0
    exact determinant_eq_zero_of_rows_eq_ordered twoNonzero gap n matrix left right distance same
  · have unequal : left.val ≠ right.val := fun equal => distinct (Fin.ext equal)
    let gap := left.val - (right.val + 1)
    have distance : left.val = right.val + 1 + gap := by unfold gap; omega0
    exact determinant_eq_zero_of_rows_eq_ordered twoNonzero gap n matrix right left distance
      (fun column => (same column).symm)

/-- Replacing one row by a weighted sum scales the determinant by that row's weight.

The row combination and the retained other rows belong to the supplied
updated matrix. The finite expansion discards each duplicated-row
contribution and retains the original determinant at the selected index.
-/
theorem determinant_rowCombination {n : Nat} (matrix updated : Mat K n) (twoNonzero : (2 : K) ≠ 0)
    (vector : Data.Vector K n) (selected : Fin n)
    (sameOther : ∀ row column, row ≠ selected → updated row column = matrix row column)
    (combined : ∀ column, updated selected column = vectorMatrix vector matrix column) :
    scalarDeterminant n updated = vector selected * scalarDeterminant n matrix := by
  cases n with
  | zero => exact Fin.elim0 selected
  | succ n =>
    let entries := fun column => sumFin (fun row => vector row * matrix row column)
    have updated_eq : updated = replaceRow matrix selected entries := by
      apply matrix_ext
      intro row column
      rewrite [replaceRow_apply]
      by_cases same : row = selected
      · subst row
        rewrite [ite_eq_left rfl, combined, vectorMatrix_apply]
        rfl
      · rewrite [ite_eq_right same]
        exact sameOther row column same
    have expansion := determinant_replace_sum (fun row => vector row) (n + 1) matrix selected (fun row => matrix row)
    have isolated :
        sumFin (fun row => vector row * scalarDeterminant (n + 1) (replaceRow matrix selected (matrix row))) =
          vector selected * scalarDeterminant (n + 1) matrix := by
      calc
        _ = sumFin (fun row => if row = selected then vector row * scalarDeterminant (n + 1) matrix else 0) := by
          apply sumFin_congr
          intro row
          by_cases same : row = selected
          · subst row
            have unchanged : replaceRow matrix selected (matrix selected) = matrix := by
              apply matrix_ext
              intro row column
              rewrite [replaceRow_apply]
              by_cases atSelected : row = selected
              · rewrite [ite_eq_left atSelected, atSelected]
                rfl
              · rewrite [ite_eq_right atSelected]
                rfl
            rewrite [unchanged, ite_eq_left rfl]
            rfl
          · let candidate := replaceRow matrix selected (matrix row)
            have equalRows (column : Fin (n + 1)) : candidate selected column = candidate row column := by
              unfold candidate
              rewrite [replaceRow_apply, replaceRow_apply, ite_eq_left rfl, ite_eq_right same]
              rfl
            have removed := determinant_eq_zero_of_rows_eq twoNonzero candidate selected row
              (fun equal => same equal.symm) equalRows
            change vector row * scalarDeterminant (n + 1) candidate = _
            rewrite [removed, ite_eq_right same, mul_zero]
            rfl
        _ = _ := sumFin_ite_eq selected _
    exact (congrArg (scalarDeterminant (n + 1)) updated_eq).trans (expansion.trans isolated)

/-- A nonzero coordinate of a left kernel vector forces the original Laplace determinant to vanish.

Replacing that coordinate's row by the original weighted sum gives the
zero row. The determinant of that replacement is the original determinant
scaled by the selected nonzero weight.
-/
theorem determinant_eq_zero_of_leftKernel {n : Nat} (matrix : Mat K n) (twoNonzero : (2 : K) ≠ 0)
    (vector : Data.Vector K n) (kernel : ∀ column, vectorMatrix vector matrix column = 0)
    (selected : Fin n) (nonzero : vector selected ≠ 0) : scalarDeterminant n matrix = 0 := by
  let updated := replaceRow matrix selected (fun _ => 0)
  have scaled := determinant_rowCombination matrix updated twoNonzero vector selected
    (fun row column different => by
      unfold updated
      rewrite [replaceRow_apply, ite_eq_right different]
      rfl)
    (fun column => by
      unfold updated
      rewrite [replaceRow_apply, ite_eq_left rfl]
      exact (kernel column).symm)
  have zero : scalarDeterminant n updated = 0 :=
    determinant_replace_sum (fun _ : Fin 0 => (0 : K)) n matrix selected (fun _ _ => 0)
  apply ExplicitField.eq_of_mul_eq_mul_right nonzero
  exact (mul_comm _ _).trans (scaled.symm.trans (zero.trans (zero_mul _).symm))

/-- A nonzero original Laplace determinant makes every coordinate of a displayed left kernel zero. -/
theorem leftKernel_zero_of_determinant_ne_zero [DecidableEq K] {n : Nat} (matrix : Mat K n) (twoNonzero : (2 : K) ≠ 0)
    (determinantNonzero : scalarDeterminant n matrix ≠ 0)
    (vector : Data.Vector K n) (kernel : ∀ column, vectorMatrix vector matrix column = 0)
    (row : Fin n) : vector row = 0 := by
  by_cases zero : vector row = 0
  · exact zero
  · exact (determinantNonzero (determinant_eq_zero_of_leftKernel matrix twoNonzero vector kernel row zero)).elim

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
