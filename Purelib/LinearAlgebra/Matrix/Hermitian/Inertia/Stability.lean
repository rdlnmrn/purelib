module
import Purelib.Algebra.Ring.Multiplication
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm

import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Inverse
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
public import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Blocks.Multiplication
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! Block-diagonal, scaling, Schur-congruence and perturbation stability laws for Hermitian inertia. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Rat.Fraction.Cast.Order (natCast_le_direct)
open Gaussian.Basic (Canonical conj)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero sumFin_neg sumFin_add sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (mul matrixVector matrixVector_apply scaleIdentity scaleIdentity_apply)
open Inverse.Scaled.Basic (ScaledInverse)
open Data.Fin (addCases addCases_split addCases_left addCases_right)

private theorem natCast_nonneg (n : Nat) : (0 : Rational) ≤ (n : Rational) :=
  natCast_le_direct (Nat.zero_le n)

namespace SignCounts

/-- Componentwise sum of two finite inertia count triples. -/
@[expose] def add (left right : SignCounts) : SignCounts :=
  ⟨left.positive + right.positive, left.negative + right.negative, left.zero + right.zero⟩

private theorem ofFamily_cast {k l : Nat} (eq : k = l) (f : Fin k → Rational) (g : Fin l → Rational)
    (same : ∀ i : Fin k, f i = g (Fin.cast eq i)) : ofFamily f = ofFamily g := by
  subst eq
  exact ofFamily_congr f g same

/-- Splitting a finite family across a block boundary adds the two sign count triples. -/
theorem ofFamily_addCases {m n : Nat} (left : Fin m → Rational) (right : Fin n → Rational) :
    ofFamily (fun index : Fin (m + n) => addCases left right index) =
      add (ofFamily left) (ofFamily right) := by
  induction m with
  | zero =>
      have equal : ofFamily (fun index : Fin (0 + n) => addCases left right index) = ofFamily right := by
        apply ofFamily_cast (Nat.zero_add n)
        intro index
        rcases addCases_split index with ⟨a, _⟩ | ⟨b, rfl⟩
        · exact Fin.elim0 a
        · rw [addCases_right]
          have castEq : Fin.cast (Nat.zero_add n) (Fin.natAdd 0 b) = b := by
            apply Fin.ext
            change 0 + b.val = b.val
            omega0
          rw [castEq]
      change ofFamily (fun index : Fin (0 + n) => addCases left right index) =
        ⟨0 + (ofFamily right).positive, 0 + (ofFamily right).negative, 0 + (ofFamily right).zero⟩
      rw [equal, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  | succ m ih =>
      let headVal := left 0
      let tailFn : Fin (m + n) → Rational :=
        fun index => addCases (fun i => left i.succ) right index
      let g : Fin ((m + n) + 1) → Rational := fun index =>
        Fin.cases headVal tailFn index
      have castEq : ofFamily (fun index : Fin (m + 1 + n) => addCases left right index) =
          ofFamily g := by
        apply ofFamily_cast (Nat.succ_add m n)
        intro i
        rcases addCases_split i with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · rw [addCases_left]
          refine Fin.cases_induction ?_ (fun a' => ?_) a
          · have zeroCast : Fin.cast (Nat.succ_add m n) (Fin.castAdd n (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) =
                (0 : Fin ((m + n) + 1)) := by
              apply Fin.ext; rfl
            rw [zeroCast]
            rfl
          · have succCast : Fin.cast (Nat.succ_add m n) (Fin.castAdd n a'.succ) =
                (Fin.castAdd n a').succ := by
              apply Fin.ext; rfl
            rw [succCast]
            change left a'.succ = addCases (fun i => left i.succ) right (Fin.castAdd n a')
            exact (addCases_left (fun i => left i.succ) right a').symm
        · rw [addCases_right]
          have natCast : Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) b) =
              (Fin.natAdd m b).succ := by
            apply Fin.ext
            change (m + 1) + b.val = (m + b.val) + 1
            omega0
          rw [natCast]
          change right b = addCases (fun i => left i.succ) right (Fin.natAdd m b)
          exact (addCases_right (fun i => left i.succ) right b).symm
      have gStep : ofFamily g =
          let tail := ofFamily tailFn
          if headVal < 0 then ⟨tail.positive, tail.negative + 1, tail.zero⟩
          else if 0 < headVal then ⟨tail.positive + 1, tail.negative, tail.zero⟩
          else ⟨tail.positive, tail.negative, tail.zero + 1⟩ := by
        rfl
      rw [castEq, gStep, ih (fun i => left i.succ)]
      let leftTail := ofFamily (fun i : Fin m => left i.succ)
      let rightCounts := ofFamily right
      change (if headVal < 0 then
          ⟨(add leftTail rightCounts).positive, (add leftTail rightCounts).negative + 1,
            (add leftTail rightCounts).zero⟩
        else if 0 < headVal then
          ⟨(add leftTail rightCounts).positive + 1, (add leftTail rightCounts).negative,
            (add leftTail rightCounts).zero⟩
        else
          ⟨(add leftTail rightCounts).positive, (add leftTail rightCounts).negative,
            (add leftTail rightCounts).zero + 1⟩ : SignCounts) =
        add (if headVal < 0 then ⟨leftTail.positive, leftTail.negative + 1, leftTail.zero⟩
          else if 0 < headVal then ⟨leftTail.positive + 1, leftTail.negative, leftTail.zero⟩
          else ⟨leftTail.positive, leftTail.negative, leftTail.zero + 1⟩) rightCounts
      by_cases neg0 : headVal < 0
      · rw [ite_eq_left neg0, ite_eq_left neg0]
        unfold add
        dsimp only
        have h : leftTail.negative + rightCounts.negative + 1 =
            leftTail.negative + 1 + rightCounts.negative := by omega0
        rw [h]
      · rw [ite_eq_right neg0, ite_eq_right neg0]
        by_cases pos0 : 0 < headVal
        · rw [ite_eq_left pos0, ite_eq_left pos0]
          unfold add
          dsimp only
          have h : leftTail.positive + rightCounts.positive + 1 =
              leftTail.positive + 1 + rightCounts.positive := by omega0
          rw [h]
        · rw [ite_eq_right pos0, ite_eq_right pos0]
          unfold add
          dsimp only
          have h : leftTail.zero + rightCounts.zero + 1 =
              leftTail.zero + 1 + rightCounts.zero := by omega0
          rw [h]

/-- Scaling a real family by a positive rational preserves all three sign counts. -/
theorem ofFamily_scale_pos {n : Nat} {c : Rational} (positive : 0 < c) (values : Fin n → Rational) :
    ofFamily (fun index => c * values index) = ofFamily values := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let tail := ofFamily (fun index : Fin n => values index.succ)
      let scaledTail := ofFamily (fun index : Fin n => c * values index.succ)
      have tailEq : scaledTail = tail := ih (fun index => values index.succ)
      change (if c * values 0 < 0 then ⟨scaledTail.positive, scaledTail.negative + 1, scaledTail.zero⟩
        else if 0 < c * values 0 then ⟨scaledTail.positive + 1, scaledTail.negative, scaledTail.zero⟩
        else ⟨scaledTail.positive, scaledTail.negative, scaledTail.zero + 1⟩ : SignCounts) =
        (if values 0 < 0 then ⟨tail.positive, tail.negative + 1, tail.zero⟩
        else if 0 < values 0 then ⟨tail.positive + 1, tail.negative, tail.zero⟩
        else ⟨tail.positive, tail.negative, tail.zero + 1⟩ : SignCounts)
      rw [tailEq]
      by_cases neg0 : values 0 < 0
      · have prodNeg : c * values 0 < 0 := by
          have scaled := mul_lt_mul_of_pos_left_direct positive neg0
          rw [mul_zero] at scaled
          exact scaled
        rw [ite_eq_left prodNeg, ite_eq_left neg0]
      · have notProdNeg : ¬ c * values 0 < 0 := by
          intro h
          apply neg0
          have scaled := mul_lt_mul_of_pos_left_direct (inv_pos_direct positive) h
          rw [mul_zero, ← mul_assoc, Rat.Fraction.Field.inv_mul_cancel c positive.ne.symm, one_mul] at scaled
          exact scaled
        rw [ite_eq_right notProdNeg, ite_eq_right neg0]
        by_cases pos0 : 0 < values 0
        · have prodPos : 0 < c * values 0 := mul_pos_direct positive pos0
          rw [ite_eq_left prodPos, ite_eq_left pos0]
        · have notProdPos : ¬ 0 < c * values 0 := by
            intro h
            apply pos0
            have scaled := mul_lt_mul_of_pos_left_direct (inv_pos_direct positive) h
            rw [mul_zero, ← mul_assoc, Rat.Fraction.Field.inv_mul_cancel c positive.ne.symm, one_mul] at scaled
            exact scaled
          rw [ite_eq_right notProdPos, ite_eq_right pos0]

/-- Scaling a real family by a negative rational swaps positive and negative counts and fixes zero count. -/
theorem ofFamily_scale_neg {n : Nat} {c : Rational} (negative : c < 0) (values : Fin n → Rational) :
    ofFamily (fun index => c * values index) =
      ⟨(ofFamily values).negative, (ofFamily values).positive, (ofFamily values).zero⟩ := by
  have negPos : 0 < -c := (negative_iff_neg_positive c).mp negative
  have step1 : ofFamily (fun index => c * values index) =
      ofFamily (fun index => (-c) * (-values index)) :=
    ofFamily_congr _ _ (fun index => by ring1)
  rw [step1, ofFamily_scale_pos negPos]
  have posEq : (ofFamily (fun index => -values index)).positive = (ofFamily values).negative :=
    positive_neg_eq_negative values
  have negEq : (ofFamily (fun index => -values index)).negative = (ofFamily values).positive := by
    have rev := positive_neg_eq_negative (fun index => -values index)
    have dbl : ofFamily (fun index => -(-values index)) = ofFamily values :=
      ofFamily_congr _ _ (fun index => neg_neg _)
    rw [dbl] at rev
    exact rev.symm
  have tot1 := ofFamily_total (fun index => -values index)
  have tot2 := ofFamily_total values
  have zeroEq : (ofFamily (fun index => -values index)).zero = (ofFamily values).zero := by
    rw [posEq, negEq] at tot1
    omega0
  cases h : ofFamily (fun index => -values index) with
  | mk p r z =>
      rw [h] at posEq negEq zeroEq
      dsimp only at posEq negEq zeroEq
      rw [posEq, negEq, zeroEq]

end SignCounts

/-- Rectangular conjugate-transpose (adjoint) of a Gaussian matrix block. -/
@[expose] def rectangularAdjoint {m n : Nat} (matrix : Rectangular Canonical m n) : Rectangular Canonical n m :=
  Rectangular.ofFn fun row column => conj (matrix column row)

/-- Reading a rectangular adjoint entry conjugates the transposed entry. -/
theorem rectangularAdjoint_apply {m n : Nat} (matrix : Rectangular Canonical m n)
    (row : Fin n) (column : Fin m) :
    rectangularAdjoint matrix row column = conj (matrix column row) :=
  Rectangular.ofFn_apply _ _ _

/-- The adjoint of a block matrix swaps and takes adjoints of all four blocks. -/
theorem adjoint_block {m n : Nat}
    (aa : SquareMatrix Canonical m) (ab : Rectangular Canonical m n)
    (ba : Rectangular Canonical n m) (bb : SquareMatrix Canonical n) :
    adjoint (Blocks.block aa ab ba bb) =
      Blocks.block (adjoint aa) (rectangularAdjoint ba) (rectangularAdjoint ab) (adjoint bb) := by
  apply Rectangular.ext
  intro row column
  rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
    rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
  · rw [adjoint_apply, Blocks.block_ll, Blocks.block_ll, adjoint_apply]
  · rw [adjoint_apply, Blocks.block_rl, Blocks.block_lr, rectangularAdjoint_apply]
  · rw [adjoint_apply, Blocks.block_lr, Blocks.block_rl, rectangularAdjoint_apply]
  · rw [adjoint_apply, Blocks.block_rr, Blocks.block_rr, adjoint_apply]

/-- The rectangular adjoint of a product reverses the factors. -/
theorem rectangularAdjoint_mul {r s t : Nat}
    (left : Rectangular Canonical r s) (right : Rectangular Canonical s t) :
    rectangularAdjoint (Rectangular.mul left right) =
      Rectangular.mul (rectangularAdjoint right) (rectangularAdjoint left) := by
  apply Rectangular.ext
  intro row column
  rw [rectangularAdjoint_apply, Rectangular.mul_at, Rectangular.mul_at,
    Purelib.Algebra.FiniteSum.Gaussian.conj_sumFin]
  apply sumFin_congr
  intro index
  rw [Gaussian.Basic.conj_mul, rectangularAdjoint_apply, rectangularAdjoint_apply, _root_.mul_comm]

open Rectangular renaming mul_zeros → rect_mul_zero, zeros_mul → rect_zero_mul

/-- The adjoint of a zero rectangular block is zero with the dimensions exchanged. -/
theorem rectangularAdjoint_zero {r s : Nat} :
    rectangularAdjoint (Rectangular.ofFn fun _ _ => 0 : Rectangular Canonical r s) =
      Rectangular.ofFn fun _ _ => 0 := by
  apply Rectangular.ext
  intro i j
  rw [rectangularAdjoint_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]

private theorem castAdd_ne_natAdd {m n : Nat} (row : Fin m) (column : Fin n) :
    Fin.castAdd n row ≠ Fin.natAdd m column := by
  intro eq
  have hv := congrArg Fin.val eq
  change row.val = m + column.val at hv
  have hlt := row.isLt
  omega0

private theorem natAdd_ne_castAdd {m n : Nat} (row : Fin n) (column : Fin m) :
    Fin.natAdd m row ≠ Fin.castAdd n column :=
  Ne.symm (castAdd_ne_natAdd column row)

private theorem castAdd_ne_of_ne {m n : Nat} {row column : Fin m} (h : row ≠ column) :
    Fin.castAdd n row ≠ Fin.castAdd n column :=
  fun eq => h (Fin.ext (show row.val = column.val from congrArg (fun x : Fin (m + n) => x.val) eq))

/-- Multiplication of two block-diagonal matrices respects the two original summands. -/
theorem mul_blockDiagonal {m n : Nat} (a c : SquareMatrix Canonical m) (b d : SquareMatrix Canonical n) :
    let z : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0
    let w : Rectangular Canonical n m := Rectangular.ofFn fun _ _ => 0
    mul (Blocks.block a z w b) (Blocks.block c z w d) = Blocks.block (mul a c) z w (mul b d) := by
  intro z w
  rw [Blocks.block_mul]
  apply Rectangular.ext
  intro i j
  rcases addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [Blocks.block_ll, Blocks.block_ll, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
    rfl
  · rw [Blocks.block_lr, Blocks.block_lr, Rectangular.ofFn_apply, rect_zero_mul, rect_mul_zero]
    dsimp only [z]
    rw [Rectangular.ofFn_apply, add_zero]
  · rw [Blocks.block_rl, Blocks.block_rl, Rectangular.ofFn_apply, rect_zero_mul, rect_mul_zero]
    dsimp only [w]
    rw [Rectangular.ofFn_apply, add_zero]
  · rw [Blocks.block_rr, Blocks.block_rr, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, zero_add]
    rfl

/-- Taking an adjoint leaves the two zero off-diagonal rectangles in place. -/
theorem adjoint_blockDiagonal {m n : Nat} (a : SquareMatrix Canonical m) (b : SquareMatrix Canonical n) :
    let z : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0
    let w : Rectangular Canonical n m := Rectangular.ofFn fun _ _ => 0
    adjoint (Blocks.block a z w b) = Blocks.block (adjoint a) z w (adjoint b) := by
  intro z w
  rw [adjoint_block, rectangularAdjoint_zero, rectangularAdjoint_zero]

private theorem natAdd_ne_of_ne {m n : Nat} {row column : Fin n} (h : row ≠ column) :
    Fin.natAdd m row ≠ Fin.natAdd m column :=
  fun eq => h (Fin.ext (by
    have hv := congrArg Fin.val eq
    change m + row.val = m + column.val at hv
    omega0))

/-- Assemble two diagonalizations into a diagonalization of their block-diagonal sum. -/
def Diagonalization.blockDiagonal {m n : Nat}
    {left : SquareMatrix Canonical m} {right : SquareMatrix Canonical n}
    (hLeft : IsHermitian left) (hRight : IsHermitian right)
    (leftDiag : Diagonalization left) (rightDiag : Diagonalization right) :
    Diagonalization (Blocks.block left (Rectangular.ofFn fun _ _ => 0)
      (Rectangular.ofFn fun _ _ => 0) right) := by
  let zeroMN : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0
  let zeroNM : Rectangular Canonical n m := Rectangular.ofFn fun _ _ => 0
  let full := Blocks.block left zeroMN zeroNM right
  have fullHermitian : IsHermitian full := by
    apply (isHermitian_iff_adjoint full).mpr
    rw [adjoint_block, (isHermitian_iff_adjoint left).mp hLeft,
      (isHermitian_iff_adjoint right).mp hRight, rectangularAdjoint_zero, rectangularAdjoint_zero]
  let basis := Blocks.block leftDiag.basis zeroMN zeroNM rightDiag.basis
  let invBasis := Blocks.block leftDiag.basisInverse.inverse zeroMN zeroNM rightDiag.basisInverse.inverse
  have leftId : mul invBasis basis = scaleIdentity 1 := by
    rw [Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      have idL := congrArg (fun M : SquareMatrix Canonical m => M row column)
        (leftDiag.basisInverse.left_identity.trans (by rw [leftDiag.basisInverse_scalar]))
      change mul leftDiag.basisInverse.inverse leftDiag.basis row column = _
      rw [idL, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : row = column
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (castAdd_ne_of_ne h)]
    · rw [Blocks.block_lr, Rectangular.ofFn_apply, rect_mul_zero, rect_zero_mul,
        Rectangular.ofFn_apply, add_zero, scaleIdentity_apply, ite_eq_right (castAdd_ne_natAdd row column)]
    · rw [Blocks.block_rl, Rectangular.ofFn_apply, rect_zero_mul, rect_mul_zero,
        Rectangular.ofFn_apply, add_zero, scaleIdentity_apply, ite_eq_right (natAdd_ne_castAdd row column)]
    · rw [Blocks.block_rr, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, zero_add]
      have idR := congrArg (fun M : SquareMatrix Canonical n => M row column)
        (rightDiag.basisInverse.left_identity.trans (by rw [rightDiag.basisInverse_scalar]))
      change mul rightDiag.basisInverse.inverse rightDiag.basis row column = _
      rw [idR, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : row = column
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (natAdd_ne_of_ne h)]
  have rightId : mul basis invBasis = scaleIdentity 1 := by
    rw [Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      have idL := congrArg (fun M : SquareMatrix Canonical m => M row column)
        (leftDiag.basisInverse.right_identity.trans (by rw [leftDiag.basisInverse_scalar]))
      change mul leftDiag.basis leftDiag.basisInverse.inverse row column = _
      rw [idL, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : row = column
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (castAdd_ne_of_ne h)]
    · rw [Blocks.block_lr, Rectangular.ofFn_apply, rect_mul_zero, rect_zero_mul,
        Rectangular.ofFn_apply, add_zero, scaleIdentity_apply, ite_eq_right (castAdd_ne_natAdd row column)]
    · rw [Blocks.block_rl, Rectangular.ofFn_apply, rect_zero_mul, rect_mul_zero,
        Rectangular.ofFn_apply, add_zero, scaleIdentity_apply, ite_eq_right (natAdd_ne_castAdd row column)]
    · rw [Blocks.block_rr, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, zero_add]
      have idR := congrArg (fun M : SquareMatrix Canonical n => M row column)
        (rightDiag.basisInverse.right_identity.trans (by rw [rightDiag.basisInverse_scalar]))
      change mul rightDiag.basis rightDiag.basisInverse.inverse row column = _
      rw [idR, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : row = column
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (natAdd_ne_of_ne h)]
  let diagMat := Blocks.block leftDiag.diagonal zeroMN zeroNM rightDiag.diagonal
  have diagValid : IsDiagonal diagMat := by
    intro row column different
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll]
      exact leftDiag.diagonal_valid row column (fun eq => different (congrArg (Fin.castAdd n) eq))
    · rw [Blocks.block_lr, Rectangular.ofFn_apply]
    · rw [Blocks.block_rl, Rectangular.ofFn_apply]
    · rw [Blocks.block_rr]
      exact rightDiag.diagonal_valid row column (fun eq => different (congrArg (Fin.natAdd m) eq))
  have cong : mul (mul (adjoint basis) full) basis = diagMat := by
    rw [adjoint_block, rectangularAdjoint_zero, rectangularAdjoint_zero, Blocks.block_mul, Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Blocks.block_ll, Rectangular.ofFn_apply]
      have h1 : Rectangular.ofFn (fun i j =>
          Rectangular.mul (adjoint leftDiag.basis) left i j +
            Rectangular.mul zeroMN zeroNM i j) = mul (adjoint leftDiag.basis) left := by
        apply Rectangular.ext; intro i j
        rw [Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, add_zero]; rfl
      have h2 : Rectangular.ofFn (fun i j =>
          Rectangular.mul (adjoint leftDiag.basis) zeroMN i j +
            Rectangular.mul zeroMN right i j) = zeroMN := by
        apply Rectangular.ext; intro i j
        rw [Rectangular.ofFn_apply, rect_mul_zero, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      rw [h1, h2, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      exact congrArg (fun M : SquareMatrix Canonical m => M row column) leftDiag.congruence
    · rw [Blocks.block_lr, Blocks.block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      have h2 : Rectangular.ofFn (fun i j =>
          Rectangular.mul (adjoint leftDiag.basis) zeroMN i j +
            Rectangular.mul zeroMN right i j) = zeroMN := by
        apply Rectangular.ext; intro i j
        rw [Rectangular.ofFn_apply, rect_mul_zero, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      rw [h2, rect_mul_zero, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
    · rw [Blocks.block_rl, Blocks.block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      have h3 : Rectangular.ofFn (fun i j =>
          Rectangular.mul zeroNM left i j +
            Rectangular.mul (adjoint rightDiag.basis) zeroNM i j) = zeroNM := by
        apply Rectangular.ext; intro i j
        rw [Rectangular.ofFn_apply, rect_zero_mul, rect_mul_zero, Rectangular.ofFn_apply, add_zero]
      rw [h3, rect_zero_mul, rect_mul_zero, Rectangular.ofFn_apply, add_zero]
    · rw [Blocks.block_rr, Blocks.block_rr, Rectangular.ofFn_apply]
      have h3 : Rectangular.ofFn (fun i j =>
          Rectangular.mul zeroNM left i j +
            Rectangular.mul (adjoint rightDiag.basis) zeroNM i j) = zeroNM := by
        apply Rectangular.ext; intro i j
        rw [Rectangular.ofFn_apply, rect_zero_mul, rect_mul_zero, Rectangular.ofFn_apply, add_zero]
      have h4 : Rectangular.ofFn (fun i j =>
          Rectangular.mul zeroNM zeroMN i j +
            Rectangular.mul (adjoint rightDiag.basis) right i j) = mul (adjoint rightDiag.basis) right := by
        apply Rectangular.ext; intro i j
        rw [Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, zero_add]; rfl
      rw [h3, h4, rect_zero_mul, Rectangular.ofFn_apply, zero_add]
      exact congrArg (fun M : SquareMatrix Canonical n => M row column) rightDiag.congruence
  exact
    { history := (Diagonalization.build full fullHermitian).history
      basis := basis
      basisInverse := ⟨1, invBasis, leftId, rightId⟩
      basisInverse_scalar := rfl
      diagonal := diagMat
      diagonal_valid := diagValid
      congruence := cong }

/-- The inertia of a block-diagonal Hermitian matrix is the componentwise sum of its block inertias. -/
theorem Diagonalization.signCounts_blockDiagonal {m n : Nat}
    {left : SquareMatrix Canonical m} {right : SquareMatrix Canonical n}
    (hLeft : IsHermitian left) (hRight : IsHermitian right)
    (leftDiag : Diagonalization left) (rightDiag : Diagonalization right)
    (fullDiag : Diagonalization (Blocks.block left (Rectangular.ofFn fun _ _ => 0)
      (Rectangular.ofFn fun _ _ => 0) right)) :
    fullDiag.signCounts = SignCounts.add leftDiag.signCounts rightDiag.signCounts := by
  let zeroMN : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0
  let zeroNM : Rectangular Canonical n m := Rectangular.ofFn fun _ _ => 0
  let full := Blocks.block left zeroMN zeroNM right
  have fullHermitian : IsHermitian full := by
    apply (isHermitian_iff_adjoint full).mpr
    rw [adjoint_block, (isHermitian_iff_adjoint left).mp hLeft,
      (isHermitian_iff_adjoint right).mp hRight, rectangularAdjoint_zero, rectangularAdjoint_zero]
  let assembled := Diagonalization.blockDiagonal hLeft hRight leftDiag rightDiag
  rw [Diagonalization.signCounts_eq fullHermitian fullDiag assembled]
  unfold Diagonalization.signCounts
  have diagEq : SignCounts.ofFamily (fun index : Fin (m + n) => (assembled.diagonal index index).re) =
      SignCounts.ofFamily (fun index : Fin (m + n) =>
        addCases (fun i => (leftDiag.diagonal i i).re) (fun j => (rightDiag.diagonal j j).re) index) := by
    apply SignCounts.ofFamily_congr
    intro index
    rcases addCases_split index with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · change (Blocks.block leftDiag.diagonal zeroMN zeroNM rightDiag.diagonal
        (Fin.castAdd n i) (Fin.castAdd n i)).re =
        addCases (fun i => (leftDiag.diagonal i i).re) (fun j => (rightDiag.diagonal j j).re) (Fin.castAdd n i)
      rw [Blocks.block_ll, addCases_left]
    · change (Blocks.block leftDiag.diagonal zeroMN zeroNM rightDiag.diagonal
        (Fin.natAdd m j) (Fin.natAdd m j)).re =
        addCases (fun i => (leftDiag.diagonal i i).re) (fun j => (rightDiag.diagonal j j).re) (Fin.natAdd m j)
      rw [Blocks.block_rr, addCases_right]
  rw [diagEq, SignCounts.ofFamily_addCases]

/-- Scaling a Hermitian matrix by a real scalar preserves its Hermitian symmetry. -/
theorem isHermitian_scale_real {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (factor : Rational) :
    IsHermitian (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) matrix) := by
  intro row column
  rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
    Gaussian.Basic.conj_mul, hermitian row column]
  have conjFactor : conj (⟨factor, 0⟩ : Canonical) = ⟨factor, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  rw [conjFactor]

/-- Scaling a Hermitian matrix by a positive rational preserves its inertia. -/
theorem Diagonalization.signCounts_scale_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) {factor : Rational} (positive : 0 < factor)
    (source : Diagonalization matrix)
    (scaled : Diagonalization (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) matrix)) :
    scaled.signCounts = source.signCounts := by
  let scaledHerm := isHermitian_scale_real hermitian factor
  let scaledDiag : Diagonalization (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) matrix) :=
    { history := scaled.history
      basis := source.basis
      basisInverse := source.basisInverse
      basisInverse_scalar := source.basisInverse_scalar
      diagonal := SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) source.diagonal
      diagonal_valid := fun row column diff => by
        rw [SquareMatrix.Arithmetic.scale_apply, source.diagonal_valid row column diff, mul_zero]
      congruence := by
        rw [SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.scale_mul, source.congruence] }
  rw [Diagonalization.signCounts_eq scaledHerm scaled scaledDiag]
  unfold Diagonalization.signCounts
  have diagEq : SignCounts.ofFamily (fun index => (scaledDiag.diagonal index index).re) =
      SignCounts.ofFamily (fun index => factor * (source.diagonal index index).re) := by
    apply SignCounts.ofFamily_congr
    intro index
    change (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) source.diagonal index index).re = _
    rw [SquareMatrix.Arithmetic.scale_apply, Gaussian.Basic.mul_re, zero_mul,
      Purelib.Algebra.Ring.Normalization.sub_zero]
  rw [diagEq, SignCounts.ofFamily_scale_pos positive]

/-- Scaling a Hermitian matrix by a negative rational swaps its positive and negative inertia. -/
theorem Diagonalization.signCounts_scale_neg {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) {factor : Rational} (negative : factor < 0)
    (source : Diagonalization matrix)
    (scaled : Diagonalization (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) matrix)) :
    scaled.signCounts = ⟨source.signCounts.negative, source.signCounts.positive, source.signCounts.zero⟩ := by
  let scaledHerm := isHermitian_scale_real hermitian factor
  let scaledDiag : Diagonalization (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) matrix) :=
    { history := scaled.history
      basis := source.basis
      basisInverse := source.basisInverse
      basisInverse_scalar := source.basisInverse_scalar
      diagonal := SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) source.diagonal
      diagonal_valid := fun row column diff => by
        rw [SquareMatrix.Arithmetic.scale_apply, source.diagonal_valid row column diff, mul_zero]
      congruence := by
        rw [SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.scale_mul, source.congruence] }
  rw [Diagonalization.signCounts_eq scaledHerm scaled scaledDiag]
  unfold Diagonalization.signCounts
  have diagEq : SignCounts.ofFamily (fun index => (scaledDiag.diagonal index index).re) =
      SignCounts.ofFamily (fun index => factor * (source.diagonal index index).re) := by
    apply SignCounts.ofFamily_congr
    intro index
    change (SquareMatrix.Arithmetic.scale (⟨factor, 0⟩ : Canonical) source.diagonal index index).re = _
    rw [SquareMatrix.Arithmetic.scale_apply, Gaussian.Basic.mul_re, zero_mul,
      Purelib.Algebra.Ring.Normalization.sub_zero]
  rw [diagEq, SignCounts.ofFamily_scale_neg negative]

private theorem conj_neg_eq (z : Canonical) : conj (-z) = -(conj z) := by
  apply Gaussian.Basic.ext
  · rfl
  · change -(-z.im) = -(-z.im); rfl

private theorem conj_sub_eq (a b : Canonical) : conj (a - b) = conj a - conj b := by
  apply Gaussian.Basic.ext
  · rfl
  · change -(a.im - b.im) = -a.im - -b.im; ring1

private theorem signCounts_cast {k : Nat} {A B : SquareMatrix Canonical k} (eq : A = B)
    (d : Diagonalization A) : (eq ▸ d).signCounts = d.signCounts := by
  cases eq; rfl

/-- The Schur complement of an invertible Hermitian lower-right block is Hermitian. -/
theorem blockSchur_hermitian {m n : Nat}
    (aa : SquareMatrix Canonical m) (ab : Rectangular Canonical m n) (bb : SquareMatrix Canonical n)
    (hAA : IsHermitian aa) (hBB : IsHermitian bb)
    (inverse : ScaledInverse bb) (unit : inverse.scalar = 1) :
    IsHermitian (Rectangular.ofFn fun i j =>
      aa i j - Rectangular.mul ab (Rectangular.mul inverse.inverse (rectangularAdjoint ab)) i j) := by
  have invHerm : IsHermitian inverse.inverse := by
    apply (isHermitian_iff_adjoint _).mpr
    have rightEq : mul bb inverse.inverse = scaleIdentity 1 := by
      rw [inverse.right_identity, unit]
    have adjEq : mul (adjoint inverse.inverse) bb = scaleIdentity 1 := by
      have h := congrArg adjoint rightEq
      rw [adjoint_mul, (isHermitian_iff_adjoint bb).mp hBB, adjoint_unit] at h
      exact h
    calc
      adjoint inverse.inverse = mul (adjoint inverse.inverse) (scaleIdentity 1) :=
        (Multiplication.mul_unit _).symm
      _ = mul (adjoint inverse.inverse) (mul bb inverse.inverse) := by rw [rightEq]
      _ = mul (mul (adjoint inverse.inverse) bb) inverse.inverse := (Multiplication.mul_assoc _ _ _).symm
      _ = mul (scaleIdentity 1) inverse.inverse := by rw [adjEq]
      _ = inverse.inverse := Multiplication.unit_mul _
  intro row column
  rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, conj_sub_eq, hAA row column]
  congr 1
  have prodAdj :
      rectangularAdjoint (Rectangular.mul ab (Rectangular.mul inverse.inverse (rectangularAdjoint ab))) =
        Rectangular.mul ab (Rectangular.mul inverse.inverse (rectangularAdjoint ab)) := by
    rw [rectangularAdjoint_mul, rectangularAdjoint_mul]
    have adjAdj : rectangularAdjoint (rectangularAdjoint ab) = ab := by
      apply Rectangular.ext; intro i j
      rw [rectangularAdjoint_apply, rectangularAdjoint_apply, Gaussian.Basic.conj_conj]
    have invAdj : rectangularAdjoint inverse.inverse = inverse.inverse := by
      apply Rectangular.ext; intro i j
      rw [rectangularAdjoint_apply]
      exact (invHerm i j).symm
    rw [adjAdj, invAdj, Rectangular.mul_assoc]
  have entry := congrArg (fun M : Rectangular Canonical m m => M row column) prodAdj
  rw [rectangularAdjoint_apply] at entry
  exact entry.symm

/-- A Hermitian block matrix with an invertible lower-right block is congruent to its Schur block diagonal. -/
theorem Diagonalization.signCounts_blockSchur {m n : Nat}
    (aa : SquareMatrix Canonical m) (ab : Rectangular Canonical m n) (bb : SquareMatrix Canonical n)
    (hAA : IsHermitian aa) (hBB : IsHermitian bb)
    (inverse : ScaledInverse bb) (unit : inverse.scalar = 1)
    (fullDiag : Diagonalization (Blocks.block aa ab (rectangularAdjoint ab) bb))
    (schurDiag : Diagonalization (Rectangular.ofFn fun i j =>
      aa i j - Rectangular.mul ab (Rectangular.mul inverse.inverse (rectangularAdjoint ab)) i j))
    (bbDiag : Diagonalization bb) :
    fullDiag.signCounts = SignCounts.add schurDiag.signCounts bbDiag.signCounts := by
  let ba := rectangularAdjoint ab
  let zeroMN : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0
  let zeroNM : Rectangular Canonical n m := Rectangular.ofFn fun _ _ => 0
  let full := Blocks.block aa ab ba bb
  have fullHerm : IsHermitian full := by
    apply (isHermitian_iff_adjoint full).mpr
    rw [adjoint_block, (isHermitian_iff_adjoint aa).mp hAA, (isHermitian_iff_adjoint bb).mp hBB]
    have adjAdj : rectangularAdjoint ba = ab := by
      apply Rectangular.ext; intro i j
      rw [rectangularAdjoint_apply, rectangularAdjoint_apply, Gaussian.Basic.conj_conj]
    rw [adjAdj]
  let shear : Rectangular Canonical n m :=
    Rectangular.ofFn fun i j => -Rectangular.mul inverse.inverse ba i j
  let negShear : Rectangular Canonical n m := Rectangular.mul inverse.inverse ba
  let basis := Blocks.block (scaleIdentity 1) zeroMN shear (scaleIdentity 1)
  let invBasis := Blocks.block (scaleIdentity 1) zeroMN negShear (scaleIdentity 1)
  have leftId : mul invBasis basis = scaleIdentity 1 := by
    rw [Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      have h := congrArg (fun M : Rectangular Canonical m m => M row column)
        (Rectangular.unit_mul (scaleIdentity (n := m) (1 : Canonical)))
      rw [h, scaleIdentity_apply, scaleIdentity_apply]
      by_cases e : row = column
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right e, ite_eq_right (castAdd_ne_of_ne e)]
    · rw [Blocks.block_lr, Rectangular.ofFn_apply, rect_mul_zero, rect_zero_mul,
        Rectangular.ofFn_apply, add_zero, scaleIdentity_apply, ite_eq_right (castAdd_ne_natAdd row column)]
    · rw [Blocks.block_rl, Rectangular.ofFn_apply, scaleIdentity_apply, ite_eq_right (natAdd_ne_castAdd row column)]
      have h1 := congrArg (fun M : Rectangular Canonical n m => M row column) (Rectangular.mul_unit negShear)
      have h2 := congrArg (fun M : Rectangular Canonical n m => M row column) (Rectangular.unit_mul shear)
      rw [h1, h2]
      dsimp only [shear, negShear]
      rw [Rectangular.ofFn_apply, add_neg_cancel]
    · rw [Blocks.block_rr, Rectangular.ofFn_apply, rect_mul_zero, Rectangular.ofFn_apply, zero_add]
      have h := congrArg (fun M : Rectangular Canonical n n => M row column)
        (Rectangular.unit_mul (scaleIdentity (n := n) (1 : Canonical)))
      rw [h, scaleIdentity_apply, scaleIdentity_apply]
      by_cases e : row = column
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right e, ite_eq_right (natAdd_ne_of_ne e)]
  have rightId : mul basis invBasis = scaleIdentity 1 := by
    rw [Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Rectangular.ofFn_apply, rect_zero_mul, Rectangular.ofFn_apply, add_zero]
      have h := congrArg (fun M : Rectangular Canonical m m => M row column)
        (Rectangular.unit_mul (scaleIdentity (n := m) (1 : Canonical)))
      rw [h, scaleIdentity_apply, scaleIdentity_apply]
      by_cases e : row = column
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right e, ite_eq_right (castAdd_ne_of_ne e)]
    · rw [Blocks.block_lr, Rectangular.ofFn_apply, rect_mul_zero, rect_zero_mul,
        Rectangular.ofFn_apply, add_zero, scaleIdentity_apply, ite_eq_right (castAdd_ne_natAdd row column)]
    · rw [Blocks.block_rl, Rectangular.ofFn_apply, scaleIdentity_apply, ite_eq_right (natAdd_ne_castAdd row column)]
      have h1 := congrArg (fun M : Rectangular Canonical n m => M row column) (Rectangular.mul_unit shear)
      have h2 := congrArg (fun M : Rectangular Canonical n m => M row column) (Rectangular.unit_mul negShear)
      rw [h1, h2]
      dsimp only [shear, negShear]
      rw [Rectangular.ofFn_apply, neg_add_cancel]
    · rw [Blocks.block_rr, Rectangular.ofFn_apply, rect_mul_zero, Rectangular.ofFn_apply, zero_add]
      have h := congrArg (fun M : Rectangular Canonical n n => M row column)
        (Rectangular.unit_mul (scaleIdentity (n := n) (1 : Canonical)))
      rw [h, scaleIdentity_apply, scaleIdentity_apply]
      by_cases e : row = column
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right e, ite_eq_right (natAdd_ne_of_ne e)]
  let schur : SquareMatrix Canonical m := Rectangular.ofFn fun i j =>
    aa i j - Rectangular.mul ab (Rectangular.mul inverse.inverse ba) i j
  have bbShear : Rectangular.mul bb shear = Rectangular.ofFn fun i j => -ba i j := by
    apply Rectangular.ext; intro i j
    rw [Rectangular.mul_at, Rectangular.ofFn_apply]
    have hNeg : sumFin (fun k => bb i k * shear k j) = -Rectangular.mul bb negShear i j := by
      rw [Rectangular.mul_at, ← sumFin_neg]
      apply sumFin_congr; intro k
      dsimp only [shear, negShear]
      rw [Rectangular.ofFn_apply, mul_neg]
    rw [hNeg]
    dsimp only [negShear]
    rw [← Rectangular.mul_assoc]
    change -(Rectangular.mul (mul bb inverse.inverse) ba i j) = -ba i j
    rw [inverse.right_identity, unit, Rectangular.unit_mul]
  have adjShearBB : Rectangular.mul (rectangularAdjoint shear) bb = Rectangular.ofFn fun i j => -ab i j := by
    have h := congrArg rectangularAdjoint bbShear
    rw [rectangularAdjoint_mul] at h
    have adjBB : rectangularAdjoint bb = bb := by
      apply Rectangular.ext; intro i j
      rw [rectangularAdjoint_apply]; exact (hBB i j).symm
    rw [adjBB] at h
    rw [h]
    apply Rectangular.ext; intro i j
    rw [rectangularAdjoint_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
      conj_neg_eq, rectangularAdjoint_apply, Gaussian.Basic.conj_conj]
  have cong : mul (mul (adjoint basis) full) basis = Blocks.block schur zeroMN zeroNM bb := by
    have firstStep : mul full basis = Blocks.block schur ab zeroNM bb := by
      rw [Blocks.block_mul]
      apply Rectangular.ext
      intro row column
      rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
        rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
      · rw [Blocks.block_ll, Blocks.block_ll, Rectangular.ofFn_apply]
        have h1 := congrArg (fun M : Rectangular Canonical m m => M row column) (Rectangular.mul_unit aa)
        rw [h1]
        have hNeg : Rectangular.mul ab shear row column = -Rectangular.mul ab negShear row column := by
          rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_neg]
          apply sumFin_congr; intro k
          dsimp only [shear, negShear]; rw [Rectangular.ofFn_apply, mul_neg]
        rw [hNeg, ← sub_eq_add_neg]
        change aa row column - Rectangular.mul ab negShear row column =
          (Rectangular.ofFn fun i j => aa i j - Rectangular.mul ab negShear i j) row column
        exact (Rectangular.ofFn_apply (fun i j => aa i j - Rectangular.mul ab negShear i j) row column).symm
      · rw [Blocks.block_lr, Blocks.block_lr, Rectangular.ofFn_apply, rect_mul_zero,
          Rectangular.ofFn_apply, zero_add]
        exact congrArg (fun M : Rectangular Canonical m n => M row column) (Rectangular.mul_unit ab)
      · rw [Blocks.block_rl, Blocks.block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
        have h1 := congrArg (fun M : Rectangular Canonical n m => M row column) (Rectangular.mul_unit ba)
        rw [h1, bbShear, Rectangular.ofFn_apply, add_neg_cancel]
      · rw [Blocks.block_rr, Blocks.block_rr, Rectangular.ofFn_apply, rect_mul_zero,
          Rectangular.ofFn_apply, zero_add]
        exact congrArg (fun M : Rectangular Canonical n n => M row column) (Rectangular.mul_unit bb)
    rw [Multiplication.mul_assoc, firstStep, adjoint_block, adjoint_unit, adjoint_unit,
      rectangularAdjoint_zero, Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Blocks.block_ll, Rectangular.ofFn_apply, rect_mul_zero,
        Rectangular.ofFn_apply, add_zero]
      exact congrArg (fun M : Rectangular Canonical m m => M row column) (Rectangular.unit_mul schur)
    · rw [Blocks.block_lr, Blocks.block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      have h1 := congrArg (fun M : Rectangular Canonical m n => M row column) (Rectangular.unit_mul ab)
      rw [h1, adjShearBB, Rectangular.ofFn_apply, add_neg_cancel]
    · rw [Blocks.block_rl, Blocks.block_rl, Rectangular.ofFn_apply, rect_zero_mul,
        Rectangular.ofFn_apply, zero_add]
      exact (congrArg (fun M : Rectangular Canonical n m => M row column) (Rectangular.unit_mul zeroNM)).trans
        (Rectangular.ofFn_apply _ row column)
    · rw [Blocks.block_rr, Blocks.block_rr, Rectangular.ofFn_apply, rect_zero_mul,
        Rectangular.ofFn_apply, zero_add]
      exact congrArg (fun M : Rectangular Canonical n n => M row column) (Rectangular.unit_mul bb)
  have hSchur := blockSchur_hermitian aa ab bb hAA hBB inverse unit
  let assembled := Diagonalization.blockDiagonal hSchur hBB schurDiag bbDiag
  have targetCong := Diagonalization.signCounts_congruence fullHerm ⟨1, invBasis, leftId, rightId⟩ rfl fullDiag
    (cong.symm ▸ assembled)
  rw [targetCong, signCounts_cast cong.symm assembled]
  exact Diagonalization.signCounts_blockDiagonal hSchur hBB schurDiag bbDiag assembled

namespace Diagonalization

/-- Minimum absolute real diagonal entry of a clear diagonalization (1 in dimension zero). -/
@[expose] def ClearInverse.minAbsDiagonal {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (_clear : ClearInverse result) : Rational :=
  let rec go : (k : Nat) → (Fin k → Rational) → Rational
    | 0, _ => 1
    | 1, f => Rat.Fraction.abs (f 0)
    | _ + 2, f => min (Rat.Fraction.abs (f 0)) (go _ (fun i => f i.succ))
  go n (fun i => (result.diagonal i i).re)

private theorem minAbsGo_pos : ∀ {k : Nat} (f : Fin k → Rational),
    (∀ i, f i ≠ 0) → 0 < ClearInverse.minAbsDiagonal.go k f
  | 0, _, _ => by change (0 : Rational) < 1; decide
  | 1, f, nz =>
      lt_of_le_of_ne (abs_nonneg_direct (f 0))
        (Ne.symm (Rat.Bounds.Abs.abs_ne_zero_direct (nz 0)))
  | _ + 2, f, nz =>
      Basic.lt_min
        (lt_of_le_of_ne (abs_nonneg_direct (f 0))
          (Ne.symm (Rat.Bounds.Abs.abs_ne_zero_direct (nz 0))))
        (minAbsGo_pos (fun i => f i.succ) (fun i => nz i.succ))

private theorem minAbsGo_le : ∀ {k : Nat} (f : Fin k → Rational) (i : Fin k),
    ClearInverse.minAbsDiagonal.go k f ≤ Rat.Fraction.abs (f i)
  | 0, _, i => Fin.elim0 i
  | 1, f, ⟨0, _⟩ => Basic.le_refl _
  | _ + 2, f, i => by
      refine Fin.cases_induction ?_ (fun i' => ?_) i
      · exact Basic.min_le_left _ _
      · exact (Basic.min_le_right _ _).trans
          (minAbsGo_le (fun j => f j.succ) i')

/-- The minimum absolute diagonal entry of a clear Hermitian diagonalization is strictly positive. -/
theorem ClearInverse.minAbsDiagonal_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (hermitian : IsHermitian matrix)
    (clear : ClearInverse result) : 0 < clear.minAbsDiagonal := by
  apply minAbsGo_pos
  intro index reZero
  apply clear.nonzero index
  apply Gaussian.Basic.ext
  · exact reZero
  · exact result.diagonal_entry_im_zero hermitian index

/-- Every diagonal entry has absolute real part at least the retained minimum. -/
theorem ClearInverse.minAbsDiagonal_le {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) (index : Fin n) :
    clear.minAbsDiagonal ≤ Rat.Fraction.abs (result.diagonal index index).re :=
  minAbsGo_le (fun i => (result.diagonal i i).re) index

/-- Explicit squared matrix-perturbation radius preserving the inertia of a clear Hermitian matrix. -/
@[expose] def ClearInverse.inertiaRadiusSq {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) : Rational :=
  clear.minAbsDiagonal ^ 2 / ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1)

/-- The computed inertia stability radius is strictly positive. -/
theorem ClearInverse.inertiaRadiusSq_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (hermitian : IsHermitian matrix)
    (clear : ClearInverse result) : 0 < clear.inertiaRadiusSq := by
  unfold ClearInverse.inertiaRadiusSq
  have numPos : 0 < clear.minAbsDiagonal ^ 2 := exact_rational_sq_pos (clear.minAbsDiagonal_pos hermitian).ne.symm
  have termNonneg : 0 ≤ (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 :=
    mul_nonneg_direct (pow_nonneg_direct (natCast_nonneg n) 4)
      (sq_nonneg_direct _)
  have denPos : 0 < (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1 := by
    have shifted := add_lt_add_left_direct (show (0 : Rational) < 1 by decide)
      ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2)
    rw [add_zero] at shifted
    exact termNonneg.trans_lt shifted
  exact div_pos_direct numPos denPos

/-- A clear Hermitian diagonalization has zero nullity. -/
theorem ClearInverse.signCounts_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (hermitian : IsHermitian matrix)
    (clear : ClearInverse result) :
    result.signCounts.zero = 0 := by
  have aux : ∀ {k : Nat} (f : Fin k → Rational),
      (∀ i, f i ≠ 0) → (SignCounts.ofFamily f).zero = 0 := by
    intro k f nz
    induction k with
    | zero => rfl
    | succ k ih =>
        change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).zero = 0
        by_cases neg0 : f 0 < 0
        · rw [ite_eq_left neg0]; exact ih (fun i => f i.succ) (fun i => nz i.succ)
        · rw [ite_eq_right neg0]
          by_cases pos0 : 0 < f 0
          · rw [ite_eq_left pos0]; exact ih (fun i => f i.succ) (fun i => nz i.succ)
          · exact (nz 0 (SignCounts.eq_zero_of_neither _ neg0 pos0)).elim
  apply aux
  intro i reZero
  apply clear.nonzero i
  apply Gaussian.Basic.ext
  · exact reZero
  · exact result.diagonal_entry_im_zero hermitian i

/-- Bound the squared norm of a quadratic form by the matrix and vector squared norms. -/
theorem normSq_quadraticForm_le {n : Nat} (error : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) :
    Gaussian.Norm.Basic.normSq (quadraticForm error vector) ≤
      (n : Rational) ^ 2 * Norm.matrix error * (Norm.vector vector) ^ 2 := by
  let action := matrixVector error vector
  have termBound (i : Fin n) :
      Gaussian.Norm.Basic.normSq (conj (vector i) * action i) ≤
        Norm.vector vector * Gaussian.Norm.Basic.normSq (action i) := by
    rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_conj]
    exact mul_le_mul_of_nonneg_right_direct (Norm.coordinate_le_vector vector i)
      (Gaussian.Norm.Basic.normSq_nonneg _)
  have dotBound := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
    (fun i => conj (vector i) * action i)
    (fun i => Norm.vector vector * Gaussian.Norm.Basic.normSq (action i))
    termBound
  have actionBound := Norm.matrixVector_le error vector
  have qfEq : quadraticForm error vector = sumFin (fun i => conj (vector i) * action i) := by
    unfold quadraticForm Vector.Dot.dot
    apply sumFin_congr; intro i
    rw [conjugateVector_apply]
  rw [qfEq]
  calc
    Gaussian.Norm.Basic.normSq (sumFin fun i => conj (vector i) * action i)
      ≤ (n : Rational) * sumFin (fun i => Norm.vector vector * Gaussian.Norm.Basic.normSq (action i)) := dotBound
    _ = (n : Rational) * (Norm.vector vector * Norm.vector action) := by
        rw [sumFin_mul_left]; rfl
    _ ≤ (n : Rational) * (Norm.vector vector * ((n : Rational) * Norm.matrix error * Norm.vector vector)) := by
        apply mul_le_mul_of_nonneg_left_direct _ (natCast_nonneg n)
        exact mul_le_mul_of_nonneg_left_direct actionBound (Norm.vector_nonnegative vector)
    _ = (n : Rational) ^ 2 * Norm.matrix error * (Norm.vector vector) ^ 2 := by ring1

private theorem matrixVector_unit_eq {n : Nat} (v : Data.Vector Canonical n) :
    matrixVector (scaleIdentity 1) v = v := by
  apply vector_ext
  intro i
  rw [matrixVector_apply]
  calc
    sumFin (fun j => scaleIdentity (n := n) (1 : Canonical) i j * v j) =
        sumFin (fun j => if j = i then v j else 0) := by
      apply sumFin_congr; intro j
      rw [scaleIdentity_apply]
      by_cases h : j = i
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
    _ = v i := Purelib.Algebra.FiniteSum.Fin.sumFin_ite_eq i _

/-- A strict positive subspace of dimension `p` forces positive inertia at least `p`. -/
private theorem positive_le_of_strict_subspace {n p : Nat}
    {candidate : SquareMatrix Canonical n} (candHerm : IsHermitian candidate)
    (candDiag : Diagonalization candidate)
    (source : Rectangular Canonical n p)
    (strictPos : ∀ x, x ≠ vectorOfFn (fun _ => 0) →
      0 < (quadraticForm candidate (Rectangular.apply source x)).re) :
    p ≤ candDiag.signCounts.positive := by
  by_cases bounded : p ≤ candDiag.signCounts.positive
  · exact bounded
  · have wide : candDiag.signCounts.positive < p := Nat.lt_of_not_ge bounded
    let diagValues := fun index : Fin n => (candDiag.diagonal index index).re
    let tests : Rectangular Canonical candDiag.signCounts.positive n :=
      Rectangular.mul (SignCounts.positiveProjection diagValues) candDiag.basisInverse.inverse
    let composite := Rectangular.mul tests source
    let coords := NormalForm.computeWideKernel composite wide
    have coordsNe : coords ≠ vectorOfFn (fun _ => 0) :=
      NormalForm.computeWideKernel_ne_zero composite wide (by decide +kernel)
    have inKernel := NormalForm.matrix_computeWideKernel composite wide
    let original := Rectangular.apply source coords
    have projZero : Rectangular.apply (SignCounts.positiveProjection diagValues)
        (matrixVector candDiag.basisInverse.inverse original) = vectorOfFn (fun _ => 0) := by
      change Rectangular.apply (Rectangular.mul
        (Rectangular.mul (SignCounts.positiveProjection diagValues) candDiag.basisInverse.inverse) source)
        coords = _ at inKernel
      rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at inKernel
      exact inKernel
    have support := SignCounts.positiveProjection_kernel_support diagValues
      (matrixVector candDiag.basisInverse.inverse original) projZero
    have targetNonpos := quadraticForm_diagonal_nonpos_support candDiag.diagonal_valid
      (fun i => candDiag.diagonal_entry_im_zero candHerm i)
      (matrixVector candDiag.basisInverse.inverse original) support
    have sameForm : quadraticForm candidate original =
        quadraticForm candDiag.diagonal (matrixVector candDiag.basisInverse.inverse original) := by
      rw [← candDiag.congruence, quadraticForm_congruence, ← Multiplication.matrixVector_mul,
        candDiag.basisInverse.right_identity, candDiag.basisInverse_scalar, matrixVector_unit_eq]
    have posOrig := strictPos coords coordsNe
    rw [sameForm] at posOrig
    exact (not_lt_of_ge targetNonpos posOrig).elim

/-- Any Hermitian matrix within `clear.inertiaRadiusSq` of a clear Hermitian matrix has the exact same inertia. -/
theorem ClearInverse.signCounts_perturbation {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (hermitian : IsHermitian matrix)
    (clear : ClearInverse result)
    (candidate error : SquareMatrix Canonical n) (candHerm : IsHermitian candidate)
    (same : matrix = SquareMatrix.add candidate error)
    (small : Norm.matrix error < clear.inertiaRadiusSq)
    (candDiag : Diagonalization candidate) :
    candDiag.signCounts = result.signCounts := by
  have qfSplit (w : Data.Vector Canonical n) :
      (quadraticForm candidate w).re = (quadraticForm matrix w).re - (quadraticForm error w).re := by
    have addEq : quadraticForm matrix w = quadraticForm candidate w + quadraticForm error w := by
      unfold quadraticForm Vector.Dot.dot
      rw [← sumFin_add]
      apply sumFin_congr; intro i
      rw [← mul_add, matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_add]
      congr 1
      apply sumFin_congr; intro j
      rw [same, SquareMatrix.add_apply, add_mul]
    have reEq := congrArg Canonical.re addEq
    rw [Gaussian.Basic.add_re] at reEq
    calc
      (quadraticForm candidate w).re = (quadraticForm candidate w).re + (quadraticForm error w).re -
          (quadraticForm error w).re := by ring1
      _ = (quadraticForm matrix w).re - (quadraticForm error w).re := by rw [← reEq]
  have vectorNormPos (v : Data.Vector Canonical n) (vNe : v ≠ vectorOfFn (fun _ => 0)) :
      0 < Norm.vector v := by
    cases Pivot.scanRow (fun i => v i) with
    | zero allZero =>
        exfalso
        apply vNe
        apply vector_ext
        intro i
        rw [vectorOfFn_apply]
        exact allZero i
    | found i nz =>
        exact (Gaussian.Norm.Basic.normSq_pos nz).trans_le (Norm.coordinate_le_vector v i)
  have errorReLt (v : Data.Vector Canonical n) (vNe : v ≠ vectorOfFn (fun _ => 0)) :
      ((quadraticForm error (matrixVector result.basis v)).re) ^ 2 <
        (clear.minAbsDiagonal * Norm.vector v) ^ 2 := by
    have vNormPos : 0 < Norm.vector v := vectorNormPos v vNe
    have wBound := Norm.matrixVector_le result.basis v
    have wSqBound : (Norm.vector (matrixVector result.basis v)) ^ 2 ≤
        ((n : Rational) * Norm.matrix result.basis * Norm.vector v) ^ 2 :=
      pow_le_pow_direct (Norm.vector_nonnegative _) wBound 2
    have reSqLe : ((quadraticForm error (matrixVector result.basis v)).re) ^ 2 ≤
        Gaussian.Norm.Basic.normSq (quadraticForm error (matrixVector result.basis v)) := by
      let q := quadraticForm error (matrixVector result.basis v)
      change q.re ^ 2 ≤ Gaussian.Norm.Basic.normSq q
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change q.re ^ 2 ≤ q.re * q.re + q.im * q.im
      have nonneg : 0 ≤ q.im * q.im := by
        have h := sq_nonneg_direct q.im
        rw [pow_two] at h
        exact h
      calc
        q.re ^ 2 = q.re * q.re + 0 := by ring1
        _ ≤ q.re * q.re + q.im * q.im := add_le_add_direct (Basic.le_refl _) nonneg
    have qfBound := normSq_quadraticForm_le error (matrixVector result.basis v)
    have prodNonneg : 0 ≤ (n : Rational) ^ 2 * Norm.matrix error :=
      mul_nonneg_direct (pow_nonneg_direct (natCast_nonneg n) 2)
        (Norm.matrix_nonnegative error)
    have combined : ((quadraticForm error (matrixVector result.basis v)).re) ^ 2 ≤
        ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 * Norm.matrix error) * (Norm.vector v) ^ 2 := by
      calc
        _ ≤ _ := reSqLe
        _ ≤ _ := qfBound
        _ ≤ (n : Rational) ^ 2 * Norm.matrix error *
            ((n : Rational) * Norm.matrix result.basis * Norm.vector v) ^ 2 :=
            mul_le_mul_of_nonneg_left_direct wSqBound prodNonneg
        _ = ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 * Norm.matrix error) *
            (Norm.vector v) ^ 2 := by ring1
    have denPos : 0 < (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1 := by
      have nonneg : 0 ≤ (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 :=
        mul_nonneg_direct (pow_nonneg_direct (natCast_nonneg n) 4)
          (sq_nonneg_direct _)
      have shifted := add_lt_add_left_direct (show (0 : Rational) < 1 by decide)
        ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2)
      rw [add_zero] at shifted
      exact nonneg.trans_lt shifted
    have coefLt : (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 * Norm.matrix error <
        clear.minAbsDiagonal ^ 2 := by
      have step1 : (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 * Norm.matrix error ≤
          ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1) * Norm.matrix error := by
        have le1 : (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 ≤
            (n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1 := by
          have shifted := add_le_add_direct
            (Basic.le_refl ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2))
            (show (0 : Rational) ≤ 1 by decide)
          rw [add_zero] at shifted
          exact shifted
        exact mul_le_mul_of_nonneg_right_direct le1 (Norm.matrix_nonnegative error)
      have step2 : ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1) * Norm.matrix error <
          ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1) * clear.inertiaRadiusSq :=
        mul_lt_mul_of_pos_left_direct denPos small
      have cancel : ((n : Rational) ^ 4 * (Norm.matrix result.basis) ^ 2 + 1) * clear.inertiaRadiusSq =
          clear.minAbsDiagonal ^ 2 := by
        unfold ClearInverse.inertiaRadiusSq
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_comm (clear.minAbsDiagonal ^ 2),
          ← mul_assoc, Rat.Fraction.Field.mul_inv_cancel _ denPos.ne.symm, one_mul]
      exact step1.trans_lt (step2.trans_eq cancel)
    have vNormSqPos : 0 < (Norm.vector v) ^ 2 := exact_rational_sq_pos vNormPos.ne.symm
    calc
      _ ≤ _ := combined
      _ < clear.minAbsDiagonal ^ 2 * (Norm.vector v) ^ 2 :=
          mul_lt_mul_of_pos_right_direct coefLt vNormSqPos
      _ = (clear.minAbsDiagonal * Norm.vector v) ^ 2 := by ring1
  have ltOfSqLt (a b : Rational) (bPos : 0 < b) (sqLt : a ^ 2 < b ^ 2) : a < b ∧ -a < b := by
    constructor
    · by_cases h : a < b
      · exact h
      · have le : b ≤ a := le_of_not_gt_direct h
        have sqLe : b ^ 2 ≤ a ^ 2 := pow_le_pow_direct bPos.le le 2
        exact (not_lt_of_ge sqLe sqLt).elim
    · by_cases h : -a < b
      · exact h
      · have le : b ≤ -a := le_of_not_gt_direct h
        have sqLe : b ^ 2 ≤ (-a) ^ 2 := pow_le_pow_direct bPos.le le 2
        have negSq : (-a) ^ 2 = a ^ 2 := by ring1
        rw [negSq] at sqLe
        exact (not_lt_of_ge sqLe sqLt).elim
  let diagValues := fun index : Fin n => (result.diagonal index index).re
  have posLe : result.signCounts.positive ≤ candDiag.signCounts.positive := by
    let emb := SignCounts.positiveEmbedding diagValues
    let source := Rectangular.mul result.basis emb
    apply positive_le_of_strict_subspace candHerm candDiag source
    · intro x xNe
      let v := Rectangular.apply emb x
      have vNe : v ≠ vectorOfFn (fun _ => 0) := by
        intro vZero
        apply xNe
        apply SignCounts.positiveEmbedding_injective diagValues
        rw [Rectangular.apply_zero]
        exact vZero
      have applyEq : Rectangular.apply source x = matrixVector result.basis v := by
        rw [Rectangular.apply_mul, ← matrixVector_eq_rectangular]
      rw [applyEq, qfSplit, ← quadraticForm_congruence, result.congruence]
      have diagLower : clear.minAbsDiagonal * Norm.vector v ≤ (quadraticForm result.diagonal v).re := by
        rw [quadraticForm_diagonal_re result.diagonal_valid
          (fun i => result.diagonal_entry_im_zero hermitian i)]
        unfold Norm.vector
        rw [← sumFin_mul_left]
        apply sumFin_le
        intro i
        cases SignCounts.positiveEmbedding_support diagValues x i with
        | inl posI =>
            have absEq : Rat.Fraction.abs (result.diagonal i i).re = (result.diagonal i i).re := by
              unfold Rat.Fraction.abs
              exact Basic.max_eq_left
                ((neg_lt_neg_direct posI).trans_le
                  (by rw [neg_zero]; exact posI.le)).le
            have leI := (clear.minAbsDiagonal_le i).trans_eq absEq
            rw [Gaussian.Norm.Basic.normSq_eq_canonical]
            exact mul_le_mul_of_nonneg_right_direct leI (Canonical.normSq_nonneg _)
        | inr zeroI =>
            change clear.minAbsDiagonal * Gaussian.Norm.Basic.normSq (v i) ≤ _
            rw [zeroI, Gaussian.Norm.Basic.normSq_zero, Canonical.normSq_zero, mul_zero, mul_zero]
      have lowerPos : 0 < clear.minAbsDiagonal * Norm.vector v :=
        mul_pos_direct (clear.minAbsDiagonal_pos hermitian) (vectorNormPos v vNe)
      have errLt := (ltOfSqLt _ _ lowerPos (errorReLt v vNe)).1
      exact sub_pos_direct (errLt.trans_le diagLower)
  have negLe : result.signCounts.negative ≤ candDiag.signCounts.negative := by
    let negDiagValues := fun index : Fin n => -(result.diagonal index index).re
    let emb := SignCounts.positiveEmbedding negDiagValues
    let source := Rectangular.mul result.basis emb
    have negHerm : IsHermitian (SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) candidate) :=
      isHermitian_scale_real candHerm (-1)
    let negCandDiag := Diagonalization.build _ negHerm
    have negCountEq := Diagonalization.signCounts_scale_neg candHerm (show (-1 : Rational) < 0 by decide)
      candDiag negCandDiag
    have negPosCount : (SignCounts.ofFamily negDiagValues).positive = result.signCounts.negative :=
      SignCounts.positive_neg_eq_negative diagValues
    rw [← negPosCount, show candDiag.signCounts.negative = negCandDiag.signCounts.positive by
      rw [negCountEq]]
    apply positive_le_of_strict_subspace negHerm negCandDiag source
    · intro x xNe
      let v := Rectangular.apply emb x
      have vNe : v ≠ vectorOfFn (fun _ => 0) := by
        intro vZero
        apply xNe
        apply SignCounts.positiveEmbedding_injective negDiagValues
        rw [Rectangular.apply_zero]
        exact vZero
      have applyEq : Rectangular.apply source x = matrixVector result.basis v := by
        rw [Rectangular.apply_mul, ← matrixVector_eq_rectangular]
      rw [applyEq]
      have negQf : (quadraticForm (SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) candidate)
          (matrixVector result.basis v)).re = -(quadraticForm candidate (matrixVector result.basis v)).re := by
        have eq : quadraticForm (SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) candidate)
            (matrixVector result.basis v) =
            -(quadraticForm candidate (matrixVector result.basis v)) := by
          unfold quadraticForm Vector.Dot.dot
          rw [← sumFin_neg]
          apply sumFin_congr; intro i
          rw [← mul_neg, matrixVector_apply, matrixVector_apply, ← sumFin_neg]
          congr 1
          apply sumFin_congr; intro j
          rw [SquareMatrix.Arithmetic.scale_apply]
          have negOne : (⟨-1, 0⟩ : Canonical) = -1 := by
            apply Gaussian.Basic.ext
            · rfl
            · exact neg_zero.symm
          rw [negOne]
          ring1
        rw [eq, Gaussian.Basic.neg_re]
      rw [negQf, qfSplit, ← quadraticForm_congruence, result.congruence]
      have diagLower : clear.minAbsDiagonal * Norm.vector v ≤ -(quadraticForm result.diagonal v).re := by
        rw [quadraticForm_diagonal_re result.diagonal_valid
          (fun i => result.diagonal_entry_im_zero hermitian i), ← sumFin_neg]
        unfold Norm.vector
        rw [← sumFin_mul_left]
        apply sumFin_le
        intro i
        cases SignCounts.positiveEmbedding_support negDiagValues x i with
        | inl posI =>
            have negI : (result.diagonal i i).re < 0 := (SignCounts.negative_iff_neg_positive _).mpr posI
            have absEq : Rat.Fraction.abs (result.diagonal i i).re = -(result.diagonal i i).re := by
              unfold Rat.Fraction.abs
              exact Basic.max_eq_right (negI.trans posI).le
            have leI := (clear.minAbsDiagonal_le i).trans_eq absEq
            rw [Gaussian.Norm.Basic.normSq_eq_canonical, ← Purelib.Algebra.Ring.Multiplication.neg_mul]
            exact mul_le_mul_of_nonneg_right_direct leI (Canonical.normSq_nonneg _)
        | inr zeroI =>
            change clear.minAbsDiagonal * Gaussian.Norm.Basic.normSq (v i) ≤ _
            rw [zeroI, Gaussian.Norm.Basic.normSq_zero, Canonical.normSq_zero, mul_zero, mul_zero, neg_zero]
      have lowerPos : 0 < clear.minAbsDiagonal * Norm.vector v :=
        mul_pos_direct (clear.minAbsDiagonal_pos hermitian) (vectorNormPos v vNe)
      have negErrLt := (ltOfSqLt _ _ lowerPos (errorReLt v vNe)).2
      have subPos := sub_pos_direct (negErrLt.trans_le diagLower)
      have arith : -(quadraticForm result.diagonal v).re - -(quadraticForm error (matrixVector result.basis v)).re =
          -((quadraticForm result.diagonal v).re - (quadraticForm error (matrixVector result.basis v)).re) := by
        ring1
      rw [← arith]
      exact subPos
  have zeroSrc := clear.signCounts_zero hermitian
  have totSrc := result.signCounts_total
  have totCand := candDiag.signCounts_total
  cases hC : candDiag.signCounts with
  | mk cp cn cz =>
      cases hR : result.signCounts with
      | mk rp rn rz =>
          rw [hR] at posLe negLe zeroSrc totSrc
          rw [hC] at posLe negLe totCand
          dsimp only at posLe negLe zeroSrc totSrc totCand
          have h1 : cp = rp := by omega0
          have h2 : cn = rn := by omega0
          have h3 : cz = rz := by omega0
          rw [h1, h2, h3]

end Diagonalization

end Purelib.LinearAlgebra.Matrix.Hermitian
