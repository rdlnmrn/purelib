module

public import Purelib.LinearAlgebra.Matrix.NormalForm.Basic
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Squared-norm coercivity from a retained Gaussian rectangular elimination -/

namespace Purelib.LinearAlgebra.Matrix.NormalForm

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Rat
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Vector.Unit (unitVector unitVector_apply)
open Purelib.LinearAlgebra.Gaussian

variable {rows columns : Nat} {matrix : Rectangular Canonical rows columns}

/-- The retained normal form has full column rank when its original action has trivial kernel. -/
private theorem rank_eq_columns (normal : NormalForm matrix)
    (kernel : ∀ values : Vec Canonical columns, (∀ row, matrix.apply values row = 0) →
      ∀ column, values column = 0) : normal.rank = columns := by
  by_cases full : normal.rank = columns
  · exact full
  · have small := Nat.lt_of_le_of_ne normal.rank_le_columns full
    let first : Fin (columns - normal.rank) := ⟨0, Nat.sub_pos_of_lt small⟩
    let free : Vec Canonical (columns - normal.rank) := unitVector first
    let values := normal.kernelVector free
    have vanishes := normal.matrix_kernelVector free
    have valuesZero : values = vectorOfFn (fun _ => 0) := by
      apply vector_ext
      intro column
      rw [vectorOfFn_apply]
      apply kernel values _ column
      intro row
      exact (congrArg (fun output : Vec Canonical rows => output row) vanishes).trans
        (vectorOfFn_apply _ row)
    have reading := normal.kernelCoordinates_kernelVector free
    change normal.kernelCoordinates values = _ at reading
    rw [valuesZero, normal.kernelCoordinates_zero] at reading
    have firstRead := congrArg (fun coordinates : Vec Canonical (columns - normal.rank) =>
      coordinates first) reading
    rw [vectorOfFn_apply, unitVector_apply, ite_eq_left rfl] at firstRead
    exact (show (0 : Canonical) ≠ 1 by decide) firstRead |>.elim

/-- An original leading block has no more coordinate quadrance than the whole vector. -/
private theorem norm_prefix_le {size used : Nat} (fits : used ≤ size)
    (value : Vec Canonical size) :
    Norm.vector (vectorOfFn (fun index : Fin used => value (Fin.castLE fits index))) ≤ Norm.vector value := by
  obtain ⟨tail, rfl⟩ := Nat.exists_eq_add_of_le fits
  have firstRead : Norm.vector (vectorOfFn (fun index : Fin used => value (Fin.castLE fits index))) =
      sumFin (fun index : Fin used => normSq (value (Fin.castAdd tail index))) :=
    (Norm.vector_ofFn _).trans (sumFin_congr (fun index =>
      congrArg (fun entry => normSq (value entry)) (Fin.ext rfl)))
  rw [firstRead]
  unfold Norm.vector
  rw [sumFin_split (fun index : Fin (used + tail) => normSq (value index))]
  exact le_add_of_nonneg_right (by
    rw [← Norm.vector_ofFn (fun index : Fin tail => value (Fin.natAdd used index))]
    exact Norm.vector_nonnegative _)

open Purelib.LinearAlgebra renaming Matrix → SquareMatrix in
/-- The existing square action bound, padded to remain positive in dimension zero. -/
private def actionScale {size : Nat} (basis : SquareMatrix Canonical size) : Rational :=
  1 + (size : Rational) * Norm.matrix basis

open Purelib.LinearAlgebra renaming Matrix → SquareMatrix in
/-- An action scale is strictly positive. -/
private theorem actionScale_pos {size : Nat} (basis : SquareMatrix Canonical size) :
    0 < actionScale basis :=
  add_pos_of_pos_of_nonneg_direct (by decide)
    (mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le size))
      (Norm.matrix_nonnegative basis))

open Purelib.LinearAlgebra renaming Matrix → SquareMatrix in
/-- The original square action obeys its padded bound. -/
private theorem apply_le {size : Nat} (basis : SquareMatrix Canonical size)
    (value : Vec Canonical size) :
    Norm.vector (Rectangular.apply basis value) ≤ actionScale basis * Norm.vector value := by
  have agrees : Rectangular.apply basis value = Multiplication.matrixVector basis value := by
    apply vector_ext
    intro row
    rw [Rectangular.apply_at, Multiplication.matrixVector_apply]
  rw [agrees]
  exact (Norm.matrixVector_le basis value).trans
    (mul_le_mul_of_nonneg_right_direct
      (le_add_of_nonneg_left (by decide : (0 : Rational) ≤ 1))
      (Norm.vector_nonnegative value))

/-- The reciprocal of the retained source and target action scales supplies the squared-norm lower coefficient. -/
public def actionLower (normal : NormalForm matrix) : Rational :=
  (actionScale normal.source * actionScale normal.target)⁻¹

/-- The coefficient computed from this original normal form is strictly positive. -/
public theorem actionLower_pos (normal : NormalForm matrix) : 0 < normal.actionLower :=
  Fraction.Order.Field.inv_pos_direct
    (mul_pos_direct (actionScale_pos normal.source) (actionScale_pos normal.target))

/-- An injective rectangular action bounds the quadrance of every input using one original elimination.

The same source and target matrices supply both finite operator estimates.
Full column rank makes the reduced action a prefix embedding, whose
quadrance is bounded by that of the complete transformed output.
-/
public theorem actionLower_mul_le (normal : NormalForm matrix)
    (kernel : ∀ values : Vec Canonical columns, (∀ row, matrix.apply values row = 0) →
      ∀ column, values column = 0) (values : Vec Canonical columns) :
    normal.actionLower * Norm.vector values ≤ Norm.vector (matrix.apply values) := by
  have rank := rank_eq_columns normal kernel
  have fits : columns ≤ rows := rank ▸ normal.rank_le_rows
  let source := normal.sourceCoordinates values
  let target := normal.targetCoordinates (matrix.apply values)
  have coordinatesRead : source = vectorOfFn (fun index : Fin columns => target (Fin.castLE fits index)) := by
    apply vector_ext
    intro index
    rw [vectorOfFn_apply]
    change source index = normal.targetCoordinates (matrix.apply values) (Fin.castLE fits index)
    rw [normal.targetCoordinates_matrix, normal.reduced_action]
    have inside : (Fin.castLE fits index).val < normal.rank := rank.symm ▸ index.isLt
    rw [dite_eq_left inside]
    rfl
  have lower : Norm.vector values ≤ (actionScale normal.source * actionScale normal.target) *
      Norm.vector (matrix.apply values) := by
    calc
      _ = Norm.vector (Rectangular.apply normal.source source) :=
        congrArg Norm.vector (normal.source_sourceCoordinates values).symm
      _ ≤ actionScale normal.source * Norm.vector source := apply_le _ _
      _ ≤ actionScale normal.source * Norm.vector target :=
        mul_le_mul_of_nonneg_left_direct
          ((congrArg Norm.vector coordinatesRead).trans_le (norm_prefix_le fits target))
          (actionScale_pos normal.source).le
      _ ≤ actionScale normal.source * (actionScale normal.target * Norm.vector (matrix.apply values)) :=
        mul_le_mul_of_nonneg_left_direct (apply_le _ _) (actionScale_pos normal.source).le
      _ = _ := by ring1
  have scalePositive := mul_pos_direct (actionScale_pos normal.source) (actionScale_pos normal.target)
  have divide := (Fraction.Order.Field.div_le_iff_pos scalePositive).mpr
    (lower.trans_eq (mul_comm _ _))
  unfold actionLower
  rw [Fraction.Field.div_eq_mul_inv_direct, mul_comm] at divide
  exact divide

end Purelib.LinearAlgebra.Matrix.NormalForm
