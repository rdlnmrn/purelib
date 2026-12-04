module

import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Rows
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.LinearAlgebra.Matrix.Determinant.Triangular
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.BlockSchur
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.LinearAlgebra.Matrix.Blocks.Multiplication
import Purelib.LinearAlgebra.Matrix.Blocks.Minor
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Matrix.Minor.Composition

/-! First-column operations on actual nondiagonal Gaussian matrices. -/

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
  (scalarDeterminant firstColumn_add firstColumn_scale firstColumn_mul firstColumnMinor_pair firstTwoColumns_zero
    adjacentColumns_zero column_add adjacentColumns_swap repeatedColumns_zero column_scale column_shear
    column_combination column_combination_repeated column_mul columnExpansion columnExpansion_mul
    columnExpansion_collision_zero columnExpansion_all_mul columns_swap
    applyColumnSwaps columnSwapsSign applyColumnSwaps_determinant columns_bijection columns_injective
    scalarDeterminant_mul scalarDeterminant_conj scalarDeterminant_swapRows scalarDeterminant_shear_mul
    scalarDeterminant_transpose scalarDeterminant_adjoint scalarDeterminant_congruence scalarDeterminant_schur
    scalarDeterminant_diagonal scalarDeterminant_blockUpper scalarDeterminant_blockSchur
    scalarDeterminant_blockSchur_scaled scalarDeterminant_ne_zero_of_scaledInverse
    scalarDeterminant_normalized_inverse
    scalarDeterminant_unitUpper scalarDeterminant_unitLower
    scalarDeterminant_blockUpperUnit scalarDeterminant_blockLowerUnit)
open Purelib.LinearAlgebra.Matrix.Minor (scalarFirstColumnMinor)
open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint shear)
open Purelib.LinearAlgebra.Matrix.Permutation (swapRows)

private def left : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if column = 0 then (if row = 0 then 1 else 2) else (if row = 0 then 3 else 4)

private def right : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if column = 0 then (if row = 0 then 5 else 6) else (if row = 0 then 3 else 4)

private def combined : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if column = 0 then left row column + right row column else left row column

private def scaled : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if column = 0 then 2 * left row column else left row column

example : scalarDeterminant 2 combined = scalarDeterminant 2 left + scalarDeterminant 2 right := by
  apply firstColumn_add left right combined
  all_goals decide +kernel

example : scalarDeterminant 2 scaled = 2 * scalarDeterminant 2 left := by
  apply firstColumn_scale left scaled 2
  all_goals decide +kernel

example : scalarDeterminant 2 (mul left right) = sumFin (fun index : Fin 2 =>
    right index 0 * scalarDeterminant 2 (matrixOfFn fun row column =>
      if column = 0 then left row index else mul left right row column)) :=
  firstColumn_mul left right

example : scalarDeterminant 2 (mul left right) = -4 := by decide +kernel

private def three : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column => if row = column then 0 else 1

example : Purelib.LinearAlgebra.Matrix.Minor.scalarFirstColumnMinor
      (Purelib.LinearAlgebra.Matrix.Minor.scalarFirstColumnMinor three 0) 1 =
    Purelib.LinearAlgebra.Matrix.Minor.scalarFirstColumnMinor
      (Purelib.LinearAlgebra.Matrix.Minor.scalarFirstColumnMinor three 2) 0 :=
  Purelib.LinearAlgebra.Matrix.Minor.firstColumnMinor_comm three 0 1

example : (-1 : Canonical) ^ 1 * (-1 : Canonical) ^ 1 * (three 1 0 * three 2 0) *
      scalarDeterminant 1 (scalarFirstColumnMinor (scalarFirstColumnMinor three 1) 1) =
    -((-1 : Canonical) ^ 2 * (-1 : Canonical) ^ 1 * (three 2 0 * three 1 0) *
      scalarDeterminant 1 (scalarFirstColumnMinor (scalarFirstColumnMinor three 2) 1)) :=
  firstColumnMinor_pair three 1 1

private def repeated : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column =>
    if column = 2 then (if row = 0 then 2 else 3) else (if row = 0 then 1 else 4)

example : scalarDeterminant 3 repeated = 0 := by
  apply firstTwoColumns_zero
  decide +kernel

private def repeatedLater : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column =>
    if column = 0 then (if row = 0 then 1 else 2) else (if row = 0 then 3 else 4)

example : scalarDeterminant 3 repeatedLater = 0 := by
  apply adjacentColumns_zero repeatedLater 1
  decide +kernel

private def rightLater : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column => if column = 2 then 2 else three row column

private def addedLater : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column =>
    if column = 2 then three row column + rightLater row column else three row column

example : scalarDeterminant 3 addedLater = scalarDeterminant 3 three + scalarDeterminant 3 rightLater := by
  apply column_add three rightLater addedLater 2
  all_goals decide +kernel

private def swappedLeft : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if column = 0 then left row 1 else left row 0

example : scalarDeterminant 2 swappedLeft = -scalarDeterminant 2 left := by
  apply adjacentColumns_swap left swappedLeft 0
  all_goals decide +kernel

private def repeatedSeparated : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column =>
    if column = 1 then (if row = 0 then 2 else 3) else (if row = 0 then 1 else 4)

example : scalarDeterminant 3 repeatedSeparated = 0 := by
  apply repeatedColumns_zero repeatedSeparated 0 2
  all_goals decide +kernel

example : scalarDeterminant 3 repeatedSeparated = 0 := by
  apply repeatedColumns_zero repeatedSeparated 2 0
  all_goals decide +kernel

private def scaledLater : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column => if column = 2 then 2 * three row column else three row column

example : scalarDeterminant 3 scaledLater = 2 * scalarDeterminant 3 three := by
  apply column_scale three scaledLater 2 2
  all_goals decide +kernel

private def sheared : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column => if column = 2 then three row column + 2 * three row 0 else three row column

example : scalarDeterminant 3 sheared = scalarDeterminant 3 three := by
  apply column_shear three sheared 0 2 2
  all_goals decide +kernel

example : scalarDeterminant 3 (mul three three) = sumFin (fun index : Fin 3 =>
    three index 2 * scalarDeterminant 3 (matrixOfFn fun row column =>
      if column = 2 then three row index else mul three three row column)) :=
  column_mul three three 2

private def partialProduct : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column => if column = 0 then three row 1 else mul three three row column

example : scalarDeterminant 3 partialProduct = sumFin (fun index : Fin 3 =>
    three index 2 * scalarDeterminant 3 (matrixOfFn fun row column =>
      if column = 2 then three row index else partialProduct row column)) := by
  apply column_combination three partialProduct 2 (fun index => three index 2)
  intro row
  rw [partialProduct, matrixOfFn_apply, ite_eq_right (by decide)]
  rw [Multiplication.mul_apply]
  apply sumFin_congr
  intro index
  exact mul_comm _ _

example : scalarDeterminant 3 (matrixOfFn fun row column =>
    if column = 2 then three row 1 else partialProduct row column) = 0 := by
  apply column_combination_repeated three partialProduct 2 0 1
  all_goals decide +kernel

example : columnExpansion three three [0, 1, 2] (mul three three) =
    scalarDeterminant 3 (mul three three) :=
  columnExpansion_mul three three [0, 1, 2] (by decide)

example (empty : SquareMatrix Canonical 0) :
    columnExpansion empty empty [] (mul empty empty) = scalarDeterminant 0 (mul empty empty) :=
  columnExpansion_mul empty empty [] (by decide)

example : columnExpansion three three (List.ofFn (fun index : Fin 3 => index)) (mul three three) =
    scalarDeterminant 3 (mul three three) := columnExpansion_all_mul three three

example : columnExpansion three three [1] (matrixOfFn fun row column =>
    if column = 2 then three row 1 else partialProduct row column) = 0 := by
  apply columnExpansion_collision_zero three three partialProduct 2 0 1
  all_goals decide +kernel

private def swappedSeparated : SquareMatrix Canonical 3 :=
  matrixOfFn fun row column => if column = 0 then three row 2 else
    if column = 2 then three row 0 else three row column

example : scalarDeterminant 3 swappedSeparated = -scalarDeterminant 3 three := by
  apply columns_swap three swappedSeparated 0 2
  all_goals decide +kernel

example : scalarDeterminant 3 swappedSeparated = -scalarDeterminant 3 three := by
  apply columns_swap three swappedSeparated 2 0
  all_goals decide +kernel

example : scalarDeterminant 3 (applyColumnSwaps three [(0, 2), (0, 1)]) =
    columnSwapsSign (n := 3) [(0, 2), (0, 1)] * scalarDeterminant 3 three :=
  applyColumnSwaps_determinant [(0, 2), (0, 1)] three

example : (columnSwapsSign (n := 3) [(0, 2), (0, 1)] : Canonical) = 1 := by decide +kernel

example : (columnSwapsSign (n := 3) [(0, 0), (0, 2)] : Canonical) = -1 := by decide +kernel

example : applyColumnSwaps three [(0, 2), (0, 1)] 0 0 = three 0 1 := by decide +kernel

private def arrangement : Bijection 3 3 :=
  Bijection.comp
    (Transposition.transposition 0 2)
    (Transposition.transposition 0 1)

example : scalarDeterminant 3 (matrixOfFn fun row column => three row (arrangement.forward column)) =
    columnSwapsSign (Factorization.swaps
      (Factorization.indices 3) arrangement.reverse) * scalarDeterminant 3 three :=
  columns_bijection three arrangement

example : (columnSwapsSign (Factorization.swaps
    (Factorization.indices 3) arrangement.reverse) : Canonical) = 1 := by
  decide +kernel

example : scalarDeterminant 3 (matrixOfFn fun row column => three row (arrangement.forward column)) =
    columnSwapsSign (Factorization.swaps
      (Factorization.indices 3)
        (Bijection.ofInjectiveEndomap arrangement.forward
          (Bijection.forward_injective arrangement)).reverse) * scalarDeterminant 3 three :=
  columns_injective three arrangement.forward (Bijection.forward_injective arrangement)

example : scalarDeterminant 3 (mul three three) = scalarDeterminant 3 three * scalarDeterminant 3 three :=
  scalarDeterminant_mul three three

example (a b : SquareMatrix Canonical 0) :
    scalarDeterminant 0 (mul a b) = scalarDeterminant 0 a * scalarDeterminant 0 b :=
  scalarDeterminant_mul a b

private def complexMatrix : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if row = 0 then
    (if column = 0 then ⟨0, 1⟩ else 1) else (if column = 0 then 2 else ⟨1, 1⟩)

example : scalarDeterminant 2 complexMatrix = ⟨-3, 1⟩ := by decide +kernel

example : scalarDeterminant 2 (matrixOfFn fun row column => conj (complexMatrix row column)) =
    conj (scalarDeterminant 2 complexMatrix) := scalarDeterminant_conj complexMatrix

example : scalarDeterminant 2 (matrixOfFn fun row column => conj (complexMatrix row column)) =
    ⟨-3, -1⟩ := by decide +kernel

example : scalarDeterminant 3 (swapRows three 2) =
    (if (0 : Fin 3) = 2 then (1 : Canonical) else -1) * scalarDeterminant 3 three :=
  scalarDeterminant_swapRows three 2

example : scalarDeterminant 3 (swapRows three 2) = -2 := by decide +kernel

example : scalarDeterminant 3 (swapRows three 0) = scalarDeterminant 3 three := by
  have result := scalarDeterminant_swapRows three 0
  change scalarDeterminant 3 (swapRows three 0) = 1 * scalarDeterminant 3 three at result
  rw [one_mul] at result
  exact result

example : scalarDeterminant 2 (mul (shear 0 1 ⟨0, 1⟩) complexMatrix) =
    scalarDeterminant 2 complexMatrix :=
  scalarDeterminant_shear_mul complexMatrix 0 1 (by decide) ⟨0, 1⟩

example : scalarDeterminant 2 (Rectangular.transpose complexMatrix) =
    scalarDeterminant 2 complexMatrix := scalarDeterminant_transpose complexMatrix

example (matrix : SquareMatrix Canonical 0) :
    scalarDeterminant 0 (Rectangular.transpose matrix) =
      scalarDeterminant 0 matrix := scalarDeterminant_transpose matrix

private def singularMatrix : SquareMatrix Canonical 2 := matrixOfFn fun row column =>
  if column = 0 then (if row = 0 then 1 else 2) else (if row = 0 then 1 else 2)

example : scalarDeterminant 2 (Rectangular.transpose singularMatrix) =
    scalarDeterminant 2 singularMatrix := scalarDeterminant_transpose singularMatrix

example : scalarDeterminant 2 singularMatrix = 0 := by decide +kernel

example : scalarDeterminant 2 (adjoint complexMatrix) = conj (scalarDeterminant 2 complexMatrix) :=
  scalarDeterminant_adjoint complexMatrix

example : scalarDeterminant 2 (mul (mul (adjoint (shear 0 1 ⟨0, 1⟩)) complexMatrix) (shear 0 1 ⟨0, 1⟩)) =
    conj (scalarDeterminant 2 (shear 0 1 ⟨0, 1⟩)) * scalarDeterminant 2 complexMatrix *
      scalarDeterminant 2 (shear 0 1 ⟨0, 1⟩) :=
  scalarDeterminant_congruence (shear 0 1 ⟨0, 1⟩) complexMatrix

example : scalarDeterminant 2 (mul (mul (adjoint (shear 0 1 ⟨0, 1⟩)) complexMatrix) (shear 0 1 ⟨0, 1⟩)) =
    ⟨-3, 1⟩ := by decide +kernel

example : Blocks.head left *
    scalarDeterminant 1 (Schur.schur left) =
      Blocks.head left ^ 1 * scalarDeterminant 2 left :=
  scalarDeterminant_schur left 1 (by decide +kernel)

example : scalarDeterminant 1 (Schur.schur left) = -2 := by
  decide +kernel

example : Blocks.head complexMatrix *
    scalarDeterminant 1 (Schur.schur complexMatrix) =
      Blocks.head complexMatrix ^ 1 * scalarDeterminant 2 complexMatrix :=
  scalarDeterminant_schur complexMatrix ⟨0, -1⟩ (by decide +kernel)

example : scalarDeterminant 1 (Schur.schur complexMatrix) = ⟨-3, 1⟩ := by
  decide +kernel

example : Blocks.head singularMatrix *
    scalarDeterminant 1 (Schur.schur singularMatrix) =
      Blocks.head singularMatrix ^ 1 * scalarDeterminant 2 singularMatrix :=
  scalarDeterminant_schur singularMatrix 1 (by decide +kernel)

example (matrix : SquareMatrix Canonical 1) (inverse : Canonical)
    (unit : Blocks.head matrix * inverse = 1) :
    Blocks.head matrix *
      scalarDeterminant 0 (Schur.schur matrix) =
        Blocks.head matrix ^ 0 * scalarDeterminant 1 matrix :=
  scalarDeterminant_schur matrix inverse unit

private def upperUnit : SquareMatrix Canonical 2 := matrixOfFn fun row column =>
  if row = column then 1 else if row.val < column.val then 2 else 0

example : scalarDeterminant 2 upperUnit = 1 := by
  apply scalarDeterminant_unitUpper upperUnit <;> decide +kernel

example : scalarDeterminant 2 (Rectangular.transpose upperUnit) = 1 := by
  apply scalarDeterminant_unitLower (Rectangular.transpose upperUnit) <;> decide +kernel

example (matrix : SquareMatrix Canonical 0) : scalarDeterminant 0 matrix = 1 := by
  apply scalarDeterminant_unitUpper matrix <;> intro index <;> exact Fin.elim0 index

private def blockAA : SquareMatrix Canonical 1 := matrixOfFn fun _ _ => 2

private def blockAB : Rectangular Canonical 1 2 :=
  Rectangular.ofFn fun _ column => if column = 0 then 1 else 3

private def blockBA : Rectangular Canonical 2 1 :=
  Rectangular.ofFn fun row _ => if row = 0 then 4 else 5

private def blockBB : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if row = column then (if row = 0 then 2 else 3) else
    (if row = 0 then 1 else 0)

/-- The two-dimensional upper-unit matrix with negated off-diagonal entry. -/
private def upperUnitInverse : SquareMatrix Canonical 2 := matrixOfFn fun row column =>
  if row = column then 1 else if row.val < column.val then -2 else 0

/-- Four entry comparisons identify two structural two-dimensional matrices. -/
private theorem matrixTwoExt (first second : SquareMatrix Canonical 2)
    (h00 : first 0 0 = second 0 0) (h01 : first 0 1 = second 0 1)
    (h10 : first 1 0 = second 1 0) (h11 : first 1 1 = second 1 1) : first = second := by
  apply Rectangular.ext
  intro row column
  refine Purelib.Data.Fin.cases_induction ?_ (fun row => ?_) row
  · refine Purelib.Data.Fin.cases_induction ?_ (fun column => ?_) column
    · exact h00
    · refine Purelib.Data.Fin.cases_induction ?_ (fun column => Fin.elim0 column) column
      exact h01
  · refine Purelib.Data.Fin.cases_induction ?_ (fun row => Fin.elim0 row) row
    refine Purelib.Data.Fin.cases_induction ?_ (fun column => ?_) column
    · exact h10
    · refine Purelib.Data.Fin.cases_induction ?_ (fun column => Fin.elim0 column) column
      exact h11

/-- The original upper-unit matrix and its explicit two-sided unit-scaled inverse. -/
private def upperUnitCertificate : Inverse.Scaled.Basic.ScaledInverse upperUnit where
  scalar := 1
  inverse := upperUnitInverse
  left_identity := by
    apply matrixTwoExt <;> decide +kernel
  right_identity := by
    apply matrixTwoExt <;> decide +kernel

/-- The same inverse cache multiplied by two is a scaled inverse at scalar two. -/
private def upperUnitScaled : Inverse.Scaled.Basic.ScaledInverse upperUnit where
  scalar := 2
  inverse := Arithmetic.scale 2 upperUnitInverse
  left_identity := by
    apply matrixTwoExt <;> decide +kernel
  right_identity := by
    apply matrixTwoExt <;> decide +kernel

/-- The retained scalar two is nonzero. -/
private theorem upperUnitScaled_nonzero : upperUnitScaled.scalar ≠ 0 := by decide +kernel

/-- The original empty matrix has a two-sided scaled inverse with scalar two. -/
private def emptyScaled : Inverse.Scaled.Basic.ScaledInverse
    (Multiplication.scaleIdentity (n := 0) (1 : Canonical)) where
  scalar := 2
  inverse := Multiplication.scaleIdentity 1
  left_identity := by
    apply Rectangular.ext
    intro row
    exact Fin.elim0 row
  right_identity := by
    apply Rectangular.ext
    intro row
    exact Fin.elim0 row

/-- The empty matrix's retained scalar two is nonzero. -/
private theorem emptyScaled_nonzero : emptyScaled.scalar ≠ 0 := by decide +kernel

example : (upperUnitScaled.normalize upperUnitScaled_nonzero).scalar = 1 := rfl

example : (upperUnitScaled.normalize upperUnitScaled_nonzero).inverse 0 1 = -2 := by decide +kernel

example : scalarDeterminant 2 upperUnit ≠ 0 :=
  scalarDeterminant_ne_zero_of_scaledInverse upperUnitScaled upperUnitScaled_nonzero

example : scalarDeterminant 2 (upperUnitScaled.normalize upperUnitScaled_nonzero).inverse =
    (scalarDeterminant 2 upperUnit)⁻¹ :=
  scalarDeterminant_normalized_inverse upperUnitScaled upperUnitScaled_nonzero

example : scalarDeterminant 0 (Multiplication.scaleIdentity (n := 0) (1 : Canonical)) ≠ 0 :=
  scalarDeterminant_ne_zero_of_scaledInverse emptyScaled emptyScaled_nonzero

example : scalarDeterminant 3 (Blocks.block blockAA blockAB blockBA upperUnit) =
    scalarDeterminant 1 (Rectangular.ofFn fun i j =>
      blockAA i j - Rectangular.mul blockAB
        (Rectangular.mul (upperUnitScaled.normalize upperUnitScaled_nonzero).inverse blockBA) i j) *
          scalarDeterminant 2 upperUnit :=
  scalarDeterminant_blockSchur_scaled blockAA blockAB blockBA upperUnit upperUnitScaled upperUnitScaled_nonzero

example (aa : SquareMatrix Canonical 1) (ab : Rectangular Canonical 1 0)
    (ba : Rectangular Canonical 0 1) :
    scalarDeterminant (1 + 0) (Blocks.block aa ab ba (Multiplication.scaleIdentity 1)) =
      scalarDeterminant 1 (Rectangular.ofFn fun i j =>
        aa i j - Rectangular.mul ab (Rectangular.mul (emptyScaled.normalize emptyScaled_nonzero).inverse ba) i j) *
          scalarDeterminant 0 (Multiplication.scaleIdentity 1) :=
  scalarDeterminant_blockSchur_scaled aa ab ba (Multiplication.scaleIdentity 1) emptyScaled emptyScaled_nonzero

example : scalarDeterminant 3 (Blocks.block blockAA blockAB blockBA upperUnit) =
    scalarDeterminant 1 (Rectangular.ofFn fun i j =>
      blockAA i j - Rectangular.mul blockAB (Rectangular.mul upperUnitInverse blockBA) i j) *
        scalarDeterminant 2 upperUnit :=
  scalarDeterminant_blockSchur blockAA blockAB blockBA upperUnit upperUnitCertificate rfl

example : scalarDeterminant 3 (Blocks.block (matrixOfFn fun _ _ => 0 : SquareMatrix Canonical 1)
    (Rectangular.ofFn fun _ _ => 0) blockBA upperUnit) =
    scalarDeterminant 1 (Rectangular.ofFn fun i j =>
      (0 : Canonical) - Rectangular.mul (Rectangular.ofFn fun _ _ => 0)
        (Rectangular.mul upperUnitInverse blockBA) i j) * scalarDeterminant 2 upperUnit :=
  scalarDeterminant_blockSchur (matrixOfFn fun _ _ => 0)
    (Rectangular.ofFn fun _ _ => 0) blockBA upperUnit upperUnitCertificate rfl

example : scalarDeterminant 3 (Blocks.block (matrixOfFn fun _ _ => 0 : SquareMatrix Canonical 1)
    (Rectangular.ofFn fun _ _ => 0) blockBA upperUnit) = 0 := by decide +kernel

example : scalarDeterminant 3
    (Blocks.block blockBB blockBA (Rectangular.ofFn fun _ _ => 0) blockAA) =
    scalarDeterminant 2 blockBB * scalarDeterminant 1 blockAA :=
  scalarDeterminant_blockUpper 2 1 blockBB blockBA blockAA

example : scalarDeterminant 3
    (Blocks.block (matrixOfFn fun _ _ => 0 : SquareMatrix Canonical 2)
      blockBA (Rectangular.ofFn fun _ _ => 0) blockAA) =
    scalarDeterminant 2 (matrixOfFn fun _ _ => 0 : SquareMatrix Canonical 2) *
      scalarDeterminant 1 blockAA :=
  scalarDeterminant_blockUpper 2 1 (matrixOfFn fun _ _ => 0) blockBA blockAA

example (aa : SquareMatrix Canonical 0) (ab : Rectangular Canonical 0 2) :
    scalarDeterminant (0 + 2) (Blocks.block aa ab (Rectangular.ofFn fun _ _ => 0) blockBB) =
      scalarDeterminant 0 aa * scalarDeterminant 2 blockBB :=
  scalarDeterminant_blockUpper 0 2 aa ab blockBB

example (ab : Rectangular Canonical 2 0) (bb : SquareMatrix Canonical 0) :
    scalarDeterminant (2 + 0) (Blocks.block blockBB ab (Rectangular.ofFn fun _ _ => 0) bb) =
      scalarDeterminant 2 blockBB * scalarDeterminant 0 bb :=
  scalarDeterminant_blockUpper 2 0 blockBB ab bb

example : Minor.scalarFirstColumnMinor
    (matrixOfFn fun i j => Blocks.block blockBB blockBA blockAB blockAA
      (Fin.cast (Nat.succ_add 1 1).symm i) (Fin.cast (Nat.succ_add 1 1).symm j))
    (Fin.cast (Nat.succ_add 1 1) (Fin.castAdd 1 (0 : Fin 2))) =
    Blocks.block (Minor.scalarFirstColumnMinor blockBB 0)
      (Rectangular.ofFn fun row column => blockBA (Purelib.Data.Fin.skipIndex 0 row) column)
      (Rectangular.ofFn fun row column => blockAB row column.succ) blockAA :=
  Blocks.firstColumnMinor_block blockBB blockBA blockAB blockAA 0

example : scalarDeterminant 3 (Blocks.diagonal 0 blockBB) =
    0 * scalarDeterminant 2 blockBB :=
  scalarDeterminant_diagonal 0 blockBB

example (corner : Canonical) (tail : SquareMatrix Canonical 0) :
    scalarDeterminant 1 (Blocks.diagonal corner tail) = corner * scalarDeterminant 0 tail :=
  scalarDeterminant_diagonal corner tail

example : Blocks.block blockAA blockAB blockBA blockBB 0 2 = 3 := by decide +kernel

example : scalarDeterminant 3 (Blocks.block (Multiplication.scaleIdentity 1) blockAB
    (Rectangular.ofFn fun _ _ => 0) (Multiplication.scaleIdentity 1)) = 1 :=
  scalarDeterminant_blockUpperUnit blockAB

example : scalarDeterminant 3 (Blocks.block (Multiplication.scaleIdentity 1)
    (Rectangular.ofFn fun _ _ => 0) blockBA (Multiplication.scaleIdentity 1)) = 1 :=
  scalarDeterminant_blockLowerUnit blockBA

example : mul (Blocks.block blockAA blockAB blockBA blockBB) (Blocks.block blockAA blockAB blockBA blockBB) =
    Blocks.block
      (Rectangular.ofFn fun i j => Rectangular.mul blockAA blockAA i j + Rectangular.mul blockAB blockBA i j)
      (Rectangular.ofFn fun i j => Rectangular.mul blockAA blockAB i j + Rectangular.mul blockAB blockBB i j)
      (Rectangular.ofFn fun i j => Rectangular.mul blockBA blockAA i j + Rectangular.mul blockBB blockBA i j)
      (Rectangular.ofFn fun i j => Rectangular.mul blockBA blockAB i j + Rectangular.mul blockBB blockBB i j) :=
  Blocks.block_mul blockAA blockAB blockBA blockBB blockAA blockAB blockBA blockBB
