module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootIncidence
public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Reality
public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
public import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity
public import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Reduction
public import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Kernel
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Inverse
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Perturbation
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Endpoint
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Prepare
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Reality
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Roots
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Clearance
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Realization
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Readback
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Ownership
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Selection
-- This regression reduces the original ordered RootIndex.enumerate body.
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
public import Purelib.RootIsolation.Subdivision.WindingOne
public import Purelib.NumberTheory.SquareClass.Gaussian.Nonsquare
public import TestPurelib.RootIsolation.Power
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.GaussianColumn
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Gaussian.Components.Projection
public import Purelib.Approximation.Gaussian.Geometric.Comparison
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Polynomial.Dense.Gaussian.Roots.Certificate
public import Purelib.Polynomial.Power.Gaussian.Squarefree
public import Purelib.Polynomial.Clearance.Box.Line.Bezout
public import Purelib.Polynomial.Clearance.Box.Boundary.Lines
public import Purelib.Polynomial.Dense.Rational.Bezout.GCD
public import Purelib.Polynomial.Dense.Gaussian.Path.Axis
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Approximation.Gaussian.Sequence.Constant
public import Purelib.Geometry.Rational.Box.Point
import Purelib.Tactic.Ring
public import Purelib.Algebra.FiniteSum.Fin

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Exact inertia of a nondiagonal matrix and its sheared congruence. -/

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.Approximation
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity
open Purelib.Riemann
open Purelib.Riemann.RootContinuation.CoherentRoot (PointComparison PointSeparation)
open Purelib.Data.Gaussian.Components
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open TestPurelib.RootIsolation.Power (squarePolynomial ambient powerInput squareInitial)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.Polynomial.Approximation.Gaussian.Localization
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

namespace TestPurelib.LinearAlgebra.Matrix.HermitianInertia

/-- Shared Hermitian inertia test fixture `matrix`. -/
@[expose] public def matrix : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if row = column then 0 else 1

/-- Shared Hermitian inertia test fixture `hermitian`. -/
public theorem hermitian : IsHermitian matrix := by
  intro row column
  change matrixOfFn (fun row column : Fin 2 => if row = column then (0 : Canonical) else 1) row column =
    conj (matrixOfFn (fun row column : Fin 2 => if row = column then (0 : Canonical) else 1) column row)
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases equal : row = column
  · rw [ite_eq_left equal, ite_eq_left equal.symm]
    rfl
  · rw [ite_eq_right equal, ite_eq_right (Ne.symm equal)]
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · exact neg_zero.symm

private def basis : SquareMatrix Canonical 2 := shear 0 1 (conj (matrix 0 1))

private def moved : SquareMatrix Canonical 2 := mul (mul (adjoint basis) matrix) basis

private theorem movedHermitian : IsHermitian moved := congruence basis hermitian

/-- Shared Hermitian inertia test fixture `original`. -/
@[expose] public def original : Diagonalization matrix := Diagonalization.build matrix hermitian
private def transformed : Diagonalization moved := Diagonalization.build moved movedHermitian

example : original.signCounts = ⟨1, 1, 0⟩ := by decide +kernel

example : transformed.signCounts = ⟨1, 1, 0⟩ := by decide +kernel

example : original.signCounts = transformed.signCounts := by
  exact Diagonalization.signCounts_congruence hermitian
    (pivotShearInverse matrix 0 1 (by decide +kernel) (by decide +kernel)) rfl original transformed

example (z : Canonical) (vector : Purelib.Data.Vector Canonical 2) :
    z.im ^ 2 * Norm.vector vector ≤
      Norm.vector
        (vectorOfFn fun index => matrixVector matrix vector index - z * vector index) :=
  shifted_action_norm_lower hermitian z vector

private def emptyMatrix : SquareMatrix Canonical 0 :=
  matrixOfFn fun row => Fin.elim0 row

example (z : Canonical) (vector : Purelib.Data.Vector Canonical 0) :
    z.im ^ 2 * Norm.vector vector ≤
      Norm.vector
        (vectorOfFn fun index => matrixVector emptyMatrix vector index - z * vector index) :=
  shifted_action_norm_lower (fun row => Fin.elim0 row) z vector

example (z : Canonical) (vector : Purelib.Data.Vector Canonical 2) :
    z.im ^ 2 * Norm.vector vector ≤
      (quadraticForm (gram (shifted matrix z)) vector).re :=
  shifted_gram_quadratic_lower hermitian z vector

example (z : Canonical) : z.im ^ 2 ≤ (gram (shifted matrix z) 0 0).re :=
  shifted_gram_diagonal_lower hermitian z 0

example (z : Canonical) (positive : 0 < z.im ^ 2) : gram (shifted matrix z) 0 0 ≠ 0 :=
  diagonal_ne_zero _ _ positive (shifted_gram_quadratic_lower hermitian z) 0

example (z : Canonical) (positive : 0 < z.im ^ 2) :
    ∃ reduction : LeadingReduction (gram (shifted matrix z)),
      ∀ vector : Purelib.Data.Vector Canonical 1,
        z.im ^ 2 * Norm.vector vector ≤
          (quadraticForm reduction.tail vector).re := by
  have gramHermitian : IsHermitian (gram (shifted matrix z)) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have pivot := diagonal_ne_zero (gram (shifted matrix z)) (z.im ^ 2) positive
    (shifted_gram_quadratic_lower hermitian z) 0
  let reduction := LeadingReduction.build (gram (shifted matrix z)) gramHermitian pivot
  refine ⟨reduction, ?_⟩
  exact reduction.tail_coercive (z.im ^ 2)
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.sq_nonneg_direct z.im)
    (shifted_gram_quadratic_lower hermitian z)

example : (scalarDeterminant 2 (gram matrix)).re =
    normSq
      (scalarDeterminant 2 matrix) :=
  scalarDeterminant_gram_re matrix

example : (scalarDeterminant 0 (gram emptyMatrix)).re =
    normSq
      (scalarDeterminant 0 emptyMatrix) :=
  scalarDeterminant_gram_re emptyMatrix

example : (scalarDeterminant 1
      (gram (matrixOfFn fun _ _ => (1 : Canonical)))).re =
    normSq
      (scalarDeterminant 1
        (matrixOfFn fun _ _ => (1 : Canonical))) :=
  scalarDeterminant_gram_re _

example (z : Canonical) :
    (z.im ^ 2) ^ 2 ≤
      normSq (scalarDeterminant 2 (shifted matrix z)) :=
  shifted_determinant_lower hermitian z

example (z : Canonical) :
    (z.im ^ 2) ^ 0 ≤
      normSq (scalarDeterminant 0 (shifted emptyMatrix z)) :=
  shifted_determinant_lower (fun row => Fin.elim0 row) z

example (z : Canonical) :
    (z.im ^ 2) ^ 1 ≤ normSq
      (scalarDeterminant 1 (shifted (matrixOfFn fun _ _ => (1 : Canonical)) z)) := by
  apply shifted_determinant_lower
  intro _ _
  rw [matrixOfFn_apply, matrixOfFn_apply]
  decide +kernel

private def singularMatrix : SquareMatrix Canonical 2 := matrixOfFn fun _ _ => 1

private theorem singularHermitian : IsHermitian singularMatrix := by
  intro row column
  change matrixOfFn (fun _ _ : Fin 2 => (1 : Canonical)) row column =
    conj (matrixOfFn (fun _ _ : Fin 2 => (1 : Canonical)) column row)
  rw [matrixOfFn_apply, matrixOfFn_apply]
  decide +kernel

private def singularDiagonalization : Diagonalization singularMatrix :=
  Diagonalization.build singularMatrix singularHermitian

example : singularDiagonalization.diagonal 1 1 = 0 := by decide +kernel

example : (match singularDiagonalization.scanZero with
    | .found index _ => index.val == 1
    | .clear _ => false) = true := by decide +kernel

example : (match original.scanZero with
    | .found _ _ => false
    | .clear _ => true) = true := by decide +kernel

example : matrixVector singularMatrix (singularDiagonalization.coordinateVector 1) =
    vectorOfFn (fun _ => 0) :=
  singularDiagonalization.matrix_coordinateVector_zero 1 (by decide +kernel)

example : singularDiagonalization.coordinateVector 1 ≠ vectorOfFn (fun _ => 0) :=
  singularDiagonalization.coordinateVector_ne_zero 1

example : (Diagonalization.build emptyMatrix (fun row => Fin.elim0 row)).basisInverse.scalar = 1 :=
  (Diagonalization.build emptyMatrix (fun row => Fin.elim0 row)).basisInverse_scalar

example : (match singularDiagonalization.prepareInverse with
    | .singular index _ => index.val == 1
    | .invertible _ => false) = true := by decide +kernel

example : (match original.prepareInverse with
    | .singular _ _ => false
    | .invertible clear => if clear.inverse.val.inverse 0 1 = 1 then true else false) = true := by
  decide +kernel

example : (match (Diagonalization.build emptyMatrix (fun row => Fin.elim0 row)).prepareInverse with
    | .singular _ _ => false
    | .invertible clear => if clear.inverse.val.scalar = 1 then true else false) = true := by
  decide +kernel

example : (match original.prepareInverse with
    | .singular _ _ => false
    | .invertible clear => if clear.actionGap = (1 : Rational) / 5
        then true else false) = true := by decide +kernel

example : (match (Diagonalization.build emptyMatrix (fun row => Fin.elim0 row)).prepareInverse with
    | .singular _ _ => false
    | .invertible clear => if clear.actionGap = 1 then true else false) = true := by decide +kernel

example (clear : Diagonalization.ClearInverse original)
    (vector : Purelib.Data.Vector Canonical 2) :
    clear.actionGap * Norm.vector vector ≤ Norm.vector (matrixVector matrix vector) :=
  clear.actionGap_lower vector

example (clear : Diagonalization.ClearInverse original) :
    clear.diagonal = original.diagonalInverseFrom clear.reciprocals clear.reciprocals_eq clear.nonzero :=
  clear.diagonal_eq

example (clear : Diagonalization.ClearInverse original) :
    clear.inverse = original.matrixInverseFrom clear.diagonal := clear.inverse_eq

private def originalClear : Diagonalization.ClearInverse original :=
  original.prepareClear (by decide +kernel)

/-- Shared Hermitian inertia test fixture `candidate`. -/
@[expose] public def candidate : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if row = column then 0 else ⟨19 / 20, 0⟩

/-- Shared Hermitian inertia test fixture `error`. -/
@[expose] public def error : SquareMatrix Canonical 2 :=
  matrixOfFn fun row column => if row = column then 0 else ⟨1 / 20, 0⟩

private theorem candidateHermitian : IsHermitian candidate := by
  intro row column
  unfold candidate
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases same : row = column
  · rw [ite_eq_left same, ite_eq_left same.symm]
    decide +kernel
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
    decide +kernel

private theorem candidateSame : matrix = SquareMatrix.add candidate error := by
  apply SquareMatrix.matrix_ext
  intro row column
  rw [SquareMatrix.add_apply]
  unfold matrix candidate error
  rw [matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
  by_cases same : row = column
  · rw [ite_eq_left same, ite_eq_left same, ite_eq_left same]
    decide +kernel
  · rw [ite_eq_right same, ite_eq_right same, ite_eq_right same]
    decide +kernel

private theorem candidateSmall :
    4 * ((2 : Rational) * Norm.matrix error) ≤ originalClear.actionGap := by
  decide +kernel

example (vector : Purelib.Data.Vector Canonical 2) :
    (originalClear.actionGap / 4) * Norm.vector vector ≤
      Norm.vector (matrixVector candidate vector) :=
  originalClear.perturbation_action_lower candidate error candidateSame candidateSmall vector

private def candidateInverse :=
  originalClear.perturbationInverse candidate error candidateHermitian candidateSame candidateSmall

example : candidateInverse.inverse.val.scalar = 1 := candidateInverse.inverse.property

example : candidateInverse.inverse.val.inverse 0 1 = ⟨20 / 19, 0⟩ := by decide +kernel

example : originalClear.shiftRadiusSq = (1 : Rational) / 100 := by
  decide +kernel

private def shiftedInverse := originalClear.shiftInverse hermitian (1 / 20) (by decide +kernel)

example : shiftedInverse.inverse.val.scalar = 1 := shiftedInverse.inverse.property

private def shiftedColumn : Purelib.Data.Vector Canonical 2 :=
  vectorOfFn fun index => if index = 0 then ⟨400 / 399, 0⟩ else ⟨20 / 399, 0⟩

private theorem shiftedColumnSolves :
    matrixVector (shifted matrix (⟨1 / 20, 0⟩ : Canonical)) shiftedColumn =
      Purelib.LinearAlgebra.Matrix.Inverse.Scaled.GaussianColumn.unitColumn 1 := by
  apply Purelib.Data.Vector.Basic.vector_ext
  intro row
  rw [shifted_matrixVector_apply]
  unfold Purelib.LinearAlgebra.Matrix.Inverse.Scaled.GaussianColumn.unitColumn
  rw [Purelib.Data.Vector.Basic.vectorOfFn_apply]
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) row
  · decide +kernel
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
    decide +kernel

example : shiftedInverse.inverse.val.inverse 0 1 = ⟨400 / 399, 0⟩ := by
  have nonzero : shiftedInverse.inverse.val.scalar ≠ 0 := by
    rw [shiftedInverse.inverse.property]
    decide +kernel
  have read := Purelib.LinearAlgebra.Matrix.Inverse.Scaled.GaussianColumn.solution_eq_column
    (shifted matrix (⟨1 / 20, 0⟩ : Canonical)) shiftedInverse.inverse.val nonzero 1
    shiftedColumn shiftedColumnSolves 0
  rw [shiftedInverse.inverse.property] at read
  have inverseOne : (1 : Canonical)⁻¹ = 1 := by decide +kernel
  rw [inverseOne, one_mul] at read
  exact read.symm

example : shifted matrix (⟨1 / 20, 0⟩ : Canonical) 0 0 = ⟨-(1 / 20), 0⟩ := by
  unfold shifted
  rw [SquareMatrix.add_apply, Purelib.LinearAlgebra.Matrix.Multiplication.scaleIdentity_apply, ite_eq_left rfl]
  have diagonal : matrix 0 0 = 0 := by decide +kernel
  rw [diagonal, zero_add]
  decide +kernel

example : mul shiftedInverse.inverse.val.inverse (shifted matrix (⟨1 / 20, 0⟩ : Canonical)) =
    Purelib.LinearAlgebra.Matrix.Multiplication.scaleIdentity 1 := by
  rw [shiftedInverse.inverse.val.left_identity, shiftedInverse.inverse.property]

private def emptyClear :=
  (Diagonalization.build emptyMatrix (fun row => Fin.elim0 row)).prepareClear (fun index => Fin.elim0 index)

example : emptyClear.shiftRadiusSq = 1 / 4 := by decide +kernel

example : (emptyClear.shiftInverse (fun row => Fin.elim0 row) 0 (by decide +kernel)).inverse.val.scalar = 1 :=
  (emptyClear.shiftInverse (fun row => Fin.elim0 row) 0 (by decide +kernel)).inverse.property

private def preparedOriginal := Diagonalization.prepareEndpoint matrix hermitian
private def preparedSingular := Diagonalization.prepareEndpoint singularMatrix singularHermitian
private def preparedEmpty := Diagonalization.prepareEndpoint emptyMatrix (fun row => Fin.elim0 row)

example : (match preparedOriginal.outcome with
    | .singular _ _ => false
    | .clear clear => if clear.radiusSq = 1 / 100 then true else false) = true := by decide +kernel

example : (match preparedSingular.outcome with
    | .singular index _ => index.val == 1
    | .clear _ => false) = true := by decide +kernel

example : (match preparedEmpty.outcome with
    | .singular _ _ => false
    | .clear clear => if clear.radiusSq = 1 / 4 then true else false) = true := by decide +kernel

example (clear : Diagonalization.EndpointClear preparedOriginal.diagonalization) :
    0 < clear.radiusSq := clear.radiusSq_pos

example (clear : Diagonalization.EndpointClear preparedOriginal.diagonalization)
    (small : normSq (⟨1 / 20, 0⟩ : Canonical) ≤ clear.radiusSq) :
    (clear.shiftInverse hermitian (1 / 20) small).inverse.val.scalar = 1 :=
  (clear.shiftInverse hermitian (1 / 20) small).inverse.property

example (index : Fin 2) (zero : preparedSingular.diagonalization.diagonal index index = 0) :
    matrixVector singularMatrix (preparedSingular.diagonalization.coordinateVector index) =
      vectorOfFn (fun _ => 0) :=
  preparedSingular.diagonalization.matrix_coordinateVector_zero index zero

example (index : Fin 2) : preparedSingular.diagonalization.coordinateVector index ≠
    vectorOfFn (fun _ => 0) :=
  preparedSingular.diagonalization.coordinateVector_ne_zero index

open Purelib.LinearAlgebra.Matrix.Hermitian.Path

private def polynomialPiece : RawPiece 2 :=
  ⟨0, 1, matrixOfFn fun row column => ⟨[if row = column then 0 else 1]⟩⟩

private def badPiece : RawPiece 2 :=
  ⟨0, 1, matrixOfFn fun row column => ⟨[if row = 0 ∧ column = 1 then 1 else 0]⟩⟩

/-- Shared Hermitian inertia test fixture `emptyPiece`. -/
@[expose] public def emptyPiece : RawPiece 0 :=
  ⟨0, 1, matrixOfFn fun row => Fin.elim0 row⟩

example : (match checkPiece polynomialPiece with
    | .valid _ _ => true | _ => false) = true := by decide +kernel

example : (match checkPiece badPiece with
    | .nonHermitian row column _ => if row = 0 ∧ column = 1 then true else false
    | _ => false) = true := by decide +kernel

example : (match checkPiece emptyPiece with
    | .valid _ _ => true | _ => false) = true := by decide +kernel

example (h : CoefficientHermitian polynomialPiece) :
    IsHermitian (polynomialPiece.eval 0) := polynomialPiece.eval_hermitian h 0

example (h : CoefficientHermitian polynomialPiece) := polynomialPiece.prepareAt h 0

example : (match checkPiece polynomialPiece with
    | .valid _ h =>
      match (polynomialPiece.prepareAt h 0).outcome with
      | .clear _ => true
      | .singular _ _ => false
    | _ => false) = true := by decide +kernel

/-- Shared Hermitian inertia test fixture `firstPiece`. -/
@[expose] public def firstPiece : RawPiece 1 :=
  ⟨0, 1, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

/-- Shared Hermitian inertia test fixture `secondPiece`. -/
@[expose] public def secondPiece : RawPiece 1 :=
  ⟨1, 2, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

/-- Shared Hermitian inertia test fixture `mismatchedPiece`. -/
@[expose] public def mismatchedPiece : RawPiece 1 :=
  ⟨1, 2, matrixOfFn fun _ _ => ⟨[0]⟩⟩

private def unorderedPiece : RawPiece 1 :=
  ⟨1, 0, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

example : (match checkChain [firstPiece, secondPiece] with
    | .ok _ => true | .error _ => false) = true := by decide +kernel

example : (match checkChain [firstPiece, mismatchedPiece] with
    | .error (.entryMismatch _ _ _) => true | _ => false) = true := by decide +kernel

example : (match checkChain [unorderedPiece] with
    | .error (.unordered _) => true | _ => false) = true := by decide +kernel

example : (match checkChain ([] : List (RawPiece 0)) with
    | .error .empty => true | _ => false) = true := by decide +kernel

example : (match checkChain [emptyPiece] with
    | .ok _ => true | .error _ => false) = true := by decide +kernel

/-- Shared Hermitian inertia test fixture `nondiagonalFirst`. -/
@[expose] public def nondiagonalFirst : RawPiece 2 :=
  ⟨0, 1, matrixOfFn fun row column => if row = column then ⟨[1, 0]⟩ else ⟨[1]⟩⟩

/-- Shared Hermitian inertia test fixture `nondiagonalSecond`. -/
@[expose] public def nondiagonalSecond : RawPiece 2 :=
  ⟨1, 2, matrixOfFn fun row column => if row = column then ⟨[1, 0]⟩ else ⟨[1]⟩⟩

/-- Shared Hermitian inertia test fixture `nondiagonalFirstHermitian`. -/
public theorem nondiagonalFirstHermitian : CoefficientHermitian nondiagonalFirst := by
  intro row column
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) row
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) column
    · decide +kernel
    · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
      decide +kernel
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
    refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) column
    · decide +kernel
    · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
      decide +kernel

private theorem emptyPieceHermitian : CoefficientHermitian emptyPiece :=
  fun row => Fin.elim0 row

example (t : Rational) :
    let spectrum := Characteristic.RationalSpectrum.prepare nondiagonalFirst t
    (spectrum.indices.map (Characteristic.resultMultiplicity spectrum.result)).foldr Nat.add 0 = 2 :=
  (Characteristic.RationalSpectrum.prepare nondiagonalFirst t).weighted

example (t : Rational) :
    let spectrum := Characteristic.RationalSpectrum.prepare emptyPiece t
    (spectrum.indices.map (Characteristic.resultMultiplicity spectrum.result)).foldr Nat.add 0 = 0 :=
  (Characteristic.RationalSpectrum.prepare emptyPiece t).weighted

example (t : Rational) (spectrum : Characteristic.RationalSpectrum nondiagonalFirst t)
    (index : Characteristic.ResultIndex spectrum.result)
    (sample : Nat) :
    ((Characteristic.resultReal spectrum.result spectrum.readbacks index).sample sample).im = 0 :=
  Characteristic.resultReal_im_zero nondiagonalFirstHermitian _ _ index sample

example (t : Rational) (spectrum : Characteristic.RationalSpectrum nondiagonalFirst t)
    (source : Geometric.GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq ((Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
      (source.sample index)) ≤ quarterRadius scale index) :
    (spectrum.locateResidual source scale nonnegative residual).index ∈ spectrum.indices :=
  (spectrum.locateResidual source scale nonnegative residual).mem_indices

example (t : Rational) (spectrum : Characteristic.RationalSpectrum nondiagonalFirst t)
    (source : Geometric.GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq ((Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
      (source.sample index)) ≤ quarterRadius scale index)
    (candidate : Characteristic.ResultIndex spectrum.result)
    (same : Equivalence.NamedEquivalent source.toApproximation.toNamed
      (Characteristic.resultRoot spectrum.result spectrum.readbacks candidate).name) :
    candidate = (spectrum.locateResidual source scale nonnegative residual).index :=
  (spectrum.locateResidual source scale nonnegative residual).unique candidate same

example (t : Rational) (spectrum : Characteristic.RationalSpectrum nondiagonalFirst t)
    (source : Geometric.GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq ((Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
      (source.sample index)) ≤ quarterRadius scale index)
    (location : Characteristic.RationalSpectrum.ResidualCache spectrum source scale nonnegative residual)
    (preprocessing : Compute.PositivePreprocessing (Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise) :
    let retained := location.positive preprocessing factors nonempty pairwise observed
    retained.preparation = Characteristic.sourcePreparation nondiagonalFirst t preprocessing
        source scale nonnegative residual ∧ retained.selection = retained.preparation.select :=
  let retained := location.positive preprocessing factors nonempty pairwise observed
  ⟨retained.preparation_eq, retained.selection_eq⟩

example : (match checkChain [nondiagonalFirst, nondiagonalSecond] with
    | .ok chain =>
      match chain.prepareStart.outcome, chain.prepareEnd.outcome with
      | .clear _, .clear _ => true
      | _, _ => false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [firstPiece, secondPiece] with
    | .ok chain =>
      match chain.prepareStart.outcome with
      | .singular _ _ => true
      | .clear _ => false
    | .error _ => false) = true := by decide +kernel

private def singularEndPiece : RawPiece 1 :=
  ⟨1, 2, matrixOfFn fun _ _ => ⟨[-1, 2]⟩⟩

private def gapPiece : RawPiece 1 :=
  ⟨2, 3, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

private def unorderedTail : RawPiece 1 :=
  ⟨2, 1, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

example : (match checkChain [firstPiece, gapPiece] with
    | .error (.boundsMismatch _) => true | _ => false) = true := by decide +kernel

example : (match checkChain [firstPiece, secondPiece, unorderedTail] with
    | .error (.tail (.tail (.unordered _))) => true | _ => false) = true := by decide +kernel

example : (match checkChain [firstPiece, singularEndPiece] with
    | .ok chain =>
      match chain.prepareEnd.outcome with
      | .singular _ _ => true
      | .clear _ => false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [nondiagonalFirst, nondiagonalSecond] with
    | .ok chain =>
      match (prepareChainEndpoints chain).result with
      | .clear _ _ _ _ => true
      | _ => false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [firstPiece, secondPiece] with
    | .ok chain =>
      match (prepareChainEndpoints chain).result with
      | .startSingular _ _ _ => true
      | _ => false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [nondiagonalFirst, nondiagonalSecond] with
    | .ok chain =>
      if lower : nondiagonalFirst.start ≤ 1 then
        if upper : 1 ≤ chain.lastPiece.stop then
          (chain.locate 1 lower upper).index.val == 0
        else false
      else false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [nondiagonalFirst, nondiagonalSecond] with
    | .ok chain =>
      if lower : nondiagonalFirst.start ≤ 2 then
        if upper : 2 ≤ chain.lastPiece.stop then
          (chain.locate 2 lower upper).index.val == 1
        else false
      else false
    | .error _ => false) = true := by decide +kernel

private def clearStartPiece : RawPiece 1 :=
  ⟨0, 1, matrixOfFn fun _ _ => ⟨[1]⟩⟩

example : (match checkChain [clearStartPiece, singularEndPiece] with
    | .ok chain =>
      match (prepareChainEndpoints chain).result with
      | .endSingular _ _ _ _ _ => true
      | _ => false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [emptyPiece] with
    | .ok chain =>
      match (prepareChainEndpoints chain).result with
      | .clear _ _ _ _ => true
      | _ => false
    | .error _ => false) = true := by decide +kernel

example : (match preparePath [nondiagonalFirst, nondiagonalSecond] with
    | .endpoints _ _ endpoint _ =>
      match endpoint.result with
      | .clear _ _ _ _ => true
      | _ => false
    | .invalid _ _ => false) = true := by decide +kernel

example : (match preparePath [firstPiece, mismatchedPiece] with
    | .invalid (.entryMismatch _ _ _) _ => true
    | _ => false) = true := by decide +kernel

example : Bivariate.Basic.eval
    (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries) 0 0 =
      (-1 : Canonical) := by decide +kernel

example : Bivariate.Basic.eval
    (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries) 0 0 =
      (1 : Canonical) := by decide +kernel

example : (match checkChain [nondiagonalFirst, nondiagonalSecond] with
    | .ok chain =>
      if lower : nondiagonalFirst.start ≤ 1 / 2 then
        if upper : 1 / 2 ≤ chain.lastPiece.stop then
          (chain.locate (1 / 2) lower upper).index.val == 0
        else false
      else false
    | .error _ => false) = true := by decide +kernel

example : (match checkChain [nondiagonalFirst, nondiagonalSecond] with
    | .ok chain =>
      if lower : nondiagonalFirst.start ≤ 3 / 2 then
        if upper : 3 / 2 ≤ chain.lastPiece.stop then
          (chain.locate (3 / 2) lower upper).index.val == 1
        else false
      else false
    | .error _ => false) = true := by decide +kernel

example : (Bivariate.Specialization.atInner 0
    (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize.coeffs =
      [1, 0, -1] := by decide +kernel

example : (Bivariate.Specialization.atInner 0
    (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).normalize.coeffs =
      [1] := by decide +kernel

example (t : Canonical) :
    (Bivariate.Specialization.atInner t
      (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize =
      (PolynomialMatrix.Determinant.determinant 2
        (PolynomialMatrix.Pencil.coefficients
          (PolynomialMatrix.Evaluation.evalMatrix t nondiagonalFirst.entries))).normalize :=
  PolynomialMatrix.Characteristic.normalize_specialization_eq_determinant _ _

example (t : Canonical) :
    Leading.DegreeAtMost
      (Bivariate.Specialization.atInner t
        (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize 2 :=
  PolynomialMatrix.Characteristic.specialization_degreeAtMost _ _

example (t : Canonical) :
    Leading.DegreeAtMost
      (Bivariate.Specialization.atInner t
        (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).normalize 0 :=
  PolynomialMatrix.Characteristic.specialization_degreeAtMost _ _

example (t : Canonical) :
    Leading.LeadingTerm
      (Bivariate.Specialization.atInner t
        (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize 2 1 :=
  PolynomialMatrix.Characteristic.specialization_monicLeading _ _

example (t : Canonical) :
    Leading.LeadingTerm
      (Bivariate.Specialization.atInner t
        (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).normalize 0 1 :=
  PolynomialMatrix.Characteristic.specialization_monicLeading _ _

example (t : Rational) :
    Gaussian.Conjugate.polynomial
        (Bivariate.Specialization.atInner ⟨t, 0⟩
          (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize =
      (Bivariate.Specialization.atInner ⟨t, 0⟩
        (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize :=
  PolynomialMatrix.Characteristic.specialization_real nondiagonalFirst nondiagonalFirstHermitian t

example (t : Rational) :
    Gaussian.Conjugate.polynomial
        (Bivariate.Specialization.atInner ⟨t, 0⟩
          (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).normalize =
      (Bivariate.Specialization.atInner ⟨t, 0⟩
        (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).normalize :=
  PolynomialMatrix.Characteristic.specialization_real emptyPiece emptyPieceHermitian t

example (t : Rational) (coefficient : Canonical)
    (member : coefficient ∈ (Bivariate.Specialization.atInner ⟨t, 0⟩
      (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries)).normalize.coeffs) :
    coefficient.im = 0 :=
  PolynomialMatrix.Characteristic.specialization_coefficient_im_zero nondiagonalFirst nondiagonalFirstHermitian
    t coefficient member

example (z t : Canonical) :
    (Bivariate.Specialization.atInner (Canonical.conj t)
      (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).eval (Canonical.conj z) =
    Canonical.conj ((Bivariate.Specialization.atInner t
      (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries)).eval z) :=
  PolynomialMatrix.Characteristic.eval_conjugate emptyPiece emptyPieceHermitian z t

example (outer : Purelib.Polynomial.Dense.Basic.DensePolynomial Canonical)
    (outerMember : outer ∈ (PolynomialMatrix.Characteristic.polynomial nondiagonalFirst.entries).coeffs)
    (inner : Canonical) (innerMember : inner ∈ outer.coeffs) : inner.im = 0 :=
  PolynomialMatrix.Characteristic.coefficient_im_zero nondiagonalFirst nondiagonalFirstHermitian
    outer outerMember inner innerMember

example (outer : Purelib.Polynomial.Dense.Basic.DensePolynomial Canonical)
    (outerMember : outer ∈ (PolynomialMatrix.Characteristic.polynomial emptyPiece.entries).coeffs)
    (inner : Canonical) (innerMember : inner ∈ outer.coeffs) : inner.im = 0 :=
  PolynomialMatrix.Characteristic.coefficient_im_zero emptyPiece emptyPieceHermitian
    outer outerMember inner innerMember

example (t : Canonical) :
    match PolynomialMatrix.Characteristic.isolate emptyPiece.entries t with
    | .constant _ _ => True
    | _ => False := by
  have shape := PolynomialMatrix.Characteristic.isolate_shape emptyPiece.entries t
  cases observed : PolynomialMatrix.Characteristic.isolate emptyPiece.entries t with
  | zero _ =>
      rw [observed] at shape
      exact shape
  | constant _ _ => exact True.intro
  | positive _ _ _ _ =>
      rw [observed] at shape
      exact (Nat.not_lt_zero _ shape).elim

example (t : Canonical) :=
  PolynomialMatrix.Characteristic.isolate_factors nondiagonalFirst.entries t

example (t : Canonical) :=
  PolynomialMatrix.Characteristic.isolate_preprocessing nondiagonalFirst.entries t

example (t : Rational) (z : Canonical) :
    (z.im ^ 2) ^ 2 ≤ normSq
      ((PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval z) :=
  PolynomialMatrix.Characteristic.atParameter_normSq_lower
    nondiagonalFirst nondiagonalFirstHermitian t z

example (t : Rational) (z : Canonical) :
    (z.im ^ 2) ^ 0 ≤ normSq
      ((PolynomialMatrix.Characteristic.atParameter emptyPiece.entries ⟨t, 0⟩).eval z) :=
  PolynomialMatrix.Characteristic.atParameter_normSq_lower emptyPiece emptyPieceHermitian t z

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (root : Gaussian.Roots.Certificate.ExactRoot context.focus.part.polynomial) : root.point.im = 0 :=
  PolynomialMatrix.Characteristic.factor_exactRoot_im_zero
    nondiagonalFirst nondiagonalFirstHermitian t preprocessing context root

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (index : Fin preprocessing.decomposition.positiveMultiplicityEntries.length)
    (root : Gaussian.Roots.Certificate.ExactRoot
      (preprocessing.decomposition.positiveMultiplicityEntries.get index).part.polynomial) :
    root.point.im = 0 :=
  PolynomialMatrix.Characteristic.positiveEntry_exactRoot_im_zero
    nondiagonalFirst nondiagonalFirstHermitian t preprocessing index root

example (t : Rational) :=
  PolynomialMatrix.Characteristic.isolate_linearRoots_real nondiagonalFirst nondiagonalFirstHermitian t

example (t : Rational) :=
  PolynomialMatrix.Characteristic.isolate_linearRoots_real emptyPiece emptyPieceHermitian t

example (t : Rational) :=
  PolynomialMatrix.Characteristic.isolate_higherTracks_meet_realAxis
    nondiagonalFirst nondiagonalFirstHermitian t

example (t : Rational) :=
  PolynomialMatrix.Characteristic.isolate_higherTracks_meet_realAxis emptyPiece emptyPieceHermitian t

example (t : Rational) :=
  PolynomialMatrix.Characteristic.isolate_higherTrack_refinements_meet_realAxis
    nondiagonalFirst nondiagonalFirstHermitian t

example (t : Rational) :=
  PolynomialMatrix.Characteristic.isolate_weighted_realOwners
    nondiagonalFirst nondiagonalFirstHermitian t

example (t : Canonical) :
    PolynomialMatrix.Characteristic.OwnerCountCorrect 2
      (PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries t) :=
  PolynomialMatrix.Characteristic.isolate_ownerCountCorrect nondiagonalFirst.entries t

example (t : Rational) :
    PolynomialMatrix.Characteristic.ResultReadbacks nondiagonalFirst t
      (PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩) :=
  PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length) :
    PolynomialMatrix.Characteristic.FactorReadback nondiagonalFirst t preprocessing (factors.get index) :=
  ((PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t).positiveFactors
    preprocessing factors nonempty pairwise observed).get index

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get index).entry.part.polynomial)
    (degree : 2 ≤ (factors.get index).entry.part.polynomial.natDegree)
    (branch : (factors.get index).result = .higher boxes degree)
    (rootIndex : Fin (factors.get index).entry.part.polynomial.natDegree) :
    let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
      preprocessing factors nonempty pairwise observed index
    let root := readback.contextHigherRoot boxes degree branch rootIndex
    Equivalence.NamedEquivalent root.2.value.name
      (PolynomialMatrix.Characteristic.factorRealApproximation nondiagonalFirst t preprocessing
        readback.context _ root.1 root.2).toApproximation.toNamed ×
    Equivalence.NamedEquivalent
      (Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.polynomialEval
        (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩) root.2.value).name
      (CoherentNamed.Coherence.exact 0).name :=
  let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
    preprocessing factors nonempty pairwise observed index
  ⟨readback.higherRoot_real_agrees nondiagonalFirstHermitian boxes degree branch rootIndex,
    readback.higherRoot_source_zero boxes degree branch rootIndex⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get index).entry.part.polynomial)
    (degree : 2 ≤ (factors.get index).entry.part.polynomial.natDegree)
    (branch : (factors.get index).result = .higher boxes degree)
    (track : Track.Basic.WindingOneTrack (factors.get index).entry.part.polynomial
      (Gaussian.Bounds.RootRadius.Box.largeSquareBox (factors.get index).entry.part.polynomial))
    (root : Purelib.Riemann.RootContinuation.CoherentRoot.CertifiedName track)
    (supported : track.initial.box.Refines boxes.isolation.support) :
    let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
      preprocessing factors nonempty pairwise observed index
    let assigned := readback.assignHigher boxes degree branch root supported
    let rootIndex := Fin.cast boxes.isolation.tracks_length assigned.selection.owner
    Equivalence.NamedEquivalent root.value.name
      ((readback.higherFamily boxes degree branch).get assigned.selection.owner).value.name ×
    PLift (boxes.isolation.trackIndex rootIndex = assigned.selection.owner ∧
      (readback.higherFamily boxes degree branch).get (boxes.isolation.trackIndex rootIndex) =
        readback.higherRoot boxes degree branch rootIndex) :=
  let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
    preprocessing factors nonempty pairwise observed index
  let assigned := readback.assignHigher boxes degree branch root supported
  let rootIndex := Fin.cast boxes.isolation.tracks_length assigned.selection.owner
  ⟨assigned.equivalent, ⟨⟨Fin.ext (by rfl), readback.higherFamily_get boxes degree branch rootIndex⟩⟩⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get index).entry.part.polynomial)
    (degree : 2 ≤ (factors.get index).entry.part.polynomial.natDegree)
    (branch : (factors.get index).result = .higher boxes degree)
    (track : Track.Basic.WindingOneTrack (factors.get index).entry.part.polynomial
      (Gaussian.Bounds.RootRadius.Box.largeSquareBox (factors.get index).entry.part.polynomial))
    (root : Purelib.Riemann.RootContinuation.CoherentRoot.CertifiedName track)
    (supported : track.initial.box.Refines boxes.isolation.support) :
    let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
      preprocessing factors nonempty pairwise observed index
    let assigned := readback.assignHigher boxes degree branch root supported
    let rootIndex := Fin.cast boxes.isolation.tracks_length assigned.selection.owner
    let retained := readback.contextHigherRoot boxes degree branch rootIndex
    Equivalence.NamedEquivalent root.value.name
      (PolynomialMatrix.Characteristic.factorRealApproximation nondiagonalFirst t preprocessing
        readback.context _ retained.1 retained.2).toApproximation.toNamed :=
  let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
    preprocessing factors nonempty pairwise observed index
  readback.assignHigher_real_agrees nondiagonalFirstHermitian boxes degree branch root supported

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get index).entry.part.polynomial)
    (degree : 2 ≤ (factors.get index).entry.part.polynomial.natDegree)
    (branch : (factors.get index).result = .higher boxes degree)
    (track : Track.Basic.WindingOneTrack (factors.get index).entry.part.polynomial
      (Gaussian.Bounds.RootRadius.Box.largeSquareBox (factors.get index).entry.part.polynomial))
    (root : Purelib.Riemann.RootContinuation.CoherentRoot.CertifiedName track) :
    let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
      preprocessing factors nonempty pairwise observed index
    let assigned := PolynomialMatrix.Characteristic.isolateAssignHigher nondiagonalFirst t
      preprocessing factors nonempty pairwise observed index readback boxes degree branch root
    Equivalence.NamedEquivalent root.value.name
      ((readback.higherFamily boxes degree branch).get assigned.selection.owner).value.name :=
  let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
    preprocessing factors nonempty pairwise observed index
  (PolynomialMatrix.Characteristic.isolateAssignHigher nondiagonalFirst t preprocessing factors
    nonempty pairwise observed index readback boxes degree branch root).equivalent

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (readback : PolynomialMatrix.Characteristic.FactorReadback nondiagonalFirst t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    Purelib.Riemann.RootContinuation.CoherentRoot.CertifiedName (boxes.isolation.trackAt index) :=
  readback.higherRoot boxes degree observed index

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (readback : PolynomialMatrix.Characteristic.FactorReadback nondiagonalFirst t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :=
  readback.higherRoot_real_agrees nondiagonalFirstHermitian boxes degree observed index

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (readback : PolynomialMatrix.Characteristic.FactorReadback nondiagonalFirst t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :=
  readback.higherRoot_source_zero boxes degree observed index

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (readback : PolynomialMatrix.Characteristic.FactorReadback nondiagonalFirst t preprocessing boxed) :=
  readback.linearRoot_correct nondiagonalFirstHermitian

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    let root := PolynomialMatrix.Characteristic.higherRoot nondiagonalFirst t preprocessing context boxes index
    Equivalence.NamedEquivalent root.value.name
      (PolynomialMatrix.Characteristic.factorRealApproximation nondiagonalFirst t preprocessing context _
        (boxes.isolation.trackAt index) root).toApproximation.toNamed :=
  PolynomialMatrix.Characteristic.factorRealApproximation_agrees nondiagonalFirst nondiagonalFirstHermitian t
    preprocessing context _ (boxes.isolation.trackAt index)
    (PolynomialMatrix.Characteristic.higherRoot nondiagonalFirst t preprocessing context boxes index)

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :=
  PolynomialMatrix.Characteristic.factorRoot_source_zero nondiagonalFirst t preprocessing context _
    (boxes.isolation.trackAt index)
    (PolynomialMatrix.Characteristic.higherRoot nondiagonalFirst t preprocessing context boxes index)

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) (epsilon : Rational) (positive : 0 < epsilon) :
    let track := boxes.isolation.trackAt index
    let refined := track.refine track.initial epsilon positive
    let interval := Box.Intervals.horizontalInterval refined.box
    interval.Refines (Box.Intervals.horizontalInterval track.initial.box) ∧
      (interval.upper - interval.lower) ^ 2 ≤ epsilon ^ 2 ∧
      refined.box.Contains ⟨interval.lower, 0⟩ :=
  PolynomialMatrix.Characteristic.factor_track_realInterval_refine
    nondiagonalFirst nondiagonalFirstHermitian t preprocessing context _
    (boxes.isolation.trackAt index) (boxes.isolation.trackAt index).initial epsilon positive

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Purelib.Geometry.Rational.Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient) :
    current.box.yLower ≤ 0 ∧ 0 ≤ current.box.yUpper :=
  PolynomialMatrix.Characteristic.factor_track_meets_realAxis
    nondiagonalFirst nondiagonalFirstHermitian t preprocessing context ambient track current

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    let state := (boxes.isolation.trackAt index).initial
    state.box.yLower ≤ 0 ∧ 0 ≤ state.box.yUpper :=
  PolynomialMatrix.Characteristic.factor_track_meets_realAxis
    nondiagonalFirst nondiagonalFirstHermitian t preprocessing context _
    (boxes.isolation.trackAt index) (boxes.isolation.trackAt index).initial

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (context : PositiveContext
      preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient region : Purelib.Geometry.Rational.Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient)
    (lower : Rational) (positive : 0 < lower)
    (contained : ∀ z, region.Contains z → ambient.Contains z)
    (margin : ∀ z, region.Contains z →
      lower * Gaussian.Bounds.Box.denseEvalNormMajorant
        (context.singleCofactor preprocessing.decomposition) ambient ≤ (z.im ^ 2) ^ 2) :
    (Purelib.RootIsolation.Track.Exclusion.Uniform.refinePastUniformMargin
      track current lower positive).box.Separated region :=
  PolynomialMatrix.Characteristic.factor_track_separated nondiagonalFirst nondiagonalFirstHermitian
    t preprocessing context ambient region track current lower positive contained margin

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (source : Geometric.GeometricApproximation) (scale : Rational) (positive : 0 ≤ scale)
    (residual : ∀ index, normSq
      ((PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
        (source.sample index)) ≤ quarterRadius scale index) :
    let preparation := PolynomialMatrix.Characteristic.sourcePreparation nondiagonalFirst t
      preprocessing source scale positive residual
    let same := PolynomialMatrix.Characteristic.sourcePreparation_decomposition nondiagonalFirst t
      preprocessing source scale positive residual
    let selected := preparation.select
    Equivalence.NamedEquivalent source.toApproximation.toNamed selected.channel.name ×
      PLift (preparation.factors.entries.get selected.occurrence.factorIndex =
        (factors.get (PolynomialMatrix.Characteristic.sourceFactorIndex nondiagonalFirst t preprocessing
          factors nonempty pairwise observed preparation same selected)).entry) :=
  let preparation := PolynomialMatrix.Characteristic.sourcePreparation nondiagonalFirst t
    preprocessing source scale positive residual
  let same := PolynomialMatrix.Characteristic.sourcePreparation_decomposition nondiagonalFirst t
    preprocessing source scale positive residual
  let selected := preparation.select
  ⟨selected.namedEquivalent, ⟨PolynomialMatrix.Characteristic.sourceFactorIndex_entry nondiagonalFirst t
    preprocessing factors nonempty pairwise observed preparation same selected⟩⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (source : Geometric.GeometricApproximation) (scale : Rational) (positive : 0 ≤ scale)
    (residual : ∀ index, normSq
      ((PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
        (source.sample index)) ≤ quarterRadius scale index) :
    let preparation := PolynomialMatrix.Characteristic.sourcePreparation nondiagonalFirst t
      preprocessing source scale positive residual
    let same := PolynomialMatrix.Characteristic.sourcePreparation_decomposition nondiagonalFirst t
      preprocessing source scale positive residual
    let selected := preparation.select
    let index := PolynomialMatrix.Characteristic.sourceFactorIndex nondiagonalFirst t
      preprocessing factors nonempty pairwise observed preparation same selected
    let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
      preprocessing factors nonempty pairwise observed index
    PolynomialMatrix.Characteristic.ReturnedComparison readback source.toApproximation.toNamed :=
  let preparation := PolynomialMatrix.Characteristic.sourcePreparation nondiagonalFirst t
    preprocessing source scale positive residual
  let same := PolynomialMatrix.Characteristic.sourcePreparation_decomposition nondiagonalFirst t
    preprocessing source scale positive residual
  let selected := preparation.select
  let index := PolynomialMatrix.Characteristic.sourceFactorIndex nondiagonalFirst t
    preprocessing factors nonempty pairwise observed preparation same selected
  let readback := PolynomialMatrix.Characteristic.isolateFactorAt nondiagonalFirst t
    preprocessing factors nonempty pairwise observed index
  PolynomialMatrix.Characteristic.sourceReturnedComparison nondiagonalFirst t preprocessing factors
    nonempty pairwise observed preparation same selected readback

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (source : Geometric.GeometricApproximation) (scale : Rational) (positive : 0 ≤ scale)
    (residual : ∀ index, normSq
      ((PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
        (source.sample index)) ≤ quarterRadius scale index) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    let preparation := PolynomialMatrix.Characteristic.sourcePreparation nondiagonalFirst t
      preprocessing source scale positive residual
    let same := PolynomialMatrix.Characteristic.sourcePreparation_decomposition nondiagonalFirst t
      preprocessing source scale positive residual
    let located := PolynomialMatrix.Characteristic.locateSourceIndex nondiagonalFirst t preprocessing
      factors nonempty pairwise observed readbacks preparation same preparation.select
    Equivalence.NamedEquivalent source.toApproximation.toNamed (located.1.name readbacks) ×
      PLift (0 < located.1.multiplicity ∧
        (((located.1.factorRoot.realApproximation (readbacks.get located.1.factor)).sample 0).im = 0)) :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  let preparation := PolynomialMatrix.Characteristic.sourcePreparation nondiagonalFirst t
    preprocessing source scale positive residual
  let same := PolynomialMatrix.Characteristic.sourcePreparation_decomposition nondiagonalFirst t
    preprocessing source scale positive residual
  let located := PolynomialMatrix.Characteristic.locateSourceIndex nondiagonalFirst t preprocessing
    factors nonempty pairwise observed readbacks preparation same preparation.select
  ⟨located.2, ⟨located.1.multiplicity_positive,
    located.1.factorRoot.realApproximation_im_zero nondiagonalFirstHermitian (readbacks.get located.1.factor) 0⟩⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (first second : Characteristic.RootIndex factors)
    (different : first.factor ≠ second.factor)
    {count : Nat} (candidates : Fin count → Sequence.ApproximationData) (left right : Fin count) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    candidates left = first.approximation readbacks → candidates right = second.approximation readbacks →
      Sequence.Selection.PairBound candidates left right :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  Characteristic.RootIndex.crossFactorPairBound
    readbacks pairwise first second different candidates left right

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (first second : Characteristic.RootIndex factors)
    (different : first.factor ≠ second.factor) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    Equivalence.NamedEquivalent (first.name readbacks) (second.name readbacks) → False :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  Characteristic.RootIndex.crossFactor_not_equivalent readbacks pairwise first second different

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (first second : Characteristic.RootIndex factors) (different : first ≠ second) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    Equivalence.NamedEquivalent (first.name readbacks) (second.name readbacks) → False :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  Characteristic.RootIndex.not_equivalent readbacks pairwise first second different

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    {source : Geometric.GeometricApproximation}
    (preparation : Preparation (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    let located := PolynomialMatrix.Characteristic.locateSourceIndex nondiagonalFirst t preprocessing
      factors nonempty pairwise observed readbacks preparation same selection
    located.1 ∈ Characteristic.RootIndex.enumerate factors ∧
      ∀ candidate, Equivalence.NamedEquivalent source.toApproximation.toNamed (candidate.name readbacks) →
        candidate = located.1 :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  let located := PolynomialMatrix.Characteristic.locateSourceIndex nondiagonalFirst t preprocessing
    factors nonempty pairwise observed readbacks preparation same selection
  ⟨Characteristic.RootIndex.mem_enumerate located.1,
    fun candidate equivalent => PolynomialMatrix.Characteristic.locateSourceIndex_unique nondiagonalFirst t
      preprocessing factors nonempty pairwise observed readbacks preparation same selection candidate equivalent⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise) :
    (Characteristic.RootIndex.enumerate factors).Nodup ∧
      ((Characteristic.RootIndex.enumerate factors).map
        Characteristic.RootIndex.multiplicity).foldr Nat.add 0 = 2 :=
  ⟨Characteristic.RootIndex.enumerate_nodup factors,
    Characteristic.RootIndex.isolate_enumerate_weighted nondiagonalFirst t
      preprocessing factors nonempty pairwise observed⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise) (index : Characteristic.RootIndex factors) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    Equivalence.NamedEquivalent (Horner.polynomialEval
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩)
      (index.coherent readbacks)).name (CoherentNamed.Coherence.exact 0).name ×
    Equivalence.NamedEquivalent (index.name readbacks) (index.realApproximation readbacks).toApproximation.toNamed ×
    PLift ((index.coherent readbacks).name = index.name readbacks ∧
      ∀ sample, ((index.realApproximation readbacks).sample sample).im = 0) :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  ⟨index.source_zero nondiagonalFirstHermitian readbacks, index.real_agrees nondiagonalFirstHermitian readbacks,
    ⟨index.coherent_name readbacks, fun sample =>
      index.realApproximation_im_zero nondiagonalFirstHermitian readbacks sample⟩⟩

example (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : PolynomialMatrix.Characteristic.isolate nondiagonalFirst.entries ⟨t, 0⟩ =
      .positive preprocessing factors nonempty pairwise)
    (source : Geometric.GeometricApproximation) (scale : Rational) (positive : 0 ≤ scale)
    (residual : ∀ index, normSq
      ((PolynomialMatrix.Characteristic.atParameter nondiagonalFirst.entries ⟨t, 0⟩).eval
        (source.sample index)) ≤ quarterRadius scale index) :
    let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
    let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
    let location := PolynomialMatrix.Characteristic.locateResidual nondiagonalFirst t preprocessing factors
      nonempty pairwise observed readbacks source scale positive residual
    Equivalence.NamedEquivalent source.toApproximation.toNamed
      (location.located.1.realApproximation readbacks).toApproximation.toNamed ×
    PLift (location.located.1 ∈ Characteristic.RootIndex.enumerate factors ∧
      ∀ candidate, Equivalence.NamedEquivalent source.toApproximation.toNamed (candidate.name readbacks) →
        candidate = location.located.1) :=
  let cache := PolynomialMatrix.Characteristic.isolateReadbacks nondiagonalFirst t
  let readbacks := cache.positiveFactors preprocessing factors nonempty pairwise observed
  let location := PolynomialMatrix.Characteristic.locateResidual nondiagonalFirst t preprocessing factors
    nonempty pairwise observed readbacks source scale positive residual
  ⟨Characteristic.ResidualLocation.real_agrees nondiagonalFirst t preprocessing factors nonempty pairwise
      observed readbacks source scale positive residual nondiagonalFirstHermitian location,
    ⟨Characteristic.ResidualLocation.mem_enumerate nondiagonalFirst t preprocessing factors nonempty pairwise
      observed readbacks source scale positive residual location,
      fun candidate equivalent => Characteristic.ResidualLocation.unique nondiagonalFirst t preprocessing factors
        nonempty pairwise observed readbacks source scale positive residual location candidate equivalent⟩⟩

end TestPurelib.LinearAlgebra.Matrix.HermitianInertia
