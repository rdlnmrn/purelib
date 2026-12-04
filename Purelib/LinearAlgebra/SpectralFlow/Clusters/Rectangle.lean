module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Boundary.Coherent
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Clearance
public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Uniform contour clearance for original Hermitian characteristic families. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction
open Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.LinearAlgebra.Matrix.Multiplication (mul scaleIdentity scaleIdentity_mul matrixVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

/-- A paid real boundary retains its action gap at every imaginary height.

The Hermitian cross term vanishes, so imaginary displacement adds a
nonnegative squared norm to the original real-shift action. -/
theorem BoundaryPreparation.vertical_action {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper)
    (height : Rational) (vector : Data.Vector Canonical n) :
    (clear.inverse.actionGap / 4) * Norm.vector vector ≤
      Norm.vector (matrixVector (shifted (piece.eval value) (⟨boundary, height⟩ : Canonical)) vector) := by
  let realMatrix := shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical)
  have realPairing : (quadraticForm realMatrix vector).im = 0 :=
    quadraticForm_im_zero (shifted_real_hermitian (piece.eval_hermitian hermitian value) boundary) vector
  have split := vector_norm_sub_imaginary vector (matrixVector realMatrix vector) realPairing height
  have same : Norm.vector (vectorOfFn fun index =>
      matrixVector realMatrix vector index - (⟨0, height⟩ : Canonical) * vector index) =
      Norm.vector (matrixVector (shifted (piece.eval value) (⟨boundary, height⟩ : Canonical)) vector) := by
    apply Norm.vector_congr
    intro index
    rw [vectorOfFn_apply, shifted_matrixVector_apply, shifted_matrixVector_apply]
    apply Gaussian.Basic.ext
    · simp only [Gaussian.Basic.sub_re, Gaussian.Basic.mul_re]
      ring1
    · simp only [Gaussian.Basic.sub_im, Gaussian.Basic.mul_im]
      ring1
  rw [same] at split
  have nonnegative : 0 ≤ height ^ 2 * Norm.vector vector :=
    mul_nonneg_direct (sq_nonneg_direct height) (Norm.vector_nonnegative vector)
  have enlarged := add_le_add_direct (Order.Basic.le_refl (Norm.vector (matrixVector realMatrix vector)))
    nonnegative
  rw [add_zero] at enlarged
  rw [split]
  exact (prepared.uniform_action clear paid value inside vector).trans enlarged

/-- Every point on a paid vertical spectral line has the same determinant margin. -/
theorem BoundaryPreparation.vertical_determinant_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) (height : Rational) :
    (clear.inverse.actionGap / 4) ^ n ≤ Gaussian.Norm.Basic.normSq
      (scalarDeterminant n (shifted (piece.eval value) (⟨boundary, height⟩ : Canonical))) := by
  let matrix := shifted (piece.eval value) (⟨boundary, height⟩ : Canonical)
  have gramHermitian : IsHermitian (gram matrix) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have bound := coercive_determinant_lower (clear.inverse.actionGap / 4)
    (prepared.uniform_gap_pos clear) (gram matrix) gramHermitian (by
      intro vector
      rw [quadraticForm_gram_re]
      exact prepared.vertical_action clear paid value inside height vector)
  rw [scalarDeterminant_gram_re] at bound
  exact bound

/-- The actual characteristic specialization reads the shifted determinant's squared norm. -/
theorem characteristic_normSq_shifted {n : Nat} (piece : RawPiece n) (value : Rational) (z : Canonical) :
    Gaussian.Norm.Basic.normSq ((atParameter piece.entries ⟨value, 0⟩).eval z) =
      Gaussian.Norm.Basic.normSq (scalarDeterminant n (shifted (piece.eval value) z)) := by
  let matrix := shifted (piece.eval value) z
  have pencil : SquareMatrix.matrixOfFn (fun row column =>
      (if row = column then z else 0) - (piece.entries row column).eval ⟨value, 0⟩) =
        mul (scaleIdentity (-1)) matrix := by
    rw [scaleIdentity_mul]
    apply SquareMatrix.matrix_ext
    intro row column
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
    change _ = (-1 : Canonical) * (shifted (piece.eval value) z) row column
    rw [shifted, SquareMatrix.add_apply, SquareMatrix.Multiplication.scaleIdentity_apply,
      show piece.eval value row column = (piece.entries row column).eval ⟨value, 0⟩ from
        Purelib.LinearAlgebra.PolynomialMatrix.Evaluation.evalMatrix_apply _ _ _ _]
    by_cases equal : row = column
    · rw [ite_eq_left equal, ite_eq_left equal]
      ring1
    · rw [ite_eq_right equal, ite_eq_right equal]
      ring1
  rw [atParameter, Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_normalize, eval_specialization,
    pencil, scalarDeterminant_mul, scalarDeterminant_scaleIdentity, Gaussian.Norm.Basic.normSq_mul,
    Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_neg, Gaussian.Norm.Basic.normSq_one, one_pow, one_mul]

/-- The spectral rectangle with the requested real boundaries and positive height. -/
@[expose] def spectralRectangle (left right height : Rational) (ordered : left ≤ right)
    (positive : 0 < height) : Box :=
  ⟨left, right, -height, height, ordered, by
    have negative := neg_le_neg_direct positive.le
    rw [neg_zero] at negative
    exact negative.trans positive.le⟩

/-- Construct a uniform contour clearance from the two original paid boundary scans.

The vertical sides use their respective inverse gaps at every imaginary
height. The horizontal sides use the Hermitian resolvent estimate. -/
@[expose] def rectangleClearance {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
    {left right : Rational} (ordered : left ≤ right) (height : Rational) (positive : 0 < height)
    (leftPrepared : BoundaryPreparation piece hermitian cell left)
    (leftClear : EndpointClear leftPrepared.anchor.diagonalization)
    (leftPaid : 4 * ((n : Rational) * leftPrepared.variation) ≤ leftClear.inverse.actionGap)
    (rightPrepared : BoundaryPreparation piece hermitian cell right)
    (rightClear : EndpointClear rightPrepared.anchor.diagonalization)
    (rightPaid : 4 * ((n : Rational) * rightPrepared.variation) ≤ rightClear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    BoundaryClearance (atParameter piece.entries ⟨value, 0⟩)
      (spectralRectangle left right height ordered positive) := by
  let leftGap := (leftClear.inverse.actionGap / 4) ^ n
  let rightGap := (rightClear.inverse.actionGap / 4) ^ n
  let horizontalGap := (height ^ 2) ^ n
  let margin := min leftGap (min rightGap horizontalGap)
  refine ⟨margin, Order.Basic.lt_min
    (pow_pos_direct (leftPrepared.uniform_gap_pos leftClear) n)
    (Order.Basic.lt_min (pow_pos_direct (rightPrepared.uniform_gap_pos rightClear) n)
      (pow_pos_direct (exact_rational_sq_pos (ne_of_gt positive)) n)), ?_⟩
  intro z boundary
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
  rcases boundary.2 with onLeft | onRight | onBottom | onTop
  · have point : z = (⟨left, z.im⟩ : Canonical) := by
      apply Gaussian.Basic.ext
      · exact onLeft
      · rfl
    rw [point, characteristic_normSq_shifted]
    exact (Order.Basic.min_le_left _ _).trans
      (leftPrepared.vertical_determinant_lower leftClear leftPaid value inside z.im)
  · have point : z = (⟨right, z.im⟩ : Canonical) := by
      apply Gaussian.Basic.ext
      · exact onRight
      · rfl
    rw [point, characteristic_normSq_shifted]
    exact ((Order.Basic.min_le_right _ _).trans
      (Order.Basic.min_le_left _ _)).trans
        (rightPrepared.vertical_determinant_lower rightClear rightPaid value inside z.im)
  · have horizontal := atParameter_normSq_lower piece hermitian value z
    change z.im = -height at onBottom
    rw [onBottom, show (-height) ^ 2 = height ^ 2 by ring1] at horizontal
    exact ((Order.Basic.min_le_right _ _).trans
      (Order.Basic.min_le_right _ _)).trans horizontal
  · have horizontal := atParameter_normSq_lower piece hermitian value z
    change z.im = height at onTop
    rw [onTop] at horizontal
    exact ((Order.Basic.min_le_right _ _).trans
      (Order.Basic.min_le_right _ _)).trans horizontal

end Purelib.LinearAlgebra.SpectralFlow.Clusters
