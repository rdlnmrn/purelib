module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Boundary
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Data.Gaussian.Power
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Tactic.Ring

/-! Quantitative determinant clearance for retained spectral-boundary cells. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.LinearAlgebra.Matrix.Multiplication (mul scaleIdentity scaleIdentity_mul)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Evaluation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)

/-- A paid cell bounds the determinant of its actual shifted matrix uniformly.

The lower bound comes from the same retained anchor inverse and applies in
every dimension, including the empty matrix. -/
theorem BoundaryPreparation.uniform_determinant_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    (clear.inverse.actionGap / 4) ^ n ≤
      Gaussian.Norm.Basic.normSq
        (scalarDeterminant n (shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical))) := by
  let matrix := shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical)
  have gramHermitian : IsHermitian (gram matrix) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have bound := coercive_determinant_lower (clear.inverse.actionGap / 4)
    (prepared.uniform_gap_pos clear) (gram matrix) gramHermitian (by
      intro vector
      rw [quadraticForm_gram_re]
      exact prepared.uniform_action clear paid value inside vector)
  rw [scalarDeterminant_gram_re] at bound
  exact bound

/-- The same paid margin bounds the actual characteristic slice at each real cell sample. -/
theorem BoundaryPreparation.uniform_slice_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical))
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    (clear.inverse.actionGap / 4) ^ n ≤
      Gaussian.Norm.Basic.normSq (slice.coefficients.eval (⟨value, 0⟩ : Canonical)) := by
  let matrix := shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical)
  have pencil : SquareMatrix.matrixOfFn (fun row column =>
      (if row = column then (⟨boundary, 0⟩ : Canonical) else 0) -
        (piece.entries row column).eval ⟨value, 0⟩) = mul (scaleIdentity (-1)) matrix := by
    rw [scaleIdentity_mul]
    apply SquareMatrix.matrix_ext
    intro row column
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
    change _ = (-1 : Canonical) * (shifted (piece.eval value) ⟨boundary, 0⟩) row column
    rw [shifted, SquareMatrix.add_apply, SquareMatrix.Multiplication.scaleIdentity_apply,
      show piece.eval value row column = (piece.entries row column).eval ⟨value, 0⟩ from
        Purelib.LinearAlgebra.PolynomialMatrix.Evaluation.evalMatrix_apply _ _ _ _]
    by_cases equal : row = column
    · rw [ite_eq_left equal, ite_eq_left equal]
      ring1
    · rw [ite_eq_right equal, ite_eq_right equal]
      ring1
  rw [slice.eval_eq_pencil, pencil, scalarDeterminant_mul, scalarDeterminant_scaleIdentity,
    Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
    Gaussian.Norm.Basic.normSq_neg, Gaussian.Norm.Basic.normSq_one, one_pow, one_mul]
  exact prepared.uniform_determinant_lower clear paid value inside

/-- Every real sample in the retained cell has the same characteristic boundary margin. -/
theorem BoundaryPreparation.uniform_sample_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical))
    (source : Geometric.GeometricApproximation)
    (real : ∀ index, (source.sample index).im = 0)
    (inside : ∀ index, cell.lower ≤ (source.sample index).re ∧ (source.sample index).re ≤ cell.upper)
    (index : Nat) :
    (clear.inverse.actionGap / 4) ^ n ≤
      Gaussian.Norm.Basic.normSq ((evaluate slice.coefficients source).sample index) := by
  rw [evaluate_sample]
  have same : source.sample index = ⟨(source.sample index).re, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · exact real index
  rw [same]
  exact prepared.uniform_slice_lower clear paid cache slice _ (inside index)

/-- A paid boundary excludes an operational characteristic zero at the retained parameter.

The real geometric samples and their cell bounds refer to the original
parameter program, and the supplied agreement connects that program to the
same coherent parameter used to evaluate the characteristic slice. -/
theorem BoundaryPreparation.slice_not_zero {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical))
    (parameter : CoherentNamed) (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (real : ∀ index, (source.sample index).im = 0)
    (inside : ∀ index, cell.lower ≤ (source.sample index).re ∧ (source.sample index).re ≤ cell.upper) :
    ¬ Nonempty (Equivalence.NamedEquivalent (slice.coherent parameter).name
      (CoherentNamed.Coherence.exact 0).name) := by
  rintro ⟨zero⟩
  let reading := evaluate slice.coefficients source
  have original := (slice.coherent_agrees parameter source agreement).symm.trans zero
  have comparison := ((Equivalence.Equivalent.toNamed_sampling reading.toApproximation).symm.trans original).compare
    0 0 ((clear.inverse.actionGap / 4) ^ n)
    (Rat.Fraction.Order.Arithmetic.pow_pos_direct (prepared.uniform_gap_pos clear) n)
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  change Gaussian.Norm.Basic.normSq (reading.sample comparison.leftIndex - 0) < _ at close
  rw [Gaussian.Basic.sub_zero] at close
  exact (not_lt_of_ge (prepared.uniform_sample_lower clear paid cache slice source real inside _)) close

/-- Exclude the boundary at a located original algebraic parameter root.

The location retains the original root, piece index, real sample program and
agreement. The cell membership concerns those same samples. -/
theorem BoundaryPreparation.located_slice_not_zero {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} (location : RootLocation pieces root)
    {hermitian : CoefficientHermitian location.piece} {cell : ParameterCell location.piece} {boundary : Rational}
    (prepared : BoundaryPreparation location.piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache location.piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical))
    (inside : ∀ index, cell.lower ≤ (location.source.sample index).re ∧
      (location.source.sample index).re ≤ cell.upper) :
    ¬ Nonempty (Equivalence.NamedEquivalent (slice.coherent root.value).name
      (CoherentNamed.Coherence.exact 0).name) :=
  prepared.slice_not_zero clear paid cache slice root.value location.source location.agreement location.real inside

end Purelib.LinearAlgebra.SpectralFlow.Clusters
