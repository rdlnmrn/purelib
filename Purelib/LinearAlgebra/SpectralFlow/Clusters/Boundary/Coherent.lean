module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.Approximation.Gaussian.Equivalence.Sampling

/-! Quantitative determinant clearance for retained spectral-boundary cells. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian (shifted)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Evaluation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)

/-- A paid cell bounds the determinant of its actual shifted matrix uniformly.

The lower bound comes from the same retained anchor inverse and applies in
every dimension, including the empty matrix. -/
theorem BoundaryWitness.uniform_determinant_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryWitness piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    (clear.inverse.actionGap / 4) ^ n ≤
      Gaussian.Norm.Basic.normSq
        (scalarDeterminant n (shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical))) :=
  prepared.vertical_determinant_lower clear paid value inside 0

/-- The same paid margin bounds the actual characteristic slice at each real cell sample. -/
theorem BoundaryWitness.uniform_slice_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryWitness piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical))
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    (clear.inverse.actionGap / 4) ^ n ≤
      Gaussian.Norm.Basic.normSq (slice.coefficients.eval (⟨value, 0⟩ : Canonical)) := by
  have same : slice.coefficients.eval (⟨value, 0⟩ : Canonical) =
      (atParameter piece.entries ⟨value, 0⟩).eval (⟨boundary, 0⟩ : Canonical) := by
    rw [slice.eval_eq_pencil, atParameter,
      Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_normalize, eval_specialization]
  rw [same, characteristic_normSq_shifted]
  exact prepared.uniform_determinant_lower clear paid value inside

/-- Every real sample in the retained cell has the same characteristic boundary margin. -/
theorem BoundaryWitness.uniform_sample_lower {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryWitness piece hermitian cell boundary)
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
theorem BoundaryWitness.slice_not_zero {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryWitness piece hermitian cell boundary)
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
theorem BoundaryWitness.located_slice_not_zero {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} (location : RootLocation pieces root)
    {hermitian : CoefficientHermitian location.piece} {cell : ParameterCell location.piece} {boundary : Rational}
    (prepared : BoundaryWitness location.piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache location.piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical))
    (inside : ∀ index, cell.lower ≤ (location.source.sample index).re ∧
      (location.source.sample index).re ≤ cell.upper) :
    ¬ Nonempty (Equivalence.NamedEquivalent (slice.coherent root.value).name
      (CoherentNamed.Coherence.exact 0).name) :=
  prepared.slice_not_zero clear paid cache slice root.value location.source location.agreement location.real inside

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
