module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Clearance
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
public import Purelib.Approximation.Gaussian.Geometric.Comparison
public import Purelib.Data.Gaussian.Components.Projection
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity

/-! Coherent roots of the original Hermitian characteristic factors. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName certifiedName)
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Data.Gaussian.Components
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Construct a coherent root from the original degree-indexed higher isolation track.

The returned certificate is indexed by the exact track stored in the supplied
factor's box result. Its cache and residual belong to that same track. -/
@[expose] def higherRoot {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    CertifiedName (boxes.isolation.trackAt index) :=
  certifiedName (boxes.isolation.trackAt index) context.focus.degreePositive

/-- Every cached state of an original characteristic factor root meets the real axis.

The certificate and its retained state cache are read directly. No numerical
sample is asserted to be the limiting root. -/
theorem factorRoot_state_meets_realAxis {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box) (track : Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (root : CertifiedName track) (index : Nat) :
    (root.stateAt index).box.yLower ≤ 0 ∧ 0 ≤ (root.stateAt index).box.yUpper :=
  factor_track_meets_realAxis piece hermitian t preprocessing context ambient track (root.stateAt index)

/-- Project the original cached characteristic root samples to the real axis.

Every output sample is the real part of the same retained root sample, with
the original geometric error scale and norm bound. -/
@[expose] def factorRealApproximation {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box) (track : Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (root : CertifiedName track) : GeometricApproximation where
  sample := fun index => Projection.realPart (root.geometric.sample index)
  errorScale := root.geometric.errorScale
  errorScale_nonneg := root.geometric.errorScale_nonneg
  later_close := by
    intro earlier later order
    rw [← Projection.realPart_sub]
    exact (Projection.normSq_realPart_le _).trans (root.geometric.later_close order)
  centerBound := root.geometric.centerBound
  centerBound_nonneg := root.geometric.centerBound_nonneg
  sample_bounded := fun index =>
    (Projection.normSq_realPart_le _).trans (root.geometric.sample_bounded index)

/-- A real-projected sample lies in the exact cached root box at that index. -/
theorem factorRealApproximation_inside {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box) (track : Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (root : CertifiedName track) (index : Nat) :
    (root.stateAt index).box.Contains
      ((factorRealApproximation piece t preprocessing context ambient track root).sample index) := by
  have axis := factorRoot_state_meets_realAxis piece hermitian t preprocessing context ambient track root index
  have inside : (root.stateAt index).box.Contains (root.approximation.sample index) := by
    rw [root.sample_stateAt]
    exact (root.stateAt index).box.contains_anchor
  exact ⟨inside.1, inside.2.1, axis.1, axis.2⟩

/-- The original characteristic root agrees with its same-cache real projection.

Each pair of samples lies in the same original root box. Its retained
quarter-geometric diagonal bound pays an operational comparison at every
requested tolerance, without selecting a completed real number. -/
def factorRealApproximation_agrees {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box) (track : Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (root : CertifiedName track) :
    Equivalence.NamedEquivalent root.value.name
      (factorRealApproximation piece t preprocessing context ambient track root).toApproximation.toNamed := by
  apply root.geometric_agrees.trans
  apply Equivalence.Equivalent.toNamed (inspect := false)
  apply GeometricApproximation.equivalentOfSamplesClose root.geometric
    (factorRealApproximation piece t preprocessing context ambient track root)
    (Purelib.Riemann.RootContinuation.CoherentRoot.scale track)
    (Purelib.Riemann.RootContinuation.CoherentRoot.scale_positive track).le
  intro index
  have inside : (root.stateAt index).box.Contains (root.geometric.sample index) := by
    change (root.stateAt index).box.Contains (root.approximation.sample index)
    rw [root.sample_stateAt]
    exact (root.stateAt index).box.contains_anchor
  have realInside := factorRealApproximation_inside piece hermitian t preprocessing context ambient track root index
  have distance := Purelib.Geometry.Rational.Box.normSq_sub_le_diagonalSq inside realInside
  have diagonal := Purelib.Riemann.RootContinuation.CoherentRoot.state_diagonal_le track index
  rw [← root.stateAt_eq index] at diagonal
  exact distance.trans diagonal

/-- The retained factor-root channel satisfies the original characteristic equation.

The original multiplicity decomposition supplies the focused-factor identity;
the computed cofactor bound uses the same cached root samples and ambient box. -/
def factorRoot_source_zero {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box) (track : Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (root : CertifiedName track) :
    Equivalence.NamedEquivalent (Horner.polynomialEval (atParameter piece.entries ⟨t, 0⟩) root.value).name
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
  let cofactor := context.singleCofactor preprocessing.decomposition
  let bound := denseEvalNormBound cofactor ambient
  have nonnegative : 0 ≤ bound := (denseHornerNormBounds_nonneg cofactor ambient).1
  have bounded : ∀ index, Purelib.Data.Gaussian.Norm.Basic.normSq
      (cofactor.eval (root.approximation.sample index)) ≤ bound :=
    fun index => normSq_eval_le_denseEvalNormBound cofactor (root.sample_inside index)
  have identity : ∀ point, (atParameter piece.entries ⟨t, 0⟩).eval point =
      context.focus.part.polynomial.eval point * cofactor.eval point := by
    intro point
    rw [← Basic.DensePolynomial.eval_normalize (atParameter piece.entries ⟨t, 0⟩) point]
    exact Gaussian.Factorization.Identity.eval_factorization
      (context.focusFactorization preprocessing.decomposition rfl) point
  exact root.factor_zero (atParameter piece.entries ⟨t, 0⟩) cofactor identity bound nonnegative bounded

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
