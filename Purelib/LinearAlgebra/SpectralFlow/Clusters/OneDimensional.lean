module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.TrackedEventZero
import Purelib.LinearAlgebra.Matrix.Determinant.Rows
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Polynomial.Approximation.CoherentEvaluation

/-! The actual one-dimensional characteristic root at a tracked event. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Approximation.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.RootIsolation

/-- A one-dimensional determinant reads the only original matrix entry. -/
theorem determinant_one (matrix : SquareMatrix Canonical 1) : scalarDeterminant 1 matrix = matrix 0 0 := by
  rw [scalarDeterminant_clearFirstRow matrix (fun column => Fin.elim0 column), scalarDeterminant, mul_one]

/-- The actual one-dimensional characteristic determinant is the spectral value minus the original entry. -/
theorem characteristic_one (piece : RawPiece 1) (spectral parameter : Canonical) :
    Bivariate.Basic.eval (polynomial piece.entries) spectral parameter =
      spectral - (piece.entries 0 0).eval parameter := by
  rw [eval_polynomial, determinant_one, SquareMatrix.matrixOfFn_apply, ite_eq_left rfl]

/-- The original zero slice is the negative of the original matrix entry at every Gaussian parameter. -/
theorem zeroSlice_one (piece : RawPiece 1) (cache : CoefficientCache piece)
    (slice : SpectralSlice cache 0) (parameter : Canonical) :
    slice.coefficients.eval parameter = -(piece.entries 0 0).eval parameter := by
  rw [slice.eval_eq_pencil, determinant_one, SquareMatrix.matrixOfFn_apply, ite_eq_left rfl, zero_sub]

/-- Compare the retained zero slice with the negated original entry at the same coherent parameter.

Both comparisons use the supplied geometric source and its exact source agreement. -/
def zeroSlice_one_agrees (piece : RawPiece 1) (cache : CoefficientCache piece)
    (slice : SpectralSlice cache 0) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Equivalence.NamedEquivalent (slice.coherent parameter).name
      (CoherentNamed.neg (piece.coherentEntry parameter 0 0)).name := by
  let entry := piece.coherentEntry parameter 0 0
  let evaluated := evaluate (piece.entries 0 0) source
  have entryAgreement : Equivalence.NamedEquivalent entry.name evaluated.toApproximation.toNamed :=
    evaluate_agrees (piece.entries 0 0) parameter source agreement
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (evaluate slice.coefficients source).toApproximation evaluated.neg.toApproximation (fun index => by
      change (evaluate slice.coefficients source).sample index = evaluated.neg.sample index
      rw [evaluate_sample, Geometric.GeometricApproximation.neg_sample, evaluate_sample, zeroSlice_one])
  exact (slice.coherent_agrees parameter source agreement).trans
    (samples.toNamed.trans (neg_agrees entry evaluated entryAgreement).symm)

/-- A zero characteristic slice forces the original one-dimensional entry to be zero.

The comparison is constructed through the same parameter source, and uses
finite operational negation laws rather than an exact parameter sample. -/
def entry_zero_of_slice (piece : RawPiece 1) (cache : CoefficientCache piece)
    (slice : SpectralSlice cache 0) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (zero : Equivalence.NamedEquivalent (slice.coherent parameter).name (CoherentNamed.Coherence.exact 0).name) :
    Equivalence.NamedEquivalent (piece.coherentEntry parameter 0 0).name (CoherentNamed.Coherence.exact 0).name := by
  let entry := piece.coherentEntry parameter 0 0
  let negative := CoherentNamed.neg entry
  have negativeZero : Equivalence.NamedEquivalent negative.name (CoherentNamed.Coherence.exact 0).name :=
    (zeroSlice_one_agrees piece cache slice parameter source agreement).symm.trans zero
  exact (Coherent.Additive.coherent_doubleNeg entry).trans
    ((Coherent.Additive.coherentNeg_respects negative (CoherentNamed.Coherence.exact 0) negativeZero).trans
      Coherent.Additive.zero_equivalent_neg_zero.symm)

/-- Evaluate the original entry through its retained coherent and geometric parameter channels. -/
def oneEntryReading (piece : RawPiece 1) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Matrix.Determinant.Coherent.Reading :=
  ⟨piece.coherentEntry parameter 0 0, evaluate (piece.entries 0 0) source,
    evaluate_agrees (piece.entries 0 0) parameter source agreement⟩

/-- Compute the actual one-dimensional pencil at the original entry channel. -/
def onePencilAtEntry (piece : RawPiece 1) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Matrix.Determinant.Coherent.Reading :=
  let entry := oneEntryReading piece parameter source agreement
  entry.add entry.neg

/-- Each retained pencil sample is the actual characteristic at the same entry and parameter samples. -/
theorem onePencilAtEntry_sample (piece : RawPiece 1) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) (index : Nat) :
    (onePencilAtEntry piece parameter source agreement).source.sample index =
      Bivariate.Basic.eval (polynomial piece.entries)
        ((evaluate (piece.entries 0 0) source).sample index) (source.sample index) := by
  rw [characteristic_one, evaluate_sample]
  change ((evaluate (piece.entries 0 0) source).add (evaluate (piece.entries 0 0) source).neg).sample index = _
  rw [Geometric.GeometricApproximation.add_sample, Geometric.GeometricApproximation.neg_sample, evaluate_sample]
  exact (Gaussian.Basic.sub_eq_add_neg _ _).symm

/-- The computed one-dimensional pencil at its original entry channel is operationally zero. -/
def onePencilAtEntry_zero (piece : RawPiece 1) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Equivalence.NamedEquivalent (onePencilAtEntry piece parameter source agreement).channel.name
      (CoherentNamed.Coherence.exact 0).name := by
  exact Arithmetic.Neg.coherentAdd_neg_right (piece.coherentEntry parameter 0 0)

/-- Construct the one-dimensional event entry from the original bounded determinant-root attempt.

A found cell retains its first-fitting original occurrence and the coherent
entry of the same original piece at the same tracked root. The zero comparison
is derived from the tracked factor; an exhausted scan remains unresolved. -/
def trackedFactor_oneEvent {pieces : List (RawPiece 1)}
    (meshes : PieceMeshes pieces) (pieceIndex : Fin pieces.length)
    (inventory : PieceDeterminantInventory (pieces.get pieceIndex))
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache (pieces.get pieceIndex)) (slice : SpectralSlice cache 0) {start budget : Nat} :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (attempt : RootCellAttempt root pieceIndex (meshes.atIndex pieceIndex) start budget) →
      (retained : RootCellAttempt root pieceIndex (meshes.atIndex pieceIndex) start budget) ×'
      (retained = attempt) ×'
      (location : Option (RootCellLocation root pieceIndex (meshes.atIndex pieceIndex))) ×'
      (location = retained.location root pieceIndex (meshes.atIndex pieceIndex)) ×'
      match location with
      | none => PUnit
      | some located =>
          {occurrence : Purelib.Data.List.Search.Occurrence
            (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
              occurrence.entry = located.cell} ×'
          Equivalence.NamedEquivalent ((pieces.get pieceIndex).coherentEntry root.value 0 0).name
            (CoherentNamed.Coherence.exact 0).name := by
  dsimp only
  intro attempt
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  let result := trackedFactor_attemptZero meshes pieceIndex inventory observed factor boxes degree branch index
    cache slice attempt
  cases reading : result.2.2.1 with
  | none => exact ⟨result.1, result.2.1, none, reading.symm.trans result.2.2.2.1, PUnit.unit⟩
  | some located =>
    have found := result.2.2.2.2
    rw [reading] at found
    exact ⟨result.1, result.2.1, some located, reading.symm.trans result.2.2.2.1,
      found.1, entry_zero_of_slice (pieces.get pieceIndex) cache slice root.value root.geometric
        root.geometric_agrees found.2⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
