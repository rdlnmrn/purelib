module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.PathMesh

/-! Original characteristic-root indices at a checked matrix-piece join. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian

/-- Transporting a polynomial transports its actual deterministic isolation result. -/
theorem isolateByBoxes_transport {first second : DensePolynomial Canonical} (same : first = second) :
    (same ▸ FTA.Multiplicity.Build.isolateByBoxes first) = FTA.Multiplicity.Build.isolateByBoxes second := by
  cases same
  rfl

variable {n : Nat} {firstPiece secondPiece : RawPiece n} {firstTime secondTime : Rational}

/-- The original computed isolation results agree along a characteristic-polynomial equality. -/
theorem spectrumResult_transport (first : RationalSpectrum firstPiece firstTime)
    (second : RationalSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩) :
    (same ▸ first.result) = second.result := by
  calc
    _ = (same ▸ isolate firstPiece.entries ⟨firstTime, 0⟩) := congrArg (fun result => same ▸ result) first.result_eq
    _ = isolate secondPiece.entries ⟨secondTime, 0⟩ := isolateByBoxes_transport same
    _ = second.result := second.result_eq.symm

/-- Move an original root index to the other retained spectrum at the same characteristic polynomial. -/
@[expose] def spectrumIndexTransport (first : RationalSpectrum firstPiece firstTime)
    (second : RationalSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩) :
    ResultIndex first.result → ResultIndex second.result :=
  transportResultIndex same (spectrumResult_transport first second same)

/-- The corresponding original factor multiplicity is preserved by spectrum index transport. -/
theorem spectrumIndexTransport_multiplicity (first : RationalSpectrum firstPiece firstTime)
    (second : RationalSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩)
    (index : ResultIndex first.result) :
    resultMultiplicity second.result (spectrumIndexTransport first second same index) =
      resultMultiplicity first.result index :=
  transportResultIndex_multiplicity same (spectrumResult_transport first second same) index

/-- Transport maps the complete ordered original index list onto the second original list. -/
theorem spectrumIndexTransport_indices (first : RationalSpectrum firstPiece firstTime)
    (second : RationalSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩) :
    first.indices.map (spectrumIndexTransport first second same) = second.indices :=
  transportResultIndex_indices same (spectrumResult_transport first second same)

/-- Transporting an index back recovers the original factor/root index. -/
theorem spectrumIndexTransport_inverse (first : RationalSpectrum firstPiece firstTime)
    (second : RationalSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩)
    (index : ResultIndex first.result) :
    spectrumIndexTransport second first same.symm (spectrumIndexTransport first second same index) = index :=
  transportResultIndex_inverse same (spectrumResult_transport first second same) index

/-- Corresponding indices in the two original caches name equivalent roots. -/
def spectrumIndexTransport_root (first : RationalSpectrum firstPiece firstTime)
    (second : RationalSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩)
    (index : ResultIndex first.result) :
    Equivalence.NamedEquivalent (resultRoot first.result first.readbacks index).name
      (resultRoot second.result second.readbacks (spectrumIndexTransport first second same index)).name :=
  resultRoot_transport_equivalent first.result second.result first.readbacks second.readbacks
    same (spectrumResult_transport first second same) index

variable {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

set_option genInjectivity false in
/-- Comparison retains the exact first cached spectrum of an original piece join.

The second original spectrum remains in the join's next cell preparation.
The observed equation identifies the first spectrum with the returned cache.
-/
structure PieceJoinRootComparison
    (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) where
  /-- The retained upper spectrum and its actual preparation equation. -/
  first : {spectrum : RationalSpectrum join.first join.firstCell.upper //
    spectrum = RationalSpectrum.prepare join.first join.firstCell.upper}
  /-- The first cell returned this exact cached spectrum. -/
  observed : FullCellPreparation.upperSpectrum (piece := join.first) (hermitian := join.firstHermitian)
    (cell := join.firstCell) positive budget ordered height heightPositive proper join.firstPrepared = some first

/-- The original matrix join identifies these two actual characteristic polynomials. -/
theorem PieceJoinRootComparison.samePolynomial
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (_comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join) :
    atParameter join.first.entries ⟨join.firstCell.upper, 0⟩ =
      atParameter join.next.entries ⟨join.nextCell.lower, 0⟩ := by
  rw [join.firstEnd, join.nextStart]
  exact join_characteristic join.entries

/-- Transport an original root index to the next retained piece's original spectrum. -/
@[expose] def PieceJoinRootComparison.index
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join) :
    ResultIndex comparison.first.val.result → ResultIndex join.nextPrepared.leftBoundary.spectrum.result :=
  spectrumIndexTransport comparison.first.val join.nextPrepared.leftBoundary.spectrum
    (comparison.samePolynomial positive budget ordered height heightPositive proper)

/-- Recover the first original index from an index of the next retained spectrum. -/
@[expose] def PieceJoinRootComparison.reverseIndex
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join) :
    ResultIndex join.nextPrepared.leftBoundary.spectrum.result → ResultIndex comparison.first.val.result :=
  spectrumIndexTransport join.nextPrepared.leftBoundary.spectrum comparison.first.val
    (comparison.samePolynomial positive budget ordered height heightPositive proper).symm

/-- The two directions recover each original index. -/
theorem PieceJoinRootComparison.reverse_index
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    comparison.reverseIndex positive budget ordered height heightPositive proper
      (comparison.index positive budget ordered height heightPositive proper index) = index :=
  spectrumIndexTransport_inverse comparison.first.val join.nextPrepared.leftBoundary.spectrum
    (comparison.samePolynomial positive budget ordered height heightPositive proper) index

/-- Reversing and then transporting recovers each next-piece original index. -/
theorem PieceJoinRootComparison.index_reverse
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex join.nextPrepared.leftBoundary.spectrum.result) :
    comparison.index positive budget ordered height heightPositive proper
      (comparison.reverseIndex positive budget ordered height heightPositive proper index) = index :=
  spectrumIndexTransport_inverse join.nextPrepared.leftBoundary.spectrum comparison.first.val
    (comparison.samePolynomial positive budget ordered height heightPositive proper).symm index

/-- The comparison maps every original index in order onto the next original index list. -/
theorem PieceJoinRootComparison.indices
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join) :
    comparison.first.val.indices.map (comparison.index positive budget ordered height heightPositive proper) =
      join.nextPrepared.leftBoundary.spectrum.indices :=
  spectrumIndexTransport_indices comparison.first.val join.nextPrepared.leftBoundary.spectrum
    (comparison.samePolynomial positive budget ordered height heightPositive proper)

/-- Corresponding original factor indices retain the same multiplicity. -/
theorem PieceJoinRootComparison.multiplicity
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    resultMultiplicity join.nextPrepared.leftBoundary.spectrum.result
      (comparison.index positive budget ordered height heightPositive proper index) =
      resultMultiplicity comparison.first.val.result index :=
  spectrumIndexTransport_multiplicity comparison.first.val join.nextPrepared.leftBoundary.spectrum
    (comparison.samePolynomial positive budget ordered height heightPositive proper) index

/-- Corresponding original cached channels name equivalent roots. -/
def PieceJoinRootComparison.root
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    Equivalence.NamedEquivalent (resultRoot comparison.first.val.result comparison.first.val.readbacks index).name
      (resultRoot join.nextPrepared.leftBoundary.spectrum.result join.nextPrepared.leftBoundary.spectrum.readbacks
        (comparison.index positive budget ordered height heightPositive proper index)).name :=
  spectrumIndexTransport_root comparison.first.val join.nextPrepared.leftBoundary.spectrum
    (comparison.samePolynomial positive budget ordered height heightPositive proper) index

set_option genInjectivity false in
/-- An original join either retains its index comparison or lacks the first cached spectrum. -/
inductive PieceJoinIncidence
    (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) : Type 1 where
  /-- The first cell did not return an upper spectrum. -/
  | unresolved (missing : FullCellPreparation.upperSpectrum (piece := join.first)
      (hermitian := join.firstHermitian) (cell := join.firstCell)
      positive budget ordered height heightPositive proper join.firstPrepared = none)
  /-- Both original spectra are retained and can be compared by original indices. -/
  | compared (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)

/-- Construct the join's root-index comparison using the existing retained spectra. -/
@[expose] def PieceJoinAttempt.incidence
    (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    PieceJoinIncidence positive budget ordered height heightPositive proper join := by
  cases observed : FullCellPreparation.upperSpectrum (piece := join.first)
      (hermitian := join.firstHermitian) (cell := join.firstCell)
      positive budget ordered height heightPositive proper join.firstPrepared with
  | none => exact .unresolved observed
  | some first => exact .compared ⟨first, observed⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
