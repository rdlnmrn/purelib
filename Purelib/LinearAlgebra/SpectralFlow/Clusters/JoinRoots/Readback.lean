module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.JoinRoots
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum

/-! Coherent readbacks along exact spectral piece joins. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat} {firstPiece secondPiece : RawPiece n} {firstTime secondTime : Rational}

/-- Corresponding indices in the two original caches name equivalent roots. -/
def spectrumIndexTransport_root (first : BoxSpectrum firstPiece firstTime)
    (second : BoxSpectrum secondPiece secondTime)
    (same : atParameter firstPiece.entries ⟨firstTime, 0⟩ = atParameter secondPiece.entries ⟨secondTime, 0⟩)
    (index : ResultIndex first.result) :
    Equivalence.NamedEquivalent (resultRoot first.result first.readbacks index).name
      (resultRoot second.result second.readbacks (spectrumIndexTransport first second same index)).name :=
  resultRoot_transport_equivalent first.result second.result first.readbacks second.readbacks
    same (spectrumResult_transport first second same) index

variable {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

/-- Corresponding original cached channels name equivalent roots. -/
def PieceJoinRootComparison.root
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    Equivalence.NamedEquivalent (resultRoot comparison.first.val.result comparison.first.val.readbacks index).name
      (resultRoot join.nextPrepared.leftBoundary.spectrum.result join.nextPrepared.leftBoundary.spectrum.readbacks
        (comparison.index positive budget ordered height heightPositive proper index)).name :=
  spectrumIndexTransport_root comparison.first.val join.nextPrepared.leftBoundary.spectrum
    (join.samePolynomial positive budget ordered height heightPositive proper) index

end Purelib.LinearAlgebra.SpectralFlow.Clusters
