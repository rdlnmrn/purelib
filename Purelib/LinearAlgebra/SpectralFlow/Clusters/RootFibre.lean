module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre

/-! Characteristic-owner fibres on cells selected by original parameter roots. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
variable {cell : ParameterCell piece} {left right epsilon : Rational}
variable (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right)
variable (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

/-- Read both endpoint fibres from the actual retained full-cell preparation.

The result is absent when a boundary is unpaid. A returned fibre retains its
own endpoint characteristic spectrum and may still contain unresolved scans. -/
def FullCellPreparation.endpointFibres
    (prepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) cell) :
    Option (OwnerFibre prepared.leftBoundary.spectrum (spectralRectangle left right height ordered heightPositive)
      budget × ((upper : RationalSpectrum piece cell.upper) ×
        OwnerFibre upper (spectralRectangle left right height ordered heightPositive) budget)) :=
  CellCountOutcome.ownerFibres positive ordered height heightPositive proper
    prepared.leftBoundary prepared.rightBoundary cell.upper ⟨cell.ordered, le_rfl⟩ prepared.outcome

/-- A full-cell preparation returns fibres exactly when both boundary scans paid.

Paid slices can still contain unresolved root scans. The original preparation
retains the boundary failure in each unpaid branch. -/
theorem FullCellPreparation.endpointFibres_status
    (prepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) cell) :
    match prepared.outcome with
    | .leftUnpaid _ => prepared.endpointFibres positive budget ordered height heightPositive proper = none
    | .rightUnpaid _ => prepared.endpointFibres positive budget ordered height heightPositive proper = none
    | .paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (prepared.endpointFibres positive budget ordered height heightPositive proper).isSome = true := by
  unfold FullCellPreparation.endpointFibres
  generalize prepared.outcome = outcome
  cases outcome with
  | leftUnpaid _ => rfl
  | rightUnpaid _ => rfl
  | paid _ _ _ _ _ _ _ _ firstAttempt _ _ _ secondAttempt _ =>
    simp only [CellCountOutcome.ownerFibres]
    cases firstAttempt <;> cases secondAttempt <;> rfl

/-- Both returned endpoint fibres cover every index of their own original spectra.

The parameter-root owner is not identified with a spectral index, and the
two endpoint spectra retain distinct owners. Unresolved scans remain covered. -/
theorem FullCellPreparation.endpointFibres_covers
    (prepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) cell)
    (first : OwnerFibre prepared.leftBoundary.spectrum (spectralRectangle left right height ordered heightPositive)
      budget) (upper : RationalSpectrum piece cell.upper)
    (last : OwnerFibre upper (spectralRectangle left right height ordered heightPositive) budget)
    (_reading : prepared.endpointFibres positive budget ordered height heightPositive proper =
      some (first, ⟨upper, last⟩))
    (firstIndex : ResultIndex prepared.leftBoundary.spectrum.result) (lastIndex : ResultIndex upper.result) :
    (∃ entry ∈ first.val, entry.1 = firstIndex ∧
      (entry ∈ first.inside ∨ entry ∈ first.outside ∨ entry ∈ first.unresolved)) ∧
    (∃ entry ∈ last.val, entry.1 = lastIndex ∧
      (entry ∈ last.inside ∨ entry ∈ last.outside ∨ entry ∈ last.unresolved)) :=
  ⟨first.covers firstIndex, last.covers lastIndex⟩

/-- Read endpoint fibres through an exact incidence's own indexed cached preparation. -/
def ExactIncidences.endpointFibres {pieces : List (RawPiece n)}
    {attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces} {value : Rational}
    (incidences : ExactIncidences positive budget ordered height heightPositive proper attempts value)
    (index : Fin incidences.occurrences.length) :
    Option (OwnerFibre (incidences.prepared index).leftBoundary.spectrum
      (spectralRectangle left right height ordered heightPositive) budget ×
      ((upper : RationalSpectrum (pieces.get (incidences.occurrences.get index).1)
          (incidences.occurrences.get index).cell.upper) ×
        OwnerFibre upper (spectralRectangle left right height ordered heightPositive) budget)) :=
  (incidences.prepared index).endpointFibres positive budget ordered height heightPositive proper

/-- Every spectral index of either fibre returned at an exact incidence remains covered. -/
theorem ExactIncidences.endpointFibres_covers {pieces : List (RawPiece n)}
    {attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces} {value : Rational}
    (incidences : ExactIncidences positive budget ordered height heightPositive proper attempts value)
    (index : Fin incidences.occurrences.length)
    (first : OwnerFibre (incidences.prepared index).leftBoundary.spectrum
      (spectralRectangle left right height ordered heightPositive) budget)
    (upper : RationalSpectrum (pieces.get (incidences.occurrences.get index).1)
      (incidences.occurrences.get index).cell.upper)
    (last : OwnerFibre upper (spectralRectangle left right height ordered heightPositive) budget)
    (reading : incidences.endpointFibres positive budget ordered height heightPositive proper index =
      some (first, ⟨upper, last⟩))
    (firstIndex : ResultIndex (incidences.prepared index).leftBoundary.spectrum.result)
    (lastIndex : ResultIndex upper.result) :
    (∃ entry ∈ first.val, entry.1 = firstIndex ∧
      (entry ∈ first.inside ∨ entry ∈ first.outside ∨ entry ∈ first.unresolved)) ∧
    (∃ entry ∈ last.val, entry.1 = lastIndex ∧
      (entry ∈ last.inside ∨ entry ∈ last.outside ∨ entry ∈ last.unresolved)) :=
  (incidences.prepared index).endpointFibres_covers positive budget ordered height heightPositive proper
    first upper last reading firstIndex lastIndex

end Purelib.LinearAlgebra.SpectralFlow.Clusters
