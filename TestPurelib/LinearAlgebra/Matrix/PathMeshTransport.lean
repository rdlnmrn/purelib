module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.JoinRoots.Readback

/-! A generic client of the checked-path count comparison. -/

public section

namespace TestPurelib.LinearAlgebra.Matrix.PathMeshTransport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Approximation.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

/-- Every prepared slice retains the actual dimension of its isolation branch. -/
theorem prepared_slice_dimension {n : Nat} {piece : RawPiece n} {t epsilon : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (proper : target.Proper)
    (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target)
    (positive : 0 < epsilon) (budget : Nat) :
    match prepareSliceCount spectrum target proper clearance positive budget with
    | .constant _ _ _ _ => n = 0
    | .positive _ _ _ _ _ _ _ _ _ _ => 0 < n := by
  cases attempt : prepareSliceCount spectrum target proper clearance positive budget with
  | constant _ _ _ dimension => exact dimension
  | positive _ _ _ _ _ dimension _ _ _ _ => exact dimension

/-- Any two resolved cell readings on a fully resolved checked path agree. -/
theorem counts_agree {n : Nat} {pieces : List (RawPiece n)} {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (chain : Chain pieces) (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces)
    (resolved : ∀ row ∈ attempts.counts positive budget ordered height heightPositive proper,
      ∀ reading ∈ row, ∃ a b, reading = some (a, b))
    (firstRow secondRow : List (Option (Nat × Nat)))
    (firstRowMem : firstRow ∈ attempts.counts positive budget ordered height heightPositive proper)
    (secondRowMem : secondRow ∈ attempts.counts positive budget ordered height heightPositive proper)
    (a b c d : Nat) (firstMem : some (a, b) ∈ firstRow) (secondMem : some (c, d) ∈ secondRow) :
    a = b ∧ b = c ∧ c = d := by
  obtain ⟨value, uniform⟩ := attempts.counts_uniform positive budget ordered height heightPositive proper chain resolved
  have first := uniform firstRow firstRowMem (some (a, b)) firstMem
  have second := uniform secondRow secondRowMem (some (c, d)) secondMem
  cases first
  cases second
  exact ⟨rfl, rfl, rfl⟩

/-- An actually unresolved cell prevents the whole-path resolution hypothesis. -/
theorem unresolved_prevents_resolution {n : Nat} {pieces : List (RawPiece n)} {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces)
    (row : List (Option (Nat × Nat)))
    (rowMem : row ∈ attempts.counts positive budget ordered height heightPositive proper)
    (unresolved : none ∈ row) :
    ¬ (∀ row ∈ attempts.counts positive budget ordered height heightPositive proper,
      ∀ reading ∈ row, ∃ a b, reading = some (a, b)) := by
  intro resolved
  obtain ⟨_, _, impossible⟩ := resolved row rowMem none unresolved
  cases impossible

/-- A compared join provides an equivalent original root channel at each original index. -/
def corresponding_roots {n : Nat} {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    Equivalence.NamedEquivalent (resultRoot comparison.first.val.result comparison.first.val.readbacks index).name
      (resultRoot join.nextPrepared.leftBoundary.spectrum.result join.nextPrepared.leftBoundary.spectrum.readbacks
        (comparison.index positive budget ordered height heightPositive proper index)).name :=
  comparison.root positive budget ordered height heightPositive proper index

/-- A join comparison recovers each original index after a round trip. -/
theorem original_index_roundtrip {n : Nat} {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    comparison.reverseIndex positive budget ordered height heightPositive proper
      (comparison.index positive budget ordered height heightPositive proper index) = index :=
  comparison.reverse_index positive budget ordered height heightPositive proper index

/-- A join comparison preserves each original factor multiplicity. -/
theorem original_multiplicity {n : Nat} {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper}
    (comparison : PieceJoinRootComparison positive budget ordered height heightPositive proper join)
    (index : ResultIndex comparison.first.val.result) :
    resultMultiplicity join.nextPrepared.leftBoundary.spectrum.result
      (comparison.index positive budget ordered height heightPositive proper index) =
      resultMultiplicity comparison.first.val.result index :=
  comparison.multiplicity positive budget ordered height heightPositive proper index

/-- Read the actual original and transported multiplicities, or the missing-cache outcome. -/
def joinMultiplicityPairs {n : Nat} {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right) (height : Rational)
    (heightPositive : 0 < height) (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    Option (List (Nat × Nat)) :=
  match join.incidence positive budget ordered height heightPositive proper with
  | .unresolved _ => none
  | .compared comparison => some (comparison.first.val.indices.map fun index =>
      (resultMultiplicity comparison.first.val.result index,
        resultMultiplicity join.nextPrepared.leftBoundary.spectrum.result
          (comparison.index positive budget ordered height heightPositive proper index)))

end TestPurelib.LinearAlgebra.Matrix.PathMeshTransport
