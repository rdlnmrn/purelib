module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Weight
public import Purelib.Geometry.Rational.Box.Bounds

/-! Geometric readbacks of retained spectral-cluster corridors. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

variable {n : Nat} {piece : RawPiece n}
variable {firstTime secondTime : Rational} {target : Box} {firstBudget secondBudget : Nat}
variable {firstSpectrum : RationalSpectrum piece firstTime} {secondSpectrum : RationalSpectrum piece secondTime}

/-- Inside owners of the same rectangle have a certified common geometric corridor.

The returned stages belong to the actual retained root approximations. Every
later pair of samples lies within the original rectangle's squared diagonal;
this does not assert an individual matching of the two owners.
-/
theorem OwnerFibre.inside_pair_bound
    (first : OwnerFibre firstSpectrum target firstBudget) (second : OwnerFibre secondSpectrum target secondBudget)
    (firstEntry : IndexedRectangleAttempt firstSpectrum target firstBudget) (firstInside : firstEntry ∈ first.inside)
    (secondEntry : IndexedRectangleAttempt secondSpectrum target secondBudget)
    (secondInside : secondEntry ∈ second.inside) :
    ∃ firstStage secondStage, ∀ firstLater secondLater, firstStage ≤ firstLater → secondStage ≤ secondLater →
      Gaussian.Norm.Basic.normSq
        ((resultOwnerApproximation firstSpectrum.result firstSpectrum.readbacks firstEntry.1).sample firstLater -
          (resultOwnerApproximation secondSpectrum.result secondSpectrum.readbacks secondEntry.1).sample secondLater) ≤
            target.diagonalSq := by
  obtain ⟨firstStage, firstSamples⟩ := first.inside_samples firstEntry firstInside
  obtain ⟨secondStage, secondSamples⟩ := second.inside_samples secondEntry secondInside
  refine ⟨firstStage, secondStage, ?_⟩
  intro firstLater secondLater firstOrder secondOrder
  exact Box.normSq_sub_le_diagonalSq (firstSamples firstLater firstOrder).contains
    (secondSamples secondLater secondOrder).contains

/-- Two inside observations of the same original root eventually lie in both rectangles.

The observations can use different scan budgets and rectangles, but retain
the same original spectrum and root index. This is an overlap witness, not
a matching between independently isolated spectra.
-/
theorem OwnerFibre.overlap_samples
    {time : Rational} {spectrum : RationalSpectrum piece time} {firstBox secondBox : Box}
    {firstDepth secondDepth : Nat} (first : OwnerFibre spectrum firstBox firstDepth)
    (second : OwnerFibre spectrum secondBox secondDepth)
    (firstEntry : IndexedRectangleAttempt spectrum firstBox firstDepth) (firstInside : firstEntry ∈ first.inside)
    (secondEntry : IndexedRectangleAttempt spectrum secondBox secondDepth) (secondInside : secondEntry ∈ second.inside)
    (sameOwner : firstEntry.1 = secondEntry.1) :
    ∃ firstStage secondStage, ∀ later, firstStage ≤ later → secondStage ≤ later →
      firstBox.StrictContains
        ((resultOwnerApproximation spectrum.result spectrum.readbacks firstEntry.1).sample later) ∧
      secondBox.StrictContains
        ((resultOwnerApproximation spectrum.result spectrum.readbacks firstEntry.1).sample later) := by
  obtain ⟨firstStage, firstSamples⟩ := first.inside_samples firstEntry firstInside
  obtain ⟨secondStage, secondSamples⟩ := second.inside_samples secondEntry secondInside
  refine ⟨firstStage, secondStage, ?_⟩
  intro later firstOrder secondOrder
  constructor
  · exact firstSamples later firstOrder
  · rw [sameOwner]
    exact secondSamples later secondOrder

variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
variable {left right : Rational} (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)
variable (leftPrepared : BoundaryPreparation piece hermitian cell left)
variable (rightPrepared : BoundaryPreparation piece hermitian cell right)
variable (second : Rational) (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper)

/-- Read the boundary clearance at a cell point from the actual paid outcome.

Unpaid outcomes return none; a paid outcome uses its retained boundary scans
and payments at the supplied point, without preparing either scan again.
-/
@[expose] def CellCountOutcome.clearanceAt
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    Option (BoundaryClearance (atParameter piece.entries ⟨value, 0⟩)
      (spectralRectangle left right height ordered heightPositive)) := by
  cases outcome with
  | leftUnpaid _ => exact none
  | rightUnpaid _ => exact none
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    exact some (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared
      rightClear rightPaid value inside)

/-- The retained paid cell uses one common positive boundary margin at all its points. -/
theorem CellCountOutcome.clearanceAt_bound_eq
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (first last : Rational) (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) :
    (outcome.clearanceAt positive budget ordered height heightPositive proper leftPrepared rightPrepared second
      secondInside first firstInside).map BoundaryClearance.bound =
    (outcome.clearanceAt positive budget ordered height heightPositive proper leftPrepared rightPrepared second
      secondInside last lastInside).map BoundaryClearance.bound := by
  cases outcome <;> rfl

/-- A resolved cell count has an actual boundary clearance at every point in its parameter cell. -/
theorem CellCountOutcome.clearanceAt_of_counts
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (firstCount secondCount : Nat)
    (resolved : outcome.counts = some (firstCount, secondCount))
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    ∃ clearance, outcome.clearanceAt positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside value inside = some clearance := by
  cases outcome with
  | leftUnpaid failure => cases resolved
  | rightUnpaid failure => cases resolved
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    exact ⟨_, rfl⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
