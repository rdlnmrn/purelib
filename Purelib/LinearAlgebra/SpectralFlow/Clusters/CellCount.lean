module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.SourceCount
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Variation
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Winding.Box.Constant

/-! Count original characteristic owners on a paid parameter cell. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Polynomial
open Dense.Gaussian.Squarefree.Decomposition
open Clearance.Box.Boundary.Basic (BoundaryClearance)

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : RationalSpectrum piece t) (target : Box) (proper : target.Proper)
variable (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target)
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)

set_option genInjectivity false in
/-- A finite slice attempt retains its original spectrum, scans and factor row.

The actual isolation cannot be zero. The constant and positive branches retain
their original isolation evidence and corresponding dimension classification.
-/
inductive SliceCountAttempt where
  /-- Positive-degree isolation retains the actual source-indexed scan and factor attempts. -/
  | positive (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
      (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
      (pairwise : factors.Pairwise fun left right =>
        Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
      (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
      (dimension : 0 < n)
      (scans : List (IndexedRectangleAttempt spectrum target budget))
      (actual : scans = rectangleInventory spectrum target budget)
      (row : SourceFactorRow spectrum preprocessing factors nonempty pairwise observed target proper clearance
        positive budget scans actual)
      (rowEq : row = prepareSourceFactors spectrum preprocessing factors nonempty pairwise observed target proper
        clearance positive budget scans actual)
  /-- The source isolation returned a nonzero constant polynomial. -/
  | constant (nonzero : (atParameter piece.entries ⟨t, 0⟩).isZero = false)
      (degree : (atParameter piece.entries ⟨t, 0⟩).natDegree = 0)
      (observed : spectrum.result = .constant nonzero degree)
      (dimension : n = 0)

/-- Prepare a slice count using the retained original spectrum and its complete scan. -/
@[expose] def prepareSliceCount : SliceCountAttempt spectrum target proper clearance positive budget := by
  have shape := isolate_shape piece.entries ⟨t, 0⟩
  rw [← spectrum.result_eq] at shape
  cases observed : spectrum.result with
  | zero certificate =>
    rw [observed] at shape
    exact shape.elim
  | constant nonzero degree =>
    rw [observed] at shape
    exact .constant nonzero degree observed shape
  | positive preprocessing factors nonempty pairwise =>
    rw [observed] at shape
    let scans := rectangleInventory spectrum target budget
    let row := prepareSourceFactors spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget scans rfl
    exact .positive preprocessing factors nonempty pairwise observed shape scans rfl row rfl

/-- Read the computed weighted count, or retain the unresolved attempt. -/
@[expose] def SliceCountAttempt.count :
    SliceCountAttempt spectrum target proper clearance positive budget → Option Nat
  | .positive preprocessing factors nonempty pairwise observed _ scans actual row _ =>
    sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance positive
      budget scans actual row
  | .constant _ _ _ _ => some 0

/-- A resolved slice count computes the original characteristic contour winding. -/
theorem SliceCountAttempt.winding (attempt : SliceCountAttempt spectrum target proper clearance positive budget)
    (total : Nat) (resolved : attempt.count = some total) :
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨t, 0⟩) target = 4 * (total : Int) := by
  cases attempt with
  | constant nonzero degree observed dimension =>
    change some 0 = some total at resolved
    have totalZero : total = 0 := (Option.some.inj resolved).symm
    subst total
    let p := atParameter piece.entries ⟨t, 0⟩
    have normalized : p.normalize = Dense.Gaussian.Constants.gaussianConstant p.leadingCoeff :=
      Dense.Basic.DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degree
    calc
      Winding.Box.Basic.quadrupledBoxWinding p target =
          Winding.Box.Basic.quadrupledBoxWinding p.normalize target :=
        (Winding.Box.Basic.quadrupledBoxWinding_normalize p target).symm
      _ = Winding.Box.Basic.quadrupledBoxWinding
          (Dense.Gaussian.Constants.gaussianConstant p.leadingCoeff) target := by rw [normalized]
      _ = 0 := Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant
        (Dense.Basic.DensePolynomial.leadingCoeff_ne_zero nonzero) target
      _ = 4 * ((0 : Nat) : Int) := by rfl
  | positive preprocessing factors nonempty pairwise observed dimension scans actual row rowEq =>
    change sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget scans actual row = some total at resolved
    rw [rowEq] at resolved
    exact prepareSourceFactors_winding spectrum preprocessing factors nonempty pairwise observed target proper clearance
      positive budget scans actual total resolved

variable {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
variable {left right : Rational} (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (properRectangle : (spectralRectangle left right height ordered heightPositive).Proper)
variable (leftPrepared : BoundaryPreparation piece hermitian cell left)
variable (rightPrepared : BoundaryPreparation piece hermitian cell right)
variable (first second : Rational) (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
variable (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper)

/-- Resolved source counts on the same paid cell are equal.

The proof compares independently computed source windings through the retained
boundary preparations; equality does not identify or transport root owners.
-/
theorem sliceCounts_eq_on_cell
    (leftClear : EndpointClear leftPrepared.anchor.diagonalization)
    (leftPaid : 4 * ((n : Rational) * leftPrepared.variation) ≤ leftClear.inverse.actionGap)
    (rightClear : EndpointClear rightPrepared.anchor.diagonalization)
    (rightPaid : 4 * ((n : Rational) * rightPrepared.variation) ≤ rightClear.inverse.actionGap)
    (firstSpectrum : RationalSpectrum piece first) (secondSpectrum : RationalSpectrum piece second)
    (firstAttempt : SliceCountAttempt firstSpectrum (spectralRectangle left right height ordered heightPositive)
      properRectangle (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared
        rightClear rightPaid first firstInside) positive budget)
    (secondAttempt : SliceCountAttempt secondSpectrum (spectralRectangle left right height ordered heightPositive)
      properRectangle (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared
        rightClear rightPaid second secondInside) positive budget)
    (firstCount secondCount : Nat) (firstResolved : firstAttempt.count = some firstCount)
    (secondResolved : secondAttempt.count = some secondCount) : firstCount = secondCount := by
  have firstWinding := SliceCountAttempt.winding firstSpectrum _ properRectangle
    (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared rightClear
      rightPaid first firstInside) positive budget firstAttempt firstCount firstResolved
  have secondWinding := SliceCountAttempt.winding secondSpectrum _ properRectangle
    (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared rightClear
      rightPaid second secondInside) positive budget secondAttempt secondCount secondResolved
  have along := characteristicWinding_eq_on_cell ordered height heightPositive properRectangle
    leftPrepared leftClear leftPaid rightPrepared rightClear rightPaid firstInside secondInside
  have equal : (4 : Int) * (firstCount : Int) = 4 * (secondCount : Int) :=
    firstWinding.symm.trans (along.trans secondWinding)
  apply Int.ofNat.inj
  exact Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) equal

set_option genInjectivity false in
/-- A cell attempt retains unpaid boundaries or both original slice attempts.

The paid constructor certifies only the contour boundaries. Each retained
slice can still be unresolved, and its original factor attempts remain available.
-/
inductive CellCountOutcome where
  /-- The original left boundary was singular or its variation payment failed. -/
  | leftUnpaid (failure : match leftPrepared.outcome with
      | .clear _ _ _ => False
      | _ => True)
  /-- The original right boundary was singular or its variation payment failed. -/
  | rightUnpaid (failure : match rightPrepared.outcome with
      | .clear _ _ _ => False
      | _ => True)
  /-- Both boundaries paid; retain the computed slice attempts and their caches. -/
  | paid (leftClear : EndpointClear leftPrepared.anchor.diagonalization)
      (leftAnchor : leftPrepared.anchor.outcome = .clear leftClear)
      (leftPaid : 4 * ((n : Rational) * leftPrepared.variation) ≤ leftClear.inverse.actionGap)
      (leftObserved : leftPrepared.outcome = .clear leftClear leftAnchor leftPaid)
      (rightClear : EndpointClear rightPrepared.anchor.diagonalization)
      (rightAnchor : rightPrepared.anchor.outcome = .clear rightClear)
      (rightPaid : 4 * ((n : Rational) * rightPrepared.variation) ≤ rightClear.inverse.actionGap)
      (rightObserved : rightPrepared.outcome = .clear rightClear rightAnchor rightPaid)
      (firstAttempt : SliceCountAttempt leftPrepared.spectrum
        (spectralRectangle left right height ordered heightPositive) properRectangle
        (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared rightClear
          rightPaid cell.lower ⟨le_rfl, cell.ordered⟩) positive budget)
      (firstEq : firstAttempt = prepareSliceCount leftPrepared.spectrum
        (spectralRectangle left right height ordered heightPositive) properRectangle
        (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared rightClear
          rightPaid cell.lower ⟨le_rfl, cell.ordered⟩) positive budget)
      (secondSpectrum : RationalSpectrum piece second)
      (secondSpectrumEq : secondSpectrum = RationalSpectrum.prepare piece second)
      (secondAttempt : SliceCountAttempt secondSpectrum (spectralRectangle left right height ordered heightPositive)
        properRectangle (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared
          rightClear rightPaid second secondInside) positive budget)
      (secondEq : secondAttempt = prepareSliceCount secondSpectrum
        (spectralRectangle left right height ordered heightPositive) properRectangle
        (rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid rightPrepared rightClear
          rightPaid second secondInside) positive budget)

/-- Compute both cell-slice attempts when the retained boundary scans pay. -/
@[expose] def prepareCellCountOutcome : CellCountOutcome positive budget ordered height heightPositive
    properRectangle leftPrepared rightPrepared second secondInside := by
  cases leftObserved : leftPrepared.outcome with
  | singular index zero anchor =>
    exact .leftUnpaid (by rw [leftObserved]; trivial)
  | unresolved clear anchor unpaid =>
    exact .leftUnpaid (by rw [leftObserved]; trivial)
  | clear leftClear leftAnchor leftPaid =>
    cases rightObserved : rightPrepared.outcome with
    | singular index zero anchor =>
      exact .rightUnpaid (by rw [rightObserved]; trivial)
    | unresolved clear anchor unpaid =>
      exact .rightUnpaid (by rw [rightObserved]; trivial)
    | clear rightClear rightAnchor rightPaid =>
      let firstClearance := rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid
        rightPrepared rightClear rightPaid cell.lower ⟨le_rfl, cell.ordered⟩
      let secondClearance := rectangleClearance ordered height heightPositive leftPrepared leftClear leftPaid
        rightPrepared rightClear rightPaid second secondInside
      let firstAttempt := prepareSliceCount leftPrepared.spectrum _ properRectangle firstClearance positive budget
      let secondSpectrum := RationalSpectrum.prepare piece second
      let secondAttempt := prepareSliceCount secondSpectrum _ properRectangle secondClearance positive budget
      exact .paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
        firstAttempt rfl secondSpectrum rfl secondAttempt rfl

set_option genInjectivity false in
/-- A cell count retains both original computed boundary preparations and their outcome. -/
structure CellCountPreparation where
  /-- The left boundary scan computed from the original piece. -/
  leftBoundary : BoundaryPreparation piece hermitian cell left
  /-- The left boundary scan is the original computation. -/
  leftEq : leftBoundary = prepareBoundary piece hermitian cell left
  /-- The right boundary scan computed from the original piece. -/
  rightBoundary : BoundaryPreparation piece hermitian cell right
  /-- Both boundary scans reuse the same computed anchor spectrum. -/
  rightSpectrumEq : rightBoundary.spectrum = leftBoundary.spectrum
  /-- The outcome retains both unpaid scans or both computed slice attempts. -/
  outcome : CellCountOutcome positive budget ordered height heightPositive properRectangle leftBoundary rightBoundary
    second secondInside
  /-- The outcome is computed from these exact retained boundaries. -/
  outcomeEq : outcome = prepareCellCountOutcome positive budget ordered height heightPositive properRectangle
    leftBoundary rightBoundary second secondInside

/-- Prepare the boundary scans and same-cell slice attempts from the original piece. -/
@[expose] def prepareCellCount : CellCountPreparation positive budget ordered height heightPositive properRectangle
    (hermitian := hermitian) (cell := cell) second secondInside :=
  let leftBoundary := prepareBoundary piece hermitian cell left
  let rightAnchor := prepareEndpoint (shifted (piece.eval cell.lower) ⟨right, 0⟩)
    (shifted_real_hermitian (piece.eval_hermitian hermitian cell.lower) right)
  let rightBoundary : BoundaryPreparation piece hermitian cell right :=
    ⟨leftBoundary.spectrum, leftBoundary.spectrum_eq, cell.variation, rfl, rightAnchor, rfl,
      prepareBoundaryOutcome rightAnchor cell.variation, rfl⟩
  ⟨leftBoundary, rfl, rightBoundary, rfl, prepareCellCountOutcome positive budget ordered height heightPositive
    properRectangle leftBoundary rightBoundary second secondInside, rfl⟩

/-- Read both source counts only when both retained slice attempts resolve. -/
@[expose] def CellCountOutcome.counts :
    CellCountOutcome positive budget ordered height heightPositive properRectangle leftPrepared rightPrepared
      second secondInside → Option (Nat × Nat)
  | .leftUnpaid _ => none
  | .rightUnpaid _ => none
  | .paid _ _ _ _ _ _ _ _ firstAttempt _ _ _ secondAttempt _ =>
    match firstAttempt.count, secondAttempt.count with
    | some firstCount, some secondCount => some (firstCount, secondCount)
    | _, _ => none

/-- Two resolved counts returned by the same paid cell are equal. -/
theorem CellCountOutcome.counts_eq
    (outcome : CellCountOutcome positive budget ordered height heightPositive properRectangle leftPrepared
      rightPrepared second secondInside) (firstCount secondCount : Nat)
    (resolved : outcome.counts = some (firstCount, secondCount)) : firstCount = secondCount := by
  cases outcome with
  | leftUnpaid failure => cases resolved
  | rightUnpaid failure => cases resolved
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    change (match firstAttempt.count, secondAttempt.count with
      | some firstCount, some secondCount => some (firstCount, secondCount)
      | _, _ => none) = some (firstCount, secondCount) at resolved
    cases firstReading : firstAttempt.count with
    | none => rw [firstReading] at resolved; cases resolved
    | some firstValue =>
      cases secondReading : secondAttempt.count with
      | none => rw [firstReading, secondReading] at resolved; cases resolved
      | some secondValue =>
        rw [firstReading, secondReading] at resolved
        cases resolved
        exact sliceCounts_eq_on_cell positive budget ordered height heightPositive properRectangle
          leftPrepared rightPrepared cell.lower second ⟨le_rfl, cell.ordered⟩ secondInside
          leftClear leftPaid rightClear rightPaid leftPrepared.spectrum secondSpectrum firstAttempt secondAttempt
          firstCount secondCount firstReading secondReading

end Purelib.LinearAlgebra.SpectralFlow.Clusters
