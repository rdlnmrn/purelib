module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Overlap
import Purelib.Data.Int.Arithmetic

/-! Two adjacent paid-cell cluster attempts on one original matrix piece. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial

variable {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
variable {cell : ParameterCell piece} {left right : Rational}
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)
variable (second : Rational) (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper)

/-- Prepare a cell using its already computed lower-endpoint spectrum.

The retained spectrum must be the result of the original preparation at the
same parameter. The two boundary preparations and lower slice consume this
exact cache; the upper slice retains its independently prepared spectrum.
-/
@[expose] def prepareCellCountWithSpectrum
    (spectrum : RationalSpectrum piece cell.lower)
    (spectrumEq : spectrum = RationalSpectrum.prepare piece cell.lower) :
    CellCountPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (cell := cell) second secondInside := by
  let leftAnchor := prepareEndpoint (shifted (piece.eval cell.lower) ⟨left, 0⟩)
    (shifted_real_hermitian (piece.eval_hermitian hermitian cell.lower) left)
  let leftBoundary : BoundaryPreparation piece hermitian cell left :=
    ⟨spectrum, spectrumEq, cell.variation, rfl, leftAnchor, rfl,
      prepareBoundaryOutcome leftAnchor cell.variation, rfl⟩
  let rightAnchor := prepareEndpoint (shifted (piece.eval cell.lower) ⟨right, 0⟩)
    (shifted_real_hermitian (piece.eval_hermitian hermitian cell.lower) right)
  let rightBoundary : BoundaryPreparation piece hermitian cell right :=
    ⟨spectrum, spectrumEq, cell.variation, rfl, rightAnchor, rfl,
      prepareBoundaryOutcome rightAnchor cell.variation, rfl⟩
  have leftEq : leftBoundary = prepareBoundary piece hermitian cell left := by
    cases spectrumEq
    rfl
  exact ⟨leftBoundary, leftEq, rightBoundary, rfl,
    prepareCellCountOutcome positive budget ordered height heightPositive proper leftBoundary rightBoundary
      second secondInside, rfl⟩

/-- Transport the exact computed spectrum along an equality of parameter endpoints. -/
theorem transportedSpectrum_prepare {first last : Rational} (same : first = last)
    (spectrum : RationalSpectrum piece first) (computed : spectrum = RationalSpectrum.prepare piece first) :
    (same ▸ spectrum) = RationalSpectrum.prepare piece last := by
  cases same
  exact computed

/-- Resolved slice counts independently read both original characteristic windings. -/
theorem CellCountOutcome.windings_of_counts
    (leftPrepared : BoundaryPreparation piece hermitian cell left)
    (rightPrepared : BoundaryPreparation piece hermitian cell right)
    (outcome : CellCountOutcome positive budget ordered height heightPositive proper leftPrepared rightPrepared
      second secondInside) (firstCount secondCount : Nat)
    (resolved : outcome.counts = some (firstCount, secondCount)) :
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨cell.lower, 0⟩)
        (spectralRectangle left right height ordered heightPositive) = 4 * (firstCount : Int) ∧
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨second, 0⟩)
        (spectralRectangle left right height ordered heightPositive) = 4 * (secondCount : Int) := by
  cases outcome with
  | leftUnpaid failure => cases resolved
  | rightUnpaid failure => cases resolved
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    change (match firstAttempt.count, secondAttempt.count with
      | some first, some last => some (first, last)
      | _, _ => none) = some (firstCount, secondCount) at resolved
    cases firstReading : firstAttempt.count with
    | none => rw [firstReading] at resolved; cases resolved
    | some firstValue =>
      cases secondReading : secondAttempt.count with
      | none => rw [firstReading, secondReading] at resolved; cases resolved
      | some secondValue =>
        rw [firstReading, secondReading] at resolved
        cases resolved
        exact ⟨SliceCountAttempt.winding _ _ proper _ positive budget firstAttempt firstCount firstReading,
          SliceCountAttempt.winding _ _ proper _ positive budget secondAttempt secondCount secondReading⟩

variable {firstCell secondCell : ParameterCell piece}
variable (join : firstCell.upper = secondCell.lower)

set_option genInjectivity false in
/-- Two original adjacent cell preparations with their common parameter join.

Each outcome remains independently inspectable, including its unpaid boundary
or unresolved factor attempts. The input cells retain their original piece.
-/
structure TwoCellPreparation where
  /-- The two original parameter cells share this exact endpoint. -/
  shared : firstCell.upper = secondCell.lower
  /-- First cell, including its source and join slice attempts. -/
  first : CellCountPreparation positive budget ordered height heightPositive proper
    (hermitian := hermitian) (cell := firstCell) firstCell.upper ⟨firstCell.ordered, le_rfl⟩
  /-- Second cell, including its join and final slice attempts. -/
  second : CellCountPreparation positive budget ordered height heightPositive proper
    (hermitian := hermitian) (cell := secondCell) secondCell.upper ⟨secondCell.ordered, le_rfl⟩

/-- Prepare both original cells, reusing the first target spectrum at the join when available. -/
@[expose] def prepareTwoCells : TwoCellPreparation positive budget ordered height heightPositive proper
    (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell) := by
  let first := prepareCellCount positive budget ordered height heightPositive proper
    (hermitian := hermitian) (cell := firstCell) firstCell.upper ⟨firstCell.ordered, le_rfl⟩
  let second := match first.outcome with
    | .leftUnpaid _ => prepareCellCount positive budget ordered height heightPositive proper
        (hermitian := hermitian) (cell := secondCell) secondCell.upper ⟨secondCell.ordered, le_rfl⟩
    | .rightUnpaid _ => prepareCellCount positive budget ordered height heightPositive proper
        (hermitian := hermitian) (cell := secondCell) secondCell.upper ⟨secondCell.ordered, le_rfl⟩
    | .paid _ _ _ _ _ _ _ _ _ _ spectrum spectrumEq _ _ =>
      prepareCellCountWithSpectrum positive budget ordered height heightPositive proper
        (hermitian := hermitian) (cell := secondCell) secondCell.upper ⟨secondCell.ordered, le_rfl⟩
        (join ▸ spectrum) (transportedSpectrum_prepare join spectrum spectrumEq)
  exact ⟨join, first, second⟩

/-- Every parameter between the two displayed endpoints lies in an original cell. -/
theorem TwoCellPreparation.covers
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell))
    (value : Rational) (inside : firstCell.lower ≤ value ∧ value ≤ secondCell.upper) :
    (firstCell.lower ≤ value ∧ value ≤ firstCell.upper) ∨
      (secondCell.lower ≤ value ∧ value ≤ secondCell.upper) := by
  cases le_total value firstCell.upper with
  | inl before => exact Or.inl ⟨inside.1, before⟩
  | inr after => exact Or.inr ⟨prepared.shared ▸ after, inside.2⟩

/-- Read the four actual slice counts only when both original cell attempts resolve. -/
@[expose] def TwoCellPreparation.counts
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell)) :
    Option (Nat × Nat × Nat × Nat) :=
  match prepared.first.outcome.counts, prepared.second.outcome.counts with
  | some (first, joinLeft), some (joinRight, last) => some (first, joinLeft, joinRight, last)
  | _, _ => none

/-- Resolved counts agree across both cells and their shared characteristic slice. -/
theorem TwoCellPreparation.counts_transport
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell))
    (a b c d : Nat) (firstResolved : prepared.first.outcome.counts = some (a, b))
    (secondResolved : prepared.second.outcome.counts = some (c, d)) : a = b ∧ b = c ∧ c = d := by
  have firstEq := prepared.first.outcome.counts_eq positive budget ordered height heightPositive proper
    prepared.first.leftBoundary prepared.first.rightBoundary firstCell.upper ⟨firstCell.ordered, le_rfl⟩
    a b firstResolved
  have secondEq := prepared.second.outcome.counts_eq positive budget ordered height heightPositive proper
    prepared.second.leftBoundary prepared.second.rightBoundary secondCell.upper ⟨secondCell.ordered, le_rfl⟩
    c d secondResolved
  have firstWinding := CellCountOutcome.windings_of_counts positive budget ordered height heightPositive proper
    firstCell.upper ⟨firstCell.ordered, le_rfl⟩ prepared.first.leftBoundary prepared.first.rightBoundary
    prepared.first.outcome a b firstResolved
  have secondWinding := CellCountOutcome.windings_of_counts positive budget ordered height heightPositive proper
    secondCell.upper ⟨secondCell.ordered, le_rfl⟩ prepared.second.leftBoundary prepared.second.rightBoundary
    prepared.second.outcome c d secondResolved
  have middle : (4 : Int) * (b : Int) = 4 * (c : Int) := by
    rw [← firstWinding.2, ← secondWinding.1, prepared.shared]
  have middleEq : b = c := by
    apply Int.ofNat.inj
    exact Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) middle
  exact ⟨firstEq, middleEq, secondEq⟩

/-- Transport the same retained scan fibre along an equality of its complete spectral owners. -/
def OwnerFibre.transport {firstTime lastTime : Rational} {first : RationalSpectrum piece firstTime}
    {last : RationalSpectrum piece lastTime} {target : Box} {depth : Nat}
    (sameTime : firstTime = lastTime) (sameSpectrum : (sameTime ▸ first) = last)
    (fibre : OwnerFibre first target depth) : OwnerFibre last target depth := by
  cases sameTime
  cases sameSpectrum
  exact fibre

/-- Read both cached scans at the actual shared parameter, when both cells retain fibres.

The first scan is transported along equality of the entire characteristic
spectrum, including its cached root readbacks. Neither scan is recomputed.
-/
def TwoCellPreparation.joinFibres
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell)) :
    Option (OwnerFibre prepared.second.leftBoundary.spectrum
        (spectralRectangle left right height ordered heightPositive) budget ×
      OwnerFibre prepared.second.leftBoundary.spectrum
        (spectralRectangle left right height ordered heightPositive) budget) := by
  cases firstOutcome : prepared.first.outcome with
  | leftUnpaid failure => exact none
  | rightUnpaid failure => exact none
  | paid firstLeftClear firstLeftAnchor firstLeftPaid firstLeftObserved firstRightClear firstRightAnchor
      firstRightPaid firstRightObserved firstStart firstStartEq joinSpectrum joinSpectrumEq firstJoin firstJoinEq =>
    cases secondOutcome : prepared.second.outcome with
    | leftUnpaid failure => exact none
    | rightUnpaid failure => exact none
    | paid secondLeftClear secondLeftAnchor secondLeftPaid secondLeftObserved secondRightClear secondRightAnchor
        secondRightPaid secondRightObserved secondJoin secondJoinEq secondSpectrum secondSpectrumEq secondEnd
        secondEndEq =>
      let firstFibre := SliceCountAttempt.fibre proper _ positive firstJoin
      let secondFibre := SliceCountAttempt.fibre proper _ positive secondJoin
      match firstFibre, secondFibre with
      | some first, some last =>
        have same : (prepared.shared ▸ joinSpectrum) = prepared.second.leftBoundary.spectrum :=
          (transportedSpectrum_prepare prepared.shared joinSpectrum joinSpectrumEq).trans
            prepared.second.leftBoundary.spectrum_eq.symm
        exact some (OwnerFibre.transport prepared.shared same first, last)
      | _, _ => exact none

/-- Compute complete shared-parameter incidence from the two retained scan fibres. -/
def TwoCellPreparation.joinOverlap
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell)) :
    Option ((first : OwnerFibre prepared.second.leftBoundary.spectrum
        (spectralRectangle left right height ordered heightPositive) budget) ×
      (last : OwnerFibre prepared.second.leftBoundary.spectrum
        (spectralRectangle left right height ordered heightPositive) budget) ×
      List (OverlapOwner first last)) :=
  match prepared.joinFibres positive budget ordered height heightPositive proper with
  | none => none
  | some (first, last) => some ⟨first, last, overlapInventory first last⟩

/-- Read the classifications of the retained join-incidence rows in original index order. -/
def TwoCellPreparation.joinClasses
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell)) :
    Option (List OverlapClass) :=
  match prepared.joinOverlap positive budget ordered height heightPositive proper with
  | none => none
  | some ⟨first, last, entries⟩ => some (entries.map fun entry => entry.classify first last)

/-- Every returned join incidence includes and classifies each original shared-spectrum index. -/
theorem TwoCellPreparation.joinOverlap_covers
    (prepared : TwoCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell)) :
    match prepared.joinOverlap positive budget ordered height heightPositive proper with
    | none => True
    | some ⟨first, last, entries⟩ =>
      ∀ index : ResultIndex prepared.second.leftBoundary.spectrum.result,
        ∃ entry ∈ entries, entry.index = index ∧
          match entry.classify first last with
          | .common => entry.firstOccurrence.entry.2.status = .inside ∧
              entry.secondOccurrence.entry.2.status = .inside
          | .excluded => entry.firstOccurrence.entry.2.status = .outside ∨
              entry.secondOccurrence.entry.2.status = .outside
          | .unresolved => entry.firstOccurrence.entry.2.status = .unresolved ∨
              entry.secondOccurrence.entry.2.status = .unresolved := by
  unfold TwoCellPreparation.joinOverlap
  cases reading : prepared.joinFibres positive budget ordered height heightPositive proper with
  | none => exact True.intro
  | some fibres =>
    cases fibres with
    | mk first last =>
      intro index
      exact overlapInventory_covers_classified first last index

end Purelib.LinearAlgebra.SpectralFlow.Clusters
