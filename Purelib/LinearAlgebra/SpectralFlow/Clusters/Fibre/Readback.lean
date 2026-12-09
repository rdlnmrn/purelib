module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Overlap
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification.Readback

/-! Coherent root samples of the original exact spectral fibre. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable {spectrum : BoxSpectrum piece t} {target : Box} {budget : Nat}

/-- All later samples of an inside fibre member lie strictly inside the same rectangle. -/
theorem OwnerFibre.inside_samples (fibre : OwnerFibre spectrum target budget)
    (entry : IndexedRectangleAttempt spectrum target budget) (member : entry ∈ fibre.inside) :
    ∃ stage, ∀ later, stage ≤ later →
      target.StrictContains ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.1).sample later) := by
  have status := ((fibre.mem_inside entry).mp member).2
  obtain ⟨stage, _selected⟩ := entry.2.insideStage_of_status.mpr status
  refine ⟨stage.val, ?_⟩
  intro later order
  exact resultOwnerBox_inside_samples spectrum.result spectrum.readbacks entry.1 target stage.val later
    (by rw [← ownerBoxes_eq_resultOwnerBox spectrum]; exact stage.property) order

/-- All later samples of an outside fibre member remain outside the same rectangle. -/
theorem OwnerFibre.outside_samples (fibre : OwnerFibre spectrum target budget)
    (entry : IndexedRectangleAttempt spectrum target budget) (member : entry ∈ fibre.outside) :
    ∃ stage, ∀ later, stage ≤ later →
      ¬ target.Contains ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.1).sample later) := by
  have status := ((fibre.mem_outside entry).mp member).2
  obtain ⟨stage, _selected⟩ := entry.2.outsideStage_of_status.mpr status
  refine ⟨stage.val, ?_⟩
  intro later order
  exact resultOwnerBox_outside_samples spectrum.result spectrum.readbacks entry.1 target stage.val later
    (by rw [← ownerBoxes_eq_resultOwnerBox spectrum]; exact stage.property) order

/-- The characteristic polynomial vanishes at the same original owner entry. -/
def OwnerFibre.inside_root_zero
    (_fibre : OwnerFibre spectrum target budget) (entry : IndexedRectangleAttempt spectrum target budget) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
      (Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.polynomialEval
        (atParameter piece.entries ⟨t, 0⟩) (resultRoot spectrum.result spectrum.readbacks entry.1)).name
      (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name :=
  resultRoot_zero spectrum.result spectrum.readbacks entry.1

variable {firstTime secondTime : Rational} {target : Box} {firstBudget secondBudget : Nat}
variable {firstSpectrum : BoxSpectrum piece firstTime} {secondSpectrum : BoxSpectrum piece secondTime}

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
    {time : Rational} {spectrum : BoxSpectrum piece time} {firstBox secondBox : Box}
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

variable {time : Rational} {spectrum : BoxSpectrum piece time}
variable {firstBox secondBox : Box} {firstBudget secondBudget : Nat}
variable (first : OwnerFibre spectrum firstBox firstBudget) (second : OwnerFibre spectrum secondBox secondBudget)

/-- Every common owner has actual late samples in both original rectangles.

The same retained root index is used on both sides. Internal collisions and
multiplicities are not resolved into invented eigenvalue branches.
-/
theorem OverlapOwner.common_samples (entry : OverlapOwner first second) (common : entry.classify = .common) :
    ∃ firstStage secondStage, ∀ later, firstStage ≤ later → secondStage ≤ later →
      firstBox.StrictContains
        ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.index).sample later) ∧
      secondBox.StrictContains
        ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.index).sample later) := by
  have statuses := OverlapOwner.common_status first second entry common
  have firstInside : entry.firstOccurrence.entry ∈ first.inside :=
    (first.mem_inside _).mpr ⟨entry.firstOccurrence.member, statuses.1⟩
  have secondInside : entry.secondOccurrence.entry ∈ second.inside :=
    (second.mem_inside _).mpr ⟨entry.secondOccurrence.member, statuses.2⟩
  have same : entry.firstOccurrence.entry.1 = entry.secondOccurrence.entry.1 :=
    entry.firstOccurrence.accepted.trans entry.secondOccurrence.accepted.symm
  obtain ⟨firstStage, secondStage, samples⟩ := first.overlap_samples second entry.firstOccurrence.entry firstInside
    entry.secondOccurrence.entry secondInside same
  refine ⟨firstStage, secondStage, ?_⟩
  intro later firstOrder secondOrder
  rw [← entry.firstOccurrence.accepted]
  exact samples later firstOrder secondOrder

/-- An excluded owner has late samples outside at least one retained rectangle. -/
theorem OverlapOwner.excluded_samples (entry : OverlapOwner first second) (excluded : entry.classify = .excluded) :
    (∃ stage, ∀ later, stage ≤ later →
      ¬ firstBox.Contains ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.index).sample later)) ∨
    (∃ stage, ∀ later, stage ≤ later →
      ¬ secondBox.Contains
        ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.index).sample later)) := by
  have statuses := OverlapOwner.classify_sound first second entry
  rw [excluded] at statuses
  cases statuses with
  | inl firstOutside =>
    have member : entry.firstOccurrence.entry ∈ first.outside :=
      (first.mem_outside _).mpr ⟨entry.firstOccurrence.member, firstOutside⟩
    obtain ⟨stage, samples⟩ := first.outside_samples entry.firstOccurrence.entry member
    refine Or.inl ⟨stage, ?_⟩
    intro later order
    rw [← entry.firstOccurrence.accepted]
    exact samples later order
  | inr secondOutside =>
    have member : entry.secondOccurrence.entry ∈ second.outside :=
      (second.mem_outside _).mpr ⟨entry.secondOccurrence.member, secondOutside⟩
    obtain ⟨stage, samples⟩ := second.outside_samples entry.secondOccurrence.entry member
    refine Or.inr ⟨stage, ?_⟩
    intro later order
    rw [← entry.secondOccurrence.accepted]
    exact samples later order

end Purelib.LinearAlgebra.SpectralFlow.Clusters
