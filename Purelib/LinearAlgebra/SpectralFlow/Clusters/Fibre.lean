module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.CellCount
import Purelib.Data.List.Filter

/-! Original spectral-owner fibres from retained rectangle scans. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat)

/-- The original ordered scan inventory, retained with its construction equation. -/
abbrev OwnerFibre := {entries : List (IndexedRectangleAttempt spectrum target budget) //
  entries = rectangleInventory spectrum target budget}

variable {spectrum target budget}

/-- Read original inside owners from the retained fibre without repeating scans. -/
@[expose] def OwnerFibre.inside (fibre : OwnerFibre spectrum target budget) :
    List (IndexedRectangleAttempt spectrum target budget) :=
  fibre.val.filter fun entry => decide (entry.2.status = .inside)

/-- Read original outside owners from the retained fibre without repeating scans. -/
@[expose] def OwnerFibre.outside (fibre : OwnerFibre spectrum target budget) :
    List (IndexedRectangleAttempt spectrum target budget) :=
  fibre.val.filter fun entry => decide (entry.2.status = .outside)

/-- Read every unresolved original owner from the retained fibre. -/
@[expose] def OwnerFibre.unresolved (fibre : OwnerFibre spectrum target budget) :
    List (IndexedRectangleAttempt spectrum target budget) :=
  fibre.val.filter fun entry => decide (entry.2.status = .unresolved)

/-- Sum the original factor multiplicities of the retained inside owners. -/
@[expose] def OwnerFibre.insideWeight (fibre : OwnerFibre spectrum target budget) : Nat :=
  fibre.inside.foldr (fun entry total => resultMultiplicity spectrum.result entry.1 + total) 0

/-- Inside membership retains the original scan and its actual terminal status. -/
theorem OwnerFibre.mem_inside (fibre : OwnerFibre spectrum target budget)
    (entry : IndexedRectangleAttempt spectrum target budget) :
    entry ∈ fibre.inside ↔ entry ∈ fibre.val ∧ entry.2.status = .inside := by
  constructor
  · intro member
    have retained := List.Filter.mem_filter.mp member
    exact ⟨retained.1, of_decide_eq_true retained.2⟩
  · rintro ⟨member, status⟩
    exact List.Filter.mem_filter.mpr ⟨member, decide_eq_true status⟩

/-- Outside membership retains the original scan and its actual terminal status. -/
theorem OwnerFibre.mem_outside (fibre : OwnerFibre spectrum target budget)
    (entry : IndexedRectangleAttempt spectrum target budget) :
    entry ∈ fibre.outside ↔ entry ∈ fibre.val ∧ entry.2.status = .outside := by
  constructor
  · intro member
    have retained := List.Filter.mem_filter.mp member
    exact ⟨retained.1, of_decide_eq_true retained.2⟩
  · rintro ⟨member, status⟩
    exact List.Filter.mem_filter.mpr ⟨member, decide_eq_true status⟩

/-- Unresolved membership retains the original scan and its actual terminal status. -/
theorem OwnerFibre.mem_unresolved (fibre : OwnerFibre spectrum target budget)
    (entry : IndexedRectangleAttempt spectrum target budget) :
    entry ∈ fibre.unresolved ↔ entry ∈ fibre.val ∧ entry.2.status = .unresolved := by
  constructor
  · intro member
    have retained := List.Filter.mem_filter.mp member
    exact ⟨retained.1, of_decide_eq_true retained.2⟩
  · rintro ⟨member, status⟩
    exact List.Filter.mem_filter.mpr ⟨member, decide_eq_true status⟩

/-- Every original owner occurs in one of the three retained fibre classes. -/
theorem OwnerFibre.covers (fibre : OwnerFibre spectrum target budget) (index : ResultIndex spectrum.result) :
    ∃ entry ∈ fibre.val, entry.1 = index ∧
      (entry ∈ fibre.inside ∨ entry ∈ fibre.outside ∨ entry ∈ fibre.unresolved) := by
  have covered := rectangleInventory_covers spectrum target budget index
  rw [← fibre.property] at covered
  obtain ⟨entry, member, same⟩ := covered
  refine ⟨entry, member, same, ?_⟩
  cases status : entry.2.status with
  | inside => exact Or.inl ((fibre.mem_inside entry).mpr ⟨member, status⟩)
  | outside => exact Or.inr (Or.inl ((fibre.mem_outside entry).mpr ⟨member, status⟩))
  | unresolved => exact Or.inr (Or.inr ((fibre.mem_unresolved entry).mpr ⟨member, status⟩))

/-- The complete retained fibre has the original dimension-weighted owner total. -/
theorem OwnerFibre.weighted (fibre : OwnerFibre spectrum target budget) :
    (fibre.val.map fun entry => resultMultiplicity spectrum.result entry.1).foldr Nat.add 0 = n := by
  change (fibre.val.map (resultMultiplicity spectrum.result ∘ Sigma.fst)).foldr Nat.add 0 = n
  rw [← List.Map.map_map, fibre.property, rectangleInventory_indices]
  exact spectrum.weighted

/-- Having a retained inside stage characterizes inside scan status. -/
theorem RectangleAttempt.insideStage_of_status {index : ResultIndex spectrum.result} {start : Nat}
    (attempt : RectangleAttempt spectrum index target start budget) :
    (∃ stage, attempt.insideStage = some stage) ↔ attempt.status = .inside := by
  induction attempt with
  | exhausted => exact Iff.intro (fun ⟨_, h⟩ => by cases h) (fun h => by cases h)
  | inside current currentEq inside => exact Iff.intro (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
  | outside current currentEq outside => exact Iff.intro (fun ⟨_, h⟩ => by cases h) (fun h => by cases h)
  | next current currentEq notInside notOutside rest ih => exact ih

/-- Having a retained separated stage characterizes outside scan status. -/
theorem RectangleAttempt.outsideStage_of_status {index : ResultIndex spectrum.result} {start : Nat}
    (attempt : RectangleAttempt spectrum index target start budget) :
    (∃ stage, attempt.outsideStage = some stage) ↔ attempt.status = .outside := by
  induction attempt with
  | exhausted => exact Iff.intro (fun ⟨_, h⟩ => by cases h) (fun h => by cases h)
  | inside current currentEq inside => exact Iff.intro (fun ⟨_, h⟩ => by cases h) (fun h => by cases h)
  | outside current currentEq outside => exact Iff.intro (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
  | next current currentEq notInside notOutside rest ih => exact ih

variable (proper : target.Proper) (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target)
variable {epsilon : Rational} (positive : 0 < epsilon)

/-- Read the exact original scan fibre from a retained nonzero slice attempt.

The constant case retains the empty original inventory. No root isolation or
rectangle scan is repeated.
-/
@[expose] def SliceCountAttempt.fibre
    (attempt : SliceCountAttempt spectrum target proper clearance positive budget) :
    OwnerFibre spectrum target budget :=
  match attempt with
  | .positive _ _ _ _ _ _ scans actual _ _ => ⟨scans, actual⟩
  | .constant _ _ observed _ => ⟨[], by
      cases entries : rectangleInventory spectrum target budget with
      | nil => rfl
      | cons head tail =>
        have impossible : ResultIndex spectrum.result := head.1
        rw [observed] at impossible
        exact nomatch impossible⟩

variable {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
variable {left right : Rational} (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (properRectangle : (spectralRectangle left right height ordered heightPositive).Proper)
variable (leftPrepared : BoundaryPreparation piece hermitian cell left)
variable (rightPrepared : BoundaryPreparation piece hermitian cell right)
variable (second : Rational) (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper)

/-- Read both original owner fibres from the same retained paid-cell outcome.

Each fibre retains its own characteristic spectrum and scan inventory. The
pair does not assert a rootwise correspondence between the two spectra.
-/
@[expose] def CellCountOutcome.ownerFibres
    (outcome : CellCountOutcome positive budget ordered height heightPositive properRectangle leftPrepared
      rightPrepared second secondInside) :
    Option (OwnerFibre leftPrepared.spectrum (spectralRectangle left right height ordered heightPositive) budget ×
      ((secondSpectrum : BoxSpectrum piece second) ×
        OwnerFibre secondSpectrum (spectralRectangle left right height ordered heightPositive) budget)) := by
  cases outcome with
  | leftUnpaid _ => exact none
  | rightUnpaid _ => exact none
  | paid leftClear leftAnchor leftPaid leftObserved rightClear rightAnchor rightPaid rightObserved
      firstAttempt firstEq secondSpectrum secondSpectrumEq secondAttempt secondEq =>
    let firstClearance := rectangleClearance ordered height heightPositive
      leftPrepared.toBoundaryWitness leftClear leftPaid
      rightPrepared.toBoundaryWitness rightClear rightPaid cell.lower ⟨le_rfl, cell.ordered⟩
    let secondClearance := rectangleClearance ordered height heightPositive
      leftPrepared.toBoundaryWitness leftClear leftPaid
      rightPrepared.toBoundaryWitness rightClear rightPaid second secondInside
    exact some (SliceCountAttempt.fibre properRectangle firstClearance positive firstAttempt,
      ⟨secondSpectrum, SliceCountAttempt.fibre properRectangle secondClearance positive secondAttempt⟩)

end Purelib.LinearAlgebra.SpectralFlow.Clusters
