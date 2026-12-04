module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Corridor
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.IndexedInventory
import Purelib.Data.List.Map

/-! Complete same-spectrum incidence between retained spectral rectangles. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat} {piece : RawPiece n} {time : Rational} {spectrum : RationalSpectrum piece time}
variable {firstBox secondBox : Box} {firstBudget secondBudget : Nat}
variable (first : OwnerFibre spectrum firstBox firstBudget) (second : OwnerFibre spectrum secondBox secondBudget)

set_option genInjectivity false in
/-- Both retained rectangle-scan occurrences of one original spectral owner.

Each occurrence retains its original inventory position, scan and proof that
its index is the same displayed characteristic-root index.
-/
structure OverlapOwner where
  /-- The original characteristic-root index. -/
  index : ResultIndex spectrum.result
  /-- The original occurrence in the first retained inventory. -/
  firstOccurrence : List.Search.Occurrence (fun entry => entry.1 = index) first.val
  /-- The original occurrence in the second retained inventory. -/
  secondOccurrence : List.Search.Occurrence (fun entry => entry.1 = index) second.val

/-- Select both cached scans of the same original root index without rerunning them. -/
def OverlapOwner.prepare (index : ResultIndex spectrum.result) : OverlapOwner first second :=
  ⟨index, (rectangleInventoryLookup spectrum firstBox firstBudget first.val first.property index).val,
    (rectangleInventoryLookup spectrum secondBox secondBudget second.val second.property index).val⟩

/-- Enumerate the paired retained scans in the original root-index order. -/
def overlapInventory : List (OverlapOwner first second) :=
  spectrum.indices.map (OverlapOwner.prepare first second)

/-- Every original root index occurs in the computed overlap inventory. -/
theorem overlapInventory_covers (index : ResultIndex spectrum.result) :
    ∃ entry ∈ overlapInventory first second, entry.index = index := by
  refine ⟨OverlapOwner.prepare first second index, ?_, rfl⟩
  exact List.Map.mem_map.mpr ⟨index, spectrum.mem_indices index, rfl⟩

/-- The computed overlap inventory retains the full original owner count. -/
theorem overlapInventory_length : (overlapInventory first second).length = spectrum.indices.length := by
  unfold overlapInventory
  exact List.Map.length_map _ _

/-- Reading paired row indices recovers the entire original ordered root inventory. -/
theorem overlapInventory_indices : (overlapInventory first second).map OverlapOwner.index = spectrum.indices := by
  unfold overlapInventory
  rw [List.Map.map_map]
  exact List.Map.map_id _

/-- A paired owner is common, excluded by a scan, or still unresolved. -/
inductive OverlapClass where
  /-- Both retained scans put the owner strictly inside their respective rectangles. -/
  | common
  /-- At least one retained scan separates the owner from its rectangle. -/
  | excluded
  /-- Neither scan excludes the owner and at least one remains unresolved. -/
  | unresolved
  deriving DecidableEq, BEq

/-- Classify both actual retained scan outcomes without discarding either scan. -/
@[expose] def OverlapOwner.classify (entry : OverlapOwner first second) : OverlapClass :=
  match entry.firstOccurrence.entry.2.status, entry.secondOccurrence.entry.2.status with
  | .inside, .inside => .common
  | .outside, _ => .excluded
  | _, .outside => .excluded
  | _, _ => .unresolved

/-- Each overlap classification records the corresponding actual scan statuses. -/
theorem OverlapOwner.classify_sound (entry : OverlapOwner first second) :
    match entry.classify with
    | .common => entry.firstOccurrence.entry.2.status = .inside ∧
        entry.secondOccurrence.entry.2.status = .inside
    | .excluded => entry.firstOccurrence.entry.2.status = .outside ∨
        entry.secondOccurrence.entry.2.status = .outside
    | .unresolved => entry.firstOccurrence.entry.2.status = .unresolved ∨
        entry.secondOccurrence.entry.2.status = .unresolved := by
  unfold OverlapOwner.classify
  cases firstStatus : entry.firstOccurrence.entry.2.status with
  | inside =>
    cases secondStatus : entry.secondOccurrence.entry.2.status with
    | inside => exact ⟨rfl, rfl⟩
    | outside => exact Or.inr rfl
    | unresolved => exact Or.inr rfl
  | outside =>
    cases secondStatus : entry.secondOccurrence.entry.2.status with
    | inside => exact Or.inl rfl
    | outside => exact Or.inl rfl
    | unresolved => exact Or.inl rfl
  | unresolved =>
    cases secondStatus : entry.secondOccurrence.entry.2.status with
    | inside => exact Or.inl rfl
    | outside => exact Or.inr rfl
    | unresolved => exact Or.inl rfl

/-- Every original index has a classified row retaining both original scans. -/
theorem overlapInventory_covers_classified (index : ResultIndex spectrum.result) :
    ∃ entry ∈ overlapInventory first second, entry.index = index ∧
      match entry.classify with
      | .common => entry.firstOccurrence.entry.2.status = .inside ∧
          entry.secondOccurrence.entry.2.status = .inside
      | .excluded => entry.firstOccurrence.entry.2.status = .outside ∨
          entry.secondOccurrence.entry.2.status = .outside
      | .unresolved => entry.firstOccurrence.entry.2.status = .unresolved ∨
          entry.secondOccurrence.entry.2.status = .unresolved := by
  obtain ⟨entry, member, owner⟩ := overlapInventory_covers first second index
  exact ⟨entry, member, owner, OverlapOwner.classify_sound first second entry⟩

/-- A common classification proves strict-inside status for both retained scans. -/
theorem OverlapOwner.common_status (entry : OverlapOwner first second) (common : entry.classify = .common) :
    entry.firstOccurrence.entry.2.status = .inside ∧ entry.secondOccurrence.entry.2.status = .inside := by
  cases firstStatus : entry.firstOccurrence.entry.2.status with
  | inside =>
    cases secondStatus : entry.secondOccurrence.entry.2.status with
    | inside => exact ⟨rfl, rfl⟩
    | outside => unfold OverlapOwner.classify at common; rw [firstStatus, secondStatus] at common; cases common
    | unresolved => unfold OverlapOwner.classify at common; rw [firstStatus, secondStatus] at common; cases common
  | outside =>
    cases secondStatus : entry.secondOccurrence.entry.2.status <;>
      unfold OverlapOwner.classify at common <;> rw [firstStatus, secondStatus] at common <;> cases common
  | unresolved =>
    cases secondStatus : entry.secondOccurrence.entry.2.status <;>
      unfold OverlapOwner.classify at common <;> rw [firstStatus, secondStatus] at common <;> cases common

/-- Two retained inside scans are classified as a common overlap owner. -/
theorem OverlapOwner.common_of_status (entry : OverlapOwner first second)
    (firstInside : entry.firstOccurrence.entry.2.status = .inside)
    (secondInside : entry.secondOccurrence.entry.2.status = .inside) : entry.classify = .common := by
  unfold OverlapOwner.classify
  rw [firstInside, secondInside]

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
