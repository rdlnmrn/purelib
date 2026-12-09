module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.BoxSpectrum
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.List.Map
import Purelib.Data.Nat.Multiplication
meta import Purelib.Elab.ConstructiveInjectivity

/-! Bounded rectangle classification of the original exact spectral-root owners. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

set_option genInjectivity false in
/-- A bounded scan of the same original root's retained boxes against one rectangle.

Every failed stage retains both failed tests and the actual retained box. Budget
exhaustion leaves the owner unresolved and asserts no geometric exclusion. -/
inductive RectangleScan (observe : Nat → Box) (target : Box) :
    Nat → Nat → Type where
  /-- The bounded scan has no stages remaining. -/
  | exhausted {start} : RectangleScan observe target start 0
  /-- The actual retained owner box lies strictly inside the target rectangle. -/
  | inside {start budget} (current : Box)
      (current_eq : current = observe start)
      (inside : current.StrictInterior target) : RectangleScan observe target start (budget + 1)
  /-- The actual retained owner box is separated from the target rectangle. -/
  | outside {start budget} (current : Box)
      (current_eq : current = observe start)
      (outside : current.Separated target) : RectangleScan observe target start (budget + 1)
  /-- This actual stage proves neither classification; retain both failures and continue. -/
  | next {start budget} (current : Box)
      (current_eq : current = observe start)
      (notInside : ¬ current.StrictInterior target) (notOutside : ¬ current.Separated target)
      (rest : RectangleScan observe target (start + 1) budget) :
      RectangleScan observe target start (budget + 1)

constructive_injectivity RectangleScan

/-- Inspect at most the requested number of retained boxes of the same original root. -/
@[expose] def scanRectangle (observe : Nat → Box) (target : Box) :
    (start budget : Nat) → RectangleScan observe target start budget
  | _, 0 => .exhausted
  | start, budget + 1 =>
      let current := observe start
      if inside : current.StrictInterior target then .inside current rfl inside
      else if outside : current.Separated target then .outside current rfl outside
      else .next current rfl inside outside (scanRectangle observe target (start + 1) budget)

/-- The number of retained boxes actually inspected by an owner attempt. -/
@[expose] def RectangleScan.spent {observe : Nat → Box} {target : Box} :
    {start budget : Nat} → RectangleScan observe target start budget → Nat
  | _, _, .exhausted => 0
  | _, _, .inside _ _ _ => 1
  | _, _, .outside _ _ _ => 1
  | _, _, .next _ _ _ _ rest => rest.spent + 1

/-- An owner attempt never inspects more stages than its request. -/
theorem RectangleScan.spent_le {observe : Nat → Box} {target : Box}
    {start budget : Nat} (attempt : RectangleScan observe target start budget) :
    attempt.spent ≤ budget := by
  induction attempt with
  | exhausted => exact Nat.le_refl 0
  | inside => exact Nat.succ_le_succ (Nat.zero_le _)
  | outside => exact Nat.succ_le_succ (Nat.zero_le _)
  | next _ _ _ _ _ previous => exact Nat.succ_le_succ previous

/-- The finite geometric result of an owner scan. -/
inductive RectangleStatus where
  /-- A retained box is strictly inside the target. -/
  | inside
  /-- A retained box is strictly separated from the target. -/
  | outside
  /-- The supplied budget ended before either test succeeded. -/
  | unresolved
  deriving DecidableEq, BEq

/-- Test whether a finite rectangle status is `.inside`. -/
@[expose] def RectangleStatus.isInside : RectangleStatus → Bool
  | .inside => true
  | _ => false

/-- Test whether a finite rectangle status is `.outside`. -/
@[expose] def RectangleStatus.isOutside : RectangleStatus → Bool
  | .outside => true
  | _ => false

/-- Test whether a finite rectangle status is `.unresolved`. -/
@[expose] def RectangleStatus.isUnresolved : RectangleStatus → Bool
  | .unresolved => true
  | _ => false

/-- Read the terminal classification without discarding the retained attempt. -/
@[expose] def RectangleScan.status {observe : Nat → Box} {target : Box} :
    {start budget : Nat} → RectangleScan observe target start budget → RectangleStatus
  | _, _, .exhausted => .unresolved
  | _, _, .inside _ _ _ => .inside
  | _, _, .outside _ _ _ => .outside
  | _, _, .next _ _ _ _ rest => rest.status

/-- Read the original retained stage and its strict interior proof when the scan found one. -/
@[expose] def RectangleScan.insideStage {observe : Nat → Box} {target : Box} :
    {start budget : Nat} → RectangleScan observe target start budget →
      Option {stage : Nat // (observe stage).StrictInterior target}
  | _, _, .exhausted => none
  | start, _, .inside _ currentEq interiorProof => some ⟨start, by rw [← currentEq]; exact interiorProof⟩
  | _, _, .outside _ _ _ => none
  | _, _, .next _ _ _ _ rest => rest.insideStage

/-- Read the original retained stage and its separation proof when the scan found one. -/
@[expose] def RectangleScan.outsideStage {observe : Nat → Box} {target : Box} :
    {start budget : Nat} → RectangleScan observe target start budget →
      Option {stage : Nat // (observe stage).Separated target}
  | _, _, .exhausted => none
  | _, _, .inside _ _ _ => none
  | start, _, .outside _ currentEq separationProof => some ⟨start, by rw [← currentEq]; exact separationProof⟩
  | _, _, .next _ _ _ _ rest => rest.outsideStage

/-- The finite rectangle scan of the original spectrum's retained owner cache. -/
abbrev RectangleAttempt {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (index : ResultIndex spectrum.result) (target : Box) :=
  RectangleScan (spectrum.ownerBoxes index) target

/-- Inspect the original cached boxes with the finite rectangle scanner. -/
@[expose] def attemptRectangle {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (index : ResultIndex spectrum.result) (target : Box) :
    (start budget : Nat) → RectangleAttempt spectrum index target start budget :=
  scanRectangle (spectrum.ownerBoxes index) target

/-- An original owner paired with its own bounded rectangle attempt. -/
abbrev IndexedRectangleAttempt {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat) :=
  (index : ResultIndex spectrum.result) × RectangleAttempt spectrum index target 0 budget

/-- Classify each original enumerated spectral owner without filtering unresolved attempts. -/
@[expose] def rectangleInventory {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat) :
    List (IndexedRectangleAttempt spectrum target budget) :=
  spectrum.indices.map fun index => ⟨index, attemptRectangle spectrum index target 0 budget⟩

/-- Every original isolation index occurs in the actual rectangle inventory. -/
theorem rectangleInventory_covers {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat) (index : ResultIndex spectrum.result) :
    ∃ entry ∈ rectangleInventory spectrum target budget, entry.1 = index := by
  refine ⟨⟨index, attemptRectangle spectrum index target 0 budget⟩, ?_, rfl⟩
  exact Data.List.Map.mem_map.mpr ⟨index, spectrum.mem_indices index, rfl⟩

/-- Reading the inventory indices recovers the original ordered owner enumeration. -/
theorem rectangleInventory_indices {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat) :
    (rectangleInventory spectrum target budget).map Sigma.fst = spectrum.indices := by
  unfold rectangleInventory
  rw [Data.List.Map.map_map]
  exact Data.List.Map.map_id _

/-- Sum the actual cached-box inspections retained by an indexed inventory. -/
@[expose] def rectangleInventorySpent {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : BoxSpectrum piece t} {target : Box} {budget : Nat}
    (entries : List (IndexedRectangleAttempt spectrum target budget)) : Nat :=
  entries.foldr (fun entry total => entry.2.spent + total) 0

/-- The total work of any inventory is bounded by its original index count times the per-owner budget. -/
theorem rectangleInventorySpent_le {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : BoxSpectrum piece t} {target : Box} {budget : Nat}
    (entries : List (IndexedRectangleAttempt spectrum target budget)) :
    rectangleInventorySpent entries ≤ entries.length * budget := by
  induction entries with
  | nil =>
      change 0 ≤ 0 * budget
      exact Nat.zero_le _
  | cons head tail previous =>
      change head.2.spent + rectangleInventorySpent tail ≤ (tail.length + 1) * budget
      rw [Data.Nat.Multiplication.right_distrib, Nat.one_mul]
      exact (Nat.add_le_add head.2.spent_le previous).trans_eq (Nat.add_comm _ _)

/-- The actual inventory preserves the original number of owner indices. -/
theorem rectangleInventory_length {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat) :
    (rectangleInventory spectrum target budget).length = spectrum.indices.length :=
  Data.List.Map.length_map _ _

/-- The actual inventory's total inspections obey its displayed per-owner budget. -/
theorem rectangleInventory_spent_le {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat) :
    rectangleInventorySpent (rectangleInventory spectrum target budget) ≤ spectrum.indices.length * budget := by
  rw [← rectangleInventory_length spectrum target budget]
  exact rectangleInventorySpent_le _

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
