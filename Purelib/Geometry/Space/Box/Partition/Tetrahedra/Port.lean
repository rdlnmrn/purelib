module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
public import Purelib.Geometry.Space.Tetrahedron.CommonFace.Port.Bank

/-! # Original tetrahedral ownership of a directed affine strip port -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Check (Unique)
open Purelib.Geometry.Space.Tetrahedron.CommonFace (DirectedPort)

variable {box : Box} {partition : Partition box}

/-- The two original packed tetrahedron indices of a possible shared interface. -/
public abbrev CellPair (partition : Partition box) := Index partition × Index partition

/-- Put two original cell indices in the one order used by physical pair banks. -/
public def orderedPair (first last : Index partition) : CellPair partition :=
  if first.val ≤ last.val then (first, last) else (last, first)

/-- Either cell remains one of the two exact indices of the ordered pair. -/
public theorem orderedPair_reads (first last : Index partition) :
    orderedPair first last = (first, last) ∨ orderedPair first last = (last, first) := by
  unfold orderedPair
  split
  · exact .inl rfl
  · exact .inr rfl

/-- Either original orientation names the same physical interface key. -/
public theorem orderedPair_comm (first last : Index partition) :
    orderedPair first last = orderedPair last first := by
  unfold orderedPair
  by_cases forward : first.val ≤ last.val
  · rw [ite_eq_left forward]
    by_cases backward : last.val ≤ first.val
    · rw [ite_eq_left backward, Fin.ext (Nat.le_antisymm forward backward)]
    · rw [ite_eq_right backward]
  · have backward : last.val ≤ first.val := (Nat.lt_of_not_ge forward).le
    rw [ite_eq_right forward, ite_eq_left backward]

/-- Distinct original cells are strictly ordered in their canonical pair. -/
public theorem orderedPair_strict {first last : Index partition} (different : first ≠ last) :
    (orderedPair first last).1.val < (orderedPair first last).2.val := by
  unfold orderedPair
  split
  · rename_i order
    exact Nat.lt_of_le_of_ne order (fun equal => different (Fin.ext equal))
  · rename_i reverse
    exact Nat.lt_of_not_ge reverse

set_option genInjectivity false in
/-- A directed port occurrence retains the original packed cell that produced its weights. -/
public structure PortOccurrence (partition : Partition box) where
  /-- The original tetrahedron occurrence in the admitted partition. -/
  cell : Index partition
  /-- The original directed port in that tetrahedron's own vertex order. -/
  port : DirectedPort

namespace PortOccurrence

variable (faces : CheckedFaces partition) (original : PortOccurrence partition)

/-- The tested cell shares a triangular facet containing the original port's entire support.

Both directions read the same ordered physical pair. If the original
port comes from its second cell, the checked vertex order reads the
weights at that cell's actual matched indices.
-/
@[expose] public def Eligible (other : Index partition) : Prop :=
  original.cell ≠ other ∧
    let pair := orderedPair original.cell other
    let face := faces pair.1 pair.2
    (List.ofFn face.shared).count true = 3 ∧
      ∀ slot, face.shared slot = false →
        original.port.point.weight (if original.cell = pair.1 then slot else face.order.forward slot) = 0

/-- Decide exact facet ownership using the original checked face and its four actual support tests. -/
public instance eligibleDecidable (other : Index partition) : Decidable (original.Eligible faces other) := by
  if same : original.cell = other then
    exact isFalse (fun accepted => accepted.1 same)
  else
    let pair := orderedPair original.cell other
    let face := faces pair.1 pair.2
    if triangular : (List.ofFn face.shared).count true = 3 then
      let supported (slot : Fin 4) : Prop := face.shared slot = false →
        original.port.point.weight (if original.cell = pair.1 then slot else face.order.forward slot) = 0
      letI : DecidablePred supported := fun slot => by unfold supported; infer_instance
      match Check.check supported with
      | .valid all => exact isTrue ⟨same, triangular, all⟩
      | .invalid slot missing => exact isFalse (fun all => missing (all.2.2 slot))
    else exact isFalse (fun accepted => triangular accepted.2.1)

/-- Scan every original cell and retain the empty, unique, or ambiguous facet ownership result. -/
public def inspect (original : PortOccurrence partition) (faces : CheckedFaces partition) :
    Unique (original.Eligible faces) :=
  Unique.inspect (original.Eligible faces)

end PortOccurrence

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
