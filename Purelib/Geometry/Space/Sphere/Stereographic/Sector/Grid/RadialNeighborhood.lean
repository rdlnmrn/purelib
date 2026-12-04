module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Crossing neighborhoods along grid lines

Each actual circle crossing contributes a bounded horizontal and vertical
sequence of original square indices. Clamping and overlapping sequences retain
repeated occurrences, including the two copies of each center.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.List

/-- Clamp an offset from `-radius` through `radius` to an original coordinate. -/
@[expose] def radialShift {n : Nat} (positive : 0 < n) (radius : Nat)
    (center : Fin n) (offset : Fin (2 * radius + 1)) : Fin n :=
  ⟨min (center.val + offset.val - radius) (n - 1), by
    have lastBound : n - 1 < n := by omega0
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) lastBound⟩

/-- Every original coordinate at distance at most the radius is a clamped offset. -/
theorem radialShift_complete {n : Nat} (positive : 0 < n) (radius : Nat)
    (center target : Fin n) (low : target.val ≤ center.val + radius)
    (high : center.val ≤ target.val + radius) :
    ∃ offset : Fin (2 * radius + 1), radialShift positive radius center offset = target := by
  have offsetBound : target.val + radius - center.val < 2 * radius + 1 := by omega0
  let offset : Fin (2 * radius + 1) := ⟨target.val + radius - center.val, offsetBound⟩
  refine ⟨offset, ?_⟩
  apply Fin.ext
  change min (center.val + (target.val + radius - center.val) - radius) (n - 1) = target.val
  have targetBound := target.isLt
  have shiftedEq : center.val + (target.val + radius - center.val) - radius = target.val := by omega0
  rewrite [shiftedEq, Nat.min_eq_left (by omega0)]
  rfl

/-- Ordered axis choices and offsets, retaining every occurrence in both directions. -/
@[expose] def radialOffsets (radius : Nat) : List (Fin 2 × Fin (2 * radius + 1)) :=
  (List.ofFn fun axis : Fin 2 => List.ofFn fun offset : Fin (2 * radius + 1) =>
    (axis, offset)).flatten

/-- Every bounded axis and offset occurs in the original ordered table. -/
theorem mem_radialOffsets {radius : Nat} (axis : Fin 2) (offset : Fin (2 * radius + 1)) :
    (axis, offset) ∈ radialOffsets radius :=
  mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨axis, rfl⟩)
    (OfFn.Basic.mem_ofFn.mpr ⟨offset, rfl⟩)

/-- The axis-offset table counts all occurrences. -/
theorem radialOffsets_length (radius : Nat) :
    (radialOffsets radius).length = 2 * (2 * radius + 1) := by
  exact Flatten.length_flatten_ofFn (fun axis offset => (axis, offset))

/-- Shift one coordinate of an original square while retaining the other. -/
@[expose] def radialOffset {n : Nat} (positive : 0 < n) (radius : Nat)
    (center : Index n) (offset : Fin 2 × Fin (2 * radius + 1)) : Index n :=
  if offset.1.val = 0 then (radialShift positive radius center.1 offset.2, center.2)
  else (center.1, radialShift positive radius center.2 offset.2)

/-- Produce the horizontal and vertical radius neighborhood of the cached crossings.

The word uses the actual `BoundaryGrid.circleCells` cache and original indices;
clamping and repeated crossings of the two axes are retained with multiplicity.
-/
@[expose] def radialNeighborhood {n : Nat} (grid : BoundaryGrid n) (radius : Nat) :
    List (Index n) :=
  grid.circleCells.flatMap fun center => (radialOffsets radius).map (radialOffset grid.positive radius center)

/-- A same-row original square within the radius occurs in the crossing word. -/
theorem mem_radialNeighborhood_horizontal {n : Nat} (grid : BoundaryGrid n) (radius : Nat)
    (center target : Index n) (crossing : center ∈ grid.circleCells)
    (sameRow : target.2 = center.2) (low : target.1.val ≤ center.1.val + radius)
    (high : center.1.val ≤ target.1.val + radius) :
    target ∈ radialNeighborhood grid radius := by
  obtain ⟨offset, equal⟩ := radialShift_complete grid.positive radius center.1 target.1 low high
  apply Flatten.mem_flatMap.mpr
  refine ⟨center, crossing, ?_⟩
  apply Map.mem_map.mpr
  refine ⟨(0, offset), mem_radialOffsets 0 offset, ?_⟩
  change (radialShift grid.positive radius center.1 offset, center.2) = target
  exact Prod.ext equal sameRow.symm

/-- A same-column original square within the radius occurs in the crossing word. -/
theorem mem_radialNeighborhood_vertical {n : Nat} (grid : BoundaryGrid n) (radius : Nat)
    (center target : Index n) (crossing : center ∈ grid.circleCells)
    (sameColumn : target.1 = center.1) (low : target.2.val ≤ center.2.val + radius)
    (high : center.2.val ≤ target.2.val + radius) :
    target ∈ radialNeighborhood grid radius := by
  obtain ⟨offset, equal⟩ := radialShift_complete grid.positive radius center.2 target.2 low high
  apply Flatten.mem_flatMap.mpr
  refine ⟨center, crossing, ?_⟩
  apply Map.mem_map.mpr
  refine ⟨(1, offset), mem_radialOffsets 1 offset, ?_⟩
  change (center.1, radialShift grid.positive radius center.2 offset) = target
  exact Prod.ext sameColumn.symm equal

/-- The occurrence count is exactly two offset sequences per cached crossing. -/
theorem radialNeighborhood_length {n : Nat} (grid : BoundaryGrid n) (radius : Nat) :
    (radialNeighborhood grid radius).length = grid.circleCells.length * (2 * (2 * radius + 1)) := by
  unfold radialNeighborhood
  rewrite [Flatten.length_flatMap_map, radialOffsets_length]
  rfl

/-- The original crossing bound controls the multiplicity-counted word length. -/
theorem radialNeighborhood_length_le {n : Nat} (grid : BoundaryGrid n) (radius : Nat) :
    (radialNeighborhood grid radius).length ≤ 8 * n * (2 * radius + 1) := by
  rewrite [radialNeighborhood_length, grid.circleCells_eq, grid.cells_eq]
  change (crossings n).length * (2 * (2 * radius + 1)) ≤ _
  have bound := crossings_length_le n
  have scaled := Nat.mul_le_mul_right (2 * (2 * radius + 1)) bound
  calc
    _ ≤ (4 * n) * (2 * (2 * radius + 1)) := scaled
    _ = (4 * n * 2) * (2 * radius + 1) := (Nat.mul_assoc _ _ _).symm
    _ = (4 * 2 * n) * (2 * radius + 1) := by
      rewrite [Nat.mul_assoc 4 n 2, Nat.mul_comm n 2, ← Nat.mul_assoc 4 2 n]
      rfl
    _ = 8 * n * (2 * radius + 1) := rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
