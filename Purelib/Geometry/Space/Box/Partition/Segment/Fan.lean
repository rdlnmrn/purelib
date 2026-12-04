module

public import Purelib.Geometry.Space.Box.Partition.Segment.Unit
public import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite tetrahedral enclosure of a whole triangle of rays

The first original corner is the apex. Every point on the opposite
edge defines a ray from that same apex. Three original tetrahedral
weight checks certify containment of every ray in a single cell.
-/

namespace Purelib.Geometry.Space.Box.Partition.SegmentPiece

open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Tetrahedra (Index)

variable {box : Box} {partition : box.Partition}

/-- The opposite-edge endpoint selected by one original affine parameter. -/
@[expose] public def fanEnd (corners : Fin 3 → Fin 3 → Rational) (edge : Rational) : Fin 3 → Rational :=
  segmentPoint (corners 1) (corners 2) edge

/-- The original fan point at an opposite-edge parameter and an apex-to-edge clock. -/
@[expose] public def fanPoint (corners : Fin 3 → Fin 3 → Rational) (edge time : Rational) : Fin 3 → Rational :=
  segmentPoint (corners 0) (fanEnd corners edge) time

/-- A specified original fan corner has four nonnegative barycentric weights in the selected cell. -/
@[expose] public def FanCornerFits (partition : box.Partition) (cell : Index partition)
    (corners : Fin 3 → Fin 3 → Rational) (corner : Fin 3) : Prop :=
  ∀ slot, 0 ≤ (partition.leaves.get (divNat cell)).tetrahedronWeights (modNat cell) (corners corner) slot

/-- Decide the four actual original cell tests of one selected corner. -/
public instance (partition : box.Partition) (cell : Index partition)
    (corners : Fin 3 → Fin 3 → Rational) (corner : Fin 3) :
    Decidable (FanCornerFits partition cell corners corner) := by
  unfold FanCornerFits
  infer_instance

/-- Check the three displayed original corners, retaining the exact failed corner when necessary. -/
public def checkFan (partition : box.Partition) (cell : Index partition) (corners : Fin 3 → Fin 3 → Rational) :
    Check (FanCornerFits partition cell corners) := Check.check (FanCornerFits partition cell corners)

/-- Nonnegative original barycentric weights persist under an affine mixture of two points. -/
private theorem weight_nonnegative (leaf : Box) (index : Fin 6) (first last : Fin 3 → Rational)
    (slot : Fin 4) (firstFits : 0 ≤ leaf.tetrahedronWeights index first slot)
    (lastFits : 0 ≤ leaf.tetrahedronWeights index last slot) (time : Rational)
    (within : 0 ≤ time ∧ time ≤ 1) : 0 ≤ leaf.tetrahedronWeights index (segmentPoint first last time) slot := by
  let a := leaf.tetrahedronWeights index first slot
  let b := leaf.tetrahedronWeights index last slot
  have rewriteWeights : leaf.tetrahedronWeights index (segmentPoint first last time) slot =
      (1 - time) * a + time * b := by
    rw [leaf.tetrahedronWeights_segment]
    change a + (b - a) * time = _
    ring1
  rw [rewriteWeights]
  have lower := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct within.2) firstFits)
    (Arithmetic.mul_nonneg_direct within.1 lastFits)
  rw [zero_add] at lower
  exact lower

/-- Every complete unit-clock ray stays in the same selected original tetrahedron.

The two affine stages preserve each original barycentric inequality.
The construction reads the same bounded cell without reclipping the ray.
-/
public def fanPiece (cell : Index partition) (corners : Fin 3 → Fin 3 → Rational)
    (fits : ∀ corner, FanCornerFits partition cell corners corner)
    (edge : Rational) (within : 0 ≤ edge ∧ edge ≤ 1) :
    { piece : SegmentPiece partition (corners 0) (fanEnd corners edge) unitClock // piece.cell = cell } :=
  let leaf := partition.leaves.get (divNat cell)
  let index := modNat cell
  ⟨⟨cell, fun time lower upper slot =>
    weight_nonnegative leaf index (corners 0) (fanEnd corners edge) slot (fits 0 slot)
      (weight_nonnegative leaf index (corners 1) (corners 2) slot (fits 1 slot) (fits 2 slot) edge within)
      time ⟨lower, upper⟩⟩, rfl⟩

/-- The affine fan edge lies on the specified plane when both retained edge corners do. -/
public theorem fanEnd_on_plane (corners : Fin 3 → Fin 3 → Rational) (edge : Rational) (axis : Fin 3)
    (coordinate : Rational) (first : corners 1 axis = coordinate) (last : corners 2 axis = coordinate) :
    fanEnd corners edge axis = coordinate := by
  rw [fanEnd, segmentPoint, first, last]
  ring1

end Purelib.Geometry.Space.Box.Partition.SegmentPiece
