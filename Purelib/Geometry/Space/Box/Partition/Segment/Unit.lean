module

public import Purelib.Geometry.Space.Box.Partition.Segment
import Purelib.Geometry.Space.Box.Tetrahedra.Segment

/-! # A whole segment in one selected original tetrahedron -/

namespace Purelib.Geometry.Space.Box.Partition.SegmentPiece

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Tetrahedra (Index)

/-- The full original unit clock before clipping. -/
@[expose] public def unitDomain : Interval := ⟨0, 1, by decide +kernel⟩

/-- The proper clock interval of the entire original segment. -/
@[expose] public def unitClock : ClockCell := ⟨0, 1, by decide +kernel⟩

variable {box : Box} {partition : box.Partition} {first last : Fin 3 → Rational}

set_option genInjectivity false in
/-- Either the selected original tetrahedron owns the whole segment or a displayed endpoint fails. -/
public inductive UnitOutcome (partition : box.Partition) (first last : Fin 3 → Rational)
    (cell : Index partition) where
  /-- Every original unit clock lies in the selected same tetrahedron. -/
  | full (piece : SegmentPiece partition first last unitClock) (owner : piece.cell = cell)
  /-- At least one of the two original endpoints fails the same original membership test. -/
  | excluded (clip : unitDomain.Clip (partition.SegmentContains first last cell)) (lastEndpoint : Bool)
      (failure : ¬ partition.SegmentContains first last cell (if lastEndpoint then 1 else 0))

/-- Use exact clipping to certify ownership of the whole segment by a specified original tetrahedron.

Checking both retained endpoints against the exact clipped interval proves
all intermediate original clocks. A stopped result displays a failing
original endpoint and keeps the original certificate returned by clipping.
-/
public def checkUnit (partition : box.Partition) (first last : Fin 3 → Rational) (cell : Index partition) :
    UnitOutcome partition first last cell :=
  let clipped := (partition.leaves.get (divNat cell)).clipTetrahedron (modNat cell) first last unitDomain
  match clipped with
  | .empty excluded => .excluded (.empty excluded) false (excluded 0 ⟨le_rfl, by decide +kernel⟩)
  | .bounded interval exactly =>
    if initial : interval.Contains 0 then
      if final : interval.Contains 1 then
        .full ⟨cell, fun time lower upper =>
          ((exactly time).mp ⟨initial.1.trans lower, upper.trans final.2⟩).2⟩ rfl
      else .excluded (.bounded interval exactly) true (fun accepts =>
        final ((exactly 1).mpr ⟨⟨by decide +kernel, le_rfl⟩, accepts⟩))
    else .excluded (.bounded interval exactly) false (fun accepts =>
      initial ((exactly 0).mpr ⟨⟨le_rfl, by decide +kernel⟩, accepts⟩))

end Purelib.Geometry.Space.Box.Partition.SegmentPiece
