module

public import Purelib.Integration.Partition.Unit.Common
public import Purelib.Integration.Partition.Unit.Reverse
public import Purelib.Integration.Partition.Affine
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Integration.Partition.Ownership
import Purelib.Integration.Partition.Interval.Reflection
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A common exact refinement of oppositely traversed rational clocks -/

namespace Purelib.Integration.Partition.Unit.Common

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct sub_le_sub_left_direct sub_pos_direct sub_nonneg_direct
    mul_nonneg_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Ownership (IntervalOwner)

/-- Merge both original banks' rational cuts on the first bank's unit clock.

The second bank's actual occurrence order is reversed under the existing
unit reflection. The common partition keeps the merged intervals and
the exact corresponding interval owners in the two supplied banks.
-/
@[expose] public def commonOpposite (first last : Normalized) : CommonRefinement first (Reverse.partition last) :=
  commonRefinement first (Reverse.partition last)

/-- Each selected merged row has a proper unit interval from its retained occurrence. -/
public theorem commonOpposite_valid {first last : Normalized}
    (entry : CommonEntry first (Reverse.partition last)) (member : entry ∈ (commonOpposite first last).entries) :
    entry.child.Valid :=
  let selected := commonOpposite first last
  selected.partition.valid entry.child (selected.children_eq ▸ Map.mem_map.mpr ⟨entry, member, rfl⟩)

namespace CommonEntry

variable {first last : Normalized}

/-- Recover the exact original second-bank parent and its bound from its retained reflected owner.

The inventory position is converted by original length and reversed index.
The original parent bounds apply on its actual reversed child clock, with
the exact original parent readback certified at that position.
-/
public def originalRight (entry : CommonEntry first (Reverse.partition last)) :
    IntervalOwner last.intervals (Reverse.interval entry.child) := by
  let selected := entry.rightOwner
  let before := last.intervals
  have inReflected := index_lt_length_of_getElem? _ selected.index _ selected.at_index
  have inMapped : selected.index < (before.reverse.map Reverse.interval).length := inReflected
  have inBefore : selected.index < before.length := by
    rw [Map.length_map, Data.List.Reverse.length_reverse] at inMapped
    exact inMapped
  have inReverse : selected.index < before.reverse.length := by
    rw [Data.List.Reverse.length_reverse]
    exact inBefore
  let reverseIndex := before.length - (selected.index + 1)
  have reverseIndexBound : reverseIndex < before.length :=
    Nat.sub_lt (Nat.zero_lt_of_lt inBefore) (Nat.succ_pos _)
  have selectedRead := Option.some.inj
    ((getElem?_eq_getElem (before.reverse.map Reverse.interval) selected.index inMapped).symm.trans selected.at_index)
  have mappedRead := Map.getElem_map Reverse.interval before.reverse selected.index inReverse inMapped
  have reversedRead := Data.List.Reverse.getElem_reverse before selected.index inBefore inReverse reverseIndexBound
  have intervalOriginal : before[reverseIndex]'reverseIndexBound = Reverse.interval selected.parent := by
    have value := congrArg Reverse.interval ((congrArg Reverse.interval reversedRead.symm).trans
      (mappedRead.symm.trans selectedRead))
    rw [show Reverse.interval (Reverse.interval (before[reverseIndex]'reverseIndexBound)) =
      before[reverseIndex]'reverseIndexBound from Interval.reflection_reflection 1 _] at value
    exact value
  refine ⟨reverseIndex, Reverse.interval selected.parent, ?_, ?_, ?_⟩
  · exact (getElem?_eq_getElem before reverseIndex reverseIndexBound).trans (congrArg some intervalOriginal)
  · exact sub_le_sub_left_direct selected.finish_le _
  · exact sub_le_sub_left_direct selected.start_le _

/-- The retained right parent returns its original directed occurrence index. -/
public theorem originalRight_index (entry : CommonEntry first (Reverse.partition last)) :
    entry.originalRight.index = last.intervals.length - (entry.rightOwner.index + 1) := (rfl)

/-- The exact reflected interval's unit clock is the original child clock traversed backwards. -/
public theorem reverse_parameter (entry : CommonEntry first (Reverse.partition last)) (time : Rational) :
    Affine.sourceParameter (Reverse.interval entry.child) time =
      Reverse.point (Affine.sourceParameter entry.child (Reverse.point time)) := by
  unfold Affine.sourceParameter Reverse.interval Reverse.point
  ring1

/-- Both actual restrictions of a common child read the same physical curve with opposite directed clocks.

The point functions are the two supplied original full-bank readings. Their
relation is invoked at the exact common child parameter of the merged row.
-/
public theorem reverse_image {Point : Type} (entry : CommonEntry first (Reverse.partition last))
    (leftPoint rightPoint : Rational → Point)
    (opposite : ∀ time, rightPoint time = leftPoint (Reverse.point time)) (time : Rational) :
    rightPoint (Affine.sourceParameter (Reverse.interval entry.child) time) =
      leftPoint (Affine.sourceParameter entry.child (Reverse.point time)) := by
  rw [opposite, entry.reverse_parameter, Reverse.point_point]

/-- Pull a common child's affine clock back into one actual original parent occurrence. -/
private def relativeClock (parent child : Interval) (time : Rational) : Rational :=
  (Affine.sourceParameter child time - parent.start) / (parent.finish - parent.start)

/-- The affine clock of a positive original parent recovers its entire input coordinate. -/
private theorem relativeClock_read (parent child : Interval) (positive : parent.start < parent.finish)
    (time : Rational) :
    Affine.sourceParameter parent (relativeClock parent child time) = Affine.sourceParameter child time := by
  unfold Affine.sourceParameter relativeClock
  have nonzero := (sub_pos_direct positive).ne'
  let width := parent.finish - parent.start
  let offset := child.start + (child.finish - child.start) * time - parent.start
  calc
    parent.start + width * (offset / width) = parent.start + (offset / width) * width := by ring1
    _ = parent.start + offset := congrArg (parent.start + ·) (div_mul_cancel_of_ne offset width nonzero)
    _ = _ := by dsimp only [offset]; ring1

/-- A common child's point stays within the actual original parent clock. -/
private theorem relativeClock_bounds {intervals : List Interval} {child : Interval}
    (owner : IntervalOwner intervals child) (positive : owner.parent.start < owner.parent.finish)
    (ordered : child.start ≤ child.finish) {time : Rational} (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    0 ≤ relativeClock owner.parent child time ∧ relativeClock owner.parent child time ≤ 1 := by
  have width := sub_nonneg_direct ordered
  have product := mul_nonneg_direct width nonnegative
  have scaled := mul_le_mul_of_nonneg_left_direct bounded width
  have lower : child.start ≤ Affine.sourceParameter child time := by
    calc
      child.start = child.start + 0 := by ring1
      _ ≤ _ := add_le_add_direct le_rfl product
  have upper : Affine.sourceParameter child time ≤ child.finish := by
    calc
      _ ≤ child.start + (child.finish - child.start) * 1 := add_le_add_direct le_rfl scaled
      _ = _ := by ring1
  exact Field.fraction_inside positive ⟨owner.start_le.trans lower, upper.trans owner.finish_le⟩

/-- Read the common row's parameter relative to its exact original first-bank piece. -/
public def leftParameter (entry : CommonEntry first (Reverse.partition last)) (time : Rational) : Rational :=
  relativeClock entry.leftOwner.parent entry.child time

/-- Read the opposite row parameter relative to its exact original second-bank piece. -/
public def rightParameter (entry : CommonEntry first (Reverse.partition last)) (time : Rational) : Rational :=
  relativeClock entry.originalRight.parent (Reverse.interval entry.child) time

/-- The original first-bank occurrence owns its retained local clock in the closed unit interval. -/
public theorem leftParameter_bounds (entry : CommonEntry first (Reverse.partition last))
    (ordered : entry.child.start ≤ entry.child.finish) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ entry.leftParameter time ∧ entry.leftParameter time ≤ 1 :=
  relativeClock_bounds entry.leftOwner (first.valid _ (mem_of_getElem? _ _ _ entry.leftOwner.at_index)).2.1
    ordered lower upper

/-- The original second-bank occurrence owns its retained local clock in the closed unit interval. -/
public theorem rightParameter_bounds (entry : CommonEntry first (Reverse.partition last))
    (ordered : entry.child.start ≤ entry.child.finish) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ entry.rightParameter time ∧ entry.rightParameter time ≤ 1 :=
  relativeClock_bounds entry.originalRight
    (last.valid _ (mem_of_getElem? _ _ _ entry.originalRight.at_index)).2.1
    (sub_le_sub_left_direct ordered 1) lower upper

/-- The merged row compares the actual two selected original side pieces with reversed unit clocks.

Each piece read is selected by its own exact sorted-bank occurrence index.
The two local clock readbacks recover the supplied opposite full curves at
the same merged rational parameters.
-/
public theorem reverse_piece_image {Point : Type} (entry : CommonEntry first (Reverse.partition last))
    (leftPoint rightPoint : Rational → Point) (leftPieces rightPieces : Nat → Rational → Point)
    (opposite : ∀ time, rightPoint time = leftPoint (Reverse.point time))
    (leftRead : ∀ time, leftPieces entry.leftOwner.index time =
      leftPoint (Affine.sourceParameter entry.leftOwner.parent time))
    (rightRead : ∀ time, rightPieces entry.originalRight.index time =
      rightPoint (Affine.sourceParameter entry.originalRight.parent time))
    (time : Rational) :
    rightPieces entry.originalRight.index (entry.rightParameter time) =
      leftPieces entry.leftOwner.index (entry.leftParameter (Reverse.point time)) := by
  have leftPositive := (first.valid _ (mem_of_getElem? _ _ _ entry.leftOwner.at_index)).2.1
  have rightPositive := (last.valid _ (mem_of_getElem? _ _ _ entry.originalRight.at_index)).2.1
  rw [leftRead, rightRead, leftParameter, rightParameter,
    relativeClock_read _ _ leftPositive, relativeClock_read _ _ rightPositive]
  exact entry.reverse_image leftPoint rightPoint opposite time

end CommonEntry
end Purelib.Integration.Partition.Unit.Common
