module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Split
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.Bisection

/-! # Exact original collar splits from clipped named gaps -/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block

open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  {left right : Fin (count * count)}

set_option genInjectivity false in
/-- A proposed rational cut lies both in the named gap and between the original windows. -/
public structure WindowCut (lower upper leftEnd rightStart : Rational) where
  /-- The exact proposed point tested against the original events. -/
  point : Rational
  /-- The named left bound precedes and the named right bound follows the proposal. -/
  named : lower < point ∧ point < upper
  /-- Both original representative windows lie strictly on their prescribed side. -/
  windows : leftEnd < point ∧ point < rightStart

set_option genInjectivity false in
/-- A clipped named-gap query either pays a split, hits an original window or has an empty clip. -/
public inductive WindowSplit (block : Block events) (left right : Fin (count * count))
    (lower upper leftEnd rightStart : Rational) where
  /-- The original canonical split preserves both exact representative occurrences. -/
  | paid (candidate : WindowCut lower upper leftEnd rightStart)
      (split : block.Split) (represented : events.CutRepresentative candidate.point)
      (cut_eq : split.cut = represented.cut)
      (past : left ∈ split.left.indices) (future : right ∈ split.right.indices)
  /-- This exact proposal intersects the window at the retained original pair index. -/
  | blocked (candidate : WindowCut lower upper leftEnd rightStart)
      (pair : Fin (count * count)) (obstruction : ¬ (events.get pair).AwayAt candidate.point)
  /-- The named gap and the open interval between both original windows do not intersect. -/
  | empty (closed : ¬ max lower leftEnd < min upper rightStart)

variable {leftCross : Crossing first last (boxes (Code.left left)) (boxes (Code.right left))}
  {rightCross : Crossing first last (boxes (Code.left right)) (boxes (Code.right right))}

/-- Check a clipped named gap by testing its exact midpoint against every original event.

The proposed point uses the paid named bounds and the nearest original
representative window ends. If the event table pays it, read the canonical
quiet cut in the same chamber and construct the original split. A failed
test retains the actual blocking original pair and the tested point. -/
public def splitNamedGap (block : Block events) (lower upper : Rational)
    (leftFound : events.get left = .crossing leftCross) (rightFound : events.get right = .crossing rightCross)
    (leftActive : left ∈ block.indices) (rightActive : right ∈ block.indices) :
    block.WindowSplit left right lower upper leftCross.window.upper rightCross.window.lower := by
  let lowerClip := max lower leftCross.window.upper
  let upperClip := min upper rightCross.window.lower
  if openGap : lowerClip < upperClip then
    let clip : Interval.Bounds := ⟨lowerClip, upperClip, openGap.le⟩
    let point := Interval.Bisection.midpoint clip
    have after := Interval.Bisection.lower_lt_midpoint clip openGap
    have before := Interval.Bisection.midpoint_lt_upper clip openGap
    let candidate : WindowCut lower upper leftCross.window.upper rightCross.window.lower :=
      ⟨point, ⟨(Basic.le_max_left _ _).trans_lt after, before.trans_le (Basic.min_le_left _ _)⟩,
        ⟨(Basic.le_max_right _ _).trans_lt after, before.trans_le (Basic.min_le_right _ _)⟩⟩
    have leftWindow := (block.mem_indices leftFound).mp leftActive
    have rightWindow := (block.mem_indices rightFound).mp rightActive
    have pointInside : block.interval.Contains point :=
      ⟨(leftWindow.1.trans_le (leftCross.window.valid.trans candidate.windows.1.le)).le,
        (candidate.windows.2.trans_le (rightCross.window.valid.trans rightWindow.2.le)).le⟩
    match events.checkCut point with
    | .invalid pair bad => exact .blocked candidate pair bad
    | .valid paid =>
      let represented := events.representCut (block.unit pointInside) paid
      have past := represented.past leftFound candidate.windows.1
      have future := represented.future rightFound candidate.windows.2
      have interior : block.interval.lower < represented.cut ∧ represented.cut < block.interval.upper :=
        ⟨leftWindow.1.trans_le (leftCross.window.valid.trans past.le),
          future.trans_le (rightCross.window.valid.trans rightWindow.2.le)⟩
      let split : block.Split := ⟨represented.cut, represented.quiet, interior⟩
      exact .paid candidate split represented rfl ((split.left.mem_indices leftFound).mpr ⟨leftWindow.1, past⟩)
        ((split.right.mem_indices rightFound).mpr ⟨future, rightWindow.2⟩)
  else
    exact .empty openGap

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block
