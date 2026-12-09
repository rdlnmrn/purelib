module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Coordinate words of the original dyadic endpoints

The original proof-bearing endpoints remain in their same dyadic edge
word. Mapping their parameters into a horizontal or vertical coordinate
line gives the existing rectangle word in exactly the same occurrence
order, including reversed or stationary endpoint intervals.
-/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rectangle.Partition

/-- The original parameter midpoint is the same scalar as the rectangle's width-based midpoint.

Cancelling the original nonzero rational factor two compares only the
two displayed scalar formulas. No endpoint or interval certificate is
replaced by that equality.
-/
private theorem midpoint_eq_rectangle (left right : Coordinate) :
    midpoint left right = PreparedBoxPartitions.midpoint left right := by
  change (left + right) / 2 = left + (right - left) / 2
  apply Fraction.mul_left_cancel_of_nonzero (factor := 2) (by decide)
  calc
    2 * ((left + right) / 2) = ((left + right) / 2) * 2 := Fraction.Field.mul_comm _ _
    _ = left + right := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    _ = 2 * left + (right - left) := by ring1
    _ = 2 * left + ((right - left) / 2) * 2 :=
      congrArg (fun value : Coordinate => 2 * left + value)
        (Fraction.Field.div_mul_cancel_of_ne (right - left) 2 (by decide)).symm
    _ = 2 * (left + (right - left) / 2) := by ring1

/-- Horizontal coordinates of the original dyadic edge word are the same ordered rectangle-side word.

Each endpoint parameter is read from its original retained object. The
recursive middle endpoint is exactly the original dyadic producer's
proof-bearing midpoint; only its scalar coordinate is transported.
-/
public theorem dyadicEdges_horizontal (depth : Nat) (left right : Endpoint) (height : Coordinate) :
    (dyadicEdges depth left right).map (fun edge =>
      ((⟨edge.left.parameter, height⟩ : Canonical), (⟨edge.right.parameter, height⟩ : Canonical))) =
        PreparedBoxBoundary.horizontalEdges depth left.parameter right.parameter height := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth ih =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change ((dyadicEdges depth left middle ++ dyadicEdges depth middle right).map _) = _
      rewrite [Map.map_append, ih left middle, ih middle right]
      have middleRead : middle.parameter = PreparedBoxPartitions.midpoint left.parameter right.parameter :=
        midpoint_eq_rectangle left.parameter right.parameter
      change PreparedBoxBoundary.horizontalEdges depth left.parameter middle.parameter height ++
          PreparedBoxBoundary.horizontalEdges depth middle.parameter right.parameter height =
        PreparedBoxBoundary.horizontalEdges depth left.parameter
            (PreparedBoxPartitions.midpoint left.parameter right.parameter) height ++
          PreparedBoxBoundary.horizontalEdges depth
            (PreparedBoxPartitions.midpoint left.parameter right.parameter) right.parameter height
      exact congrArg₂ List.append
        (congrArg (fun upper : Coordinate =>
          PreparedBoxBoundary.horizontalEdges depth left.parameter upper height) middleRead)
        (congrArg (fun lower : Coordinate =>
          PreparedBoxBoundary.horizontalEdges depth lower right.parameter height) middleRead)

/-- Vertical coordinates of the original dyadic edge word are the same ordered rectangle-side word.

The fixed horizontal coordinate is unchanged. Both original endpoints
and every recursively retained middle endpoint supply their own parameter;
no endpoint cache is rebuilt, flattened or identified with another owner.
-/
public theorem dyadicEdges_vertical (depth : Nat) (left right : Endpoint) (horizontal : Coordinate) :
    (dyadicEdges depth left right).map (fun edge =>
      ((⟨horizontal, edge.left.parameter⟩ : Canonical), (⟨horizontal, edge.right.parameter⟩ : Canonical))) =
        PreparedBoxBoundary.verticalEdges depth horizontal left.parameter right.parameter := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth ih =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change ((dyadicEdges depth left middle ++ dyadicEdges depth middle right).map _) = _
      rewrite [Map.map_append, ih left middle, ih middle right]
      have middleRead : middle.parameter = PreparedBoxPartitions.midpoint left.parameter right.parameter :=
        midpoint_eq_rectangle left.parameter right.parameter
      change PreparedBoxBoundary.verticalEdges depth horizontal left.parameter middle.parameter ++
          PreparedBoxBoundary.verticalEdges depth horizontal middle.parameter right.parameter =
        PreparedBoxBoundary.verticalEdges depth horizontal left.parameter
            (PreparedBoxPartitions.midpoint left.parameter right.parameter) ++
          PreparedBoxBoundary.verticalEdges depth horizontal
            (PreparedBoxPartitions.midpoint left.parameter right.parameter) right.parameter
      exact congrArg₂ List.append
        (congrArg (fun upper : Coordinate =>
          PreparedBoxBoundary.verticalEdges depth horizontal left.parameter upper) middleRead)
        (congrArg (fun lower : Coordinate =>
          PreparedBoxBoundary.verticalEdges depth horizontal lower right.parameter) middleRead)

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
