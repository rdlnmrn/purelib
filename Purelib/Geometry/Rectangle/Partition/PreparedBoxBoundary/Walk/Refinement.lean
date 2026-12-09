module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Reverse

/-! Exact dyadic refinements retain the original ordered rectangle-side
occurrences. Signed exterior words keep both their coarse side order and
the direction of every original descendant interval. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Geometry.Rational

universe u

/-- The finer horizontal word is the ordered flat-map of the original coarse intervals.

Each descendant uses the exact two retained endpoint coordinates and height
of its own original coarse edge. Repeated occurrences and interval order
are preserved without selecting another geometric edge.
-/
theorem horizontalEdges_add (depth extra : Nat) (lower upper height : Fraction.Rational) :
    horizontalEdges (depth + extra) lower upper height =
      (horizontalEdges depth lower upper height).flatMap
        (fun edge => horizontalEdges extra edge.1.re edge.2.re edge.1.im) := by
  induction depth generalizing lower upper with
  | zero =>
      rewrite [Nat.zero_add]
      change horizontalEdges extra lower upper height = horizontalEdges extra lower upper height ++ []
      exact (Append.append_nil _).symm
  | succ depth previous =>
      rewrite [Nat.succ_add]
      change (horizontalEdges (depth + extra) lower (PreparedBoxPartitions.midpoint lower upper) height ++
        horizontalEdges (depth + extra) (PreparedBoxPartitions.midpoint lower upper) upper height) =
          (horizontalEdges depth lower (PreparedBoxPartitions.midpoint lower upper) height ++
            horizontalEdges depth (PreparedBoxPartitions.midpoint lower upper) upper height).flatMap
              (fun edge => horizontalEdges extra edge.1.re edge.2.re edge.1.im)
      exact (congrArg₂ List.append (previous lower (PreparedBoxPartitions.midpoint lower upper))
        (previous (PreparedBoxPartitions.midpoint lower upper) upper)).trans
          (Flatten.flatMap_append _ _ _).symm

/-- The finer vertical word is the ordered flat-map of the original coarse intervals.

Each descendant keeps its original coarse edge's horizontal coordinate
and exact two vertical endpoints. The same bottom-to-top occurrence order
is retained before any signed exterior reversal.
-/
theorem verticalEdges_add (depth extra : Nat) (horizontal lower upper : Fraction.Rational) :
    verticalEdges (depth + extra) horizontal lower upper =
      (verticalEdges depth horizontal lower upper).flatMap
        (fun edge => verticalEdges extra edge.1.re edge.1.im edge.2.im) := by
  induction depth generalizing lower upper with
  | zero =>
      rewrite [Nat.zero_add]
      change verticalEdges extra horizontal lower upper = verticalEdges extra horizontal lower upper ++ []
      exact (Append.append_nil _).symm
  | succ depth previous =>
      rewrite [Nat.succ_add]
      change (verticalEdges (depth + extra) horizontal lower (PreparedBoxPartitions.midpoint lower upper) ++
        verticalEdges (depth + extra) horizontal (PreparedBoxPartitions.midpoint lower upper) upper) =
          (verticalEdges depth horizontal lower (PreparedBoxPartitions.midpoint lower upper) ++
            verticalEdges depth horizontal (PreparedBoxPartitions.midpoint lower upper) upper).flatMap
              (fun edge => verticalEdges extra edge.1.re edge.1.im edge.2.im)
      exact (congrArg₂ List.append (previous lower (PreparedBoxPartitions.midpoint lower upper))
        (previous (PreparedBoxPartitions.midpoint lower upper) upper)).trans
          (Flatten.flatMap_append _ _ _).symm

/-- Reversing grouped directed words reverses their coarse order and every complete descendant word. -/
theorem reverseEdges_flatMap {Alpha : Type u} (edges : List Alpha) (descendants : Alpha → List Edge) :
    reverseEdges (edges.flatMap descendants) =
      edges.reverse.flatMap (fun edge => reverseEdges (descendants edge)) := by
  induction edges with
  | nil => rfl
  | cons head remaining previous =>
      rewrite [Flatten.flatMap_cons, reverseEdges_append, Reverse.reverse_cons, Flatten.flatMap_append]
      change reverseEdges (remaining.flatMap descendants) ++ reverseEdges (descendants head) =
        remaining.reverse.flatMap (fun edge => reverseEdges (descendants edge)) ++
          (reverseEdges (descendants head) ++ [])
      exact congrArg₂ List.append previous (Append.append_nil _).symm

/-- Every finer exterior subedge belongs to its same ordered signed coarse side block.

Bottom and right expand in the original forward order. Top and left keep
the reversed coarse order, and each retained descendant word is itself
reversed with both endpoint orientations swapped. This is literal edge-word
equality, independent of sheet transport or winding values.
-/
theorem boundaryEdges_add (depth extra : Nat) (box : Box) :
    boundaryEdges (depth + extra) box =
      (horizontalEdges depth box.xLower box.xUpper box.yLower).flatMap
        (fun edge => horizontalEdges extra edge.1.re edge.2.re edge.1.im) ++
      ((verticalEdges depth box.xUpper box.yLower box.yUpper).flatMap
        (fun edge => verticalEdges extra edge.1.re edge.1.im edge.2.im) ++
      ((horizontalEdges depth box.xLower box.xUpper box.yUpper).reverse.flatMap
        (fun edge => reverseEdges (horizontalEdges extra edge.1.re edge.2.re edge.1.im)) ++
      (verticalEdges depth box.xLower box.yLower box.yUpper).reverse.flatMap
        (fun edge => reverseEdges (verticalEdges extra edge.1.re edge.1.im edge.2.im)))) := by
  unfold boundaryEdges
  exact congrArg₂ List.append (horizontalEdges_add depth extra _ _ _)
    (congrArg₂ List.append (verticalEdges_add depth extra _ _ _)
      (congrArg₂ List.append
        ((congrArg reverseEdges (horizontalEdges_add depth extra _ _ _)).trans
          (reverseEdges_flatMap _ _))
        ((congrArg reverseEdges (verticalEdges_add depth extra _ _ _)).trans
          (reverseEdges_flatMap _ _))))

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
