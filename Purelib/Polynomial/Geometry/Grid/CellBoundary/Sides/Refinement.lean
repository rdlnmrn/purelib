module

public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision.Boundary

namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open PreparedBoxBoundary

/-- The fine signed side word expands every original side occurrence in its retained order.

The original bottom and right sides use their increasing coordinate words.
Top and left reverse the coarse blocks and every descendant within each
block, preserving the original counterclockwise direction.
-/
public theorem edges_descendants (side : GridSide) (depth extra : Nat) (box : Box) (proper : box.Proper) :
    side.edges (depth + extra) box = (side.edges depth box).flatMap (descendants extra) := by
  cases side with
  | bottom => exact horizontal_descendants depth extra box.xLower box.xUpper box.yLower proper.1
  | right => exact vertical_descendants depth extra box.xUpper box.yLower box.yUpper proper.2
  | top =>
      have axis : ∀ edge ∈ horizontalEdges depth box.xLower box.xUpper box.yUpper,
          edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re := by
        intro edge member
        have geometry := horizontalEdges_geometry depth box.xLower box.xUpper box.yUpper proper.1 member
        exact Or.inl (geometry.2.1.trans geometry.2.2.symm)
      exact (congrArg reverseEdges
        (horizontal_descendants depth extra box.xLower box.xUpper box.yUpper proper.1)).trans
        (reverseEdges_descendants extra _ axis).symm
  | left =>
      have axis : ∀ edge ∈ verticalEdges depth box.xLower box.yLower box.yUpper,
          edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re := by
        intro edge member
        have geometry := verticalEdges_geometry depth box.xLower box.yLower box.yUpper proper.2 member
        exact Or.inr (geometry.2.1.trans geometry.2.2.symm)
      exact (congrArg reverseEdges
        (vertical_descendants depth extra box.xLower box.yLower box.yUpper proper.2)).trans
        (reverseEdges_descendants extra _ axis).symm

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide
