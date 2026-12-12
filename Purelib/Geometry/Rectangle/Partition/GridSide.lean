module

public import Purelib.Geometry.Rectangle.Partition.RectangularEdgeUniqueness

/-! Directed sides, endpoints, and neighbor contacts of axis-aligned grid cells. -/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps

/-- One of the four oriented sides of the original rectangular grid cell. -/
inductive GridSide where
  /-- The bottom side, oriented from lower left to lower right. -/ | bottom /-- The right side, oriented from lower
    right to upper right. -/ | right /-- The top side, oriented from upper right to upper left. -/ | top /-- The left
    side, oriented from upper left to lower left. -/ | left
  deriving DecidableEq

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps


namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

open Purelib.Geometry.Rectangle.Partition in
/-- The original rectangle-edge kind corresponding to the selected grid side. -/
@[expose] def kind : GridSide → RectangularEdgeUniqueness.RectangleEdge.Kind
  | .bottom => .bottom
  | .right => .right
  | .top => .top
  | .left => .left

open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
/-- The original oriented start coordinate of the selected box side. -/
@[expose] def start (side : GridSide) (box : Box) : Basic.Canonical :=
  (RectangularEdgeUniqueness.RectangleEdge.coordinates box side.kind).1
/-- The original oriented finish coordinate of the selected box side. -/
@[expose] def finish (side : GridSide) (box : Box) : Basic.Canonical :=
  (RectangularEdgeUniqueness.RectangleEdge.coordinates box side.kind).2

/-- The original directed face side and neighboring box share exactly their transverse extents and boundary coordinate.
-/
@[expose] def Matches : GridSide →
  Box → Box → Prop
  | .bottom, first, next => first.xLower = next.xLower ∧ first.xUpper = next.xUpper ∧ first.yLower = next.yUpper
  | .top, first, next => first.xLower = next.xLower ∧ first.xUpper = next.xUpper ∧ first.yUpper = next.yLower
  | .left, first, next => first.yLower = next.yLower ∧ first.yUpper = next.yUpper ∧ first.xLower = next.xUpper
  | .right, first, next => first.yLower = next.yLower ∧ first.yUpper = next.yUpper ∧ first.xUpper = next.xLower

/-- The original directed face side lies exactly on the corresponding ambient boundary. -/
@[expose] def Exterior : GridSide →
  Box → Box → Prop
  | .bottom, face, ambient => face.yLower = ambient.yLower
  | .top, face, ambient => face.yUpper = ambient.yUpper
  | .left, face, ambient => face.xLower = ambient.xLower
  | .right, face, ambient => face.xUpper = ambient.xUpper

/-- The next side in the original counterclockwise rectangle boundary order. -/
@[expose] def next : GridSide → GridSide
  | .bottom => .right
  | .right => .top
  | .top => .left
  | .left => .bottom

/-- The next side starts at the original side's finishing corner. -/
theorem start_next (side : GridSide) (box :
  Box) : side.next.start box = side.finish box := by cases side <;> rfl

/-- Reverse the original directed rectangle side. -/
@[expose] def opposite : GridSide → GridSide
  | .bottom => .top
  | .top => .bottom
  | .left => .right
  | .right => .left

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide
