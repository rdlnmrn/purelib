module

public import Purelib.Geometry.Surfaces.Triangulation.Face.Cache
public import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Data.Fin.Cases
import Purelib.Geometry.Plane.Point.Vector

/-!
# Original cached face sectors

The local sector view selects the same original corner record from the face's
retained dissection. Its vector, pair and lifted readbacks preserve the exact
source caches and original cyclic position without preparing another corner.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Topology.Polygon
open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane.Point.Vector (displacement displacement_reverse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Fin
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {data : FaceData}

/-- Select the exact original corner cache at the face's same cyclic position, retaining its coordinate indices. -/
@[expose] def sector (face : Face owner index data) (position : Fin 3) : Metric.Sector data.form :=
  if position.val = 0 then Metric.Sector.ofCorner face.triangle.first
  else if position.val = 1 then Metric.Sector.ofCorner face.triangle.second
  else Metric.Sector.ofCorner face.triangle.third

/-- The selected sector adopts the same original cached outgoing ray. -/
theorem sector_left (face : Face owner index data) (position : Fin 3) :
    (face.sector position).corner.left = face.triangle.edgeVectorAt position := by
  rcases Cases.three position with position | position | position <;> cases position <;> rfl

/-- The selected sector adopts the same original cached incoming ray. -/
theorem sector_right (face : Face owner index data) (position : Fin 3) :
    (face.sector position).corner.right = face.triangle.rightVectorAt position := by
  rcases Cases.three position with position | position | position <;> cases position <;> rfl

/-- The selected cached outgoing sector ray is the displacement between the same original consecutive input points. -/
theorem sector_left_readback (face : Face owner index data) (position : Fin 3) :
    (face.sector position).corner.left =
      displacement (data.points position) (data.points (Corner.nextPosition position)) :=
  (face.sector_left position).trans (face.edgeVector_readback position)

/-- The selected cached incoming sector ray is the displacement to the same original preceding input point. -/
theorem sector_right_readback (face : Face owner index data) (position : Fin 3) :
    (face.sector position).corner.right =
      displacement (data.points position) (data.points (Corner.previousPosition position)) := by
  have actual := face.next_rightVector (Corner.previousPosition position)
  rewrite [Corner.next_previous_position, face.edgeVector_readback, Corner.next_previous_position] at actual
  exact (face.sector_right position).trans
    (actual.trans (displacement_reverse _ _).symm)

/-- The selected sector adopts the same original cached metric pair. -/
theorem sector_turn (face : Face owner index data) (position : Fin 3) :
    (face.sector position).corner.turn = face.triangle.turnAt position := by
  rcases Cases.three position with position | position | position <;> cases position <;> rfl

/-- The selected original sector reads the exact same canonical lift as the original face's stored direction. -/
theorem sector_lifted (face : Face owner index data) (position : Fin 3) :
    Metric.Sector.lifted face.positive (face.sector position) = face.cornerTurn position := by
  change Lifted.positiveTurn face.positive.2 (face.sector position).corner.direction =
    Lifted.positiveTurn face.positive.2 (face.directions position)
  rewrite [face.direction_eq position]
  apply congrArg (Lifted.positiveTurn face.positive.2)
  exact Direction.ext (congrArg Direction.normalizedPair (face.sector_turn position))

end Purelib.Geometry.Surfaces.Triangulation.Face

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Fin

/-- The original cached sector retains its three actual face vertices in their cyclic positions.

The selected original corner cache supplies all three point owners. This
readback preserves translation and nominal position information that
cannot be recovered from its two displacement vectors alone.
-/
theorem sector_points {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {index : Fin faceCount} {data : FaceData} (face : Face owner index data) (position : Fin 3) :
    (face.sector position).base = data.points position ∧
      (face.sector position).first = data.points (Corner.nextPosition position) ∧
      (face.sector position).last = data.points (Corner.previousPosition position) := by
  rcases Cases.three position with position | position | position <;> cases position <;> exact ⟨rfl, rfl, rfl⟩

end Purelib.Geometry.Surfaces.Triangulation.Face

end
