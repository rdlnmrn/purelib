module

import Purelib.Geometry.Polygons.SignedArea.BoxChains

/-! # Ordinary-import subdivided box boundary -/

namespace TestPurelib.Geometry.PolygonBoxChains

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea.BoxChains
open Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary (edgeSum)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

/-- Five retained vertices, including the midpoint of the bottom side. -/
private def coordinates (i : Fin 5) : Canonical :=
  match i.val with
  | 0 => ⟨0, 0⟩
  | 1 => ⟨1 / 2, 0⟩
  | 2 => ⟨1, 0⟩
  | 3 => ⟨1, 1⟩
  | _ => ⟨0, 1⟩

/-- The bottom side keeps its midpoint and a degenerate repeated occurrence. -/
private def bottom : List (OrientedEdge 5) := [⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩]

/-- The right side retains its original directed edge. -/
private def right : List (OrientedEdge 5) := [⟨2, 3⟩]

/-- The top side retains its original directed edge. -/
private def top : List (OrientedEdge 5) := [⟨3, 4⟩]

/-- The left side retains its original directed edge. -/
private def left : List (OrientedEdge 5) := [⟨4, 0⟩]

/-- The actual subdivided unit-box edge list satisfies the positive area law. -/
private theorem subdivided_area :
    edgeSum coordinates (bottom ++ right ++ top ++ left) = 1 := by
  have result := counterclockwise coordinates Box.unit 0 2 3 4 bottom right top left
    rfl rfl rfl rfl
    (Chain.cons ⟨0, 1⟩ rfl rfl
      (Chain.cons ⟨1, 1⟩ rfl rfl
        (Chain.cons ⟨1, 2⟩ rfl rfl (Chain.nil 2 rfl))))
    (Chain.cons ⟨2, 3⟩ rfl rfl (Chain.nil 3 rfl))
    (Chain.cons ⟨3, 4⟩ rfl rfl (Chain.nil 4 rfl))
    (Chain.cons ⟨4, 0⟩ rfl rfl (Chain.nil 0 rfl))
  exact result

end TestPurelib.Geometry.PolygonBoxChains
