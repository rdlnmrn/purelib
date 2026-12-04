module

public import Purelib.Geometry.Space.Torus.TriangleCharts
import Purelib.Geometry.Gaussian.UnitCircle.Polygon
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The paired rational edge clocks of the original ring torus triangles -/

namespace Purelib.Geometry.Space.Torus.TriangleCharts

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Gaussian.UnitCircle
open Basic (UnitVertex)
open Polygon (quarterPoint)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Stellar.Triangle
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane (Point)
open QuarterCharts (PointOnLevel)

/-- Every original circle quarter joins the initial point of its cyclic successor. -/
private theorem next_join (index : Fin 4) :
    quarterPoint (quarterAt index) 1 = quarterPoint (quarterAt (index + 1)) 0 := by
  apply UnitVertex.eq_of_value_eq
  have positions := (by decide +kernel : ∀ index : Fin 4,
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases positions with rfl | rfl | rfl | rfl
  · exact Polygon.quarter_joins.1
  · exact Polygon.quarter_joins.2.1
  · exact Polygon.quarter_joins.2.2.1
  · exact Polygon.quarter_joins.2.2.2

/-- The last point in the predecessor quarter is the current quarter's first point. -/
private theorem previous_join (index : Fin 4) :
    quarterPoint (quarterAt (index + 3)) 1 = quarterPoint (quarterAt index) 0 := by
  have original := next_join (index + 3)
  have cycle := (by decide +kernel : ∀ index : Fin 4, index + 3 + 1 = index) index
  rw [cycle] at original
  exact original

/-- The exact coordinate traces agree along each opposite original grid edge.

The local edge is either an original diagonal or a longitude/profile
edge. The diagonals use the same original quarter maps, and the
other edges use the adjacent circle's exact endpoint join.
-/
public theorem opposite_agrees (radii : Radii) (corner : Corner Grid.owner) (time : Rational) :
    position radii corner.face ((triangle corner.face).edge corner.position time) =
      position radii (Grid.opposite corner).face
        ((triangle (Grid.opposite corner).face).edge (Grid.opposite corner).position (1 - time)) := by
  rcases corner with ⟨face, side⟩
  let x := Grid.longitude face
  let y := Grid.profile face
  have reverse : 1 - (1 - time) = time := by ring1
  apply Subtype.ext
  cases selected : Grid.upperTriangle face
  · rcases Purelib.Data.Fin.Cases.three side with rfl | rfl | rfl
    · have oppositeCorner : Grid.opposite ⟨face, 0⟩ =
          ⟨Grid.ofCell x (y + 3) true, 1⟩ := by
        unfold Grid.opposite
        dsimp only
        rewrite [selected]
        rfl
      rewrite [oppositeCorner]
      have oppositeReading := Grid.ofCell_readback x (y + 3) true
      have originalTriangle : triangle face = UnitSquare.lower := by
        rewrite [triangle_readback, selected]
        rfl
      have oppositeTriangle : triangle (Grid.ofCell x (y + 3) true) = UnitSquare.upper := by
        rewrite [triangle_readback, oppositeReading.2.2]
        rfl
      rewrite [position_value, position_value, originalTriangle, oppositeTriangle,
        UnitSquare.lower_bottom, UnitSquare.upper_top, oppositeReading.1, oppositeReading.2.1]
      rewrite [reverse, previous_join y]
      rfl
    · have oppositeCorner : Grid.opposite ⟨face, 1⟩ =
          ⟨Grid.ofCell (x + 1) y true, 2⟩ := by
        unfold Grid.opposite
        dsimp only
        rewrite [selected]
        rfl
      rewrite [oppositeCorner]
      have oppositeReading := Grid.ofCell_readback (x + 1) y true
      have originalTriangle : triangle face = UnitSquare.lower := by
        rewrite [triangle_readback, selected]
        rfl
      have oppositeTriangle : triangle (Grid.ofCell (x + 1) y true) = UnitSquare.upper := by
        rewrite [triangle_readback, oppositeReading.2.2]
        rfl
      rewrite [position_value, position_value, originalTriangle, oppositeTriangle,
        UnitSquare.lower_right, UnitSquare.upper_left, oppositeReading.1, oppositeReading.2.1]
      rewrite [reverse, next_join x]
      rfl
    · have oppositeCorner : Grid.opposite ⟨face, 2⟩ =
          ⟨Grid.ofCell x y true, 0⟩ := by
        unfold Grid.opposite
        dsimp only
        rewrite [selected]
        rfl
      rewrite [oppositeCorner]
      have oppositeReading := Grid.ofCell_readback x y true
      have originalTriangle : triangle face = UnitSquare.lower := by
        rewrite [triangle_readback, selected]
        rfl
      have oppositeTriangle : triangle (Grid.ofCell x y true) = UnitSquare.upper := by
        rewrite [triangle_readback, oppositeReading.2.2]
        rfl
      rewrite [position_value, position_value, originalTriangle, oppositeTriangle,
        UnitSquare.lower_diagonal, UnitSquare.upper_diagonal, oppositeReading.1, oppositeReading.2.1]
      rfl
  · rcases Purelib.Data.Fin.Cases.three side with rfl | rfl | rfl
    · have oppositeCorner : Grid.opposite ⟨face, 0⟩ =
          ⟨Grid.ofCell x y false, 2⟩ := by
        unfold Grid.opposite
        dsimp only
        rewrite [selected]
        rfl
      rewrite [oppositeCorner]
      have oppositeReading := Grid.ofCell_readback x y false
      have originalTriangle : triangle face = UnitSquare.upper := by
        rewrite [triangle_readback, selected]
        rfl
      have oppositeTriangle : triangle (Grid.ofCell x y false) = UnitSquare.lower := by
        rewrite [triangle_readback, oppositeReading.2.2]
        rfl
      rewrite [position_value, position_value, originalTriangle, oppositeTriangle,
        UnitSquare.upper_diagonal, UnitSquare.lower_diagonal, oppositeReading.1, oppositeReading.2.1]
      rewrite [reverse]
      rfl
    · have oppositeCorner : Grid.opposite ⟨face, 1⟩ =
          ⟨Grid.ofCell x (y + 1) false, 0⟩ := by
        unfold Grid.opposite
        dsimp only
        rewrite [selected]
        rfl
      rewrite [oppositeCorner]
      have oppositeReading := Grid.ofCell_readback x (y + 1) false
      have originalTriangle : triangle face = UnitSquare.upper := by
        rewrite [triangle_readback, selected]
        rfl
      have oppositeTriangle : triangle (Grid.ofCell x (y + 1) false) = UnitSquare.lower := by
        rewrite [triangle_readback, oppositeReading.2.2]
        rfl
      rewrite [position_value, position_value, originalTriangle, oppositeTriangle,
        UnitSquare.upper_top, UnitSquare.lower_bottom, oppositeReading.1, oppositeReading.2.1]
      rewrite [next_join y]
      rfl
    · have oppositeCorner : Grid.opposite ⟨face, 2⟩ =
          ⟨Grid.ofCell (x + 3) y false, 1⟩ := by
        unfold Grid.opposite
        dsimp only
        rewrite [selected]
        rfl
      rewrite [oppositeCorner]
      have oppositeReading := Grid.ofCell_readback (x + 3) y false
      have originalTriangle : triangle face = UnitSquare.upper := by
        rewrite [triangle_readback, selected]
        rfl
      have oppositeTriangle : triangle (Grid.ofCell (x + 3) y false) = UnitSquare.lower := by
        rewrite [triangle_readback, oppositeReading.2.2]
        rfl
      rewrite [position_value, position_value, originalTriangle, oppositeTriangle,
        UnitSquare.upper_left, UnitSquare.lower_right, oppositeReading.1, oppositeReading.2.1]
      rewrite [previous_join x]
      rfl

/-- The original successor-checker incidence pairs the same exact curved edge clocks. -/
public theorem mate_agrees (radii : Radii) {gluing : Gluing Grid.owner} (checked : Incidence gluing)
    (first last : Corner Grid.owner) (paired : checked.mate first = some last) (time : Rational) :
    position radii first.face ((triangle first.face).edge first.position time) =
      position radii last.face ((triangle last.face).edge last.position (1 - time)) := by
  have original := checked.mate_edge first last paired
  have expected := Grid.opposite_endpoints first
  have equal : (Grid.opposite first).edge = first.edge.reverse :=
    Purelib.Topology.Mesh.EdgeCancellation.edge_eq_of_endpoints expected.1 expected.2
  have same : last = Grid.opposite first := Grid.edge_injective last (Grid.opposite first)
    (original.trans equal.symm)
  rw [same]
  exact opposite_agrees radii first time

/-- Reversal of an original unit edge time stays in the unit interval. -/
private theorem reverse_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 := by
  refine ⟨Arithmetic.sub_nonneg_direct upper, ?_⟩
  have bound := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct lower) 1
  exact (by ring1 : 1 - time = -time + 1).trans_le
    (bound.trans_eq (by ring1))

/-- Build the original closed ring torus mesh from its checked finite manifold.

The same indexed curved triangles supply their parametrizations,
original inverse maps and common reversed seam clocks. Observations
are supplied for these same original faces.
-/
public def mesh (radii : Radii) {Observation : Fin 32 → Type*} (observed : ∀ face, Observation face)
    {gluing : Gluing Grid.owner} {orders : VectorData (LinkOrder Grid.owner) 16}
    (surface : Manifold gluing orders) :
    Stellar.Mesh Grid.owner (charts radii observed) 16 32 :=
  Stellar.Mesh.initial surface (fun _ time => 1 - time)
    (fun _ _ _ time lower upper => reverse_bounds time lower upper)
    (fun _ _ _ => ⟨by decide +kernel, by decide +kernel⟩)
    (fun first last paired time _ _ => by
      rewrite [charts_position, charts_position, charts_triangle, charts_triangle]
      exact mate_agrees radii surface.incidence first last paired time)

/-- The original mesh and any checked refinement cover the entire original rational quartic level. -/
public def locateMesh (radii : Radii) {Observation : Fin 32 → Type*}
    {observed : ∀ face, Observation face} {vertices faces : Nat}
    (saved : Stellar.Mesh Grid.owner (charts radii observed) vertices faces)
    (point : PointOnLevel radii) :
    (source : Fin 32) × (face : Fin faces) × {time : Point Rational //
      saved.source face = source ∧ (saved.triangles face).Contains time ∧
        (charts radii observed).position (saved.source face) time = point} :=
  let original := locate radii point
  ⟨original.1, saved.locateImage original.1 original.2.val (by
    rewrite [charts_triangle]
    exact original.2.property.1) point (by
    rewrite [charts_position]
    exact original.2.property.2)⟩

end Purelib.Geometry.Space.Torus.TriangleCharts
