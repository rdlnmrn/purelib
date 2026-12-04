module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Transport
public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Geometry.Triangles.Crossing
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Actual coverage by the reference faces transported onto the original region -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles

/-- The chosen retained crossing marker lies strictly in the whole original horizontal extent. -/
public theorem cut_interior (depth : Nat) : 0 < cut depth ∧ cut depth < 1 := by
  have stage := bracket_in_initial depth
  have midpoint := cut_inside depth
  exact ⟨(by decide +kernel : (0 : Rational) < 7 / 10).trans_le (stage.1.trans midpoint.1),
    (midpoint.2.trans stage.2).trans_lt (by decide +kernel : (3 / 4 : Rational) < 1)⟩

/-- The five original vertices realize the checked triangulation in the reference box.

The top-wall split carries the actual rational marker of the retained
crossing bracket. All remaining vertices are the original box corners.
-/
@[expose] public def referenceVertex (depth : Nat) (vertex : Fin 5) : Point Rational :=
  if vertex.val = 0 then ⟨0, 0⟩
  else if vertex.val = 1 then ⟨1, 0⟩
  else if vertex.val = 2 then ⟨1, 1⟩
  else if vertex.val = 3 then ⟨cut depth, 1⟩
  else ⟨0, 1⟩

/-- A reference face uses precisely the vertices of the retained indexed triangulation. -/
@[expose] public def InReferenceFace (depth : Nat) (face : Fin 3) (point : Canonical) : Prop :=
  let vertices := triangulation.faces face
  LiesOnTriangle ⟨point.re, point.im⟩ (referenceVertex depth vertices.first)
    (referenceVertex depth vertices.second) (referenceVertex depth vertices.third)

/-- The deterministic reference lookup uses the two actual radial edges of the fan. -/
@[expose] public def referenceFaceAt (depth : Nat) (point : Canonical) : Fin 3 :=
  if point.im ≤ point.re then 0 else if cut depth * point.im ≤ point.re then 1 else 2

/-- Between the original bottom and diagonal edge, the first original triangular face covers the point. -/
private theorem inFirstFace (depth : Nat) (point : Canonical) (inside : Box.unit.Contains point)
    (below : point.im ≤ point.re) : InReferenceFace depth 0 point := by
  unfold InReferenceFace
  rw [face_indices]
  change LiesOnTriangle ⟨point.re, point.im⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩
  apply Crossing.contains_of_positive_sides
  · decide +kernel
  · exact inside.2.2.1.trans_eq (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.sub_nonneg_direct (show point.re ≤ (1 : Rational) from inside.2.1)).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.sub_nonneg_direct below).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)

/-- Between the two original radial edges, the middle original triangular face covers the point. -/
private theorem inMiddleFace (depth : Nat) (point : Canonical) (inside : Box.unit.Contains point)
    (above : point.re ≤ point.im) (right : cut depth * point.im ≤ point.re) :
    InReferenceFace depth 1 point := by
  unfold InReferenceFace
  rw [face_indices]
  change LiesOnTriangle ⟨point.re, point.im⟩ ⟨0, 0⟩ ⟨1, 1⟩ ⟨cut depth, 1⟩
  have cutBelow := Arithmetic.sub_pos_direct (cut_interior depth).2
  have yLe : point.im ≤ (1 : Rational) := inside.2.2.2
  apply Crossing.contains_of_positive_sides
  · exact cutBelow.trans_eq (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.sub_nonneg_direct above).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.mul_nonneg_direct cutBelow.le (Arithmetic.sub_nonneg_direct yLe)).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.sub_nonneg_direct right).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)

/-- Between the original last radial edge and the left wall, the last original triangular face covers the point. -/
private theorem inLastFace (depth : Nat) (point : Canonical) (inside : Box.unit.Contains point)
    (left : point.re ≤ cut depth * point.im) : InReferenceFace depth 2 point := by
  unfold InReferenceFace
  rw [face_indices]
  change LiesOnTriangle ⟨point.re, point.im⟩ ⟨0, 0⟩ ⟨cut depth, 1⟩ ⟨0, 1⟩
  have cutPositive := (cut_interior depth).1
  have yLe : point.im ≤ (1 : Rational) := inside.2.2.2
  apply Crossing.contains_of_positive_sides
  · exact cutPositive.trans_eq (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.sub_nonneg_direct left).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact (Arithmetic.mul_nonneg_direct cutPositive.le (Arithmetic.sub_nonneg_direct yLe)).trans_eq
      (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)
  · exact inside.1.trans_eq (by dsimp only [Crossing.side, positionDeterminant, displacement]; ring1)

/-- The original finite lookup covers every point of the whole reference box by its selected face. -/
public theorem referenceFaceAt_contains (depth : Nat) (point : Canonical) (inside : Box.unit.Contains point) :
    InReferenceFace depth (referenceFaceAt depth point) point := by
  unfold referenceFaceAt
  split
  · apply inFirstFace depth point inside
    assumption
  · rename_i notBelow
    have above := (Arithmetic.lt_of_not_ge_direct notBelow).le
    split
    · apply inMiddleFace depth point inside above
      assumption
    · rename_i notRight
      exact inLastFace depth point inside (Arithmetic.lt_of_not_ge_direct notRight).le

/-- A physical face is the original indexed reference triangle transported by the exact whole-region bijection. -/
@[expose] public def InPhysicalFace (depth : Nat) (face : Fin 3) (point : Canonical) : Prop :=
  InReferenceFace depth face (lower point)

/-- Every original physical point retains the exact bounded checked face selected by the original inverse. -/
public def locateFace (depth : Nat) (point : Canonical) (inside : Contains point) :
    {face : Fin 3 // InPhysicalFace depth face point} :=
  ⟨referenceFaceAt depth (lower point), referenceFaceAt_contains depth (lower point) (lower_inside inside)⟩

/-- Every original reference vertex lies in the actual common reference box. -/
private theorem vertex_inside (depth : Nat) (vertex : Fin 5) :
    Box.unit.Contains ⟨(referenceVertex depth vertex).x, (referenceVertex depth vertex).y⟩ := by
  unfold referenceVertex
  split
  · decide +kernel
  · split
    · decide +kernel
    · split
      · decide +kernel
      · split
        · exact ⟨(cut_interior depth).1.le, (cut_interior depth).2.le,
            (by decide +kernel : (0 : Rational) ≤ 1), Basic.le_refl 1⟩
        · decide +kernel

/-- Weighted averages of three original unit coordinates remain in the same closed unit interval. -/
private theorem average_inside {a b c x y z : Rational}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (mass : a + b + c = 1)
    (first : 0 ≤ x ∧ x ≤ 1) (second : 0 ≤ y ∧ y ≤ 1) (last : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ a * x + b * y + c * z ∧ a * x + b * y + c * z ≤ 1 := by
  constructor
  · exact (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct ha first.1)
          (Arithmetic.mul_nonneg_direct hb second.1)) (Arithmetic.mul_nonneg_direct hc last.1))
  · have paid := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct first.2 ha)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct second.2 hb))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct last.2 hc)
    rw [Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct, mass] at paid
    exact paid

/-- Every original reference face lies wholly in its common reference box. -/
public theorem referenceFace_inside {depth : Nat} {face : Fin 3} {point : Canonical}
    (inside : InReferenceFace depth face point) : Box.unit.Contains point := by
  let vertices := triangulation.faces face
  let first := referenceVertex depth vertices.first
  let second := referenceVertex depth vertices.second
  let last := referenceVertex depth vertices.third
  have firstInside := vertex_inside depth vertices.first
  have secondInside := vertex_inside depth vertices.second
  have lastInside := vertex_inside depth vertices.third
  obtain ⟨a, b, c, ha, hb, hc, mass, reading⟩ := inside
  have horizontal := average_inside ha hb hc mass ⟨firstInside.1, firstInside.2.1⟩
    ⟨secondInside.1, secondInside.2.1⟩ ⟨lastInside.1, lastInside.2.1⟩
  have vertical := average_inside ha hb hc mass ⟨firstInside.2.2.1, firstInside.2.2.2⟩
    ⟨secondInside.2.2.1, secondInside.2.2.2⟩ ⟨lastInside.2.2.1, lastInside.2.2.2⟩
  have x : a * first.x + b * second.x + c * last.x = point.re := congrArg Point.x reading
  have y : a * first.y + b * second.y + c * last.y = point.im := congrArg Point.y reading
  rw [x] at horizontal
  rw [y] at vertical
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- The exact transported three original faces cover exactly the whole original physical region. -/
public theorem physicalFace_cover (depth : Nat) (point : Canonical) :
    Contains point ↔ ∃ face : Fin 3, InPhysicalFace depth face point := by
  constructor
  · intro inside
    let selected := locateFace depth point inside
    exact ⟨selected.val, selected.property⟩
  · rintro ⟨face, inside⟩
    exact (roundtrip point).2 ▸ lift_inside (referenceFace_inside (depth := depth) (face := face) inside)

/-- Strict face membership retains genuine positive barycentric coordinates in the same reference triangle. -/
@[expose] public def InPhysicalInterior (depth : Nat) (face : Fin 3) (point : Canonical) : Prop :=
  let vertices := triangulation.faces face
  ∃ saved : InteriorPoint (referenceVertex depth vertices.first) (referenceVertex depth vertices.second)
    (referenceVertex depth vertices.third),
    saved.point = ⟨(lower point).re, (lower point).im⟩

/-- A genuine physical face interior is sent to its own original selected reference index. -/
private theorem physicalInterior_face {depth : Nat} {face : Fin 3} {point : Canonical}
    (inside : InPhysicalInterior depth face point) :
    referenceFaceAt depth (lower point) = face := by
  let x := (lower point).re
  let y := (lower point).im
  let m := cut depth
  have cutPositive : 0 < m := (cut_interior depth).1
  have remainingPositive : 0 < 1 - m := Arithmetic.sub_pos_direct (cut_interior depth).2
  have cases : ∀ face : Fin 3, face = 0 ∨ face = 1 ∨ face = 2 := by decide +kernel
  rcases cases face with rfl | rfl | rfl
  · unfold InPhysicalInterior at inside
    rw [face_indices] at inside
    change ∃ saved : InteriorPoint ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩, saved.point = ⟨x, y⟩ at inside
    obtain ⟨saved, same⟩ := inside
    have original := saved.point_eq.symm.trans same
    have horizontal : saved.firstWeight * 0 + saved.secondWeight * 1 + saved.thirdWeight * 1 = x :=
      congrArg Point.x original
    have vertical : saved.firstWeight * 0 + saved.secondWeight * 0 + saved.thirdWeight * 1 = y :=
      congrArg Point.y original
    have ordered : y ≤ x := (Arithmetic.lt_of_sub_pos_direct (saved.secondPositive.trans_eq (by
      rw [← horizontal, ← vertical]
      ring1))).le
    exact ite_eq_left ordered
  · unfold InPhysicalInterior at inside
    rw [face_indices] at inside
    change ∃ saved : InteriorPoint ⟨0, 0⟩ ⟨1, 1⟩ ⟨m, 1⟩, saved.point = ⟨x, y⟩ at inside
    obtain ⟨saved, same⟩ := inside
    have original := saved.point_eq.symm.trans same
    have horizontal : saved.firstWeight * 0 + saved.secondWeight * 1 + saved.thirdWeight * m = x :=
      congrArg Point.x original
    have vertical : saved.firstWeight * 0 + saved.secondWeight * 1 + saved.thirdWeight * 1 = y :=
      congrArg Point.y original
    have above : x < y := Arithmetic.lt_of_sub_pos_direct
      ((Arithmetic.mul_pos_direct remainingPositive saved.thirdPositive).trans_eq (by
        rw [← horizontal, ← vertical]
        ring1))
    have right : m * y ≤ x := (Arithmetic.lt_of_sub_pos_direct
      ((Arithmetic.mul_pos_direct remainingPositive saved.secondPositive).trans_eq (by
        rw [← horizontal, ← vertical]
        ring1))).le
    unfold referenceFaceAt
    rw [ite_eq_right above.2, ite_eq_left right]
  · unfold InPhysicalInterior at inside
    rw [face_indices] at inside
    change ∃ saved : InteriorPoint ⟨0, 0⟩ ⟨m, 1⟩ ⟨0, 1⟩, saved.point = ⟨x, y⟩ at inside
    obtain ⟨saved, same⟩ := inside
    have original := saved.point_eq.symm.trans same
    have horizontal : saved.firstWeight * 0 + saved.secondWeight * m + saved.thirdWeight * 0 = x :=
      congrArg Point.x original
    have vertical : saved.firstWeight * 0 + saved.secondWeight * 1 + saved.thirdWeight * 1 = y :=
      congrArg Point.y original
    have left : x < m * y := Arithmetic.lt_of_sub_pos_direct
      ((Arithmetic.mul_pos_direct cutPositive saved.thirdPositive).trans_eq (by
        rw [← horizontal, ← vertical]
        ring1))
    have yPositive : 0 < y :=
      (Arithmetic.add_pos_of_pos_of_nonneg_direct saved.secondPositive saved.thirdPositive.le).trans_eq (by
        rw [← vertical]
        ring1)
    have below : m * y ≤ y :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (cut_interior depth).2.le yPositive.le).trans_eq
        (Fraction.Field.one_mul _)
    unfold referenceFaceAt
    rw [ite_eq_right (left.trans_le below).2, ite_eq_right left.2]

/-- Different original indexed faces have disjoint transported interiors. -/
public theorem disjoint_physical_interiors {depth : Nat} {first last : Fin 3} (different : first ≠ last)
    {point : Canonical} (left : InPhysicalInterior depth first point) (right : InPhysicalInterior depth last point) :
    False :=
  different ((physicalInterior_face left).symm.trans (physicalInterior_face right))

/-- Every original face vertex maps from its own reference coordinate under the exact transported layout. -/
public def physicalVertex (depth : Nat) (vertex : Fin 5) : Canonical :=
  let original := referenceVertex depth vertex
  lift ⟨original.x, original.y⟩

/-- At the checked crossing occurrence, the transported vertex stays in the same shrinking physical enclosure. -/
public theorem physical_crossing_enclosed (depth : Nat) :
    (enclosure depth).Contains (physicalVertex depth 3) :=
  lift_crossing_marker depth

/-- The original edge clock follows the transported affine side of the same indexed reference face. -/
public def physicalEdge (depth : Nat) (edge : Stokes.OrientedEdge 5) (time : Rational) : Canonical :=
  let original := Affine.affineCombination (1 - time) (referenceVertex depth edge.start)
    time (referenceVertex depth edge.finish)
  lift ⟨original.x, original.y⟩

/-- The original oriented clock reads its actual transported initial vertex. -/
public theorem physicalEdge_start (depth : Nat) (edge : Stokes.OrientedEdge 5) :
    physicalEdge depth edge 0 = physicalVertex depth edge.start := by
  unfold physicalEdge physicalVertex
  apply congrArg lift
  apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The original oriented clock reads its actual transported terminal vertex. -/
public theorem physicalEdge_finish (depth : Nat) (edge : Stokes.OrientedEdge 5) :
    physicalEdge depth edge 1 = physicalVertex depth edge.finish := by
  unfold physicalEdge physicalVertex
  apply congrArg lift
  apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- Reversing both the original edge and its clock reads the same transported physical curve. -/
public theorem physicalEdge_reverse (depth : Nat) (edge : Stokes.OrientedEdge 5) (time : Rational) :
    physicalEdge depth edge.reverse (1 - time) = physicalEdge depth edge time := by
  unfold physicalEdge
  rw [Stokes.OrientedEdge.reverse_start, Stokes.OrientedEdge.reverse_finish]
  apply congrArg lift
  apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The actual checked interior occurrence mates agree along their entire transported edges. -/
public theorem physical_seam (depth : Nat) (first last : Corner triangulation)
    (matched : incidence.mate first = some last) (time : Rational) :
    physicalEdge depth last.edge (1 - time) = physicalEdge depth first.edge time := by
  rw [incidence.mate_edge first last matched, physicalEdge_reverse]

/-- The physical curves read the original boundary occurrence order of the checked face bank. -/
public def physicalExterior (depth : Nat) (slot : Fin triangulation.boundary.length) (time : Rational) : Canonical :=
  physicalEdge depth (triangulation.boundary[slot.val]'slot.isLt) time

/-- The actual original boundary successor joins the same transported endpoint. -/
public theorem physicalExterior_join (depth : Nat) (slot : Fin triangulation.boundary.length) :
    physicalExterior depth slot 1 = physicalExterior depth (boundary.traversal.forward slot) 0 := by
  unfold physicalExterior
  rw [physicalEdge_finish, physicalEdge_start, boundary.traversal_endpoints]

/-- A top-wall point to the right of the marker has its actual positive exterior clock. -/
public theorem right_top_clock (depth : Nat) (x : Rational) (after : cut depth ≤ x) (bounded : x ≤ 1) :
    let time := (1 - x) / (1 - cut depth)
    extent.Contains time ∧ physicalEdge depth ⟨2, 3⟩ time = lift ⟨x, 1⟩ := by
  let denominator := 1 - cut depth
  let time := (1 - x) / denominator
  have positive : 0 < denominator := Arithmetic.sub_pos_direct (cut_interior depth).2
  have numerator := Arithmetic.sub_nonneg_direct bounded
  have timeIn : extent.Contains time :=
    ⟨Field.div_nonneg_direct numerator positive.le, (Field.div_le_iff_pos positive).mpr
      ((Arithmetic.sub_le_sub_left_direct after 1).trans_eq (Fraction.Field.one_mul _).symm)⟩
  have paid : time * (1 - cut depth) = 1 - x := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  refine ⟨timeIn, ?_⟩
  unfold physicalEdge
  apply congrArg lift
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - time) * 1 + time * cut depth = x
    calc
      _ = 1 - time * (1 - cut depth) := by ring1
      _ = 1 - (1 - x) := congrArg (fun value : Rational => 1 - value) paid
      _ = _ := by ring1
  · change (1 - time) * 1 + time * 1 = 1
    ring1

/-- A top-wall point to the left of the marker has its actual positive exterior clock. -/
public theorem left_top_clock (depth : Nat) (x : Rational) (nonnegative : 0 ≤ x) (before : x ≤ cut depth) :
    let time := (cut depth - x) / cut depth
    extent.Contains time ∧ physicalEdge depth ⟨3, 4⟩ time = lift ⟨x, 1⟩ := by
  let time := (cut depth - x) / cut depth
  have positive := (cut_interior depth).1
  have numerator := Arithmetic.sub_nonneg_direct before
  have capped : cut depth - x ≤ cut depth :=
    (Arithmetic.sub_le_sub_left_direct nonnegative (cut depth)).trans_eq (by ring1)
  have timeIn : extent.Contains time :=
    ⟨Field.div_nonneg_direct numerator positive.le, (Field.div_le_iff_pos positive).mpr
      (capped.trans_eq (Fraction.Field.one_mul _).symm)⟩
  have paid : time * cut depth = cut depth - x := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  refine ⟨timeIn, ?_⟩
  unfold physicalEdge
  apply congrArg lift
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - time) * cut depth + time * 0 = x
    calc
      _ = cut depth - time * cut depth := by ring1
      _ = cut depth - (cut depth - x) := congrArg (fun value : Rational => cut depth - value) paid
      _ = _ := by ring1
  · change (1 - time) * 1 + time * 1 = 1
    ring1

/-- The original positive traversal retains the same actual two top-edge slots at every bracket. -/
public theorem actual_top_edges :
    triangulation.boundary[2]? = some ⟨2, 3⟩ ∧ triangulation.boundary[3]? = some ⟨3, 4⟩ := by
  rw [boundary_edges]
  decide +kernel

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
