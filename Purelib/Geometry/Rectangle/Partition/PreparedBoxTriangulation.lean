module
import Purelib.Data.List.Membership
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Geometry.Rational.Box.Dimensions
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Topology.Mesh.CoordinateTriangulation
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Geometry.Triangles.SignedArea

open Purelib
open Purelib.Algebra
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CoordinateTriangulation
open _root_.Purelib.Topology.Mesh renaming CoordinateTriangulation -> CoordinateTriangulation

public section

/-!
# Shared-edge triangulations of the actual observation refinements

Split each cached rectangle into two counterclockwise triangles, index equal
corner coordinates consistently, and cancel internal edges by a proved finite
algorithm.  The resulting incidence-certified triangulation retains exactly
the box partition's area and has positively oriented faces.

The uncancelled boundary is computed, not identified here with an A/B period
word.  Sheet-consistent primitive construction and that global identification
remain separate obligations.
-/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation

/-- Rational coordinates of the rectangle triangulation. -/
private abbrev Coordinate := Fraction.Rational
/-- Gaussian rational vertices of the triangulation. -/
private abbrev Gaussian := Data.Gaussian.Basic.Canonical
open _root_.Purelib.Topology.Mesh (CoordinateTriangulation)
open _root_.Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (Box Coordinate sumCells)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerRight upperRight upperLeft)

/-- The counterclockwise triangle below the lower-left to upper-right diagonal. -/
@[expose] def lowerTriangle (box : PreparedBoxPartitions.Box) : CoordinateTriangle :=
  ⟨lowerLeft box, Corners.lowerRight box, Corners.upperRight box⟩

/-- The counterclockwise triangle above the lower-left to upper-right diagonal. -/
@[expose] def upperTriangle (box : PreparedBoxPartitions.Box) : CoordinateTriangle :=
  ⟨lowerLeft box, Corners.upperRight box, Corners.upperLeft box⟩

/-- The oriented coordinate area of a triangle. -/
@[expose] def coordinateArea (triangle : CoordinateTriangulation.CoordinateTriangle) : Fraction.Rational :=
  coordinateTriangleArea triangle.first triangle.second triangle.third

/-- The lower triangle has half the rectangle area.

The original three rectangle corners define the lower counterclockwise triangle. Direct coordinate expansion identifies
its oriented area with half the same retained box content. -/
theorem lowerTriangle_area (box : PreparedBoxPartitions.Box) : coordinateArea
  (lowerTriangle box) =
    Content.boxContent box / 2 := by
  dsimp only [coordinateArea, lowerTriangle,
    coordinateTriangleArea, Corners.lowerLeft, Corners.lowerRight, Corners.upperRight,
    Content.boxContent, Rational.Box.widthX, Rational.Box.widthY,
      Components.Basic.point]
  apply congrArg (fun value : Fraction.Rational => value / 2)
  ring1

/-- The upper triangle has half the rectangle area.

The original three rectangle corners define the upper counterclockwise triangle. Direct coordinate expansion identifies
its oriented area with half the same retained box content. -/
theorem upperTriangle_area (box : PreparedBoxPartitions.Box) : coordinateArea
  (upperTriangle box) =
    Content.boxContent box / 2 := by
  dsimp only [coordinateArea, upperTriangle,
    coordinateTriangleArea, Corners.lowerLeft, Corners.upperRight, Corners.upperLeft,
    Content.boxContent, Rational.Box.widthX, Rational.Box.widthY,
      Components.Basic.point]
  apply congrArg (fun value : Fraction.Rational => value / 2)
  ring1

/-- Two positively oriented faces per actual rectangle leaf. -/
@[expose] def boxTriangles : List Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Box -> List
  Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle
  | [] => []
  | box :: rest => lowerTriangle box ::
    upperTriangle box ::
    boxTriangles rest

/-- The triangle list has two faces for each input box. -/
theorem boxTriangles_length (boxes : List PreparedBoxPartitions.Box) :
  (boxTriangles boxes).length = 2 * boxes.length := by
  induction boxes with
  | nil => rfl
  | cons box rest inductionHypothesis =>
      simp only [boxTriangles, List.length_cons,
        inductionHypothesis]
      omega

/-- Read the actual input box index of one retained lower or upper face occurrence.

The original triangle list stores two successive faces per box. This bounded
reader retains the original list and derives its index bound from that exact
ordered-list length, without rebuilding triangles or searching coordinates.
-/
@[expose] def boxIndex (boxes : List PreparedBoxPartitions.Box)
    (face : Fin (boxTriangles boxes).length) : Fin boxes.length :=
  ⟨face.val / 2, by
    have count : (boxTriangles boxes).length ≤ 2 * boxes.length := Nat.le_of_eq (boxTriangles_length boxes)
    have bound : face.val < 2 * boxes.length := Nat.lt_of_lt_of_le face.isLt count
    omega0⟩

/-- Each bounded original triangle occurrence reads its same input box and actual lower or upper orientation. -/
theorem boxTriangles_get (boxes : List PreparedBoxPartitions.Box) (face : Fin (boxTriangles boxes).length) :
    (boxTriangles boxes).get face =
      if face.val % 2 = 0 then lowerTriangle (boxes.get (boxIndex boxes face))
      else upperTriangle (boxes.get (boxIndex boxes face)) := by
  induction boxes with
  | nil => exact Fin.elim0 face
  | cons first rest ih =>
    rcases face with ⟨position, bound⟩
    cases position with
    | zero =>
      have selected : boxIndex (first :: rest) ⟨0, bound⟩ =
          ⟨0, Nat.zero_lt_succ rest.length⟩ := by
        apply Fin.ext
        change (0 : Nat) / 2 = 0
        decide
      rewrite [selected]
      change lowerTriangle first =
        if (0 : Nat) % 2 = 0 then lowerTriangle first else upperTriangle first
      rewrite [ite_eq_left (by decide : (0 : Nat) % 2 = 0)]
      rfl
    | succ position =>
      cases position with
      | zero =>
        have selected : boxIndex (first :: rest) ⟨1, bound⟩ =
            ⟨0, Nat.zero_lt_succ rest.length⟩ := by
          apply Fin.ext
          change (1 : Nat) / 2 = 0
          decide
        rewrite [selected]
        change upperTriangle first =
          if (1 : Nat) % 2 = 0 then lowerTriangle first else upperTriangle first
        rewrite [ite_eq_right (by decide : ¬ (1 : Nat) % 2 = 0)]
        rfl
      | succ position =>
        have tailBound : position < (boxTriangles rest).length := by
          change position + 2 < (boxTriangles rest).length + 2 at bound
          omega0
        let tailFace : Fin (boxTriangles rest).length := ⟨position, tailBound⟩
        have quotient : (position + 2) / 2 = position / 2 + 1 := by omega0
        have remainder : (position + 2) % 2 = position % 2 := by omega0
        have sameIndex : boxIndex (first :: rest) ⟨position + 2, bound⟩ =
            (boxIndex rest tailFace).succ := Fin.ext quotient
        have sameBox : (first :: rest).get (boxIndex (first :: rest) ⟨position + 2, bound⟩) =
            rest.get (boxIndex rest tailFace) := by
          rewrite [sameIndex]
          rfl
        change (boxTriangles rest).get tailFace =
          if (position + 2) % 2 = 0 then
            lowerTriangle ((first :: rest).get (boxIndex (first :: rest) ⟨position + 2, bound⟩))
          else upperTriangle ((first :: rest).get (boxIndex (first :: rest) ⟨position + 2, bound⟩))
        rewrite [remainder, sameBox]
        exact ih tailFace

open Purelib.Data.List in
/-- Proper input boxes give strictly positive oriented triangle areas.

Each original proper rectangle has positive content. Both retained corner triangles have half that content, and
structural membership identifies the exact triangle or passes the occurrence to the unchanged tail. -/
theorem boxTriangles_positive (boxes : List PreparedBoxPartitions.Box) (proper : forall box, box ∈ boxes -> box.Proper)
    {triangle : CoordinateTriangulation.CoordinateTriangle} (member : triangle ∈
      boxTriangles boxes) : 0 <
      coordinateArea triangle := by
  induction boxes with
  | nil => exact (List.not_mem_nil member).elim
  | cons box rest inductionHypothesis =>
      rcases Membership.mem_cons.mp member with equal | member
      · rw [equal, lowerTriangle_area]
        exact Fraction.Order.Field.div_pos_direct
          (Content.boxContent_pos_of_proper (proper box List.mem_cons_self)) (by decide)
      · rcases Membership.mem_cons.mp member with equal | member
        · rw [equal, upperTriangle_area]
          exact Fraction.Order.Field.div_pos_direct
            (Content.boxContent_pos_of_proper (proper box List.mem_cons_self)) (by decide)
        · exact inductionHypothesis (fun box member => proper box (List.mem_cons_of_mem _ member)) member

/-- Sum oriented areas along a finite triangle list. -/
@[expose] def sumTriangleAreas : List Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle ->
  Purelib.Data.Rat.Fraction.Rational
  | [] => 0
  | triangle :: rest => coordinateArea triangle +
    sumTriangleAreas rest

/-- The structural triangle-area sum equals its finite-index sum. -/
theorem sumTriangleAreas_eq_sumFin (triangles : List CoordinateTriangulation.CoordinateTriangle) :
    sumTriangleAreas triangles = FiniteSum.Fin.sumFin (fun index :
      Fin triangles.length => coordinateArea triangles[index.val])
      := by
  induction triangles with
  | nil => rfl
  | cons triangle rest inductionHypothesis =>
      rw [FiniteSum.Fin.sumFin_succ]
      change coordinateArea triangle +
        sumTriangleAreas rest =
        coordinateArea triangle +
        FiniteSum.Fin.sumFin (fun index : Fin rest.length =>
          coordinateArea rest[index.val])
      rw [inductionHypothesis]

/-- Splitting boxes into two triangles preserves their total area. -/
theorem boxTriangles_areaSum (boxes : List PreparedBoxPartitions.Box) :
    sumTriangleAreas
      (boxTriangles boxes) = PreparedBoxPartitions.sumCells
      Content.boxContent boxes := by
  induction boxes with
  | nil => rfl
  | cons box rest inductionHypothesis =>
      rw [boxTriangles,
        sumTriangleAreas,
        sumTriangleAreas, inductionHypothesis,
        lowerTriangle_area,
          upperTriangle_area, PreparedBoxPartitions.sumCells]
      calc
        _ = (Content.boxContent box / 2) * 2 + PreparedBoxPartitions.sumCells Content.boxContent rest := by ring1
        _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]

open Purelib.Data.List in
/-- Each triangle's three vertices lie in one actual input leaf box.

Structural membership identifies the original lower or upper triangle of a displayed box, or retains the exact
occurrence in the tail. The retained corner inequalities certify containment in that same input leaf. -/
theorem triangle_in_leaf (boxes : List PreparedBoxPartitions.Box) {triangle :
  CoordinateTriangulation.CoordinateTriangle}
    (member : triangle ∈ boxTriangles boxes) :
    ∃ box ∈ boxes, box.Contains triangle.first ∧ box.Contains triangle.second ∧ box.Contains triangle.third := by
  induction boxes with
  | nil => cases member
  | cons box boxes ih =>
      rcases Membership.mem_cons.mp member with equal | member
      · subst triangle
        exact ⟨box, List.mem_cons_self ..,
          ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩,
          ⟨box.x_valid, le_rfl, le_rfl, box.y_valid⟩,
          ⟨box.x_valid, le_rfl, box.y_valid, le_rfl⟩⟩
      · rcases Membership.mem_cons.mp member with equal | member
        · subst triangle
          exact ⟨box, List.mem_cons_self ..,
            ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩,
            ⟨box.x_valid, le_rfl, box.y_valid, le_rfl⟩,
            ⟨le_rfl, box.x_valid, box.y_valid, le_rfl⟩⟩
        · obtain ⟨leaf, inLeaves, first, second, third⟩ := ih member
          exact ⟨leaf, List.mem_cons_of_mem _ inLeaves, first, second, third⟩

end Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
