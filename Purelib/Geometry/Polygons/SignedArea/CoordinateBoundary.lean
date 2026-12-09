module

public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Topology.Polygon.Stokes
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Rational area of indexed face boundaries

The indices and reordering are the original finite Stokes occurrence lists.
A coordinate realization reads every indexed face back at its original list
position, including duplicate and degenerate faces.
-/

@[expose] public section

namespace Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

/-- The signed half-determinant of two directed coordinate endpoints. -/
def edgeArea (first last : Canonical) : Rational :=
  (first.re * last.im - last.re * first.im) / 2

/-- Read the directed edges in their supplied occurrence order. -/
def edgeSum {n : Nat} (coordinates : Fin n → Canonical) :
    List (Stokes.OrientedEdge n) → Rational
  | [] => 0
  | edge :: rest => edgeArea (coordinates edge.start) (coordinates edge.finish) + edgeSum coordinates rest

/-- The three cyclic edge contributions give the exact signed coordinate area. -/
theorem triangle_area (a b c : Canonical) :
    coordinateTriangleArea a b c = edgeArea a b + edgeArea b c + edgeArea c a := by
  have fan := CoordinateFan.triangle_area (⟨a.re, a.im⟩ : Plane.Point Rational)
    (⟨b.re, b.im⟩ : Plane.Point Rational) (⟨c.re, c.im⟩ : Plane.Point Rational)
  change coordinateTriangleArea a b c = _ at fan
  rw [fan]
  dsimp only [Triangles.SignedArea.triangleDoubleSignedArea, Plane.Point.Determinant.positionDeterminant,
    edgeArea]
  simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The structural area fold uses precisely the bounded indices of the input list. -/
theorem areaSum_eq_sumFin (faces : List CoordinateTriangle) :
    CoordinateFan.areaSum faces = sumFin (fun index : Fin faces.length =>
      coordinateTriangleArea (faces[index.val]'index.isLt).first
        (faces[index.val]'index.isLt).second (faces[index.val]'index.isLt).third) := by
  induction faces with
  | nil => rfl
  | cons face rest ih =>
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
      exact congrArg (fun tail => coordinateTriangleArea face.first face.second face.third + tail) ih

/-- Concatenation keeps both original edge occurrence lists. -/
theorem edgeSum_append {n : Nat} (coordinates : Fin n → Canonical)
    (left right : List (Stokes.OrientedEdge n)) :
    edgeSum coordinates (left ++ right) = edgeSum coordinates left + edgeSum coordinates right := by
  induction left with
  | nil => change edgeSum coordinates right = 0 + edgeSum coordinates right; ring1
  | cons edge rest ih =>
      change edgeArea (coordinates edge.start) (coordinates edge.finish) + edgeSum coordinates (rest ++ right) = _
      rw [ih]
      change _ = (edgeArea (coordinates edge.start) (coordinates edge.finish) +
        edgeSum coordinates rest) + edgeSum coordinates right
      ring1

/-- An occurrence-preserving Stokes reordering preserves the rational edge sum. -/
theorem edgeSum_reordering {n : Nat} (coordinates : Fin n → Canonical) {left right}
    (reordering : Stokes.EdgeReordering left right) : edgeSum coordinates left = edgeSum coordinates right := by
  induction reordering with
  | nil => rfl
  | cons edge remaining ih =>
      exact congrArg (fun tail => edgeArea (coordinates edge.start) (coordinates edge.finish) + tail) ih
  | swap first second remaining =>
      change edgeArea (coordinates first.start) (coordinates first.finish) +
        (edgeArea (coordinates second.start) (coordinates second.finish) + edgeSum coordinates remaining) =
        edgeArea (coordinates second.start) (coordinates second.finish) +
          (edgeArea (coordinates first.start) (coordinates first.finish) + edgeSum coordinates remaining)
      ring1
  | trans left right ihLeft ihRight => exact ihLeft.trans ihRight

/-- Oppositely directed occurrences cancel in the original finite pairing. -/
theorem paired_zero {n : Nat} (coordinates : Fin n → Canonical)
    (edges : List (Stokes.OrientedEdge n)) :
    edgeSum coordinates (Stokes.pairedEdgeOccurrences edges) = 0 := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      change edgeArea (coordinates edge.start) (coordinates edge.finish) +
        (edgeArea (coordinates edge.finish) (coordinates edge.start) +
          edgeSum coordinates (Stokes.pairedEdgeOccurrences rest)) = 0
      rw [ih]
      dsimp only [edgeArea]
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- A finite list of equal-coordinate endpoint loops contributes zero. -/
theorem loops_zero {n : Nat} (coordinates : Fin n → Canonical)
    (edges : List (Stokes.OrientedEdge n))
    (loops : ∀ edge ∈ edges, coordinates edge.start = coordinates edge.finish) :
    edgeSum coordinates edges = 0 := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      have same := loops edge (List.Mem.head rest)
      have tail := ih (fun item member => loops item (List.Mem.tail edge member))
      change edgeArea (coordinates edge.start) (coordinates edge.finish) + edgeSum coordinates rest = 0
      rw [same, tail]
      dsimp only [edgeArea]
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The indexed face bank reads all three actual directed edge occurrences of every face in order. -/
theorem indexed_area_eq_edges {vertexCount faceCount : Nat} (coordinates : Fin vertexCount → Canonical)
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount) :
    sumFin (fun index => coordinateTriangleArea (coordinates (faces index).first)
      (coordinates (faces index).second) (coordinates (faces index).third)) =
      edgeSum coordinates (Stokes.triangleEdgeOccurrences faces) := by
  induction faceCount with
  | zero => rfl
  | succ count ih =>
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
      rw [show Stokes.triangleEdgeOccurrences faces = (faces 0).boundary ++
          Stokes.triangleEdgeOccurrences (fun index : Fin count => faces index.succ) by
        unfold Stokes.triangleEdgeOccurrences
        rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
        rfl]
      rw [edgeSum_append, ← ih]
      change coordinateTriangleArea (coordinates (faces 0).first) (coordinates (faces 0).second)
        (coordinates (faces 0).third) + _ =
        (edgeArea (coordinates (faces 0).first) (coordinates (faces 0).second) +
          (edgeArea (coordinates (faces 0).second) (coordinates (faces 0).third) +
            (edgeArea (coordinates (faces 0).third) (coordinates (faces 0).first) + 0))) + _
      rw [triangle_area]
      ring1

/-- Read the original face-list area through any indexed bank with exact per-occurrence corner readbacks.

The three equalities refer to each actual bounded list index. No identification of
face slots follows merely from equal coordinates.
-/
theorem areaSum_eq_edges {vertexCount : Nat} (faces : List CoordinateTriangle)
    (coordinates : Fin vertexCount → Canonical)
    (indexed : Fin faces.length → Stokes.OrientedTriangle vertexCount)
    (first : ∀ i, coordinates (indexed i).first = (faces[i.val]'i.isLt).first)
    (second : ∀ i, coordinates (indexed i).second = (faces[i.val]'i.isLt).second)
    (third : ∀ i, coordinates (indexed i).third = (faces[i.val]'i.isLt).third) :
    CoordinateFan.areaSum faces = edgeSum coordinates (Stokes.triangleEdgeOccurrences indexed) := by
  rw [areaSum_eq_sumFin]
  calc
    _ = sumFin (fun i => coordinateTriangleArea (coordinates (indexed i).first)
        (coordinates (indexed i).second) (coordinates (indexed i).third)) := by
      apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
      intro i
      rw [first i, second i, third i]
    _ = _ := indexed_area_eq_edges coordinates indexed

/-- Exhaustive occurrence reordering cancels reversed pairs and loops, retaining the ordered boundary.

The hypothesis accounts for every original indexed face edge with multiplicity;
geometry must supply this reordering and the boundary's intended interpretation.
-/
theorem areaSum_eq_boundary {vertexCount : Nat} (faces : List CoordinateTriangle)
    (coordinates : Fin vertexCount → Canonical)
    (indexed : Fin faces.length → Stokes.OrientedTriangle vertexCount)
    (first : ∀ i, coordinates (indexed i).first = (faces[i.val]'i.isLt).first)
    (second : ∀ i, coordinates (indexed i).second = (faces[i.val]'i.isLt).second)
    (third : ∀ i, coordinates (indexed i).third = (faces[i.val]'i.isLt).third)
    (boundary pairs loops : List (Stokes.OrientedEdge vertexCount))
    (incidence : Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences indexed)
      (boundary ++ Stokes.pairedEdgeOccurrences pairs ++ loops))
    (loopEndpoints : ∀ edge ∈ loops, coordinates edge.start = coordinates edge.finish) :
    CoordinateFan.areaSum faces = edgeSum coordinates boundary := by
  calc
    _ = edgeSum coordinates (Stokes.triangleEdgeOccurrences indexed) :=
      areaSum_eq_edges faces coordinates indexed first second third
    _ = edgeSum coordinates (boundary ++ Stokes.pairedEdgeOccurrences pairs ++ loops) :=
      edgeSum_reordering coordinates incidence
    _ = _ := by
      rw [edgeSum_append, edgeSum_append, paired_zero, loops_zero coordinates loops loopEndpoints]
      ring1

end Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary

end
