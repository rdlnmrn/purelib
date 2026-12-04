module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.CellArea

import Purelib.Geometry.Triangles.BoxRefinement.LineReadback
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Area of the original retained box cuts

The indexed list is filtered from the actual ordered four-line leaves. Its
indices remain those of the original list, including repeated and degenerate
faces; exterior leaves contribute zero to the clipped reading.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.List
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Whether all three vertices belong to the original closed box. -/
abbrev VertexwiseContained (box : Box) (face : CoordinateTriangle) : Prop :=
  box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third

/-- The contained occurrences of the actual four-cut leaves, with their original indices.

Filtering the indexed original list preserves order, duplicates and zero-area
faces. An occurrence that is both contained and exterior is retained.
-/
@[expose] def retainedOccurrences (box : Box) (original : CoordinateTriangle) :
    List (CoordinateTriangle × Nat) :=
  ((boxLineSequence box original).leaves.zipIdx).filter
    (fun entry => decide (VertexwiseContained box entry.1))

/-- The selected original faces, in their actual occurrence order. -/
@[expose] def retainedFaces (box : Box) (original : CoordinateTriangle) : List CoordinateTriangle :=
  (retainedOccurrences box original).map Prod.fst

/-- A noncontained actual leaf misses the strict box and has zero clipped area. -/
theorem originalLeaf_exterior_zero (box : Box) (proper : box.Proper) (original face : CoordinateTriangle)
    (member : face ∈ (boxLineSequence box original).leaves)
    (outside : ¬ VertexwiseContained box face) :
    BoxExterior box face ∧ cellArea box face = 0 := by
  cases (boxLineSequence box original).classify_box box proper face member with
  | inl contained => exact (outside contained).elim
  | inr exterior =>
      exact ⟨exterior, cellArea_zero_of_disjoint box face exterior⟩

private theorem filtered_area (box : Box) (faces : List CoordinateTriangle)
    (classified : ∀ face ∈ faces, VertexwiseContained box face ∨ BoxExterior box face)
    (start : Nat) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) faces) =
      CoordinateFan.areaSum (((faces.zipIdx start).filter
        (fun entry => decide (VertexwiseContained box entry.1))).map Prod.fst) := by
  induction faces generalizing start with
  | nil => rfl
  | cons face rest ih =>
      have tail := ih (fun item member => classified item (List.Mem.tail face member)) (start + 1)
      have split := continueCuts_area_append (boxCuts box) [face] rest
      change CoordinateFan.areaSum (continueCuts (boxCuts box) (face :: rest)) =
        cellArea box face + CoordinateFan.areaSum (continueCuts (boxCuts box) rest) at split
      by_cases contained : VertexwiseContained box face
      · have area := cellArea_of_triangle_contained box face contained.1 contained.2.1 contained.2.2
        change CoordinateFan.areaSum (continueCuts (boxCuts box) (face :: rest)) =
          CoordinateFan.areaSum ((match decide (VertexwiseContained box face) with
            | true => (face, start) :: (rest.zipIdx (start + 1)).filter
                (fun entry => decide (VertexwiseContained box entry.1))
            | false => (rest.zipIdx (start + 1)).filter
                (fun entry => decide (VertexwiseContained box entry.1))).map Prod.fst)
        rw [decide_eq_true contained]
        change CoordinateFan.areaSum (continueCuts (boxCuts box) (face :: rest)) =
          _ + CoordinateFan.areaSum (((rest.zipIdx (start + 1)).filter
            (fun entry => decide (VertexwiseContained box entry.1))).map Prod.fst)
        rw [split, area, tail]
      · have exterior : BoxExterior box face := by
          cases classified face (List.Mem.head rest) with
          | inl inside => exact (contained inside).elim
          | inr outside => exact outside
        have zero := cellArea_zero_of_disjoint box face exterior
        change CoordinateFan.areaSum (continueCuts (boxCuts box) (face :: rest)) =
          CoordinateFan.areaSum ((match decide (VertexwiseContained box face) with
            | true => (face, start) :: (rest.zipIdx (start + 1)).filter
                (fun entry => decide (VertexwiseContained box entry.1))
            | false => (rest.zipIdx (start + 1)).filter
                (fun entry => decide (VertexwiseContained box entry.1))).map Prod.fst)
        rw [decide_eq_false contained]
        rw [split, zero, tail]
        exact Purelib.Data.Rat.Fraction.Field.zero_add _

/-- The original clipped area is the ordered signed-area fold of its retained leaves.

The refinement and all classifications come from the same four original box
line cuts. This equality alone does not identify the sum with the box area.
-/
theorem cellArea_eq_retainedFaces (box : Box) (proper : box.Proper) (original : CoordinateTriangle) :
    cellArea box original = CoordinateFan.areaSum (retainedFaces box original) := by
  let work := boxLineSequence box original
  have refinement := work.refine [] [] .original
  have preservation := cellArea_refinement box refinement
  rw [List.nil_append, List.append_nil] at preservation
  have reduction := filtered_area box work.leaves
    (fun face member => work.classify_box box proper face member) 0
  exact preservation.symm.trans reduction

/-- Select contained face occurrences from an original ordered leaf bank. -/
@[expose] def containedOccurrences (box : Box) (leaves : List CoordinateTriangle) : List (CoordinateTriangle × Nat) :=
  leaves.zipIdx.filter (fun entry => decide (VertexwiseContained box entry.1))

/-- Removing the occurrence labels reads the same selection on the original face list. -/
theorem containedOccurrences_faces (box : Box) (faces : List CoordinateTriangle) (start : Nat) :
    ((faces.zipIdx start).filter (fun entry => decide (VertexwiseContained box entry.1))).map Prod.fst =
      faces.filter (fun face => decide (VertexwiseContained box face)) := by
  induction faces generalizing start with
  | nil => rfl
  | cons head tail ih =>
      let keep := fun face : CoordinateTriangle => decide (VertexwiseContained box face)
      change (((head, start) :: tail.zipIdx (start + 1)).filter
        (fun entry => keep entry.1)).map Prod.fst = (head :: tail).filter keep
      rw [Filter.filter_cons, Filter.filter_cons]
      cases decision : keep head with
      | false =>
          change (((tail.zipIdx (start + 1)).filter (fun entry => keep entry.1)).map Prod.fst) =
            tail.filter keep
          exact ih (start + 1)
      | true =>
          change head :: ((tail.zipIdx (start + 1)).filter (fun entry => keep entry.1)).map Prod.fst =
            head :: tail.filter keep
          exact congrArg (List.cons head) (ih (start + 1))

/-- The actual global selected cut leaves give the exact sum of the independently clipped source areas.

The ordered global sequence uses the original source occurrence list.
Its selected leaves keep the original global labels, while the right
side retains the independent source indices and exact signed cell areas.
-/
theorem cellArea_sum_eq_containedOccurrences {count : Nat} (box : Box) (proper : box.Proper)
    (faces : Fin count → CoordinateTriangle) :
    let work := LineSequence.build (boxLines box) (List.ofFn faces)
    sumFin (fun i : Fin count => cellArea box (faces i)) =
      CoordinateFan.areaSum ((containedOccurrences box work.leaves).map Prod.fst) := by
  dsimp only
  unfold containedOccurrences
  rw [containedOccurrences_faces, LineSequence.build_leaves_flatMap]
  induction count with
  | zero =>
      rw [List.ofFn_zero]
      rfl
  | succ count ih =>
      rw [OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, Filter.filter_append, areaSum_append, sumFin_succ]
      rw [cellArea_eq_retainedFaces box proper (faces 0), ih]
      unfold retainedFaces retainedOccurrences
      rw [containedOccurrences_faces, boxLineSequence_eq]

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
