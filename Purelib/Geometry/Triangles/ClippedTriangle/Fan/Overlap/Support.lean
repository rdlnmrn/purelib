module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap
public import Purelib.Geometry.Triangles.Containment
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Provenance
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Bounds
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Triangles.SignedArea

/-! # Geometric support of actual indexed nonzero clip weights -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlaps

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List.Membership (mem_append)
open Purelib.Data.Vector (DependentMatrix)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle (toPoint)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A nonzero ordered area sum retains an occurrence with nonzero signed area. -/
private theorem areaSum_ne_zero_piece (pieces : List CoordinateTriangle)
    (nonzero : CoordinateFan.areaSum pieces ≠ 0) :
    ∃ piece ∈ pieces, coordinateTriangleArea piece.first piece.second piece.third ≠ 0 := by
  induction pieces with
  | nil => exact (nonzero rfl).elim
  | cons piece rest ih =>
      by_cases zero : coordinateTriangleArea piece.first piece.second piece.third = 0
      · have restNonzero : CoordinateFan.areaSum rest ≠ 0 := by
          intro restZero
          apply nonzero
          change coordinateTriangleArea piece.first piece.second piece.third + CoordinateFan.areaSum rest = 0
          rw [zero, Purelib.Data.Rat.Fraction.Field.zero_add, restZero]
        obtain ⟨other, member, nonzero⟩ := ih restNonzero
        exact ⟨other, List.mem_cons_of_mem piece member, nonzero⟩
      · exact ⟨piece, List.mem_cons_self, zero⟩

/-- A saved clip occurrence comes from one original occurrence in the input list. -/
private theorem continueCuts_source_mem (box : Box) (originals : List CoordinateTriangle)
    (piece : CoordinateTriangle) (member : piece ∈ continueCuts (boxCuts box) originals) :
    ∃ original ∈ originals, piece ∈ continueCuts (boxCuts box) [original] := by
  induction originals with
  | nil =>
      rw [continueCuts_nil] at member
      exact (List.not_mem_nil member).elim
  | cons original rest ih =>
      change piece ∈ continueCuts (boxCuts box) ([original] ++ rest) at member
      rw [continueCuts_append] at member
      rcases mem_append.mp member with current | later
      · exact ⟨original, List.mem_cons_self, current⟩
      · obtain ⟨source, input, output⟩ := ih later
        exact ⟨source, List.mem_cons_of_mem original input, output⟩

/-- A nonzero original overlap has an actual saved nonzero piece meeting its original source and target.

The selected piece belongs to the original stored matrix entry. Its first
vertex lies in the original closed target box and has barycentric weights
in the same original source face.
-/
theorem weight_support {Source Target : Type} {sources : List Source} {targets : List Target}
    {sourceFaces : Source → List CoordinateTriangle} {targetBox : Target → Box}
    (overlaps : Overlaps sources targets sourceFaces targetBox)
    (i : Fin sources.length) (j : Fin targets.length) (nonzero : overlaps.weight i j ≠ 0) :
    let entry := DependentMatrix.get overlaps i j
    let box := targetBox (targets[j.val]'j.isLt)
    ∃ original ∈ sourceFaces (sources[i.val]'i.isLt), ∃ piece ∈ entry.1.val,
      coordinateTriangleArea piece.first piece.second piece.third ≠ 0 ∧
      box.Contains piece.first ∧ LiesOnTriangle (toPoint piece.first)
        (toPoint original.first) (toPoint original.second) (toPoint original.third) := by
  let entry := DependentMatrix.get overlaps i j
  let box := targetBox (targets[j.val]'j.isLt)
  let originals := sourceFaces (sources[i.val]'i.isLt)
  have nonzeroArea : CoordinateFan.areaSum entry.1.val ≠ 0 := by
    intro zero
    exact nonzero ((overlaps.weight_original i j).trans
      ((congrArg CoordinateFan.areaSum entry.1.property).symm.trans zero))
  obtain ⟨piece, retained, pieceNonzero⟩ := areaSum_ne_zero_piece entry.1.val nonzeroArea
  have member : piece ∈ continueCuts (boxCuts box) originals :=
    Eq.mp (congrArg (fun pieces => piece ∈ pieces) entry.1.property) retained
  obtain ⟨original, input, output⟩ := continueCuts_source_mem box originals piece member
  exact ⟨original, input, piece, retained, pieceNonzero,
    (boxCuts_vertices_contained box original piece output).1,
    (continueCuts_original_corners (boxCuts box) original piece output).1⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlaps
