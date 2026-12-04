module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary

/-! # Support of exposed original seam occurrences

An unselected original leaf has an outward box-side half-plane. Its shared
seam endpoints also belong to the selected leaf and hence lie on that side.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

private theorem line_member (box : Box) (side : Fin 4) :
    (Corners.sideStart box side, Corners.sideFinish box side) ∈ boxLines box := by
  rw [boxLines_eq]
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

/-- A leaf of the original box-line sequence outside vertexwise selection is in an outward half-plane. -/
theorem outward_of_not_contained {box : Box} {faces : List CoordinateTriangle}
    (proper : box.Proper) (work : LineSequence (boxLines box) faces)
    (face : CoordinateTriangle) (member : face ∈ work.leaves)
    (unselected : ¬ VertexwiseContained box face) :
    ∃ boundary : Fin 4,
      sideDistance box boundary face.first ≤ 0 ∧ sideDistance box boundary face.second ≤ 0 ∧
        sideDistance box boundary face.third ≤ 0 := by
  have classify (side : Fin 4) : SideInside box side face ∨
      (sideDistance box side face.first ≤ 0 ∧ sideDistance box side face.second ≤ 0 ∧
        sideDistance box side face.third ≤ 0) := by
    obtain ⟨sign, half⟩ := work.all_halves _ (line_member box side) face member
    have distances := side_half_distances box proper side face sign half
    cases sign with
    | false => exact Or.inr distances
    | true => exact Or.inl distances
  rcases classify 0 with bottom | outside
  · rcases classify 1 with right | outside
    · rcases classify 2 with top | outside
      · rcases classify 3 with left | outside
        · exact (unselected (sides_inside_box box face bottom right top left)).elim
        · exact ⟨3, outside⟩
      · exact ⟨2, outside⟩
    · exact ⟨1, outside⟩
  · exact ⟨0, outside⟩

/-- Both endpoints of an unselected indexed leaf side are in one outward box half-plane. -/
theorem side_outward_of_not_contained {box : Box} {faces : List CoordinateTriangle}
    (proper : box.Proper) (work : LineSequence (boxLines box) faces) (side : IndexedSide work.leaves)
    (unselected : ¬ VertexwiseContained box (work.leaves.get side.val.source)) :
    ∃ boundary : Fin 4,
      sideDistance box boundary (sourceCoordinates work.leaves side.val).1 ≤ 0 ∧
      sideDistance box boundary (sourceCoordinates work.leaves side.val).2 ≤ 0 := by
  obtain ⟨boundary, bounds⟩ := outward_of_not_contained proper work _
    (List.getElem_mem side.val.source.isLt) unselected
  refine ⟨boundary, ?_⟩
  rw [side.coordinates]
  revert bounds
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first
  · intro bounds; exact ⟨bounds.1, bounds.2.1⟩
  · intro bounds; exact ⟨bounds.2.1, bounds.2.2⟩
  · intro bounds; exact ⟨bounds.2.2, bounds.1⟩

/-- An unselected original side has both endpoints in one outward box half-plane.

The half-plane is obtained from its own leaf, without assuming that the
side is a cut seam or that the face is nondegenerate.
-/
theorem FilteredIncidence.unselectedSide_outward {box : Box} {original : CoordinateTriangle}
    (proper : box.Proper) (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (unselected : selectedSide work.selected.val side = false) :
    ∃ boundary : Fin 4,
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 ≤ 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 ≤ 0 := by
  apply side_outward_of_not_contained proper (boxLineSequence box original) side
  intro contained
  have selected := (work.selectedIndex_contained side.val.source).mpr contained
  change selectedIndex work.selected.val side.val.source.val = false at unselected
  rw [unselected] at selected
  cases selected

/-- Opposite-leaf outward bounds and supplied inward endpoint bounds give same-side support.

The original occurrence and its opposite seam are retained. The supplied
inward bounds must cover every original box side for these same endpoints.
-/
theorem FilteredIncidence.exposedSide_same_support_of_nonnegative {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides)
    (inward : ∀ boundary : Fin 4,
      0 ≤ sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 ∧
      0 ≤ sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2) :
    ∃ boundary : Fin 4,
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0 := by
  obtain ⟨_, seam, _, forward | reverse⟩ := work.exposedSide_selected side member
  · obtain ⟨same, unselected⟩ := forward
    obtain ⟨boundary, outside⟩ := work.unselectedSide_outward proper seam.reverseSide unselected
    have reversal := seam.reverseSide_coordinates
    rw [reversal] at outside
    have inside := inward boundary
    rw [same] at inside ⊢
    exact ⟨boundary, Basic.le_antisymm _ 0 outside.2 inside.1,
      Basic.le_antisymm _ 0 outside.1 inside.2⟩
  · obtain ⟨same, unselected⟩ := reverse
    obtain ⟨boundary, outside⟩ := work.unselectedSide_outward proper seam.forwardSide unselected
    have inside := inward boundary
    rw [same, seam.reverseSide_coordinates] at inside ⊢
    exact ⟨boundary, Basic.le_antisymm _ 0 outside.2 inside.1,
      Basic.le_antisymm _ 0 outside.1 inside.2⟩

/-- Both endpoints of an exposed original occurrence lie on one box side.

The selected occurrence supplies its original endpoints inside the box; the
opposite unselected leaf supplies a common outward half-plane. The conclusion
retains the occurrence and uses the same original box side for both endpoints.
-/
theorem FilteredIncidence.exposedSide_same_support {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides) :
    ∃ boundary : Fin 4,
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0 := by
  have inside := work.exposedSide_endpoints_inside side member
  apply work.exposedSide_same_support_of_nonnegative proper side member
  intro boundary
  exact ⟨sideDistance_nonnegative box boundary _ inside.1,
    sideDistance_nonnegative box boundary _ inside.2⟩

/-- A one-selected indexed seam in a box-line sequence lies on the target box boundary.

Containment and outward separation are applied to the two actual leaves of
the reversed pair after transport. The forward endpoint order is retained
regardless of which indexed leaf was selected.
-/
theorem one_selected_seam_support {box : Box} {faces : List CoordinateTriangle}
    (proper : box.Proper) (work : LineSequence (boxLines box) faces) (seam : IndexedSeamPair work.leaves)
    (one : (VertexwiseContained box (work.leaves.get seam.forwardSide.val.source) ∧
        ¬ VertexwiseContained box (work.leaves.get seam.reverseSide.val.source)) ∨
      (VertexwiseContained box (work.leaves.get seam.reverseSide.val.source) ∧
        ¬ VertexwiseContained box (work.leaves.get seam.forwardSide.val.source))) :
    ∃ boundary : Fin 4,
      sideDistance box boundary (sourceCoordinates work.leaves seam.forwardSide.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates work.leaves seam.forwardSide.val).2 = 0 := by
  have endpoints (side : IndexedSide work.leaves)
      (contained : VertexwiseContained box (work.leaves.get side.val.source)) :
      box.Contains (sourceCoordinates work.leaves side.val).1 ∧
        box.Contains (sourceCoordinates work.leaves side.val).2 := by
    rw [side.coordinates]
    revert contained
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first
    · exact fun h => ⟨h.1, h.2.1⟩
    · exact fun h => ⟨h.2.1, h.2.2⟩
    · exact fun h => ⟨h.2.2, h.1⟩
  rcases one with ⟨forward, reverse⟩ | ⟨reverse, forward⟩
  · have inside := endpoints seam.forwardSide forward
    obtain ⟨boundary, outside⟩ := side_outward_of_not_contained proper work seam.reverseSide reverse
    rw [seam.reverseSide_coordinates] at outside
    exact ⟨boundary, Basic.le_antisymm _ 0 outside.2 (sideDistance_nonnegative _ _ _ inside.1),
      Basic.le_antisymm _ 0 outside.1 (sideDistance_nonnegative _ _ _ inside.2)⟩
  · have inside := endpoints seam.reverseSide reverse
    obtain ⟨boundary, outside⟩ := side_outward_of_not_contained proper work seam.forwardSide forward
    rw [seam.reverseSide_coordinates] at inside
    exact ⟨boundary, Basic.le_antisymm _ 0 outside.1 (sideDistance_nonnegative _ _ _ inside.2),
      Basic.le_antisymm _ 0 outside.2 (sideDistance_nonnegative _ _ _ inside.1)⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
