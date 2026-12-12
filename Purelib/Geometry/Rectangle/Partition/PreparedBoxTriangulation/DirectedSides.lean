module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision

import Purelib.Geometry.Rational.Box.Gaussian.Corners

-- The finite directed-side cases reduce the opaque IndexedQuadrilateral.faceCorner table.
import Purelib.Topology.Mesh.IndexedQuadrilaterals

/-! # Directed sides of the original two box triangles -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical re im)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian.Corners
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Mesh.IndexedQuadrilaterals

/-- Read an original oriented side from the ordered corners of the lower or upper rectangle triangle. -/
@[expose] public def directedSide (box : Box) (half : Fin 2) (side : Fin 3) : PreparedBoxBoundary.Edge :=
  (sideStart box (IndexedQuadrilateral.faceCorner half side),
    sideStart box (IndexedQuadrilateral.faceCorner half (cyclicSuccessor (by decide) side)))

/-- Both endpoints of any original directed triangle side belong to the same box. -/
public theorem directedSide_contains (box : Box) (half : Fin 2) (side : Fin 3) :
    box.Contains (directedSide box half side).1 ∧ box.Contains (directedSide box half side).2 :=
  ⟨sideStart_inside box _, sideStart_inside box _⟩

/-- The actual four corners of a proper rectangle have distinct coordinates. -/
private theorem corner_injective (box : Box) (proper : box.Proper) :
    Function.Injective (sideStart box) := by
  let read (point : Canonical) : Fin 4 :=
    if point.re = box.xLower then
      if point.im = box.yLower then 0 else 3
    else if point.im = box.yLower then 1 else 2
  have restored : ∀ corner, read (sideStart box corner) = corner := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => nomatch empty))))
    · change (if box.xLower = box.xLower then
        (if box.yLower = box.yLower then (0 : Fin 4) else 3)
        else if box.yLower = box.yLower then 1 else 2) = 0
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · change (if box.xUpper = box.xLower then
        (if box.yLower = box.yLower then (0 : Fin 4) else 3)
        else if box.yLower = box.yLower then 1 else 2) = 1
      rw [ite_eq_right (ne_of_gt proper.1), ite_eq_left rfl]
    · change (if box.xUpper = box.xLower then
        (if box.yUpper = box.yLower then (0 : Fin 4) else 3)
        else if box.yUpper = box.yLower then 1 else 2) = 2
      rw [ite_eq_right (ne_of_gt proper.1), ite_eq_right (ne_of_gt proper.2)]
    · change (if box.xLower = box.xLower then
        (if box.yUpper = box.yLower then (0 : Fin 4) else 3)
        else if box.yUpper = box.yLower then 1 else 2) = 3
      rw [ite_eq_left rfl, ite_eq_right (ne_of_gt proper.2)]
  intro first last same
  exact (restored first).symm.trans ((congrArg read same).trans (restored last))

/-- The directed sides of one proper rectangle distinguish the original triangle half and side. -/
public theorem directedSide_injective (box : Box) (proper : box.Proper)
    (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (same : directedSide box firstHalf firstSide = directedSide box lastHalf lastSide) :
    firstHalf = lastHalf ∧ firstSide = lastSide := by
  let code (half : Fin 2) (side : Fin 3) :=
    (IndexedQuadrilateral.faceCorner half side,
      IndexedQuadrilateral.faceCorner half (cyclicSuccessor (by decide) side))
  have unique : ∀ (first last : Fin 2) (left right : Fin 3), code first left = code last right →
      first = last ∧ left = right := by
    change ∀ (first last : Fin 2) (left right : Fin 3),
      (IndexedQuadrilateral.faceCorner first left,
          IndexedQuadrilateral.faceCorner first (cyclicSuccessor (by decide) left)) =
        (IndexedQuadrilateral.faceCorner last right,
          IndexedQuadrilateral.faceCorner last (cyclicSuccessor (by decide) right)) →
      first = last ∧ left = right
    decide +kernel
  have left := corner_injective box proper (congrArg Prod.fst same)
  have right := corner_injective box proper (congrArg Prod.snd same)
  exact unique firstHalf lastHalf firstSide lastSide (Prod.ext left right)

/-- Each directed side of a proper box has distinct start and finish coordinates. -/
public theorem directedSide_nonloop (box : Box) (proper : box.Proper) (half : Fin 2) (side : Fin 3) :
    (directedSide box half side).1 ≠ (directedSide box half side).2 := by
  have distinct : ∀ (half : Fin 2) (side : Fin 3), IndexedQuadrilateral.faceCorner half side ≠
      IndexedQuadrilateral.faceCorner half (cyclicSuccessor (by decide) side) := by decide +kernel
  exact fun same => distinct half side (corner_injective box proper same)

/-- Every original triangle side is a directed perimeter occurrence or one of the two original diagonals. -/
private theorem directedSide_cases (box : Box) (half : Fin 2) :
    ∀ side : Fin 3, directedSide box half side ∈ PreparedBoxBoundary.boundaryEdges 0 box ∨
      directedSide box half side = (lowerLeft box, upperRight box) ∨
      directedSide box half side = (upperRight box, lowerLeft box) := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) half
  · intro side
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) side
    · exact .inl (List.Mem.head _)
    · exact .inl (List.Mem.tail _ (List.Mem.head _))
    · exact .inr (.inr rfl)
  · intro side
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) side
    · exact .inr (.inl rfl)
    · exact .inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · exact .inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

/-- A perimeter side of an original box triangle has one of the four native perimeter positions. -/
public theorem directedSide_perimeter_positions (box : Box) (proper : box.Proper) :
    ∀ (half : Fin 2) (side : Fin 3), directedSide box half side ∈ PreparedBoxBoundary.boundaryEdges 0 box →
      (half = 0 ∧ (side = 0 ∨ side = 1)) ∨ (half = 1 ∧ (side = 1 ∨ side = 2)) := by
  let horizontal : box.yLower ≠ box.yUpper := ne_of_lt proper.2
  let vertical : box.xLower ≠ box.xUpper := ne_of_lt proper.1
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))
    · intro _
      exact .inl ⟨rfl, .inl rfl⟩
    · intro _
      exact .inl ⟨rfl, .inr rfl⟩
    · intro member
      rcases PreparedBoxBoundary.boundaryEdges_axis 0 box member with same | same
      · exact (horizontal same.symm).elim
      · exact (vertical same.symm).elim
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))
    · intro member
      rcases PreparedBoxBoundary.boundaryEdges_axis 0 box member with same | same
      · exact (horizontal same).elim
      · exact (vertical same).elim
    · intro _
      exact .inr ⟨rfl, .inl rfl⟩
    · intro _
      exact .inr ⟨rfl, .inr rfl⟩

/-- A proper box cannot have both its opposite diagonal corners in an interior-separated box. -/
private theorem diagonal_disjoint {first last : Box} (proper : first.Proper)
    (separated : first.InteriorSeparated last)
    (lower : last.Contains (lowerLeft first)) (upper : last.Contains (upperRight first)) : False := by
  rcases separated with before | after | below | above
  · exact proper.1.2 (before.trans lower.1)
  · exact proper.1.2 (upper.2.1.trans after)
  · exact proper.2.2 (below.trans lower.2.2.1)
  · exact proper.2.2 (upper.2.2.2.trans above)

/-- Two interior-separated boxes can meet across a triangle side only at their original perimeter.

If the first direction is a diagonal, the other box would contain both
opposite corners of the first box. The exact axis separation excludes it.
-/
public theorem directedSide_boundary_of_opposite {first last : Box} (proper : first.Proper)
    (separated : first.InteriorSeparated last) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (opposite : directedSide first firstHalf firstSide = (directedSide last lastHalf lastSide).swap) :
    directedSide first firstHalf firstSide ∈ PreparedBoxBoundary.boundaryEdges 0 first := by
  let inside (edge : PreparedBoxBoundary.Edge) := last.Contains edge.1 ∧ last.Contains edge.2
  have other := directedSide_contains last lastHalf lastSide
  have both : inside (directedSide first firstHalf firstSide) :=
    Eq.mpr (congrArg inside opposite) ⟨other.2, other.1⟩
  rcases directedSide_cases first firstHalf firstSide with perimeter | rising | falling
  · exact perimeter
  · have corners := Eq.mp (congrArg inside rising) both
    exact (diagonal_disjoint proper separated corners.1 corners.2).elim
  · have corners := Eq.mp (congrArg inside falling) both
    exact (diagonal_disjoint proper separated corners.2 corners.1).elim

/-- Proper interior-separated boxes cannot share a directed side of their original triangles.

Equal perimeter sides contradict the original directed rectangle-word law.
If either side is a diagonal, the other box would contain both opposite
corners of its owner, contradicting the exact axis separation.
-/
public theorem directedSide_disjoint {first last : Box} (firstProper : first.Proper) (lastProper : last.Proper)
    (separated : first.InteriorSeparated last)
    (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (same : directedSide first firstHalf firstSide = directedSide last lastHalf lastSide) : False := by
  let inside (box : Box) (edge : PreparedBoxBoundary.Edge) := box.Contains edge.1 ∧ box.Contains edge.2
  have leftIn : inside last (directedSide first firstHalf firstSide) :=
    Eq.mpr (congrArg (inside last) same) (directedSide_contains last lastHalf lastSide)
  have rightIn : inside first (directedSide last lastHalf lastSide) :=
    Eq.mp (congrArg (inside first) same) (directedSide_contains first firstHalf firstSide)
  rcases directedSide_cases first firstHalf firstSide with boundary | rising | falling
  · rcases directedSide_cases last lastHalf lastSide with boundaryRight | risingRight | fallingRight
    · exact GridSide.boundaryEdges_disjoint 0 0 firstProper lastProper separated boundary (same.symm ▸ boundaryRight)
    · have corners := Eq.mp (congrArg (inside first) risingRight) rightIn
      exact diagonal_disjoint lastProper (Box.interiorSeparated_symm separated) corners.1 corners.2
    · have corners := Eq.mp (congrArg (inside first) fallingRight) rightIn
      exact diagonal_disjoint lastProper (Box.interiorSeparated_symm separated) corners.2 corners.1
  · have corners := Eq.mp (congrArg (inside last) rising) leftIn
    exact diagonal_disjoint firstProper separated corners.1 corners.2
  · have corners := Eq.mp (congrArg (inside last) falling) leftIn
    exact diagonal_disjoint firstProper separated corners.2 corners.1

end Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
