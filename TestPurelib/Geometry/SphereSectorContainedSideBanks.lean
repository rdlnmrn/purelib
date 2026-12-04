module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideBanks

/-! Ordinary-import checks for the constructed original-occurrence side banks. -/

namespace TestPurelib.Geometry.SphereSectorContainedSideBanks

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- A positive triangle whose boundary contains two sides of the unit box. -/
private abbrev triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The same triangle with reversed orientation and its own original indices. -/
private abbrev reversed : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩

private theorem corners : ∀ i : Fin 4, FaceContains triangle (Chain.point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun c => Fin.cases ?_ (fun empty => Fin.elim0 empty) c) b) a) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 1 / 2, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩

private theorem reversedCorners : ∀ i : Fin 4, FaceContains reversed (Chain.point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun c => Fin.cases ?_ (fun empty => Fin.elim0 empty) c) b) a) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 1 / 2, 0, by decide, by decide, by decide, by decide, by decide⟩

/-- Actual positive-orientation banks retain the original combined occurrence list. -/
example : let work := filteredIncidence Box.unit triangle
    let banks := work.containedBoundaryBanks ⟨by decide, by decide⟩ corners (by decide)
    List.Perm (work.boundarySides ++ work.exposedSides)
      (banks.bottom ++ banks.right ++ banks.top ++ banks.left) :=
  ((filteredIncidence Box.unit triangle).containedBoundaryBanks
    ⟨by decide, by decide⟩ corners (by decide)).partition

/-- Reversal constructs banks over the reversed triangle's own original indices. -/
example : let work := filteredIncidence Box.unit reversed
    let banks := work.containedBoundaryBanks ⟨by decide, by decide⟩ reversedCorners (by decide)
    List.Perm (work.boundarySides ++ work.exposedSides)
      (banks.bottom ++ banks.right ++ banks.top ++ banks.left) :=
  ((filteredIncidence Box.unit reversed).containedBoundaryBanks
    ⟨by decide, by decide⟩ reversedCorners (by decide)).partition

/-- A positive triangle's constructed bottom bank has its certified original endpoints. -/
example : let work := filteredIncidence Box.unit triangle
    let banks := work.containedBoundaryBanks ⟨by decide, by decide⟩ corners (by decide)
    ∀ e ∈ banks.bottom.map (edge cornerIndex),
      (boundaryCoordinates Box.unit triangle e.start).im = Box.unit.yLower ∧
      (boundaryCoordinates Box.unit triangle e.finish).im = Box.unit.yLower :=
  ((filteredIncidence Box.unit triangle).containedBoundaryBanks
    ⟨by decide, by decide⟩ corners (by decide)).bottom_on

/-- Each positive bank is read from the corresponding filtered original positions. -/
example : let work := filteredIncidence Box.unit triangle
    (work.containedBoundaryBanks ⟨by decide, by decide⟩ corners (by decide)).bottom =
      work.combinedBank 0 :=
  ((filteredIncidence Box.unit triangle).containedBoundaryBanks_readback
    ⟨by decide, by decide⟩ corners (by decide)).1

/-- A tied corner loop is assigned to the first of its supporting sides. -/
private theorem tiedSide (item : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (coordinates : sourceCoordinates (boxLineSequence Box.unit triangle).leaves item.val =
      (Corners.sideStart Box.unit 2, Corners.sideStart Box.unit 2)) :
    supportingSide item = 1 := by
  apply supportingSide_first item 1
  · change sideDistance Box.unit 1 (sourceCoordinates _ item.val).1 = 0 ∧
      sideDistance Box.unit 1 (sourceCoordinates _ item.val).2 = 0
    rw [coordinates]
    rw [sideDistance_right]
    exact ⟨by decide, by decide⟩
  · intro candidate earlier
    revert earlier
    refine Fin.cases ?_ (fun s => ?_) candidate
    · intro earlier supported
      change sideDistance Box.unit 0 (sourceCoordinates _ item.val).1 = 0 ∧ _ at supported
      rw [coordinates] at supported
      rw [sideDistance_bottom] at supported
      exact (by decide : (Corners.sideStart Box.unit 2).im - Box.unit.yLower ≠ 0) supported.1
    · intro earlier
      change s.val + 1 < 1 at earlier
      exact False.elim ((Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le s.val))) earlier)

/-- A collapsed occurrence at the upper-right corner enters the right bank once by position. -/
example (index : Fin (filteredIncidence Box.unit triangle).combinedSides.length)
    (coordinates : sourceCoordinates (boxLineSequence Box.unit triangle).leaves
      ((filteredIncidence Box.unit triangle).combinedAt index).val =
      (Corners.sideStart Box.unit 2, Corners.sideStart Box.unit 2)) :
    index ∈ (filteredIncidence Box.unit triangle).combinedPositions 1 :=
  ((filteredIncidence Box.unit triangle).mem_combinedPositions 1 index).mpr
    (tiedSide _ coordinates)

/-- The top right corner is a tie on the original diagonal. -/
example : (Corners.sideStart Box.unit 2).re + (Corners.sideStart Box.unit 2).im = 2 ∧
    triangle.second.re + triangle.second.im = 2 ∧ triangle.third.re + triangle.third.im = 2 :=
  ⟨by decide, by decide, by decide⟩

end TestPurelib.Geometry.SphereSectorContainedSideBanks
