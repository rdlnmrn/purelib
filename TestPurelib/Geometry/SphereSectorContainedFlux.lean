module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedFlux

/-! Ordinary-import checks for contained original-boundary endpoints. -/

namespace TestPurelib.Geometry.SphereSectorContainedFlux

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

/-- Both endpoints of every selected original boundary occurrence reach the unit-box boundary. -/
example (item : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (member : item ∈ (filteredIncidence Box.unit triangle).boundarySides) :
    let ends := sourceCoordinates (boxLineSequence Box.unit triangle).leaves item.val
    (Box.unit.Contains ends.1 ∧ ¬ Box.unit.StrictContains ends.1) ∧
      (Box.unit.Contains ends.2 ∧ ¬ Box.unit.StrictContains ends.2) :=
  (filteredIncidence Box.unit triangle).contained_boundary_endpoints
    ⟨by decide, by decide⟩ corners (by decide) item member

/-- The reversed triangle retains its own indexed boundary endpoints on the box boundary. -/
example (item : IndexedSide (boxLineSequence Box.unit reversed).leaves)
    (member : item ∈ (filteredIncidence Box.unit reversed).boundarySides) :
    let ends := sourceCoordinates (boxLineSequence Box.unit reversed).leaves item.val
    (Box.unit.Contains ends.1 ∧ ¬ Box.unit.StrictContains ends.1) ∧
      (Box.unit.Contains ends.2 ∧ ¬ Box.unit.StrictContains ends.2) :=
  (filteredIncidence Box.unit reversed).contained_boundary_endpoints
    ⟨by decide, by decide⟩ reversedCorners (by decide) item member


/-- Each positive-orientation original occurrence has one common unit-box side. -/
example (item : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (member : item ∈ (filteredIncidence Box.unit triangle).boundarySides) :
    ∃ boundary : Fin 4, sideSupport item boundary :=
  (filteredIncidence Box.unit triangle).contained_boundary_same_support
    ⟨by decide, by decide⟩ corners (by decide) item member

/-- The same common-side conclusion holds for the reversed original occurrence. -/
example (item : IndexedSide (boxLineSequence Box.unit reversed).leaves)
    (member : item ∈ (filteredIncidence Box.unit reversed).boundarySides) :
    ∃ boundary : Fin 4, sideSupport item boundary :=
  (filteredIncidence Box.unit reversed).contained_boundary_same_support
    ⟨by decide, by decide⟩ reversedCorners (by decide) item member

/-- A tied corner loop is assigned to the first of its supporting sides. -/
example (item : IndexedSide (boxLineSequence Box.unit triangle).leaves)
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

/-- The top right corner is a tie on the original diagonal. -/
example : (Corners.sideStart Box.unit 2).re + (Corners.sideStart Box.unit 2).im = 2 ∧
    triangle.second.re + triangle.second.im = 2 ∧ triangle.third.re + triangle.third.im = 2 :=
  ⟨by decide, by decide, by decide⟩

end TestPurelib.Geometry.SphereSectorContainedFlux
