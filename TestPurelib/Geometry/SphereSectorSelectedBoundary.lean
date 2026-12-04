module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary

/-! Ordinary-import checks of the original selected boundary occurrence fold. -/

namespace TestPurelib.Geometry.SphereSectorSelectedBoundary

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- A triangle cut by the unit box, retaining the actual original cut work. -/
private abbrev triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

/-- Every selected original occurrence in the unit-box example appears at most once. -/
example (work : FilteredIncidence Box.unit triangle) : work.faceSides.Nodup :=
  work.faceSides_nodup

/-- Original indexed sides enter the retained bank exactly when selected. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves) :
    let work := filteredIncidence Box.unit triangle
    side ∈ work.faceSides ↔ selectedSide work.selected.val side = true :=
  (filteredIncidence Box.unit triangle).mem_faceSides side

/-- The selected boundary bank retains original boundary membership and selection. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves) :
    let work := filteredIncidence Box.unit triangle
    side ∈ work.boundarySides ↔
      side ∈ boundaryBank work.incidence ∧ selectedSide work.selected.val side = true :=
  (filteredIncidence Box.unit triangle).mem_boundarySides side

/-- An exposed original occurrence retains its seam, opposite selection and box endpoints. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (member : side ∈ (filteredIncidence Box.unit triangle).exposedSides) :
    let work := filteredIncidence Box.unit triangle
    (selectedSide work.selected.val side = true ∧
      ∃ seam ∈ work.indexed.val.1,
        (side = seam.forwardSide ∧ selectedSide work.selected.val seam.reverseSide = false) ∨
        (side = seam.reverseSide ∧ selectedSide work.selected.val seam.forwardSide = false)) ∧
    Box.unit.Contains (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).1 ∧
    Box.unit.Contains (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).2 :=
  ⟨(filteredIncidence Box.unit triangle).exposedSide_selected side member,
    (filteredIncidence Box.unit triangle).exposedSide_endpoints_inside side member⟩

/-- The actual selected side fold retains boundary and exposed seam occurrences. -/
example :
    let work := filteredIncidence Box.unit triangle
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit triangle).leaves))
      (work.faceSides.map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit triangle).leaves))
      ((work.boundarySides ++ work.exposedSides).map (edge cornerIndex)) :=
  (filteredIncidence Box.unit triangle).faceSides_area

/-- The actual clipped triangle area uses its original retained boundary and exposed seams. -/
example :
    let work := filteredIncidence Box.unit triangle
    cellArea Box.unit triangle =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit triangle).leaves))
        ((work.boundarySides ++ work.exposedSides).map (edge cornerIndex)) :=
  (filteredIncidence Box.unit triangle).cellArea_eq_boundary ⟨by decide, by decide⟩

/-- One selected forward side retains its original direction. -/
example {faces : List CoordinateTriangle} (selected : List (CoordinateTriangle × Nat))
    (seam : IndexedSeamPair faces) (status : seamDisposition selected seam = .forwardOnly) :
    exposedSeamSides selected seam = [seam.forwardSide] := by
  rw [exposedSeamSides, status]

/-- One selected reverse side retains its original direction. -/
example {faces : List CoordinateTriangle} (selected : List (CoordinateTriangle × Nat))
    (seam : IndexedSeamPair faces) (status : seamDisposition selected seam = .reverseOnly) :
    exposedSeamSides selected seam = [seam.reverseSide] := by
  rw [exposedSeamSides, status]

/-- A both-selected seam cancels at the original corner labels. -/
example {faces : List CoordinateTriangle} (selected : List (CoordinateTriangle × Nat))
    (seam : IndexedSeamPair faces) (status : seamDisposition selected seam = .both) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((selectedSeamSides selected seam).map (edge cornerIndex)) = 0 :=
  selectedSeamSides_both_zero selected seam status

/-- An original loop contributes zero at the original corner labels. -/
example {faces : List CoordinateTriangle} (loop : IndexedLoop faces) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      [edge cornerIndex loop.side] = 0 := selectedLoop_zero loop

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves LineSequence.originalIncidenceWork

private abbrev originalWork := (boxLineSequence Box.unit triangle).originalIncidenceWork

private theorem seam2Bound : 2 < originalWork.indexedSeams.1.length := by
  have count := unitBox_skewTriangle_seamCount
  change originalWork.indexedSeams.1.length = 6 at count
  rw [count]
  decide

private theorem seam3Bound : 3 < originalWork.indexedSeams.1.length := by
  have count := unitBox_skewTriangle_seamCount
  change originalWork.indexedSeams.1.length = 6 at count
  rw [count]
  decide

private def seam2 := originalWork.indexedSeams.1[2]'seam2Bound
private def seam3 := originalWork.indexedSeams.1[3]'seam3Bound
private def loop0 := originalWork.indexedSeams.2[0]'unitBox_skewTriangle_loopBound

private theorem seam2Positions :
    (seam2.forwardSide.val.source.val, seam2.forwardSide.val.first.val,
      seam2.reverseSide.val.source.val, seam2.reverseSide.val.first.val) = (3, 1, 2, 2) := by
  have reading := unitBox_skewTriangle_seam2
  change (originalWork.indexedSeams.1[2]?).map _ = _ at reading
  rw [List.getElem?_eq_getElem seam2Bound] at reading
  exact Option.some.inj reading

private theorem seam3Positions :
    (seam3.forwardSide.val.source.val, seam3.forwardSide.val.first.val,
      seam3.reverseSide.val.source.val, seam3.reverseSide.val.first.val) = (6, 1, 2, 0) := by
  have reading := unitBox_skewTriangle_seam3
  change (originalWork.indexedSeams.1[3]?).map _ = _ at reading
  rw [List.getElem?_eq_getElem seam3Bound] at reading
  exact Option.some.inj reading

private theorem loop0Position : (loop0.side.val.source.val, loop0.side.val.first.val) = (2, 1) := by
  have reading := unitBox_skewTriangle_loop0
  change (originalWork.indexedSeams.2[0]?).map _ = _ at reading
  rw [List.getElem?_eq_getElem unitBox_skewTriangle_loopBound] at reading
  exact Option.some.inj reading

private theorem selected2 : selectedIndex (filteredIncidence Box.unit triangle).selected.val 2 = true := by
  obtain ⟨bound, contained⟩ := unitBox_skewTriangle_leaf2_contained
  exact ((filteredIncidence Box.unit triangle).selectedIndex_contained ⟨2, bound⟩).mpr contained

private theorem selected6 : selectedIndex (filteredIncidence Box.unit triangle).selected.val 6 = true := by
  obtain ⟨bound, contained⟩ := unitBox_skewTriangle_leaf6_contained
  exact ((filteredIncidence Box.unit triangle).selectedIndex_contained ⟨6, bound⟩).mpr contained

private theorem unselected3 : selectedIndex (filteredIncidence Box.unit triangle).selected.val 3 = false := by
  obtain ⟨bound, outside⟩ := unitBox_skewTriangle_leaf3_notContained
  cases status : selectedIndex (filteredIncidence Box.unit triangle).selected.val 3 with
  | false => rfl
  | true => exact False.elim (outside (((filteredIncidence Box.unit triangle).selectedIndex_contained
      ⟨3, bound⟩).mp status))

/-- The third actual pair has an exposed reverse occurrence at original face 2, slot 2. -/
example : seamDisposition (filteredIncidence Box.unit triangle).selected.val seam2 = .reverseOnly ∧
    exposedSeamSides (filteredIncidence Box.unit triangle).selected.val seam2 = [seam2.reverseSide] ∧
    seam2.reverseSide.val.source.val = 2 ∧ seam2.reverseSide.val.first.val = 2 := by
  have forward : seam2.forwardSide.val.source.val = 3 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.1) seam2Positions
  have reverse : seam2.reverseSide.val.source.val = 2 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.2.2.1) seam2Positions
  have slot : seam2.reverseSide.val.first.val = 2 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.2.2.2) seam2Positions
  have status : seamDisposition (filteredIncidence Box.unit triangle).selected.val seam2 = .reverseOnly := by
    unfold seamDisposition
    rw [forward, reverse, unselected3, selected2]
    rfl
  exact ⟨status, by rw [exposedSeamSides, status], reverse, slot⟩

/-- The fourth actual pair has two selected occurrences and cancels at original corner labels. -/
example : seamDisposition (filteredIncidence Box.unit triangle).selected.val seam3 = .both ∧
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit triangle).leaves))
      ((selectedSeamSides (filteredIncidence Box.unit triangle).selected.val seam3).map (edge cornerIndex)) = 0 := by
  have forward : seam3.forwardSide.val.source.val = 6 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.1) seam3Positions
  have reverse : seam3.reverseSide.val.source.val = 2 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.2.2.1) seam3Positions
  have status : seamDisposition (filteredIncidence Box.unit triangle).selected.val seam3 = .both := by
    unfold seamDisposition
    rw [forward, reverse, selected6, selected2]
    rfl
  exact ⟨status, selectedSeamSides_both_zero _ seam3 status⟩

/-- The first actual loop is selected at face 2, slot 1 and has zero edge contribution. -/
example : loop0.side.val.source.val = 2 ∧ loop0.side.val.first.val = 1 ∧
    selectedSide (filteredIncidence Box.unit triangle).selected.val loop0.side = true ∧
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit triangle).leaves))
      [edge cornerIndex loop0.side] = 0 := by
  have source : loop0.side.val.source.val = 2 := congrArg Prod.fst loop0Position
  have slot : loop0.side.val.first.val = 1 := congrArg Prod.snd loop0Position
  refine ⟨source, slot, ?_, selectedLoop_zero loop0⟩
  unfold selectedSide
  rw [source, selected2]

end TestPurelib.Geometry.SphereSectorSelectedBoundary
