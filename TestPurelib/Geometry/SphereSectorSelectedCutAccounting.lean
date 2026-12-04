module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedCutAccounting

/-! Ordinary-import checks of selected original supported-cut accounting. -/

namespace TestPurelib.Geometry.SphereSectorSelectedCutAccounting

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- The original skew triangle used by the four-cut incidence work. -/
private abbrev triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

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

/-- The generic identity applies to the actual original filtered incidence. -/
example (boundary : Fin 4) (cut : Rational) :
    let work := filteredIncidence Box.unit triangle
    supportedScalarCutSum Box.unit boundary cut work.faceSides =
      supportedScalarCutSum Box.unit boundary cut (work.boundarySides ++ work.exposedSides) :=
  (filteredIncidence Box.unit triangle).faceSides_supportedScalarCut boundary cut

/-- The actual reverse-only seam keeps its original selected occurrence. -/
example (boundary : Fin 4) (cut : Rational) :
    seamDisposition (filteredIncidence Box.unit triangle).selected.val seam2 = .reverseOnly ∧
    exposedSeamSides (filteredIncidence Box.unit triangle).selected.val seam2 = [seam2.reverseSide] ∧
    supportedScalarCutSum Box.unit boundary cut
      (selectedSeamSides (filteredIncidence Box.unit triangle).selected.val seam2) =
      supportedScalarCutSum Box.unit boundary cut [seam2.reverseSide] := by
  have forward : seam2.forwardSide.val.source.val = 3 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.1) seam2Positions
  have reverse : seam2.reverseSide.val.source.val = 2 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.2.2.1) seam2Positions
  have status : seamDisposition (filteredIncidence Box.unit triangle).selected.val seam2 = .reverseOnly := by
    unfold seamDisposition
    rw [forward, reverse, unselected3, selected2]
    rfl
  refine ⟨status, by rw [exposedSeamSides, status], ?_⟩
  have accounting := selectedSeamSides_supportedScalarCut Box.unit boundary cut
    (filteredIncidence Box.unit triangle).selected.val seam2
  rw [exposedSeamSides, status] at accounting
  exact accounting

/-- The actual both-selected seam cancels its original reversed pair. -/
example (boundary : Fin 4) (cut : Rational) :
    seamDisposition (filteredIncidence Box.unit triangle).selected.val seam3 = .both ∧
    supportedScalarCutSum Box.unit boundary cut
      (selectedSeamSides (filteredIncidence Box.unit triangle).selected.val seam3) = 0 := by
  have forward : seam3.forwardSide.val.source.val = 6 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.1) seam3Positions
  have reverse : seam3.reverseSide.val.source.val = 2 :=
    congrArg (fun positions : Nat × Nat × Nat × Nat => positions.2.2.1) seam3Positions
  have status : seamDisposition (filteredIncidence Box.unit triangle).selected.val seam3 = .both := by
    unfold seamDisposition
    rw [forward, reverse, selected6, selected2]
    rfl
  refine ⟨status, ?_⟩
  have accounting := selectedSeamSides_supportedScalarCut Box.unit boundary cut
    (filteredIncidence Box.unit triangle).selected.val seam3
  rw [exposedSeamSides, status] at accounting
  exact accounting

/-- The actual original selected loop contributes zero for every supported cut. -/
example (boundary : Fin 4) (cut : Rational) :
    loop0.side.val.source.val = 2 ∧ loop0.side.val.first.val = 1 ∧
    selectedSide (filteredIncidence Box.unit triangle).selected.val loop0.side = true ∧
    supportedScalarCut Box.unit boundary cut loop0.side = 0 := by
  have source : loop0.side.val.source.val = 2 := congrArg Prod.fst loop0Position
  have slot : loop0.side.val.first.val = 1 := congrArg Prod.snd loop0Position
  refine ⟨source, slot, ?_, ?_⟩
  · unfold selectedSide
    rw [source, selected2]
  · apply supportedScalarCut_of_collapsed
    exact (congrArg Prod.fst loop0.coordinates).trans (congrArg Prod.snd loop0.coordinates).symm

end TestPurelib.Geometry.SphereSectorSelectedCutAccounting
