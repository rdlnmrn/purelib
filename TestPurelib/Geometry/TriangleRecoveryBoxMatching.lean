module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxMatching
-- The finite bank calculation reduces the original stagewise seam producer.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.FilteredIncidence
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxMatching
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for selected sides of actual box-line refinements. -/

namespace TestPurelib.Geometry.TriangleRecoveryBoxMatching

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A nondegenerate original coordinate triangle. -/
private def triangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨2, -1⟩, ⟨-1, 2⟩⟩

/-- The box is proper and the original triangle has positive signed area. -/
example : Box.unit.Proper ∧
    0 < coordinateTriangleArea triangle.first triangle.second triangle.third :=
  ⟨⟨by decide, by decide⟩, by decide⟩

/-- The four cuts of the original unit box, in their stored order. -/
private def work := boxLineSequence Box.unit triangle

section

attribute [local irreducible] LineSequence.originalIncidenceWork LineSequence.OriginalIncidenceWork.indexedSeams

/-- An actual selected unit-box side belongs to a retained boundary, seam or loop occurrence. -/
example (selection : RecoverySelection (recoveryCandidates work.leaves
    (Corners.sideStart Box.unit 0) (Corners.sideFinish Box.unit 0))) :
    (∃ original : Fin 3, selection.trackedSide ∈ work.originalIncidenceWork.boundarySides original) ∨
    (∃ index : Fin work.originalIncidenceWork.indexedSeams.1.length,
      let seam := work.originalIncidenceWork.indexedSeams.1[index.val]'index.isLt
      selection.trackedSide = seam.reverseSide ∨ selection.trackedSide = seam.forwardSide) ∨
    (∃ index : Fin work.originalIncidenceWork.indexedSeams.2.length,
      selection.trackedSide = (work.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt).side) := by
  cases box_selected_side_cover Box.unit triangle 0 selection with
  | inl boundary =>
    obtain ⟨original, member, _⟩ := boundary
    exact Or.inl ⟨original, member⟩
  | inr rest =>
    cases rest with
    | inl seam => exact Or.inr (Or.inl seam)
    | inr looped =>
      obtain ⟨index, same, _⟩ := looped
      exact Or.inr (Or.inr ⟨index, same⟩)

end

/-- Read the actual original bank search, retaining exhaustion and no-match as distinct outcomes. -/
private def bankSearch (face : CoordinateTriangle) (target : Fin 4) : Option (Option (Nat × Bool)) :=
  let work := boxLineSequence Box.unit face
  match selectRecovery (recoveryCandidates work.leaves
    (Corners.sideStart Box.unit target) (Corners.sideFinish Box.unit target)) with
  | .exhausted .. => none
  | .found selection =>
    match selection.findCurrentSeam work.originalIncidenceWork.currentBank.seams with
    | .inl found => some (some (found.val.1.val, found.val.2))
    | .inr _ => some none

/-- info: [none, none, none, none, none, none, none, none] -/
#guard_msgs in
#eval [bankSearch triangle 0, bankSearch triangle 1, bankSearch triangle 2, bankSearch triangle 3,
  bankSearch ⟨⟨-1, 1 / 4⟩, ⟨2, 1 / 4⟩, ⟨1 / 2, 2⟩⟩ 0,
  bankSearch ⟨⟨-1, 1 / 4⟩, ⟨2, 1 / 4⟩, ⟨1 / 2, 2⟩⟩ 1,
  bankSearch ⟨⟨-1, 1 / 4⟩, ⟨2, 1 / 4⟩, ⟨1 / 2, 2⟩⟩ 2,
  bankSearch ⟨⟨-1, 1 / 4⟩, ⟨2, 1 / 4⟩, ⟨1 / 2, 2⟩⟩ 3]

/-- The top cut also triangulates the opposite quadrilateral. -/
private def diagonalTriangle : CoordinateTriangle :=
  ⟨⟨1 / 4, 2⟩, ⟨1 / 4, 1 / 4⟩, ⟨3 / 4, 1 / 4⟩⟩

/-- The original second seam is the off-line diagonal of the final top cut. -/
example :
    ((boxLineSequence Box.unit diagonalTriangle).originalIncidenceWork.indexedSeams.1[1]?).map
      (fun seam => (seam.forwardSide.val.source.val, seam.forwardSide.val.first.val,
        seam.reverseSide.val.source.val, seam.reverseSide.val.first.val,
        seam.first, seam.last)) = some (2, 2, 0, 0, ⟨3 / 4, 1 / 4⟩, ⟨1 / 4, 1⟩) := by
  decide +kernel

/-- The diagonal's first endpoint lies on none of the four box cutting lines. -/
private theorem diagonal_first_off_line (side : Fin 4) :
    AffineCut.level (Corners.sideStart Box.unit side) (Corners.sideFinish Box.unit side)
      ⟨3 / 4, 1 / 4⟩ ≠ 0 := by
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side => Fin.cases ?_
    (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side <;> decide +kernel

attribute [local irreducible] LineSequence.originalIncidenceWork LineSequence.OriginalIncidenceWork.indexedSeams in
/-- The original seam bank does not have universal box-line support. -/
example :
    let bank := (boxLineSequence Box.unit diagonalTriangle).originalIncidenceWork.indexedSeams.1
    ¬ ∀ index : Fin bank.length, ∃ side : Fin 4,
      let seam := bank[index.val]'index.isLt
      AffineCut.level (Corners.sideStart Box.unit side) (Corners.sideFinish Box.unit side) seam.first = 0 ∧
        AffineCut.level (Corners.sideStart Box.unit side) (Corners.sideFinish Box.unit side) seam.last = 0 := by
  dsimp only
  intro support
  let bank := (boxLineSequence Box.unit diagonalTriangle).originalIncidenceWork.indexedSeams.1
  have bound : 1 < bank.length := by decide +kernel
  let index : Fin bank.length := ⟨1, bound⟩
  obtain ⟨side, onLine, _⟩ := support index
  have first : (bank[index.val]'index.isLt).first = ⟨3 / 4, 1 / 4⟩ := by
    change (bank[1]'(by decide +kernel)).first = _
    dsimp only [bank]
    decide +kernel
  rw [first] at onLine
  exact diagonal_first_off_line side onLine

open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- Both face occurrences of the diagonal pass the original containment selection. -/
example :
    selectedIndex (retainedOccurrences Box.unit diagonalTriangle) 2 = true ∧
      selectedIndex (retainedOccurrences Box.unit diagonalTriangle) 0 = true := by
  decide +kernel

end TestPurelib.Geometry.TriangleRecoveryBoxMatching
