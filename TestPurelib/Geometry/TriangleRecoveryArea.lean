module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.CellArea.Recovery
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import regression for actual recovery terminal cell readings. -/

namespace TestPurelib.Geometry.TriangleRecoveryArea

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.ClippedTriangle.Planar
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original unit triangle for the retained cuts. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The ordered original-coordinate leaves of two cuts. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- The exact original refinement passed to the search. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- Read the ordered terminal occurrences without selecting again. -/
private def terminalFaces {original : CoordinateTriangle} {first last : Canonical}
    (result : RecoveryIteration.Terminal original first last) : List CoordinateTriangle :=
  match result with
  | .zero faces _ _ | .exhausted faces _ _ _ _ | .recovered faces _ _ _ => faces

/-- The area theorem applies to the terminal actually produced by a run. -/
private theorem reading (box : Box) {first last : Canonical}
    {initial : List CoordinateTriangle} {refinement : Refinement original initial}
    (run : RecoveryIteration original first last initial refinement) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (terminalFaces run.terminal)) =
      cellArea box original :=
  by
    have preserved := cellArea_iteration box run
    cases result : run.terminal <;> rw [result] at preserved <;> exact preserved

example (box : Box) :
    CoordinateFan.areaSum (continueCuts (boxCuts box)
      (terminalFaces (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal)) =
      cellArea box original :=
  reading box _

example (box : Box) :
    CoordinateFan.areaSum (continueCuts (boxCuts box)
      (terminalFaces (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal)) =
      cellArea box original :=
  reading box _

example (box : Box) :
    CoordinateFan.areaSum (continueCuts (boxCuts box)
      (terminalFaces (iterateRecovery original ⟨0, 0⟩ ⟨0, 0⟩ faces previous).terminal)) =
      cellArea box original :=
  reading box _

example (box : Box) :
    CoordinateFan.areaSum (continueCuts (boxCuts box)
      (terminalFaces (iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [original] .original).terminal)) =
      cellArea box original :=
  reading box _

/-- Distinguish the retained terminal cases. -/
private def terminalKind {first last : Canonical}
    (result : RecoveryIteration.Terminal original first last) : Nat :=
  match result with
  | .zero _ _ _ => 0
  | .exhausted _ _ _ _ _ => 1
  | .recovered _ _ _ _ => 2

/-- info: [2, 0, 0, 1] -/
#guard_msgs in
#eval [terminalKind (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal,
  terminalKind (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal,
  terminalKind (iterateRecovery original ⟨0, 0⟩ ⟨0, 0⟩ faces previous).terminal,
  terminalKind (iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [original] .original).terminal]

end TestPurelib.Geometry.TriangleRecoveryArea
