module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.CellArea
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration

/-! # Four-cut readings of recovery terminals

The original cell reading is preserved by the exact refinement retained in
any terminal of the ordered recovery iteration. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The actual terminal occurrences have the original four-cut reading.

The terminal's own original-index refinement supplies the equality in each
branch. Zero and exhausted results retain their distinct evidence and do not
assert that the requested edge was recovered.
-/
theorem cellArea_terminal (box : Box) {original : CoordinateTriangle} {first last : Canonical}
    (terminal : RecoveryIteration.Terminal original first last) :
    (match terminal with
    | .zero faces _ _ => CoordinateFan.areaSum (continueCuts (boxCuts box) faces)
    | .exhausted faces _ _ _ _ => CoordinateFan.areaSum (continueCuts (boxCuts box) faces)
    | .recovered faces _ _ _ => CoordinateFan.areaSum (continueCuts (boxCuts box) faces)) =
      cellArea box original := by
  cases terminal with
  | zero faces refinement count => exact cellArea_refinement box refinement
  | exhausted faces refinement attempts originals unready => exact cellArea_refinement box refinement
  | recovered faces refinement forward reverse => exact cellArea_refinement box refinement

/-- An iteration's terminal occurrences have the original four-cut reading.

This reads the existing terminal of the supplied iteration, including clear
continuations and the selected recovered flip, without running the selector again.
-/
theorem cellArea_iteration (box : Box) {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) :
    (match run.terminal with
    | .zero faces _ _ => CoordinateFan.areaSum (continueCuts (boxCuts box) faces)
    | .exhausted faces _ _ _ _ => CoordinateFan.areaSum (continueCuts (boxCuts box) faces)
    | .recovered faces _ _ _ => CoordinateFan.areaSum (continueCuts (boxCuts box) faces)) =
      cellArea box original :=
  cellArea_terminal box run.terminal

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
