module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import regression for iterated original-coordinate recovery. -/

namespace TestPurelib.Geometry.TriangleRecoveryIteration

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original unit triangle for the retained cuts. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The ordered original-coordinate leaves of two cuts. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- The actual refinement whose leaves are searched. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- Identify the retained complete decision. -/
private def tag {faces : List CoordinateTriangle} {first last : Canonical}
    (attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)) : Nat :=
  match attempt.complete with
  | .initialIncomplete _ => 0
  | .recovered _ _ => 1
  | .crossed _ _ _ => 2
  | .clear _ _ => 3

/-- Read counts, ordered attempted decisions and terminal kind from the retained run. -/
private def read {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) : List Nat × List (List Nat) × Nat :=
  match run with
  | .zero _ _ => ([strictCrossingCount first last faces], [], 0)
  | .exhausted _ attempts _ _ => ([strictCrossingCount first last faces], [attempts.map tag], 1)
  | .recovered _ selection _ _ _ =>
    ([strictCrossingCount first last faces], [selection.before.map tag ++ [tag selection.selected]], 2)
  | .clear _ selection _ _ _ next =>
    let tail := read next
    (strictCrossingCount first last faces :: tail.1,
      (selection.before.map tag ++ [tag selection.selected]) :: tail.2.1, tail.2.2)

/- The first target performs one actual clear flip after an incomplete attempt;
its crossing count then vanishes. The collapsed target has zero count directly. -/
/-- info: [([2, 0], [[0, 3]], 0), ([0], [], 0)] -/
#guard_msgs in
#eval [read (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous),
  read (iterateRecovery original ⟨0, 0⟩ ⟨0, 0⟩ faces previous)]

/-- Observe the actual terminal faces and, on recovery, both target orientations. -/
private def terminalView {original : CoordinateTriangle} {first last : Canonical}
    (result : RecoveryIteration.Terminal original first last) : Nat × Nat × Bool × Bool :=
  match result with
  | .zero faces _ _ => (0, faces.length, false, false)
  | .exhausted faces _ _ _ _ => (1, faces.length, false, false)
  | .recovered faces _ _ _ =>
    (2, faces.length, (faceEdges faces).any (fun edge => edge == (first, last)),
      (faceEdges faces).any (fun edge => edge == (last, first)))

/-- info: [(2, 3, true, true), (0, 3, false, false), (0, 3, false, false), (1, 1, false, false)] -/
#guard_msgs in
#eval [terminalView (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal,
  terminalView (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal,
  terminalView (iterateRecovery original ⟨0, 0⟩ ⟨0, 0⟩ faces previous).terminal,
  terminalView (iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [original] .original).terminal]

/-- Extract terminal faces for an exact ordered comparison. -/
private def terminalFaces {original : CoordinateTriangle} {first last : Canonical}
    (result : RecoveryIteration.Terminal original first last) : List CoordinateTriangle :=
  match result with
  | .zero faces _ _ | .exhausted faces _ _ _ _ | .recovered faces _ _ _ => faces

/-- Identify each vertex in the fixed example. -/
private def vertexTag (point : Canonical) : Nat :=
  if point == ⟨0, 0⟩ then 0 else if point == ⟨1 / 2, 0⟩ then 1 else
  if point == ⟨1, 0⟩ then 2 else if point == ⟨0, 1⟩ then 3 else
  if point == ⟨0, 1 / 2⟩ then 4 else 5

/-- Read the ordered vertices of each terminal face. -/
private def faceTags (result : List CoordinateTriangle) : List (Nat × Nat × Nat) :=
  result.map (fun face => (vertexTag face.first, vertexTag face.second, vertexTag face.third))

/-- info: [(3, 4, 2), (0, 1, 4), (4, 1, 2)] -/
#guard_msgs in
#eval faceTags (terminalFaces (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal)
/-- info: [(1, 3, 0), (3, 4, 0), (1, 2, 3)] -/
#guard_msgs in
#eval faceTags
  (terminalFaces (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal)

end TestPurelib.Geometry.TriangleRecoveryIteration
