module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundary
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundary
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import clients of retained recovery edge counts. -/

namespace TestPurelib.Geometry.TriangleRecoveryBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle for the two-cut example. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The original ordered leaves of both cuts. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- The actual two-cut refinement, before recovery. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- Read the balance's four actual counts from the same iteration. -/
private def counts {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (edge : Canonical × Canonical) :
    Nat × Nat × Nat × Nat :=
  (edgeMultiplicity edge (faceEdges faces), edgeMultiplicity edge run.insertedEdges,
    edgeMultiplicity edge (faceEdges run.terminal.faces), edgeMultiplicity edge run.removedEdges)

/-- A client can use the exact balance with no symmetry assumption. -/
example {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (edge : Canonical × Canonical) :
    edgeMultiplicity edge (faceEdges faces) + edgeMultiplicity edge run.insertedEdges =
      edgeMultiplicity edge (faceEdges run.terminal.faces) + edgeMultiplicity edge run.removedEdges :=
  run.multiplicity_balance edge

/-- The unchanged-count client supplies both exclusions. -/
example {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (edge : Canonical × Canonical)
    (inserted : edge ∉ run.insertedEdges) (removed : edge ∉ run.removedEdges) :
    edgeMultiplicity edge (faceEdges faces) = edgeMultiplicity edge (faceEdges run.terminal.faces) :=
  run.multiplicity_preserved edge inserted removed

/-- info: (0, 1, 1, 0) -/
#guard_msgs in
#eval counts (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous) (⟨0, 1 / 2⟩, ⟨1, 0⟩)
/-- info: (1, 0, 1, 0) -/
#guard_msgs in
#eval counts (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous) (⟨0, 0⟩, ⟨1 / 2, 0⟩)
/-- info: 6 -/
#guard_msgs in
#eval edgeMultiplicity (⟨0, 0⟩, ⟨0, 0⟩)
  (faceEdges [⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩])

/-- Distinguish the retained terminal cases in executable readback. -/
private def terminalTag {original : CoordinateTriangle} {first last : Canonical}
    (result : RecoveryIteration.Terminal original first last) : Nat :=
  match result with
  | .zero _ _ _ => 0
  | .exhausted _ _ _ _ _ => 1
  | .recovered _ _ _ _ => 2

/-- info: [2, 0, 1] -/
#guard_msgs in
#eval [terminalTag (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal,
  terminalTag (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal,
  terminalTag (iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [original] .original).terminal]

/-- info: [(0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 0, 1)] -/
#guard_msgs in
#eval let recovered := iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous
  let clear := iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous
  [(counts recovered (⟨1, 0⟩, ⟨0, 1 / 2⟩)),
   (counts recovered (⟨1 / 2, 0⟩, ⟨0, 1⟩)),
   (counts recovered (⟨0, 1⟩, ⟨1 / 2, 0⟩)),
   (counts clear (⟨0, 0⟩, ⟨0, 1⟩)),
   (counts clear (⟨0, 1⟩, ⟨0, 0⟩)),
   (counts clear (⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩)),
   (counts clear (⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩))]

/-- Identify each coordinate in the two-cut example. -/
private def vertexTag (point : Canonical) : Nat :=
  if point == ⟨0, 0⟩ then 0 else if point == ⟨1 / 2, 0⟩ then 1 else
  if point == ⟨1, 0⟩ then 2 else if point == ⟨0, 1⟩ then 3 else
  if point == ⟨0, 1 / 2⟩ then 4 else 5

/-- Read ordered face vertices from the actual terminal. -/
private def faceTags (result : List CoordinateTriangle) : List (Nat × Nat × Nat) :=
  result.map (fun face => (vertexTag face.first, vertexTag face.second, vertexTag face.third))

/-- info: [[(3, 4, 2), (0, 1, 4), (4, 1, 2)], [(1, 3, 0), (3, 4, 0), (1, 2, 3)]] -/
#guard_msgs in
#eval [faceTags (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal.faces,
  faceTags (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal.faces]

end TestPurelib.Geometry.TriangleRecoveryBoundary
