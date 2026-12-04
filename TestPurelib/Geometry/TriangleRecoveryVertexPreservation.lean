module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration.VertexPreservation
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import vertex-origin checks for actual recovery runs. -/

namespace TestPurelib.Geometry.TriangleRecoveryVertexPreservation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- First original vertex. -/
private def a : Canonical := ⟨0, 0⟩
/-- Second original vertex. -/
private def b : Canonical := ⟨1, 0⟩
/-- Third original vertex. -/
private def c : Canonical := ⟨0, 1⟩
/-- Midpoint of the first edge. -/
private def m : Canonical := ⟨1 / 2, 0⟩
/-- Midpoint of the third edge. -/
private def n : Canonical := ⟨0, 1 / 2⟩
/-- Original triangle. -/
private def triangle : CoordinateTriangle := ⟨a, b, c⟩
/-- The first edge split. -/
private def firstSplit : Refinement triangle [⟨a, m, c⟩, ⟨m, b, c⟩] :=
  .insert [] [] triangle m (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) .original
/-- A second split with three input occurrences. -/
private def secondSplit : Refinement triangle [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] :=
  .insert [] [⟨m, b, c⟩] ⟨a, m, c⟩ n
    (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) firstSplit
/-- An endpoint split with a collapsed face. -/
private def endpointSplit : Refinement triangle [⟨a, a, c⟩, triangle] :=
  .insert [] [] triangle a (.firstSecond 0 (by decide) (by decide) (by decide)) .original
/-- Two equal collapsed occurrences followed by the original face. -/
private def repeatedSplit : Refinement triangle [⟨a, a, c⟩, ⟨a, a, c⟩, triangle] :=
  .insert [] [triangle] ⟨a, a, c⟩ a (.firstSecond 0 (by decide) (by decide) (by decide)) endpointSplit

/-- Count clear flips and identify the terminal constructor. -/
private def runView {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) : Nat × Nat :=
  match run with
  | .zero _ _ => (0, 0)
  | .exhausted _ _ _ _ => (0, 1)
  | .recovered _ _ _ _ _ => (0, 2)
  | .clear _ _ _ _ _ next => let rest := runView next; (rest.1 + 1, rest.2)

/-- info: [(0, 2), (0, 0), (0, 1), (1, 0)] -/
#guard_msgs in
#eval [runView (iterateRecovery triangle n b _ secondSplit),
  runView (iterateRecovery triangle a a _ secondSplit),
  runView (iterateRecovery triangle ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [triangle] .original),
  runView (iterateRecovery triangle ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ _ secondSplit)]

/-- A recovered run's actual output vertices come from its input faces. -/
example (vertex : Canonical) :
    HasVertex (iterateRecovery triangle n b _ secondSplit).terminal.faces vertex →
      HasVertex [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] vertex :=
  (iterateRecovery triangle n b _ secondSplit).terminal_vertex_origin vertex

/-- A zero run retains the same origin property. -/
example (vertex : Canonical) :
    HasVertex (iterateRecovery triangle a a _ secondSplit).terminal.faces vertex →
      HasVertex [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] vertex :=
  (iterateRecovery triangle a a _ secondSplit).terminal_vertex_origin vertex

/-- An exhausted run does not require recovery to locate its output vertices. -/
example (vertex : Canonical) :
    HasVertex (iterateRecovery triangle ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [triangle] .original).terminal.faces vertex →
      HasVertex [triangle] vertex :=
  (iterateRecovery triangle ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [triangle] .original).terminal_vertex_origin vertex

/-- The actual clear flip preserves vertex origins through its terminal. -/
example (vertex : Canonical) :
    HasVertex (iterateRecovery triangle ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ _ secondSplit).terminal.faces vertex →
      HasVertex [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] vertex :=
  (iterateRecovery triangle ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ _ secondSplit).terminal_vertex_origin vertex

/-- Read terminal kinds of the actual ordered sequence. -/
private def sequenceView {original : CoordinateTriangle} {targets : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (work : RecoverySequence original targets faces previous) : List Nat :=
  match work with
  | .nil _ => []
  | .stopped run _ _ _ => [runView run |>.2]
  | .cons run _ _ _ tail => (runView run).2 :: sequenceView tail

/-- info: [2, 1] -/
#guard_msgs in
#eval sequenceView (RecoverySequence.build triangle [(n, b), (a, n), (n, b)] _ secondSplit)

/-- A successful prefix and stopped tail retain original input vertices. -/
example (vertex : Canonical) :
    HasVertex (RecoverySequence.build triangle [(n, b), (a, n), (n, b)] _ secondSplit).faces vertex →
      HasVertex [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] vertex :=
  (RecoverySequence.build triangle [(n, b), (a, n), (n, b)] _ secondSplit).vertex_origin vertex

/-- info: [1] -/
#guard_msgs in
#eval sequenceView (RecoverySequence.build triangle [(a, a), (n, b)] _ repeatedSplit)

/-- Repeated collapsed input occurrences are admitted by the same sequence law. -/
example (vertex : Canonical) :
    HasVertex (RecoverySequence.build triangle [(a, a), (n, b)] _ repeatedSplit).faces vertex →
      HasVertex [⟨a, a, c⟩, ⟨a, a, c⟩, triangle] vertex :=
  (RecoverySequence.build triangle [(a, a), (n, b)] _ repeatedSplit).vertex_origin vertex

end TestPurelib.Geometry.TriangleRecoveryVertexPreservation
