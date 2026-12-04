module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration.InteriorUnique
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Edge
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import checks for uniqueness through actual recovery runs. -/

namespace TestPurelib.Geometry.TriangleRecoveryInteriorUnique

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
/-- Original coordinate triangle. -/
private def triangle : CoordinateTriangle := ⟨a, b, c⟩

/-- Split the first original edge. -/
private def firstSplit : Refinement triangle [⟨a, m, c⟩, ⟨m, b, c⟩] :=
  .insert [] [] triangle m (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) .original

/-- The first split retains uniqueness. -/
private theorem firstSplitUnique : firstSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [] triangle m (1 / 2)
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique triangle)

/-- Split the third edge of the first occurrence. -/
private def secondSplit : Refinement triangle [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] :=
  .insert [] [⟨m, b, c⟩] ⟨a, m, c⟩ n
    (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) firstSplit

/-- The second split retains uniqueness. -/
private theorem secondSplitUnique : secondSplit.StrictInteriorUnique :=
  Refinement.insert_thirdFirst_strictInteriorUnique [] [⟨m, b, c⟩] ⟨a, m, c⟩ n (1 / 2)
    (by decide) (by decide) (by decide) firstSplit firstSplitUnique

/-- Read the actual number of clear steps and the terminal constructor. -/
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

/-- A computed recovery run retains uniqueness of its actual terminal refinement. -/
example : (iterateRecovery triangle n b _ secondSplit).terminal.refinement.StrictInteriorUnique :=
  (iterateRecovery triangle n b _ secondSplit).terminal_strictInteriorUnique secondSplitUnique

/-- The collapsed target takes the zero outcome without replacing the refinement. -/
example : (iterateRecovery triangle a a _ secondSplit).terminal.refinement.StrictInteriorUnique :=
  (iterateRecovery triangle a a _ secondSplit).terminal_strictInteriorUnique secondSplitUnique

/-- An inconclusive search also retains uniqueness. -/
example : (iterateRecovery triangle ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [triangle]
    .original).terminal.refinement.StrictInteriorUnique :=
  (iterateRecovery triangle ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [triangle] .original).terminal_strictInteriorUnique
    (Refinement.original_strictInteriorUnique triangle)

/-- A clear flip followed by a terminal result retains uniqueness. -/
example : (iterateRecovery triangle ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩
    _ secondSplit).terminal.refinement.StrictInteriorUnique :=
  (iterateRecovery triangle ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ _ secondSplit).terminal_strictInteriorUnique
    secondSplitUnique

/-- Read the retained terminal kinds of an ordered sequence. -/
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

/-- A sequence retains the final refinement of its actual successful prefix and stop. -/
example : (RecoverySequence.build triangle [(n, b), (a, n), (n, b)] _ secondSplit).refinement.StrictInteriorUnique :=
  (RecoverySequence.build triangle [(n, b), (a, n), (n, b)] _ secondSplit).refinement_strictInteriorUnique
    secondSplitUnique

/-- Split at an endpoint to create a collapsed occurrence. -/
private def endpointSplit : Refinement triangle [⟨a, a, c⟩, triangle] :=
  .insert [] [] triangle a (.firstSecond 0 (by decide) (by decide) (by decide)) .original

/-- The endpoint split retains uniqueness. -/
private theorem endpointSplitUnique : endpointSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [] triangle a 0
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique triangle)

/-- Split the collapsed occurrence to obtain two equal indexed faces. -/
private def repeatedSplit : Refinement triangle [⟨a, a, c⟩, ⟨a, a, c⟩, triangle] :=
  .insert [] [triangle] ⟨a, a, c⟩ a (.firstSecond 0 (by decide) (by decide) (by decide)) endpointSplit

/-- The repeated collapsed occurrences retain uniqueness. -/
private theorem repeatedSplitUnique : repeatedSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [triangle] ⟨a, a, c⟩ a 0
    (by decide) (by decide) (by decide) endpointSplit endpointSplitUnique

/-- Two equal collapsed faces remain separate occurrences in the actual input. -/
example : (RecoverySequence.build triangle [(a, a), (n, b)] _ repeatedSplit).refinement.StrictInteriorUnique :=
  (RecoverySequence.build triangle [(a, a), (n, b)] _ repeatedSplit).refinement_strictInteriorUnique
    repeatedSplitUnique

end TestPurelib.Geometry.TriangleRecoveryInteriorUnique
