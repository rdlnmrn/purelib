module
import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
meta import Purelib.Geometry.Triangles.BoxRefinement.LineCuts

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxLoopExclusion
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxMatching
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxMatching
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion

/-! Explore the retained four-cut box loop occurrences. -/

namespace TestPurelib.Geometry.TriangleRecoveryBoxLoopExclusion

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A collapsed original triangle whose middle vertex lies on the right box side. -/
private def triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

/-- The original four-cut work, including its incidence and occurrence banks. -/
private def work := boxLineSequence Box.unit triangle

/-- Any selected ready occurrence differs from every actual indexed loop. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) (loop : IndexedLoop faces) :
    selection.trackedSide ≠ loop.side := selection.trackedSide_ne_loop loop

/-- The provenance law applies to the actual built sequence for arbitrary inputs. -/
example (lines : List (Canonical × Canonical)) (faces : List CoordinateTriangle)
    (vertex : Canonical) (present : HasVertex (LineSequence.build lines faces).leaves vertex) :
    HasVertex faces vertex ∨ ∃ line ∈ lines, AffineCut.level line.1 line.2 vertex = 0 :=
  (LineSequence.build lines faces).vertex_origin vertex present

/-- The empty sequence has no line witness and preserves the input vertices. -/
example (faces : List CoordinateTriangle) (vertex : Canonical)
    (present : HasVertex (LineSequence.build [] faces).leaves vertex) : HasVertex faces vertex := by
  cases (LineSequence.build [] faces).vertex_origin vertex present with
  | inl original => exact original
  | inr onLine =>
      obtain ⟨_, impossible, _⟩ := onLine
      cases impossible

/-- Repeated actual cuts retain a witness in the original list of lines. -/
example (line : Canonical × Canonical) (faces : List CoordinateTriangle)
    (vertex : Canonical)
    (present : HasVertex (LineSequence.build [line, line] faces).leaves vertex) :
    HasVertex faces vertex ∨ ∃ source ∈ [line, line], AffineCut.level source.1 source.2 vertex = 0 :=
  (LineSequence.build [line, line] faces).vertex_origin vertex present

/-- The actual four box cuts preserve the origin alternative for this collapsed face. -/
example (vertex : Canonical) (present : HasVertex work.leaves vertex) :
    HasVertex [triangle] vertex ∨ ∃ line ∈ boxLines Box.unit,
      AffineCut.level line.1 line.2 vertex = 0 :=
  work.vertex_origin vertex present

/-- The unit box used by the original four-cut work is proper. -/
example : Box.unit.Proper := ⟨by decide, by decide⟩

-- The actual retained loop has the right-side midpoint and its original occurrence.
/-- info: [(true, 2, 1)] -/
#guard_msgs in
#eval work.originalIncidenceWork.indexedSeams.2.map fun loop =>
  (decide (loop.vertex = ⟨1, 1 / 2⟩), loop.side.val.source.val, loop.side.val.first.val)

-- The same occurrence is the earlier side of two actual edge candidates.
/-- info: [3, 6] -/
#guard_msgs in
#eval (edgeCandidatesWithSide work.leaves).filterMap fun entry =>
  if entry.1.val == 1 && entry.2.pair.left.faceIndex.val == 2 then
    some entry.2.pair.rightFaceIndex.val else none

-- The original search exhausts this example; its loop is not a selected occurrence.
/-- info: none -/
#guard_msgs in
#eval match selectRecovery (recoveryCandidates work.leaves
    (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)) with
  | .exhausted .. => none
  | .found selection => some (selection.trackedSide.val.source.val, selection.trackedSide.val.first.val)

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves
  LineSequence.originalIncidenceWork in
/-- A strict target-side loop in the actual four-cut work comes from an original vertex. -/
example (box : Box) (proper : box.Proper) (face : CoordinateTriangle) (target : Fin 4)
    (index : Fin (boxLineSequence box face).originalIncidenceWork.indexedSeams.2.length)
    (position : DiagonalCrossing.SegmentPosition
      ((boxLineSequence box face).originalIncidenceWork.indexedSeams.2[index.val]'index.isLt).vertex
      (Corners.sideStart box target) (Corners.sideFinish box target))
    (positive : 0 < position.time) (below : position.time < 1) :
    VertexAt face ((boxLineSequence box face).originalIncidenceWork.indexedSeams.2[index.val]'index.isLt).vertex :=
  (boxLineSequence box face).originalIncidenceWork.loop_strict_boxSide_inputVertex
    box proper index target position positive below

/-- A target endpoint is still admitted as a bounded, non-strict segment position. -/
example : Nonempty (DiagonalCrossing.SegmentPosition (Corners.sideStart Box.unit 1)
    (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)) :=
  ⟨DiagonalCrossing.SegmentPosition.first _ _⟩

/-- Repeated input loop occurrences retain an original indexed parent in the batch. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    {cut : LineCuts first last faces} (loop : LoopCandidate faces)
    (batch : cut.LoopBatch [loop, loop]) (child : LoopCandidate cut.leaves)
    (member : child ∈ batch.childLoops) :
    ∃ index : Fin 2, child.1 = ([loop, loop][index.val]'index.isLt).1 :=
  batch.childLoops_origin child member

-- The coincident midpoint edge is counted as a strict target crossing.
/-- info: 1 -/
#guard_msgs in
#eval strictEdgeWeight (Corners.sideStart Box.unit 1) (Corners.sideFinish Box.unit 1)
  ⟨1, 1 / 2⟩ ⟨1, 1 / 2⟩

-- Each candidate paired to the loop vertex retains the target-boundary decision.
/-- info: [(3, 1), (6, 1), (3, 1), (6, 1), (3, 1), (6, 1)] -/
#guard_msgs in
#eval (recoveryCandidates work.leaves (Corners.sideStart Box.unit 1)
  (Corners.sideFinish Box.unit 1)).filterMap fun candidate =>
    if candidate.pair.left.faceIndex.val == 2 &&
        decide (candidate.first = ⟨1, 1 / 2⟩) && decide (candidate.last = ⟨1, 1 / 2⟩) then
      some (candidate.pair.rightFaceIndex.val, match candidate.checked with
        | .targetIncomplete _ => 0 | .targetBoundary .. => 1 | .flipIncomplete .. => 2 | .ready .. => 3)
    else none

/-- Strict point membership really does cross a coincident point edge. -/
example {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last)
    (positive : 0 < position.time) (below : position.time < 1) :
    StrictEdgeCrossing first last query query := position.collapsed_strictCrossing positive below

/-- Read which actual pairing constructor produced a candidate loop. -/
private def splitTag {first last a b : Canonical}
    {left right leaves : List CoordinateTriangle} : CutEdgePairing first last a b left right leaves → String
  | .whole .. => "whole"
  | .split .. => "split"
  | .leftSplit .. => "leftSplit"
  | .rightSplit .. => "rightSplit"

/-- Read the split branch and both original face indices for each midpoint-loop birth. -/
private def births {first last : Canonical}
    {faces : List CoordinateTriangle} {cut : LineCuts first last faces} {pairs : List (EdgeCandidate faces)} :
    cut.PairBatch pairs → List (String × Nat × Nat × Bool × Bool)
  | .nil => []
  | .cons candidate step tail =>
      let loops := step.val.childLoops
      let next := births tail
      if loops.any (fun loop => decide (loop.1 = ⟨1, 1 / 2⟩)) then
        (splitTag step.val.pairing, candidate.pair.left.faceIndex.val,
          candidate.pair.rightFaceIndex.val, decide (candidate.first = ⟨1, 1 / 2⟩),
          decide (candidate.last = ⟨1, 1 / 2⟩)) :: next
      else next

/-- Read births and carried midpoint loops from the original four retained stages. -/
private def birthStages {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {cutWork : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)} :
    cutWork.SeamPairTransport pairs loops → List (List (String × Nat × Nat × Bool × Bool) × Nat)
  | .nil .. => []
  | .cons _ _ _ pairWork _ tail =>
      match pairWork.val with
      | .cons _ _ _ pairBatch loopBatch _ =>
          (births pairBatch.val,
            (loopBatch.val.childLoops.filter fun loop => decide (loop.1 = ⟨1, 1 / 2⟩)).length) :: birthStages tail

-- The right split on the second cut uses parent faces 0 and 2, then the
-- original loop batch carries the midpoint through the third and fourth cuts.
/-- info: [([], 0), ([("rightSplit", 0, 2, true, false)], 0), ([], 1), ([], 1)] -/
#guard_msgs in
#eval birthStages work.originalIncidenceWork.seams.val

end TestPurelib.Geometry.TriangleRecoveryBoxLoopExclusion
