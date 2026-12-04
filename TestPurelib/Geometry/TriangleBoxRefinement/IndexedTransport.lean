module

import Purelib.Geometry.Triangles.BoxRefinement
meta import Purelib.Geometry.Triangles.BoxRefinement

/-! Indexed seam and loop transport across retained triangle line cuts. -/

namespace TestPurelib.Geometry.TriangleBoxRefinement.IndexedTransport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh

/-- Compare the retained finite face indices by their exact bounded values. -/
local instance {size : Nat} : BEq (Fin size) where
  beq left right := @decide _ (instDecidableEqFin size left right)

/-- Read the exact child-face and side positions of the two fresh seams at a selected cut entry. -/
private def selectedSeamPositions {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) : List (Nat × Nat) :=
  let selected := work.select index
  let cut := selected.cut
  let entry := selected.entry
  match branch : cut.classification with
  | .inr (.inr apex) =>
      let firstSeam := entry.crossingOutputSeam apex branch 0
      let secondSeam := entry.crossingOutputSeam apex branch 1
      [(firstSeam.1.source.val, firstSeam.1.first.val), (firstSeam.2.source.val, firstSeam.2.first.val),
        (secondSeam.1.source.val, secondSeam.1.first.val), (secondSeam.2.source.val, secondSeam.2.first.val)]
  | _ => []

/-- Read indexed fresh seams after each of two actual cuts of one original triangle. -/
private def twoCutSeamPositions (triangle : CoordinateTriangle) : List (List (Nat × Nat)) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  let initial := selectedSeamPositions firstCut ⟨0, Nat.zero_lt_succ _⟩
  if bound : 2 < firstCut.leaves.length then
    [initial, selectedSeamPositions secondCut ⟨0, Nat.zero_lt_of_lt bound⟩,
      selectedSeamPositions secondCut ⟨1, Nat.lt_trans (by decide) bound⟩,
      selectedSeamPositions secondCut ⟨2, bound⟩]
  else [initial]

/-- info: [[(1, 1), (0, 2), (2, 2), (0, 0)], [], [], [(3, 1), (2, 2), (4, 2), (2, 0)]] -/
#guard_msgs in
#eval twoCutSeamPositions ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [[(1, 1), (0, 2), (2, 2), (0, 0)], [], [], []] -/
#guard_msgs in
#eval twoCutSeamPositions ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Read the indexed descendants of all three original sides of one selected crossing entry. -/
private def selectedSidePositions {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) : List (List (Nat × Nat)) :=
  let selected := work.select index
  let cut := selected.cut
  let entry := selected.entry
  match branch : cut.classification with
  | .inr (.inr apex) =>
      List.ofFn fun side : Fin 3 =>
        (entry.originalSideCrossingSources apex branch side).map (fun source => (source.source.val, source.first.val))
  | _ => []

/-- Select original side descendants from each actual crossing in two successive cuts. -/
private def twoCutSidePositions (triangle : CoordinateTriangle) : List (List (List (Nat × Nat))) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  let initial := selectedSidePositions firstCut ⟨0, Nat.zero_lt_succ _⟩
  if bound : 2 < firstCut.leaves.length then
    [initial, selectedSidePositions secondCut ⟨2, bound⟩]
  else [initial]

/-- info: [[[(0, 1), (1, 2)], [(1, 0), (2, 0)], [(2, 1)]], [[(4, 1)], [(2, 1), (3, 2)], [(3, 0), (4, 0)]]] -/
#guard_msgs in
#eval twoCutSidePositions ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [[[(0, 1), (1, 2)], [(1, 0), (2, 0)], [(2, 1)]], []] -/
#guard_msgs in
#eval twoCutSidePositions ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

attribute [local irreducible] LineCuts.transportEdgePair LineCuts.build in
/-- Transport both indexed sides of each fresh seam into the actual second cut. -/
private def pairedLocalSideChecks (triangle : CoordinateTriangle) : List Bool :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  firstCut.freshIndexedSeamPairs.map fun seam =>
    let retained := secondCut.transportEdgePair seam.pair
    let ordered := retained.ordered
    let left := (ordered.leftEntry.localTrace seam.pair.left.cycle).faceIndices.map
      (fun index => (ordered.leftEntry.liftLeaf index).val)
    let right := (ordered.rightEntry.localTrace seam.pair.right.cycle).faceIndices.map
      (fun index => (ordered.rightEntry.liftLeaf index).val)
    let leftSides := (ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source)
    let rightSides := (ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)
    let _retainedProof := seam.transport_localTrace_sources secondCut
    left == leftSides && right == rightSides

/-- info: [true, true] -/
#guard_msgs in
#eval pairedLocalSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [true, true] -/
#guard_msgs in
#eval pairedLocalSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Check whole and double-split paired outputs against two indexed face-position lists. -/
private def pairedOutputPositions {first last a b : Canonical} {left right leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing first last a b left right leaves)
    (leftPositions rightPositions : List (Fin leaves.length)) : Option (Nat × Bool) :=
  match pairing with
  | .whole pair => some (0, leftPositions == [pair.left.faceIndex] && rightPositions == [pair.rightFaceIndex])
  | .split _ _ _ _ _ firstPair lastPair =>
      some (1, leftPositions == [firstPair.left.faceIndex, lastPair.left.faceIndex] &&
        rightPositions == [lastPair.rightFaceIndex, firstPair.rightFaceIndex])
  | .leftSplit _ _ _ _ _ _ _ _ _ _ => none
  | .rightSplit _ _ _ _ _ _ _ _ _ _ => none

/-- Classify the actual transported pair's indexed child positions. -/
private def pairedOutputSideChecks (triangle : CoordinateTriangle) (height : Rational) : List (Option (Nat × Bool)) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, height⟩ ⟨3, height⟩ firstCut.leaves
  firstCut.freshIndexedSeamPairs.map fun seam =>
    let retained := secondCut.transportEdgePair seam.pair
    let ordered := retained.ordered
    let left := (ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source)
    let right := (ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)
    pairedOutputPositions retained.pairing left right

/-- info: [some (0, true), none] -/
#guard_msgs in
#eval pairedOutputSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩ 1

/-- info: [some (0, true), some (0, true)] -/
#guard_msgs in
#eval pairedOutputSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩ 1

/-- info: [some (1, true), some (1, true)] -/
#guard_msgs in
#eval pairedOutputSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩ (1 / 2)

/-- Actual pair transport retains both indexed side-position lists in nonmixed cases. -/
example {first last : Canonical} {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    retained.pairing.PairedSidePositions
      ((ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source))
      ((ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)) :=
  seam.transport_pairedSidePositions work

/-- Check the completed pair and loop against both ordered indexed side-position lists. -/
private def completedOutputPositions {first last a b : Canonical} {left right leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing first last a b left right leaves) (completion : pairing.Completion)
    (leftPositions rightPositions : List (Fin leaves.length)) : Nat × Bool :=
  match pairing, completion with
  | .whole pair, _ => (0, leftPositions == [pair.left.faceIndex] && rightPositions == [pair.rightFaceIndex])
  | .split _ _ _ _ _ firstPair lastPair, _ =>
      (1, leftPositions == [firstPair.left.faceIndex, lastPair.left.faceIndex] &&
        rightPositions == [lastPair.rightFaceIndex, firstPair.rightFaceIndex])
  | .leftSplit middle _ _ _ _ _ _ _ _ _, complete =>
      if middle == a then
        (2, leftPositions == [complete.2.faceIndex, complete.1.left.faceIndex] &&
          rightPositions == [complete.1.rightFaceIndex])
      else
        (3, middle == b && leftPositions == [complete.1.left.faceIndex, complete.2.faceIndex] &&
          rightPositions == [complete.1.rightFaceIndex])
  | .rightSplit _ _ _ _ middle _ _ _ _ _, complete =>
      if middle == b then
        (4, leftPositions == [complete.1.left.faceIndex] &&
          rightPositions == [complete.2.faceIndex, complete.1.rightFaceIndex])
      else
        (5, middle == a && leftPositions == [complete.1.left.faceIndex] &&
          rightPositions == [complete.1.rightFaceIndex, complete.2.faceIndex])

/-- Read the completed pair and loop work of original-triangle seams through a second actual cut. -/
private def completedOutputSideChecks (triangle : CoordinateTriangle) (height : Rational) : List (Nat × Bool) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, height⟩ ⟨3, height⟩ firstCut.leaves
  firstCut.freshIndexedSeamPairs.map fun seam =>
    let retained := secondCut.transportEdgePair seam.pair
    let ordered := retained.ordered
    let left := (ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source)
    let right := (ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)
    completedOutputPositions retained.pairing retained.completion left right

/-- info: [(0, true), (5, true)] -/
#guard_msgs in
#eval completedOutputSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩ 1

/-- info: [(0, true), (0, true)] -/
#guard_msgs in
#eval completedOutputSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩ 1

/-- info: [(1, true), (1, true)] -/
#guard_msgs in
#eval completedOutputSideChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩ (1 / 2)

/-- An ordinary client sees the actual completed pair and loop side-position correspondence. -/
example {first last : Canonical} {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    retained.pairing.CompletedSidePositions retained.completion
      ((ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source))
      ((ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)) :=
  seam.transport_completedSidePositions work

/-- Read both original side tags from an actual whole-pair transport result. -/
private def wholeOutputSideTags {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seam : IndexedSeamPair faces) : Option (Nat × Nat × Nat × Nat) :=
  match same : (work.transportEdgePair seam.pair).pairing with
  | .whole pair =>
      let result := seam.transport_wholeIndexed work pair same
      some (result.reverseSide.val.source.val, result.reverseSide.val.first.val,
        result.forwardSide.val.source.val, result.forwardSide.val.first.val)
  | _ => none

/-- Build whole-pair indexed outputs from the original triangle's fresh seams after a second cut. -/
private def twoCutWholeOutputTags (triangle : CoordinateTriangle) : List (Option (Nat × Nat × Nat × Nat)) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  firstCut.freshIndexedSeamPairs.map (wholeOutputSideTags secondCut)

/-- info: [some (0, 2, 1, 1), none] -/
#guard_msgs in
#eval twoCutWholeOutputTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [some (0, 2, 1, 1), some (0, 0, 2, 2)] -/
#guard_msgs in
#eval twoCutWholeOutputTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- The constructed indexed whole output reads back the actual transported coordinate pair. -/
example {first last : Canonical} {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seam : IndexedSeamPair faces) (pair : EdgePair seam.first seam.last work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing = .whole pair) :
    let result := seam.transport_wholeIndexed work pair same
    (⟨result.first, result.last, result.pair⟩ : EdgeCandidate work.leaves) = ⟨seam.first, seam.last, pair⟩ :=
  seam.transport_wholeIndexed_pair work pair same

/-- Read both indexed outputs of an actual double-split pair transport. -/
private def splitOutputSideTags {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seam : IndexedSeamPair faces) : List (Nat × Nat × Nat × Nat) :=
  match same : (work.transportEdgePair seam.pair).pairing with
  | .split middle leftPosition rightPosition onLine distinct firstPair lastPair =>
      let result := seam.transport_splitIndexed work middle leftPosition rightPosition onLine distinct
        firstPair lastPair same
      [result.1, result.2].map fun pair =>
        (pair.reverseSide.val.source.val, pair.reverseSide.val.first.val,
          pair.forwardSide.val.source.val, pair.forwardSide.val.first.val)
  | _ => []

/-- Build indexed double-split pair outputs from fresh seams of the original triangle. -/
private def twoCutSplitOutputTags (triangle : CoordinateTriangle) : List (List (Nat × Nat × Nat × Nat)) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1 / 2⟩ ⟨3, 1 / 2⟩ firstCut.leaves
  firstCut.freshIndexedSeamPairs.map (splitOutputSideTags secondCut)

/-- info: [[(0, 1, 5, 0), (1, 2, 4, 0)], [(1, 0, 8, 0), (2, 0, 7, 0)]] -/
#guard_msgs in
#eval twoCutSplitOutputTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [[], []] -/
#guard_msgs in
#eval twoCutSplitOutputTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- The indexed split outputs read back the actual two transported coordinate pairs. -/
example {first last : Canonical} {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftPosition : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (rightPosition : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level first last middle = 0)
    (distinct : AffineCut.level first last seam.last ≠ AffineCut.level first last seam.first)
    (firstPair : EdgePair middle seam.last work.leaves) (lastPair : EdgePair seam.first middle work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing =
      .split middle leftPosition rightPosition onLine distinct firstPair lastPair) :
    let result := seam.transport_splitIndexed work middle leftPosition rightPosition onLine distinct
      firstPair lastPair same
    ([⟨result.1.first, result.1.last, result.1.pair⟩, ⟨result.2.first, result.2.last, result.2.pair⟩] :
      List (EdgeCandidate work.leaves)) = [⟨middle, seam.last, firstPair⟩, ⟨seam.first, middle, lastPair⟩] :=
  seam.transport_splitIndexed_pairs work middle leftPosition rightPosition onLine distinct firstPair lastPair same

/-- Construct an indexed mixed pair and loop from the exact retained completion. -/
private def mixedOutputSideTags {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seam : IndexedSeamPair faces) : Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  match same : (work.transportEdgePair seam.pair).pairing with
  | .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let result := seam.transport_leftSplitIndexed work middle position onLine distinct firstEdge lastEdge
        rightEdge sign rightFirst rightLast same
      some (result.1.reverseSide.val.source.val, result.1.reverseSide.val.first.val,
        result.1.forwardSide.val.source.val, result.1.forwardSide.val.first.val,
        result.2.side.val.source.val, result.2.side.val.first.val)
  | .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let result := seam.transport_rightSplitIndexed work middle leftEdge sign leftFirst leftLast position onLine
        distinct firstEdge lastEdge same
      some (result.1.reverseSide.val.source.val, result.1.reverseSide.val.first.val,
        result.1.forwardSide.val.source.val, result.1.forwardSide.val.first.val,
        result.2.side.val.source.val, result.2.side.val.first.val)
  | _ => none

/-- Build indexed endpoint pair and loop outputs from original-triangle fresh seams. -/
private def twoCutMixedOutputTags (triangle : CoordinateTriangle) : List (Option (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  firstCut.freshIndexedSeamPairs.map (mixedOutputSideTags secondCut)

/-- info: [none, some (0, 0, 3, 0, 4, 0)] -/
#guard_msgs in
#eval twoCutMixedOutputTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [none, none] -/
#guard_msgs in
#eval twoCutMixedOutputTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Carry an actual mixed endpoint loop through the next retained cut. -/
private def mixedLoopAfterCut {first last nextFirst nextLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (next : LineCuts nextFirst nextLast work.leaves)
    (seam : IndexedSeamPair faces) : Option (Nat × Nat × Nat × Nat) :=
  match same : (work.transportEdgePair seam.pair).pairing with
  | .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let loop := (seam.transport_leftSplitIndexed work middle position onLine distinct firstEdge lastEdge
        rightEdge sign rightFirst rightLast same).2
      let child := loop.transport next
      some (loop.side.val.source.val, loop.side.val.first.val, child.side.val.source.val, child.side.val.first.val)
  | .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let loop := (seam.transport_rightSplitIndexed work middle leftEdge sign leftFirst leftLast position onLine
        distinct firstEdge lastEdge same).2
      let child := loop.transport next
      some (loop.side.val.source.val, loop.side.val.first.val, child.side.val.source.val, child.side.val.first.val)
  | _ => none

/-- Produce an endpoint loop from one original triangle and retain it through a third cut. -/
private def threeCutLoopTags (triangle : CoordinateTriangle) : List (Option (Nat × Nat × Nat × Nat)) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  let thirdCut := LineCuts.build ⟨0, -1⟩ ⟨0, 3⟩ secondCut.leaves
  firstCut.freshIndexedSeamPairs.map (mixedLoopAfterCut secondCut thirdCut)

/-- info: [none, some (4, 0, 4, 0)] -/
#guard_msgs in
#eval threeCutLoopTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [none, none] -/
#guard_msgs in
#eval threeCutLoopTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- An ordinary-import client reads the original loop transport and its selected side. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loop : IndexedLoop faces) :
    (loop.transport work).candidate = ⟨loop.vertex, (work.transportLoop loop.edge).result⟩ ∧
      (loop.transport work).side ∈ (work.transportLoop loop.edge).entry.sideSources loop.side.val.first :=
  ⟨loop.transport_candidate work, loop.transport_side_mem work⟩

/-- Transport two occurrences of an endpoint loop through the actual stored loop batch. -/
private def mixedLoopBatchAfterCut {first last nextFirst nextLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (next : LineCuts nextFirst nextLast work.leaves)
    (seam : IndexedSeamPair faces) : Option (List (Nat × Nat)) :=
  match same : (work.transportEdgePair seam.pair).pairing with
  | .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let loop := (seam.transport_leftSplitIndexed work middle position onLine distinct firstEdge lastEdge
        rightEdge sign rightFirst rightLast same).2
      let loops := [loop, loop]
      let batch := next.loopBatch (loops.map IndexedLoop.candidate)
      some ((IndexedLoop.transportBatch next loops batch).map fun child =>
        (child.side.val.source.val, child.side.val.first.val))
  | .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let loop := (seam.transport_rightSplitIndexed work middle leftEdge sign leftFirst leftLast position onLine
        distinct firstEdge lastEdge same).2
      let loops := [loop, loop]
      let batch := next.loopBatch (loops.map IndexedLoop.candidate)
      some ((IndexedLoop.transportBatch next loops batch).map fun child =>
        (child.side.val.source.val, child.side.val.first.val))
  | _ => none

/-- Retain repeated loop occurrences from an original triangle through a later batch. -/
private def threeCutLoopBatchTags (triangle : CoordinateTriangle) : List (Option (List (Nat × Nat))) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  let thirdCut := LineCuts.build ⟨0, -1⟩ ⟨0, 3⟩ secondCut.leaves
  firstCut.freshIndexedSeamPairs.map (mixedLoopBatchAfterCut secondCut thirdCut)

/-- info: [none, some [(4, 0), (4, 0)]] -/
#guard_msgs in
#eval threeCutLoopBatchTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- An ordinary-import client reads the retained loop batch without dropping duplicates. -/
example {first last : Canonical} {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (loops : List (IndexedLoop faces)) (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) :
    (IndexedLoop.transportBatch work loops batch).map IndexedLoop.candidate = batch.childLoops :=
  IndexedLoop.transportBatch_candidates work loops batch

/-- Transport the actual fresh seam batch through the second retained cut. -/
private def twoCutPairBatchTags (triangle : CoordinateTriangle) : List (Nat × Nat × Nat × Nat) × List (Nat × Nat) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  let seams := firstCut.freshIndexedSeamPairs
  let batch := secondCut.pairBatch (seams.map IndexedSeamPair.candidate)
  let children := IndexedSeamPair.transportBatch secondCut seams batch
  (children.1.map (fun seam => (seam.reverseSide.val.source.val, seam.reverseSide.val.first.val,
    seam.forwardSide.val.source.val, seam.forwardSide.val.first.val)),
    children.2.map (fun loop => (loop.side.val.source.val, loop.side.val.first.val)))

/-- info: ([(0, 2, 1, 1), (0, 0, 3, 0)], [(4, 0)]) -/
#guard_msgs in
#eval twoCutPairBatchTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: ([(0, 2, 1, 1), (0, 0, 2, 2)], []) -/
#guard_msgs in
#eval twoCutPairBatchTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- The actual indexed pair batch reads the original pair and loop output batches. -/
example {first last : Canonical} {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seams : List (IndexedSeamPair faces)) (batch : work.PairBatch (seams.map IndexedSeamPair.candidate)) :
    (IndexedSeamPair.transportBatch work seams batch).1.map IndexedSeamPair.candidate = batch.childPairs ∧
      (IndexedSeamPair.transportBatch work seams batch).2.map IndexedLoop.candidate = batch.childLoops :=
  IndexedSeamPair.transportBatch_readback work seams batch

end TestPurelib.Geometry.TriangleBoxRefinement.IndexedTransport
