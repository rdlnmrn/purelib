module

import TestPurelib.Geometry.TriangleBoxRefinement.IndexedTransport
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.CellArea
import Purelib.Tactic.Ring
meta import Purelib.Geometry.Triangles.BoxRefinement
meta import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import clients for finite corner insertion data. -/

namespace TestPurelib.Geometry.TriangleBoxRefinement

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.ClippedTriangle.Planar
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh

/-- Compare the retained finite face indices by their exact bounded values. -/
local instance {size : Nat} : BEq (Fin size) where
  beq left right := @decide _ (instDecidableEqFin size left right)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle pairedEdgeOccurrences)

/-- The original seam occurrences retain their reversed coordinate endpoints. -/
example {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    sourceCoordinates faces seam.reverseSide.val =
      (sourceCoordinates faces seam.forwardSide.val).swap :=
  seam.reverseSide_coordinates

/-- An ordinary client sees that coordinate-degenerate sides lose their side identity. -/
example (vertex : Canonical) :
    (⟨[], ⟨vertex, vertex, vertex⟩, [], rfl, vertex, .inl rfl⟩ :
      EdgeLocation vertex vertex [⟨vertex, vertex, vertex⟩]) =
    ⟨[], ⟨vertex, vertex, vertex⟩, [], rfl, vertex, .inr (.inr rfl)⟩ :=
  EdgeLocation.collapsed_sides vertex

/-- The three original boundary slots remain distinct for an all-coincident triangle. -/
example (vertex : Canonical) : Function.Injective
    (originalBoundarySource (⟨vertex, vertex, vertex⟩ : CoordinateTriangle)) :=
  originalBoundarySource_injective _

/-- The original indexed boundary reads the exact oriented side of its single triangle. -/
example (triangle : CoordinateTriangle) (side : Fin 3) :
    sourceCoordinates [triangle] (originalBoundarySource triangle side) = coordinateSide triangle side :=
  originalBoundarySource_coordinates triangle side

/-- Cyclic apex selection retains the same indexed original side. -/
example (triangle : CoordinateTriangle) (turn side : Fin 3) :
    coordinateSide (AffineCut.rotate triangle turn) (rotatedSideIndex turn side) = coordinateSide triangle side :=
  rotatedSideIndex_coordinates triangle turn side

/-- An ordinary client reads indexed descendants from the selected retained side trace. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    entry.sideSources side = (entry.sideTrace side).sources := entry.sideSources_trace side

/-- An indexed side supplies the same branch work used by its coordinate trace. -/
example {first last a b opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) (cycle : CyclicFace face a b opposite) :
    (entry.sideTrace side).localTrace cycle = entry.localTrace cycle := entry.sideTrace_localTrace side cycle

/-- An actual crossing-child side is inherited or belongs to a retained indexed seam pair. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    let pairs := entry.indexedCrossingSeamPairs apex branch
    (∃ parent : Fin 3, entry.crossingOutputSide apex branch child side ∈ entry.sideSources parent) ∨
      ∃ pair ∈ [pairs.1, pairs.2],
        (entry.crossingOutputSide apex branch child side).val = pair.forwardSide.val ∨
          (entry.crossingOutputSide apex branch child side).val = pair.reverseSide.val :=
  entry.crossingOutputSide_indexedOrigin apex branch child side

/-- Actual inherited crossing sides do not overlap either direction of a fresh seam. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (parent : Fin 3) (side : IndexedSide work.leaves)
    (member : side ∈ entry.sideSources parent) (seam : Fin 2) :
    side.val ≠ (entry.crossingOutputSeam apex branch seam).1 ∧
      side.val ≠ (entry.crossingOutputSeam apex branch seam).2 :=
  entry.sideSources_disjointCrossingSeam apex branch parent side member seam

/-- An actual inherited child occurrence has a unique original parent side. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : IndexedSide work.leaves)
    (firstParent lastParent : Fin 3) (firstMember : side ∈ entry.sideSources firstParent)
    (lastMember : side ∈ entry.sideSources lastParent) : firstParent = lastParent :=
  entry.crossingSide_uniqueParent apex branch side firstParent lastParent firstMember lastMember

/-- The exact fresh seam and direction are unique for an actual crossing occurrence. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (firstSeam lastSeam : Fin 2)
    (firstReverse lastReverse : Bool)
    (same : (if firstReverse then (entry.crossingOutputSeam apex branch firstSeam).2
      else (entry.crossingOutputSeam apex branch firstSeam).1) =
      (if lastReverse then (entry.crossingOutputSeam apex branch lastSeam).2
      else (entry.crossingOutputSeam apex branch lastSeam).1)) :
    firstSeam = lastSeam ∧ firstReverse = lastReverse :=
  entry.crossingOutputSeam_unique apex branch firstSeam lastSeam firstReverse lastReverse same

/-- A side's edge trace and indexed descendants retain the same output face occurrences. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side) :
    trace.indexedTrace.faceIndices = trace.sources.map (fun item => item.val.source) :=
  trace.indexedTrace_faceIndices

/-- The actual coordinate edge trace retains the indexed descendants of the same original side. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    (entry.traceEdge (CyclicFace.coordinateSide face side)).faceIndices =
      (entry.sideSources side).map (fun item => item.val.source) := entry.traceEdge_sideSources side

/-- A local pair-transport trace lifts to the same original indexed side descendants. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    (entry.localTrace (CyclicFace.coordinateSide face side)).faceIndices.map
        (fun index => (entry.liftLeaf index).val) =
      (entry.sideSources side).map (fun item => item.val.source) := entry.localTrace_sideSources side

/-- A retained side step selects the original face position, even if face values repeat. -/
example {first last : Canonical} {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    {side : IndexedSide faces} (step : work.SideStep side) :
    step.selected.val.entry.index = side.val.source.val := step.selected_index

/-- Batch readback preserves the original side order and uses the same per-side work. -/
example {first last : Canonical} {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    {sides : List (IndexedSide faces)} (batch : work.SideBatch sides) :
    batch.sources = sides.flatMap work.sideDescendants := batch.sources_eq

/-- Read the original perimeter or seam slot selected for a crossing child side. -/
private def crossingClassTag (child side : Fin 3) : Nat × Nat :=
  match classifyCrossingChild child side with
  | .boundary index _ => (0, index.val)
  | .seamFirst index _ => (1, index.val)
  | .seamSecond index _ => (2, index.val)

/-- All nine child-side positions retain their original indexed perimeter or seam slot. -/
private def crossingClassChecks : List (Nat × Nat) :=
  [crossingClassTag 0 0, crossingClassTag 0 1, crossingClassTag 0 2,
    crossingClassTag 1 0, crossingClassTag 1 1, crossingClassTag 1 2,
    crossingClassTag 2 0, crossingClassTag 2 1, crossingClassTag 2 2]

/-- info: [(0, 1), (1, 0), (0, 0), (0, 2), (0, 3), (1, 1), (2, 1), (0, 4), (2, 0)] -/
#guard_msgs in
#eval crossingClassChecks

/-- An ordinary client reads the actual cached coordinates at the retained indexed source. -/
example {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (child side : Fin 3) :
    coordinateSide (cached.child child) side =
      (cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).start,
        cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).finish) :=
  crossingChildSource_coordinates cached child side

/-- The same readback is available from an actual selected cached cut entry. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    coordinateSide (cached.child child) side =
      (cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).start,
        cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).finish) :=
  (entry.classifyCrossingChild apex branch child side).property

/-- Every selected cached crossing child retains its own output position. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    Function.Injective (fun child => (entry.crossingChildPosition apex branch child).val) :=
  entry.crossingChildPosition_injective apex branch

/-- Complete-output source edges retain the original child and side indices. -/
example {first last : Canonical} {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    Function.Injective (fun indices : Fin 3 × Fin 3 =>
      entry.crossingOutputSource apex branch indices.1 indices.2) :=
  entry.crossingOutputSource_injective apex branch

/-- Both occurrences in a lifted pair retain their own bounded output-face indices. -/
example {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (pair : EdgePair a b localWork.val.1) :
    (entry.liftPair pair).left.faceIndex = (entry.liftLeaf pair.left.faceIndex).val ∧
      (entry.liftPair pair).rightFaceIndex = (entry.liftLeaf pair.rightFaceIndex).val :=
  ⟨entry.liftPair_leftIndex pair, entry.liftPair_rightIndex pair⟩

/-- An all-coincident face for checking distinct indexed edge occurrences. -/
private def coincidentFace (vertex : Canonical) : CoordinateTriangle := ⟨vertex, vertex, vertex⟩

/-- Two distinct indexed seam choices cannot be recovered from their shared coordinate-only pair. -/
example (vertex : Canonical) :
    let faces := [coincidentFace vertex, coincidentFace vertex]
    ¬ ∃ decode : EdgeCandidate faces → Fin 3, ∀ seam : IndexedSeamPair faces,
      decode ⟨seam.first, seam.last, seam.pair⟩ = seam.seam.val.1.first :=
  IndexedSeamPair.no_forgetful_side_decoder vertex

/-- Even the entire actual pair transport cannot recover arbitrary erased input side identities. -/
example {lines : List (Canonical × Canonical)} (vertex : Canonical)
    (work : LineSequence lines [coincidentFace vertex, coincidentFace vertex]) :
    let faces := [coincidentFace vertex, coincidentFace vertex]
    ∃ first second : IndexedSeamPair faces,
      (⟨⟨first.first, first.last, first.pair⟩, work.transportPairs [⟨first.first, first.last, first.pair⟩] []⟩ :
          Σ input : EdgeCandidate faces, work.PairTransport [input] []) =
        ⟨⟨second.first, second.last, second.pair⟩, work.transportPairs [⟨second.first, second.last, second.pair⟩] []⟩ ∧
      first.seam.val.1.first ≠ second.seam.val.1.first :=
  IndexedSeamPair.pairTransport_side_ambiguity vertex work

/-- Two whole-cut coincident faces keep their distinct indexed sides in the ordered pair lift. -/
example {first last : Canonical} (vertex : Canonical)
    {leftCut : AffineCut.Cut first last (coincidentFace vertex)}
    {leftWork : {value : Σ leaves, Refinement (coincidentFace vertex) leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut first last (coincidentFace vertex)}
    {rightWork : {value : Σ leaves, Refinement (coincidentFace vertex) leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (ordered : LineCuts.Ordered (coincidentFace vertex) leftCut leftWork
      (coincidentFace vertex) rightCut rightWork work)
    (leftWhole : (cutFace leftCut).1 = [coincidentFace vertex])
    (rightWhole : (cutFace rightCut).1 = [coincidentFace vertex]) :
    let leftCycle : CyclicFace (coincidentFace vertex) vertex vertex vertex := .inl rfl
    let rightCycle : CyclicFace (coincidentFace vertex) vertex vertex vertex := .inl rfl
    let pair := ordered.liftPair (cutWholeEdge (localWork := leftWork) leftWhole leftCycle)
      (cutWholeEdge (localWork := rightWork) rightWhole rightCycle)
    let leftSource := ordered.leftEntry.wholeSideSource leftWhole 0
    let rightSource := ordered.rightEntry.wholeSideSource rightWhole 1
    pair.left.faceIndex = leftSource.source ∧ pair.rightFaceIndex = rightSource.source ∧
      sourceCoordinates work.leaves leftSource = (vertex, vertex) ∧
      sourceCoordinates work.leaves rightSource = (vertex, vertex) ∧
      pair.left.faceIndex.val < pair.rightFaceIndex.val := by
  have retained := ordered.wholeSides_liftPair leftWhole rightWhole 0 1 (.inl rfl) (.inl rfl) rfl rfl
  exact ⟨retained.1, retained.2.1, retained.2.2.1, retained.2.2.2, EdgePair.faceIndices_lt _⟩

/-- Read the complete-output position of the first local leaf at an original cut entry. -/
private def firstLocalPosition {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) : Nat :=
  let selected := work.select index
  let localWork := selected.localWork
  if bound : 0 < localWork.val.1.length then
    (selected.entry.liftLeaf ⟨0, bound⟩).val.val
  else 999

/-- Two cuts retain the two selected source positions in the actual second cut. -/
private def originalTwoCutPositions : Nat × Nat × Nat :=
  let triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  if bound : 1 < firstCut.leaves.length then
    (firstLocalPosition secondCut ⟨0, Nat.zero_lt_of_lt bound⟩,
      firstLocalPosition secondCut ⟨1, bound⟩, secondCut.leaves.length)
  else (999, 999, 999)

/-- info: (0, 1, 5) -/
#guard_msgs in
#eval originalTwoCutPositions

/-- Repeat the two-cut readback with an original loop and a later endpoint line. -/
private def loopTwoCutPositions : Nat × Nat × Nat :=
  let triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 1⟩ [triangle]
  let secondCut := LineCuts.build ⟨0, -1⟩ ⟨0, 1⟩ firstCut.leaves
  if bound : 1 < firstCut.leaves.length then
    (firstLocalPosition secondCut ⟨0, Nat.zero_lt_of_lt bound⟩,
      firstLocalPosition secondCut ⟨1, bound⟩, secondCut.leaves.length)
  else (999, 999, 999)

/-- info: (0, 1, 3) -/
#guard_msgs in
#eval loopTwoCutPositions

/-- Read every output occurrence's original cut-entry and local cached-leaf indices. -/
private def outputOrigins {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (Nat × Nat) :=
  List.ofFn fun position : Fin work.leaves.length =>
    let selected := work.selectOutput position
    (selected.2.2.2.1.index, selected.2.2.2.2.val.val)

/-- Select all outputs of a second actual cut, including an endpoint cut. -/
private def twoCutOutputOrigins : List (Nat × Nat) :=
  let triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  outputOrigins secondCut

/-- info: [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)] -/
#guard_msgs in
#eval twoCutOutputOrigins

/-- Repeated coordinates and a retained loop still select original entry positions. -/
private def loopCutOutputOrigins : List (Nat × Nat) :=
  let triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 1⟩ [triangle]
  let secondCut := LineCuts.build ⟨0, -1⟩ ⟨0, 1⟩ firstCut.leaves
  outputOrigins secondCut

/-- info: [(0, 0), (1, 0), (2, 0)] -/
#guard_msgs in
#eval loopCutOutputOrigins

/-- The selected output reads back the same original bounded occurrence. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (position : Fin work.leaves.length) :
    let selected := work.selectOutput position
    (selected.2.2.2.1.liftLeaf selected.2.2.2.2.val).val = position :=
  (work.selectOutput position).2.2.2.2.property

/-- Every output side of the actual cut has a selected-entry origin. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide work.leaves) :
    let selected := work.selectOutput side.val.source
    let entry := selected.2.2.2.1
    (∃ parent : Fin 3, side ∈ entry.sideSources parent) ∨
      ∃ (apex : AffineCut.Apex first last selected.2.1.original)
        (branch : selected.2.1.classification = .inr (.inr apex)),
        let pairs := entry.indexedCrossingSeamPairs apex branch
        ∃ pair ∈ [pairs.1, pairs.2], side.val = pair.forwardSide.val ∨ side.val = pair.reverseSide.val :=
  work.outputSide_indexedOrigin side

/-- The inherited alternative uses the actual original indexed-side traversal. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide work.leaves) :
    (∃ parent : IndexedSide faces, side ∈ work.sideDescendants parent) ∨
      let selected := work.selectOutput side.val.source
      let entry := selected.2.2.2.1
      ∃ (apex : AffineCut.Apex first last selected.2.1.original)
        (branch : selected.2.1.classification = .inr (.inr apex)),
        let pairs := entry.indexedCrossingSeamPairs apex branch
        ∃ pair ∈ [pairs.1, pairs.2], side.val = pair.forwardSide.val ∨ side.val = pair.reverseSide.val :=
  work.outputSide_descendant_or_fresh side

/-- Both output-side origins use the actual cut traversal's retained work. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide work.leaves) :
    (∃ parent : IndexedSide faces, side ∈ work.sideDescendants parent) ∨
      ∃ pair ∈ work.freshIndexedSeamPairs, side.val = pair.forwardSide.val ∨ side.val = pair.reverseSide.val :=
  work.outputSide_descendant_or_freshPair side

/-- A retained loop side has exactly its actual transported loop as descendant. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loop : IndexedLoop faces) :
    work.sideDescendants loop.side = [(loop.transport work).side] :=
  loop.sideDescendants_transport work

/-- The retained loop batch covers the full descendant list of each input loop. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loops : List (IndexedLoop faces))
    (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) (loop : IndexedLoop faces)
    (member : loop ∈ loops) :
    ∃ child ∈ IndexedLoop.transportBatch work loops batch,
      work.sideDescendants loop.side = [child.side] :=
  IndexedLoop.transportBatch_sideDescendants work loops batch loop member

/-- The actual indexed pair step retains each old loop's full side traversal. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (loop : IndexedLoop faces) (member : loop ∈ indexedLoops) :
    ∃ child ∈ (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val.2,
      cut.sideDescendants loop.side = [child.side] :=
  cut.indexedPairStep_loop_sideDescendants pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead
    loop member

/-- The actual indexed pair step covers both original sides of each supplied seam. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (seam : IndexedSeamPair faces) (seamMember : seam ∈ seams) (side : IndexedSide cut.leaves)
    (sideMember : side ∈ cut.sideDescendants seam.reverseSide ∨ side ∈ cut.sideDescendants seam.forwardSide) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side :=
  cut.indexedPairStep_seam_sideDescendants pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead
    seam seamMember side sideMember

/-- Carry the actual first-cut indexed seams through a retained two-line sequence. -/
private def threeCutSequenceTags (triangle : CoordinateTriangle) : List (Nat × Nat × Nat × Nat) × List (Nat × Nat) :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let lines := [(⟨-1, 1⟩, ⟨3, 1⟩), (⟨0, -1⟩, ⟨0, 3⟩)]
  let sequence := LineSequence.build lines firstCut.leaves
  let seams := firstCut.freshIndexedSeamPairs
  let transport := sequence.transportPairs (seams.map IndexedSeamPair.candidate) []
  let result := transport.indexedOutputs seams [] rfl rfl
  (result.val.1.map (fun seam => (seam.reverseSide.val.source.val, seam.reverseSide.val.first.val,
      seam.forwardSide.val.source.val, seam.forwardSide.val.first.val)),
    result.val.2.map (fun loop => (loop.side.val.source.val, loop.side.val.first.val)))

/-- info: ([(0, 2, 1, 1), (0, 0, 3, 0)], [(4, 0)]) -/
#guard_msgs in
#eval threeCutSequenceTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: ([(0, 2, 1, 1), (0, 0, 2, 2)], []) -/
#guard_msgs in
#eval threeCutSequenceTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- An ordinary-import client retains exact readback of the original sequence output. -/
example {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport work pairs loops) (seams : List (IndexedSeamPair faces))
    (indexedLoops : List (IndexedLoop faces)) (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) :
    let result := transport.indexedOutputs seams indexedLoops pairsRead loopsRead
    result.val.1.map IndexedSeamPair.candidate = transport.resultPairs ∧
      result.val.2.map IndexedLoop.candidate = transport.resultLoops :=
  (transport.indexedOutputs seams indexedLoops pairsRead loopsRead).property

/-- Read boundary, pair and loop occurrence tags from an original triangle and all its cut caches. -/
private def originalIncidenceTags (triangle : CoordinateTriangle) :
    List (Nat × List (Nat × Nat)) × List (Nat × Nat × Nat × Nat) × List (Nat × Nat) :=
  let lines := [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let sequence := LineSequence.build lines [triangle]
  let retained := sequence.originalIncidenceWork
  let boundary := retained.boundaries.map (fun group =>
    (group.1.val, group.2.map fun side => (side.val.source.val, side.val.first.val)))
  let seams := retained.indexedSeams
  (boundary, seams.1.map (fun seam => (seam.reverseSide.val.source.val, seam.reverseSide.val.first.val,
    seam.forwardSide.val.source.val, seam.forwardSide.val.first.val)),
    seams.2.map (fun loop => (loop.side.val.source.val, loop.side.val.first.val)))

/-- info: ([(0, [(0, 1), (1, 2)]), (1, [(1, 0), (4, 1)]), (2, [(2, 1), (3, 2)])],
  [(0, 2, 1, 1), (0, 0, 3, 0), (2, 2, 3, 1), (2, 0, 4, 2)], [(4, 0)]) -/
#guard_msgs in
#eval originalIncidenceTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: ([(0, [(0, 1), (1, 2)]), (1, [(1, 0), (2, 0)]), (2, [(2, 1)])], [(0, 2, 1, 1), (0, 0, 2, 2)], []) -/
#guard_msgs in
#eval originalIncidenceTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Compare actual indexed boundary occurrences with all retained pair and loop occurrences. -/
private def originalIncidenceSeparated (triangle : CoordinateTriangle) : Bool :=
  let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]
  let retained := work.originalIncidenceWork
  let position (side : IndexedSide work.leaves) := (side.val.source.val, side.val.first.val)
  (List.ofFn fun original : Fin 3 => retained.boundarySides original).all fun sides =>
    sides.all fun side =>
      retained.indexedSeams.1.all (fun pair =>
        position side != position pair.reverseSide && position side != position pair.forwardSide) &&
      retained.indexedSeams.2.all (fun loop => position side != position loop.side)

/-- info: [true, true] -/
#guard_msgs in
#eval [originalIncidenceSeparated ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩,
  originalIncidenceSeparated ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩]

/-- Every indexed side after the actual two cuts has an original retained incidence. -/
example (triangle : CoordinateTriangle)
    (side : IndexedSide (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]).leaves) :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]
    let retained := work.originalIncidenceWork
    (∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
      (∃ pair ∈ retained.indexedSeams.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ retained.indexedSeams.2, side = loop.side :=
  (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]).originalIncidenceWork.cover side

/-- The actual two-cut output cannot assign one side to two original boundary indices. -/
example (triangle : CoordinateTriangle)
    (side : IndexedSide (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]).leaves)
    (first last : Fin 3)
    (firstMember : side ∈ (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [triangle]).originalIncidenceWork.boundarySides first)
    (lastMember : side ∈ (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [triangle]).originalIncidenceWork.boundarySides last) : first = last :=
  LineSequence.OriginalIncidenceWork.boundarySides_unique
    ((LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]).originalIncidenceWork)
    first last side firstMember lastMember

/-- The actual two-cut boundary descendants have no repeated indexed occurrences. -/
example (triangle : CoordinateTriangle) :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]
    (work.sideDescendants (originalBoundarySides triangle)).Nodup :=
  (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]).originalBoundarySides_nodup

/-- Every retained boundary side is separate from pair and loop outputs of both actual cuts. -/
example (triangle : CoordinateTriangle)
    (side : IndexedSide (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [triangle]).leaves)
    (original : Fin 3)
    (member : side ∈ (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [triangle]).originalIncidenceWork.boundarySides original) :
    let retained := (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [triangle]).originalIncidenceWork
    ¬ ((∃ pair ∈ retained.indexedSeams.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ retained.indexedSeams.2, side = loop.side) :=
  (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [triangle]).originalIncidenceWork.boundarySides_separate original side member

/-- Inherited output sides retain a unique original face and corner occurrence. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (firstParent lastParent : IndexedSide faces)
    (side : IndexedSide work.leaves) (firstMember : side ∈ work.sideDescendants firstParent)
    (lastMember : side ∈ work.sideDescendants lastParent) : firstParent = lastParent :=
  work.sideDescendants_uniqueParent firstParent lastParent side firstMember lastMember

/-- A non-boundary output side has a retained loop or distinct reversed seam occurrence. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (side : IndexedSide work.leaves)
    (notBoundary : ∀ original : Fin 3, side ∉ work.originalIncidenceWork.boundarySides original) :
    let retained := work.originalIncidenceWork
    (∃ loop ∈ retained.indexedSeams.2, side = loop.side) ∨
      ∃ pair ∈ retained.indexedSeams.1, ∃ reverse : Bool,
        side = pair.side reverse ∧
          sourceCoordinates work.leaves (pair.oppositeSide reverse).val =
            (sourceCoordinates work.leaves side.val).swap ∧
          side.val ≠ (pair.oppositeSide reverse).val :=
  work.originalIncidenceWork.neighbor_or_loop side notBoundary

/-- Non-boundary sides use bounded positions in the actual retained pair or loop bank. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (side : IndexedSide work.leaves)
    (notBoundary : ∀ original : Fin 3, side ∉ work.originalIncidenceWork.boundarySides original) :
    let retained := work.originalIncidenceWork
    (∃ index : Fin retained.indexedSeams.2.length,
      side = (retained.indexedSeams.2[index.val]'index.isLt).side) ∨
    ∃ (index : Fin retained.indexedSeams.1.length) (reverse : Bool),
      side = (retained.indexedSeams.1[index.val]'index.isLt).side reverse ∧
      sourceCoordinates work.leaves (retained.oppositeSide index reverse).val =
        (sourceCoordinates work.leaves side.val).swap ∧
      side.val ≠ (retained.oppositeSide index reverse).val :=
  work.originalIncidenceWork.neighbor_or_loop_indexed side notBoundary

/-- A selected actual seam occurrence supplies its distinct reversed neighbor. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (index : Fin work.originalIncidenceWork.indexedSeams.1.length)
    (reverse : Bool) :
    let retained := work.originalIncidenceWork
    let selected := retained.indexedSeams.1[index.val]'index.isLt
    sourceCoordinates work.leaves (retained.oppositeSide index reverse).val =
        (sourceCoordinates work.leaves (selected.side reverse).val).swap ∧
      (selected.side reverse).val ≠ (retained.oppositeSide index reverse).val :=
  work.originalIncidenceWork.oppositeSide_spec index reverse

/-- Enumerate the actual zero-length face sides after the two cuts. -/
private def originalLoopTags (triangle : CoordinateTriangle) : List (Nat × Nat) :=
  let lines := [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let leaves := (LineSequence.build lines [triangle]).leaves
  ((List.ofFn fun face : Fin leaves.length =>
    (List.ofFn fun side : Fin 3 =>
      let coordinates := coordinateSide (leaves[face.val]'face.isLt) side
      (face.val, side.val, coordinates.1 == coordinates.2))).flatten.filter (fun value => value.2.2)).map
      (fun value => (value.1, value.2.1))

/-- info: [(4, 0)] -/
#guard_msgs in
#eval originalLoopTags ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

attribute [local irreducible] LineSequence.build LineSequence.originalIncidenceWork in
/-- The actual two-cut endpoint example has unique boundary or internal side positions. -/
example (side : IndexedSide (LineSequence.build
    [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).leaves) :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    let bank := IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2
    (∃ original : Fin 3, side ∈ retained.boundarySides original ∧
      (∀ other : Fin 3, side ∈ retained.boundarySides other → original = other) ∧ side ∉ bank) ∨
    (∃ index : Fin bank.length, side = bank[index.val]'index.isLt ∧
      (∀ other : Fin bank.length, side = bank[other.val]'other.isLt → index = other) ∧
      ∀ original : Fin 3, side ∉ retained.boundarySides original) :=
  (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).originalIncidenceWork.classify_unique side

/-- The ordinary-import obstruction retains the actual loop and excludes original boundary ancestry. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    (retained.indexedSeams.2.map fun loop => (loop.side.val.source.val, loop.side.val.first.val)) = [(4, 0)] ∧
      (4, 0) ∉ (retained.boundaries.flatMap fun group =>
        group.2.map fun side => (side.val.source.val, side.val.first.val)) :=
  ⟨LineSequence.endpointCut_loopObstruction.1, LineSequence.endpointCut_loopObstruction.2.1⟩

/-- The loop obstruction retains its actual bank index and its original face and side slots. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    ∃ index : Fin retained.indexedSeams.2.length,
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      loop.side.val.source.val = 4 ∧ loop.side.val.first.val = 0 ∧
      (∀ original : Fin 3, loop.side ∉ retained.boundarySides original) ∧
      ∀ opposite : IndexedSide work.leaves,
        sourceCoordinates work.leaves opposite.val = (sourceCoordinates work.leaves loop.side.val).swap →
          opposite.val = loop.side.val :=
  LineSequence.endpointCut_indexedLoopObstruction

/-- Every other indexed face side in the same actual output has distinct endpoints. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    ∀ (face : Fin work.leaves.length) (side : Fin 3), face.val ≠ 4 ∨ side.val ≠ 0 →
      let ends := coordinateSide (work.leaves[face.val]'face.isLt) side
      ends.1 ≠ ends.2 :=
  LineSequence.endpointCut_loopObstruction.2.2.1

/-- Any reversed zero-length side in the actual output is the same indexed occurrence. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    ∀ (side opposite : IndexedSide work.leaves),
      (sourceCoordinates work.leaves side.val).1 = (sourceCoordinates work.leaves side.val).2 →
      sourceCoordinates work.leaves opposite.val = (sourceCoordinates work.leaves side.val).swap →
      opposite.val = side.val :=
  LineSequence.endpointCut_loopObstruction.2.2.2

/-- A selected actual collapsed-loop face contributes zero to the actual box-cut area. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (box : Box)
    (index : Fin work.originalIncidenceWork.indexedSeams.2.length) :
    let loop := work.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt
    cellArea box loop.edge.face = 0 :=
  cellArea_zero_triangle
    box _ (work.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt).faceArea_zero

/-- An actual retained loop face can be removed from its exact signed refinement sum. -/
example {original : CoordinateTriangle} {faces : List CoordinateTriangle} (loop : IndexedLoop faces)
    (refinement : Refinement original faces) :
    CoordinateFan.areaSum (loop.edge.before ++ loop.edge.after) =
      coordinateTriangleArea original.first original.second original.third :=
  loop.refinement_area_remove refinement

/-- Enumerate the actual fresh seam indices after each of the two retained cuts. -/
private def freshSeamCounts (triangle : CoordinateTriangle) : Nat × Nat :=
  let firstCut := LineCuts.build ⟨1, -1⟩ ⟨1, 3⟩ [triangle]
  let secondCut := LineCuts.build ⟨-1, 1⟩ ⟨3, 1⟩ firstCut.leaves
  (firstCut.freshIndexedSeams.length, secondCut.freshIndexedSeams.length)

/-- info: (2, 2) -/
#guard_msgs in
#eval freshSeamCounts ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: (2, 0) -/
#guard_msgs in
#eval freshSeamCounts ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Count the fresh indexed seams retained at every stage of the actual sequence. -/
private def seamStageCounts {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)} :
    LineSequence.SeamPairTransport work pairs loops → List Nat
  | .nil _ _ => []
  | .cons _ _ _ _ fresh remaining => fresh.val.length :: seamStageCounts remaining

/-- Begin with one original triangle and no assumed pair or loop bank. -/
private def originalSeamTransport (triangle : CoordinateTriangle) : List Nat × Nat × Nat :=
  let lines : List (Canonical × Canonical) :=
    [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let work := LineSequence.build lines [triangle]
  let retained := work.transportSeamPairs [] []
  (seamStageCounts retained, retained.resultPairs.length, retained.resultLoops.length)

/-- info: ([2, 2], 4, 1) -/
#guard_msgs in
#eval originalSeamTransport ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: ([2, 0], 2, 0) -/
#guard_msgs in
#eval originalSeamTransport ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Read every indexed descendant of the three original sides after the same two cuts. -/
private def originalBoundaryReadback (triangle : CoordinateTriangle) : List (List (Nat × Nat × Nat)) :=
  let lines : List (Canonical × Canonical) :=
    [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let work := LineSequence.build lines [triangle]
  List.ofFn fun original : Fin 3 =>
    (work.originalBoundaryDescendants original).map
      (fun side => (side.val.source.val, side.val.first.val, side.val.last.val))

/-- info: [[(0, 1, 2), (1, 2, 0)], [(1, 0, 1), (4, 1, 2)], [(2, 1, 2), (3, 2, 0)]] -/
#guard_msgs in
#eval originalBoundaryReadback ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [[(0, 1, 2), (1, 2, 0)], [(1, 0, 1), (2, 0, 1)], [(2, 1, 2)]] -/
#guard_msgs in
#eval originalBoundaryReadback ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Read the actual oriented endpoints grouped by their original boundary side. -/
private def originalBoundaryCoordinates (triangle : CoordinateTriangle) : List (List (Canonical × Canonical)) :=
  let lines : List (Canonical × Canonical) :=
    [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let work := LineSequence.build lines [triangle]
  List.ofFn fun original : Fin 3 =>
    (work.originalBoundaryDescendants original).map (fun side => sourceCoordinates work.leaves side.val)

/-- The two cuts preserve original-side order and the degenerate original loop. -/
private def originalBoundaryCoordinateChecks : List Bool :=
  let zero : Canonical := ⟨0, 0⟩
  let midBottom : Canonical := ⟨1, 0⟩
  let right : Canonical := ⟨2, 0⟩
  let middle : Canonical := ⟨1, 1⟩
  let midLeft : Canonical := ⟨0, 1⟩
  let top : Canonical := ⟨0, 2⟩
  [originalBoundaryCoordinates ⟨zero, right, top⟩ ==
      [[(zero, midBottom), (midBottom, right)], [(right, middle), (middle, top)],
        [(top, midLeft), (midLeft, zero)]],
    originalBoundaryCoordinates ⟨zero, right, zero⟩ ==
      [[(zero, midBottom), (midBottom, right)], [(right, midBottom), (midBottom, zero)], [(zero, zero)]]]

/-- info: [true, true] -/
#guard_msgs in
#eval originalBoundaryCoordinateChecks

/-- Read the original face index and whole/crossing branch of each retained side step. -/
private def sideBatchReadback {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {sides : List (IndexedSide faces)} :
    work.SideBatch sides → List (Nat × Nat)
  | .nil => []
  | .cons _ step remaining =>
      let selected := step.val.selected.val
      let tag := match step.val.trace.val with
        | .whole _ _ _ => 0
        | .crossing _ _ => 1
      (selected.entry.index, tag) :: sideBatchReadback remaining

/-- Read the retained selected-entry indices and branch tags at each line cut. -/
private def sideTransportReadback {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {sides : List (IndexedSide faces)} :
    work.SideTransport sides → List (List (Nat × Nat))
  | .nil _ => []
  | .cons _ _ batch remaining => sideBatchReadback batch.val :: sideTransportReadback remaining

/-- Check output face occurrences of every retained indexed side trace in a cut batch. -/
private def sideBatchIndexedChecks {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {sides : List (IndexedSide faces)} :
    work.SideBatch sides → List Bool
  | .nil => []
  | .cons side step remaining =>
      let branch := step.val.trace.val
      let entry := step.val.selected.val.entry
      let cycle := CyclicFace.coordinateSide step.val.selected.val.face side.val.first
      let localPositions := (entry.localTrace cycle).faceIndices.map (fun index => (entry.liftLeaf index).val)
      (branch.indexedTrace.faceIndices == step.val.sources.map (fun item => item.val.source) &&
        (branch.traceEdge cycle).faceIndices == branch.indexedTrace.faceIndices &&
        localPositions == branch.indexedTrace.faceIndices) :: sideBatchIndexedChecks remaining

/-- Check every retained indexed side at every actual cut in the sequence. -/
private def sideTransportIndexedChecks {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {sides : List (IndexedSide faces)} :
    work.SideTransport sides → List (List Bool)
  | .nil _ => []
  | .cons _ _ batch remaining => sideBatchIndexedChecks batch.val :: sideTransportIndexedChecks remaining

/-- Check all original boundary occurrences across two retained cuts. -/
private def originalBoundaryIndexedChecks (triangle : CoordinateTriangle) : List (List (List Bool)) :=
  let lines : List (Canonical × Canonical) :=
    [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let work := LineSequence.build lines [triangle]
  List.ofFn fun side : Fin 3 => sideTransportIndexedChecks (work.originalBoundaryTransport side)

/-- info: [[[true], [true, true]], [[true], [true, true]], [[true], [true]]] -/
#guard_msgs in
#eval originalBoundaryIndexedChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [[[true], [true, true]], [[true], [true, true]], [[true], [true]]] -/
#guard_msgs in
#eval originalBoundaryIndexedChecks ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- Inspect each original side's retained selection and branch at both actual cuts. -/
private def originalBoundaryTraceReadback (triangle : CoordinateTriangle) : List (List (List (Nat × Nat))) :=
  let lines : List (Canonical × Canonical) :=
    [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
  let work := LineSequence.build lines [triangle]
  List.ofFn fun side : Fin 3 => sideTransportReadback (work.originalBoundaryTransport side)

/-- info: [[[(0, 1)], [(0, 0), (1, 0)]], [[(0, 1)], [(1, 0), (2, 1)]], [[(0, 1)], [(2, 1)]]] -/
#guard_msgs in
#eval originalBoundaryTraceReadback ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- info: [[[(0, 1)], [(0, 0), (1, 0)]], [[(0, 1)], [(1, 0), (2, 0)]], [[(0, 1)], [(2, 0)]]] -/
#guard_msgs in
#eval originalBoundaryTraceReadback ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

/-- An ordinary-import client replays the actual retained crossing through its original face. -/
example {original triangle : CoordinateTriangle} {first last : Canonical}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (before after : List CoordinateTriangle) (previous : Refinement original (before ++ triangle :: after)) :
    Refinement original (before ++ cached.children.2.2 :: cached.children.1 :: cached.children.2.1 :: after) :=
  Refinement.replayCut cached before after previous

/-- The actual cached patch classifies every indexed original child-edge occurrence. -/
example {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (edge : OrientedEdge 5)
    (member : edge ∈ [TriangleCut.faces 0, TriangleCut.faces 1, TriangleCut.faces 2].flatMap
      OrientedTriangle.boundary) :
    edge ∈ TriangleCut.boundary ∨ edge ∈ pairedEdgeOccurrences [⟨1, 4⟩, ⟨3, 1⟩] :=
  crossingPatch_edge_case cached edge member

/-- An ordinary client reads the factory identity of the actual retained crossing cache. -/
example {first last : Canonical} {triangle : CoordinateTriangle} (cut : AffineCut.Cut first last triangle)
    (apex : AffineCut.Apex first last cut.original) (branch : cut.classification = .inr (.inr apex)) :
    cutCrossingCache cut apex branch = AffineCut.acquireCrossing first last cut.original apex :=
  cutCrossingCache_factory cut apex branch

/-- An ordinary client removes a bounded boundary vertex while retaining its degenerate face occurrence. -/
example {original : CoordinateTriangle} (before between after : List CoordinateTriangle)
    (apex first middle last : Canonical) (left right : CoordinateTriangle)
    (leftCycle : CyclicFace left apex first middle) (rightCycle : CyclicFace right apex middle last)
    (position : DiagonalCrossing.SegmentPosition middle first last)
    (previous : Refinement original (before ++ (left :: (between ++ right :: after)))) :
    Refinement original (before ++ ((⟨apex, first, last⟩ : CoordinateTriangle) ::
      (between ++ (⟨first, middle, last⟩ : CoordinateTriangle) :: after))) :=
  Refinement.boundaryPeel before between after apex first middle last left right leftCycle rightCycle position previous

/-- Flip the actual two box triangles through their original diagonal midpoint. -/
example {original : CoordinateTriangle} (box : Box) (before between after : List CoordinateTriangle) :
    let c := Corners.sideStart box
    Refinement original (before ++ ((⟨c 0, c 1, c 2⟩ : CoordinateTriangle) ::
      (between ++ (⟨c 0, c 2, c 3⟩ : CoordinateTriangle) :: after))) →
    Refinement original (before ++ ((⟨c 0, c 1, c 3⟩ : CoordinateTriangle) ::
      (between ++ (⟨c 1, c 2, c 3⟩ : CoordinateTriangle) :: after))) := by
  dsimp only
  intro previous
  exact .flip before between after _ _ _ _
    ⟨_, _, _, _, .inl rfl, .inl rfl, .inl rfl, .inl rfl, DiagonalCrossing.box box⟩ previous

/- The original unit box crossing retains both actual half-diagonal parameters. -/
/-- info: true -/
#guard_msgs in
#eval (DiagonalCrossing.box Box.unit).firstTime == (1 / 2 : Rational) &&
  (DiagonalCrossing.box Box.unit).secondTime == (1 / 2 : Rational)

/-- Every original box corner acquires its actual original-triangle insertion position. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) :
    ∀ i : Fin 4, Insertion (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third) :=
  cornerInsertion box triangle inside

/-- Each retained edge fraction is bounded, and the interior branch keeps its original point. -/
example {query a b c : Point Rational} (site : Insertion query a b c) :
    (∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) b time c = query) ∨
    (∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) c time a = query) ∨
    (∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) a time b = query) ∨
    (∃ value : InteriorPoint a b c, value.point = query) := by
  cases site with
  | secondThird time lower upper reading => exact .inl ⟨time, lower, upper, reading⟩
  | thirdFirst time lower upper reading => exact .inr (.inl ⟨time, lower, upper, reading⟩)
  | firstSecond time lower upper reading => exact .inr (.inr (.inl ⟨time, lower, upper, reading⟩))
  | interior value reading => exact .inr (.inr (.inr ⟨value, reading⟩))

/-- Read the branch and exact retained edge fraction for a unit-triangle weight triple. -/
private def inspect (a b c : Rational) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (sum : a + b + c = 1) : Nat × Rational :=
  let first : Point Rational := ⟨0, 0⟩
  let second : Point Rational := ⟨1, 0⟩
  let third : Point Rational := ⟨0, 1⟩
  let query := Affine.affineCombinationThree a first b second c third
  let weights : LiesOnTriangle.Weights query first second third := ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, sum, rfl⟩
  match insertion weights with
  | .secondThird time _ _ _ => (0, time)
  | .thirdFirst time _ _ _ => (1, time)
  | .firstSecond time _ _ _ => (2, time)
  | .interior _ _ => (3, 0)

/-- All original edges, a vertex tie and a strict interior retain their actual branches. -/
private def checks : List Bool :=
  [inspect 0 (1 / 2) (1 / 2) (by decide) (by decide) (by decide) (by decide) == (0, 1 / 2),
   inspect (1 / 2) 0 (1 / 2) (by decide) (by decide) (by decide) (by decide) == (1, 1 / 2),
   inspect (1 / 2) (1 / 2) 0 (by decide) (by decide) (by decide) (by decide) == (2, 1 / 2),
   inspect 1 0 0 (by decide) (by decide) (by decide) (by decide) == (1, 1),
   inspect (1 / 3) (1 / 3) (1 / 3) (by decide) (by decide) (by decide) (by decide) == (3, 0)]

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval checks

/-- A production client selects an original child from exact parent weights and a retained split point. -/
example {a b c middle query : Point Rational} (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : middle = Affine.affineCombination (1 - time) a time b)
    (weights : LiesOnTriangle.Weights query a b c) :
    { index : Fin 2 // EdgeChild a b c middle query index } :=
  edgeSelect time lower upper middle_eq weights

/-- Read the selected original child for a bounded split and retained unit-triangle weights. -/
private def inspectSplit (time a b c : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a + b + c = 1) : Nat :=
  let first : Point Rational := ⟨0, 0⟩
  let second : Point Rational := ⟨1, 0⟩
  let third : Point Rational := ⟨0, 1⟩
  let query := Affine.affineCombinationThree a first b second c third
  let weights : LiesOnTriangle.Weights query first second third := ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, sum, rfl⟩
  (edgeSelect time lower upper rfl weights).val.val

/-- Endpoint splits and both strict children keep their selected original occurrence. -/
private def splitChecks : List Nat :=
  [inspectSplit 0 (1 / 2) (1 / 2) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   inspectSplit 1 (1 / 2) (1 / 2) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   inspectSplit (1 / 2) (3 / 4) (1 / 4) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   inspectSplit (1 / 2) (1 / 4) (3 / 4) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- info: [1, 0, 0, 1] -/
#guard_msgs in
#eval splitChecks

/-- Arbitrary bounded splits preserve the original closed triangle exactly. -/
example {a b c middle query : Point Rational} (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : middle = Affine.affineCombination (1 - time) a time b) :
    LiesOnTriangle query a b c ↔ ∃ index : Fin 2, EdgeChild a b c middle query index :=
  edge_partition time lower upper middle_eq

/-- An original box-corner position constructs its ordered original-coordinate children. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) (i : Fin 4) :
    List CoordinateTriangle :=
  children triangle (Corners.sideStart box i) (cornerInsertion box triangle inside i)

/-- Every classified original box corner yields ordered children covering the exact original triangle. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third))
    (i : Fin 4) (query : Point Rational) :
    FaceContains triangle query ↔
      ∃ face ∈ children triangle (Corners.sideStart box i) (cornerInsertion box triangle inside i),
        FaceContains face query :=
  children_cover triangle (Corners.sideStart box i) (cornerInsertion box triangle inside i) query

/-- The original positively oriented unit coordinate triangle. -/
private def unitTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- Inspect the last local step of an arbitrary retained refinement. -/
private def endsCyclic {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) : Bool :=
  match work with
  | .cyclic .. => true
  | _ => false

/-- Classify and replay an actual cut through the unit triangle. -/
private def affineReplayCheck : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  match AffineCut.classify first last unitTriangle with
  | .inr (.inr apex) =>
      let cached := AffineCut.acquireCrossing first last unitTriangle apex
      let work := Refinement.replayCut cached [] [] .original
      endsCyclic work
  | _ => false

/-- info: true -/
#guard_msgs in
#eval affineReplayCheck

/-- Inspect the paired child edges of two actual classifications and their retained caches. -/
private def sharedCrossingCheck (endpoint expected : Canonical) : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, endpoint, ⟨0, 1⟩⟩
  let right : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, -1⟩, endpoint⟩
  match AffineCut.classify first last left, AffineCut.classify first last right with
  | .inr (.inr leftApex), .inr (.inr rightApex) =>
      let leftCut := AffineCut.acquireCrossing first last left leftApex
      let rightCut := AffineCut.acquireCrossing first last right rightApex
      if same : leftCut.original.first = rightCut.original.first ∧
          leftCut.original.second = rightCut.original.third then
        let pairs := crossingSharedEdges leftCut rightCut same
        let reversedOrder := crossingSharedLastEdges rightCut leftCut ⟨same.1.symm, same.2.symm⟩
        leftCut.point 0 == expected && rightCut.point 1 == expected &&
          pairs.1.left.before.length == 1 && pairs.1.right.before.length == 2 &&
          pairs.2.left.before.length == 2 && pairs.2.right.before.length == 0 &&
          reversedOrder.1.left.before.length == 0 && reversedOrder.1.right.before.length == 4 &&
          reversedOrder.2.left.before.length == 1 && reversedOrder.2.right.before.length == 2
      else false
  | _, _ => false

/- A strict shared crossing and an endpoint crossing retain their actual ordered child pairs. -/
/-- info: [true, true] -/
#guard_msgs in
#eval [sharedCrossingCheck ⟨0, 0⟩ ⟨1 / 2, 0⟩,
  sharedCrossingCheck ⟨1 / 2, 0⟩ ⟨1 / 2, 0⟩]

/-- Classify both sides of a strictly crossed edge with opposite cached apex endpoints. -/
private def reversedCrossingCheck : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  let right : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, -1⟩⟩
  match AffineCut.classify first last left, AffineCut.classify first last right with
  | .inr (.inr leftApex), .inr (.inr rightApex) =>
      let leftCut := AffineCut.acquireCrossing first last left leftApex
      let rightCut := AffineCut.acquireCrossing first last right rightApex
      if opposite : leftCut.original.first = rightCut.original.second ∧
          leftCut.original.second = rightCut.original.first then
        let pairs := crossingReverseEdges leftCut rightCut opposite
        leftCut.point 0 == (⟨1 / 2, 0⟩ : Canonical) && rightCut.point 0 == leftCut.point 0 &&
          pairs.1.left.before.length == 1 && pairs.1.right.before.length == 3 &&
          pairs.2.left.before.length == 2 && pairs.2.right.before.length == 1
      else false
  | _, _ => false

/- Reversed apexes retain their original opposite orientations and ordered occurrence positions. -/
/-- info: true -/
#guard_msgs in
#eval reversedCrossingCheck

/-- Inspect reversed cached apexes when both occurrences use their last cyclic side. -/
private def reversedLastCrossingCheck : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
  let right : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 0⟩⟩
  match AffineCut.classify first last left, AffineCut.classify first last right with
  | .inr (.inr leftApex), .inr (.inr rightApex) =>
      let leftCut := AffineCut.acquireCrossing first last left leftApex
      let rightCut := AffineCut.acquireCrossing first last right rightApex
      if opposite : leftCut.original.first = rightCut.original.third ∧
          leftCut.original.third = rightCut.original.first then
        let pairs := crossingReverseLastEdges leftCut rightCut opposite
        leftCut.point 1 == (⟨1 / 2, 0⟩ : Canonical) && rightCut.point 1 == leftCut.point 1 &&
          pairs.1.left.before.length == 0 && pairs.1.right.before.length == 3 &&
          pairs.2.left.before.length == 1 && pairs.2.right.before.length == 1
      else false
  | _, _ => false

/- Both last-side crossings preserve their distinct original occurrence positions. -/
/-- info: true -/
#guard_msgs in
#eval reversedLastCrossingCheck

/-- Execute an endpoint cut alongside a separately classified uncut opposite face. -/
private def endpointUncutCheck (lastSide : Bool) : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := if lastSide then
    ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1 / 2, 0⟩⟩ else ⟨⟨1, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1⟩⟩
  match AffineCut.classify first last left with
  | .inr (.inr apex) =>
      let cached := AffineCut.acquireCrossing first last left apex
      if lastSide then
        let uncut : CoordinateTriangle := ⟨cached.original.first, cached.original.third, ⟨2, -1⟩⟩
        match AffineCut.classify first last uncut with
        | .inr (.inl _) =>
            let edge : EdgeLocation cached.original.first cached.original.third [uncut] :=
              ⟨[], uncut, [], rfl, ⟨2, -1⟩, .inl rfl⟩
            if endpoint : cached.time 1 = 1 then
              let result := crossingLastEndpointEdge cached edge endpoint
              result.1.left.before.length == 1 && result.1.right.before.length == 1 &&
                result.2.before.length == 0 && result.2.face.second == result.2.face.third
            else false
        | _ => false
      else
        let uncut : CoordinateTriangle := ⟨cached.original.second, cached.original.first, ⟨2, -1⟩⟩
        match AffineCut.classify first last uncut with
        | .inr (.inl _) =>
            let edge : EdgeLocation cached.original.second cached.original.first [uncut] :=
              ⟨[], uncut, [], rfl, ⟨2, -1⟩, .inl rfl⟩
            if endpoint : cached.time 0 = 1 then
              let result := crossingEndpointEdge cached edge endpoint
              result.1.left.before.length == 1 && result.1.right.before.length == 1 &&
                result.2.before.length == 2 && result.2.face.first == result.2.face.second
            else false
        | _ => false
  | _ => false

/- Both side positions keep the opposite uncut face and the coincident endpoint loop. -/
/-- info: [true, true] -/
#guard_msgs in
#eval [endpointUncutCheck false, endpointUncutCheck true]

/-- Lift a pair through actual cut work with repeated preceding, intervening and following faces. -/
private def orderedLineCutPairCheck : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  let right : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let leftCut := AffineCut.build first last left
  let rightCut := AffineCut.build first last right
  let surroundingCut := AffineCut.build first last surrounding
  let leftWork : {value : Σ leaves, Refinement left leaves // value = cutFace leftCut} :=
    ⟨cutFace leftCut, rfl⟩
  let rightWork : {value : Σ leaves, Refinement right leaves // value = cutFace rightCut} :=
    ⟨cutFace rightCut, rfl⟩
  let surroundingWork : {value : Σ leaves, Refinement surrounding leaves // value = cutFace surroundingCut} :=
    ⟨cutFace surroundingCut, rfl⟩
  let ending : LineCuts first last [surrounding] := .cons surroundingCut surroundingWork .nil
  let rightTail : LineCuts first last [right, surrounding] := .cons rightCut rightWork ending
  let middle : LineCuts first last [surrounding, right, surrounding] :=
    .cons surroundingCut surroundingWork rightTail
  let selectedTail : LineCuts first last [left, surrounding, right, surrounding] :=
    .cons leftCut leftWork middle
  let work : LineCuts first last [surrounding, left, surrounding, right, surrounding] :=
    .cons surroundingCut surroundingWork selectedTail
  let ordered : LineCuts.Ordered left leftCut leftWork right rightCut rightWork work :=
    .later surroundingCut surroundingWork (.here middle (.later surroundingCut surroundingWork (.here ending)))
  let firstSurrounding := work.select 0
  let leftEntry := work.select 1
  let middleSurrounding := work.select 2
  let rightEntry := work.select 3
  match locateEdge ⟨1, 0⟩ ⟨1 / 2, 0⟩ leftWork.val.1,
      locateEdge ⟨1 / 2, 0⟩ ⟨1, 0⟩ rightWork.val.1 with
  | .found leftEdge, .found rightEdge =>
      let pair := ordered.liftPair leftEdge rightEdge
      work.leaves.length == 9 && pair.left.before.length == 2 && pair.right.before.length == 3 &&
        pair.right.after.length == 2 && pair.left.face.first == (⟨1, 0⟩ : Canonical) &&
        pair.right.face.first == (⟨1, 0⟩ : Canonical) &&
        firstSurrounding.face.first == middleSurrounding.face.first &&
        firstSurrounding.entry.index == 0 && middleSurrounding.entry.index == 2 &&
        leftEntry.face.second == (⟨0, 0⟩ : Canonical) && leftEntry.entry.index == 1 &&
        rightEntry.face.second == (⟨0, -1⟩ : Canonical) && rightEntry.entry.index == 3
  | _, _ => false

/- Equal surrounding inputs remain separate positions in the ordered cut output. -/
/-- info: true -/
#guard_msgs in
#eval orderedLineCutPairCheck

/-- Select and order actual cached work by the original input indices. -/
private def indexedLineCutPairCheck : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  let right : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let work := LineCuts.build first last [surrounding, left, surrounding, right, surrounding]
  let leftEntry := work.select 1
  let rightEntry := work.select 3
  let ordered := work.selectOrdered 1 3 (by decide)
  let repeated := work.selectOrdered 0 2 (by decide)
  match locateEdge ⟨1, 0⟩ ⟨1 / 2, 0⟩ leftEntry.localWork.val.1,
      locateEdge ⟨1 / 2, 0⟩ ⟨1, 0⟩ rightEntry.localWork.val.1 with
  | .found leftEdge, .found rightEdge =>
      let pair := ordered.liftPair leftEdge rightEdge
      ordered.leftIndex == 1 && ordered.rightIndex == 3 &&
        repeated.leftIndex == 0 && repeated.rightIndex == 2 &&
        pair.left.before.length == 2 && pair.right.before.length == 3 && pair.right.after.length == 2 &&
        pair.left.face.first == (⟨1, 0⟩ : Canonical) && pair.right.face.first == (⟨1, 0⟩ : Canonical)
  | _, _ => false

/- The builder keeps two distinct occurrences even when their original face values coincide. -/
/-- info: true -/
#guard_msgs in
#eval indexedLineCutPairCheck

/-- Pair the actual retained crossing branches selected from a built line-cut traversal. -/
private def indexedCachedCrossingCheck (endpoint : Canonical) : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, endpoint, ⟨0, 1⟩⟩
  let right : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, -1⟩, endpoint⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let work := LineCuts.build first last [surrounding, left, surrounding, right, surrounding]
  let leftEntry := work.select 1
  let rightEntry := work.select 3
  let ordered := work.selectOrdered 1 3 (show (1 : Nat) < 3 from by decide)
  match leftBranch : leftEntry.cut.classification, rightBranch : rightEntry.cut.classification with
  | .inr (.inr leftApex), .inr (.inr rightApex) =>
      let leftCache := cutCrossingCache leftEntry.cut leftApex leftBranch
      let rightCache := cutCrossingCache rightEntry.cut rightApex rightBranch
      if same : leftCache.original.first = rightCache.original.first ∧
          leftCache.original.second = rightCache.original.third then
        let pairs := ordered.crossingSharedEdges leftApex leftBranch rightApex rightBranch same
        let lifted := leftEntry.entry.crossingEdges leftApex leftBranch
        let internal := leftEntry.entry.crossingInternalPairs leftApex leftBranch
        let leftFirst := ordered.leftEntry.crossingOutputSource leftApex leftBranch 0 0
        let leftLast := ordered.leftEntry.crossingOutputSource leftApex leftBranch 1 0
        let rightFirst := ordered.rightEntry.crossingOutputSource rightApex rightBranch 0 2
        let rightLast := ordered.rightEntry.crossingOutputSource rightApex rightBranch 2 1
        let _indexed := ordered.crossingSharedEdges_sourceIndices leftApex leftBranch rightApex rightBranch same
        pairs.1.left.faceIndex == leftFirst.source && pairs.1.rightFaceIndex == rightFirst.source &&
          pairs.2.left.faceIndex == leftLast.source && pairs.2.rightFaceIndex == rightLast.source &&
          leftFirst.first.val == 0 && leftLast.first.val == 0 &&
          rightFirst.first.val == 2 && rightLast.first.val == 1 &&
        leftCache.point 0 == (⟨1 / 2, 0⟩ : Canonical) &&
          rightCache.point 1 == leftCache.point 0 &&
          pairs.1.left.before.length == 2 && pairs.1.right.before.length == 3 &&
          pairs.2.left.before.length == 3 && pairs.2.right.before.length == 1 &&
          lifted.1.1.before.length == 2 && lifted.2.2.before.length == 3 &&
          internal.1.left.before.length == 1 && internal.1.right.before.length == 0 &&
          internal.2.left.before.length == 1 && internal.2.right.before.length == 1
      else false
  | _, _ => false

/- Both strict and endpoint crossings use the actual selected cuts and their cached ordered leaves. -/
/-- info: [true, true] -/
#guard_msgs in
#eval [indexedCachedCrossingCheck ⟨0, 0⟩, indexedCachedCrossingCheck ⟨1 / 2, 0⟩]

/-- Read whether an actual original edge stays whole or meets the cut at its retained point. -/
private def traceReading {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle} :
    CutEdgeTrace lineFirst lineLast first last faces → Nat × Option Canonical
  | .whole _ _ _ _ => (0, none)
  | .split middle _ _ _ _ _ => (1, some middle)

/-- Trace all three original directed edges through the actual retained line cut. -/
private def traceFace (face : CoordinateTriangle) : List (Nat × Option Canonical) :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let cut := AffineCut.build first last face
  let localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut} := ⟨cutFace cut, rfl⟩
  let work : LineCuts first last [face] := .cons cut localWork .nil
  let entry : LineCuts.Entry face cut localWork work := .here .nil
  have firstCycle : CyclicFace face face.first face.second face.third := by cases face; exact .inl rfl
  have secondCycle : CyclicFace face face.second face.third face.first := by cases face; exact .inr (.inr rfl)
  have thirdCycle : CyclicFace face face.third face.first face.second := by cases face; exact .inr (.inl rfl)
  [traceReading (entry.traceEdge firstCycle), traceReading (entry.traceEdge secondCycle),
    traceReading (entry.traceEdge thirdCycle)]

/-- Strict, endpoint, and one-sided cuts retain their original directed edge readings. -/
private def traceFaceChecks : List Bool :=
  let strict : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  let endpoint : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1⟩⟩
  let uncut : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  [traceFace strict == [(1, some ⟨1 / 2, 0⟩), (0, none), (1, some ⟨1 / 2, 1 / 2⟩)],
    traceFace endpoint == [(1, some ⟨1 / 2, 0⟩), (0, none), (1, some ⟨1 / 2, 1 / 2⟩)],
    traceFace uncut == [(0, none), (0, none), (0, none)]]

/-- info: [true, true, true] -/
#guard_msgs in
#eval traceFaceChecks

/-- Classify a pair of oppositely directed original edges in one actual ordered cut traversal. -/
private def pairTraceTag (a b c d : Canonical) : Nat :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨a, b, c⟩
  let right : CoordinateTriangle := ⟨b, a, d⟩
  let leftCut := AffineCut.build first last left
  let rightCut := AffineCut.build first last right
  let leftWork : {value : Σ leaves, Refinement left leaves // value = cutFace leftCut} := ⟨cutFace leftCut, rfl⟩
  let rightWork : {value : Σ leaves, Refinement right leaves // value = cutFace rightCut} :=
    ⟨cutFace rightCut, rfl⟩
  let tail : LineCuts first last [right] := .cons rightCut rightWork .nil
  let work : LineCuts first last [left, right] := .cons leftCut leftWork tail
  let ordered : LineCuts.Ordered left leftCut leftWork right rightCut rightWork work := .here tail (.here .nil)
  match ordered.pairTraces (.inl rfl) (.inl rfl) with
  | .whole _ => 0
  | .split middle _ _ _ _ _ _ => if middle == (⟨1 / 2, 0⟩ : Canonical) then 1 else 3
  | .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge side firstHalf lastHalf =>
      let completed := ordered.completePairing
        (.leftSplit middle position onLine distinct firstEdge lastEdge rightEdge side firstHalf lastHalf)
      let loop := completed.2.face
      if loop.first == loop.second || loop.second == loop.third || loop.third == loop.first then 2 else 4
  | .rightSplit leftEdge side firstHalf lastHalf middle position onLine distinct firstEdge lastEdge =>
      let completed := ordered.completePairing
        (.rightSplit leftEdge side firstHalf lastHalf middle position onLine distinct firstEdge lastEdge)
      let loop := completed.2.face
      if loop.first == loop.second || loop.second == loop.third || loop.third == loop.first then 5 else 4

/-- Both cuts, a single endpoint cut, and two uncut edges retain distinct typed results. -/
private def pairTraceChecks : List Nat :=
  [pairTraceTag ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, -1⟩,
   pairTraceTag ⟨1, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1⟩ ⟨2, -1⟩,
   pairTraceTag ⟨1 / 2, 0⟩ ⟨1, 0⟩ ⟨2, -1⟩ ⟨0, 1⟩,
   pairTraceTag ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩ ⟨2, -1⟩]

/-- info: [1, 2, 5, 0] -/
#guard_msgs in
#eval pairTraceChecks

/-- Transport an original edge pair with equal surrounding faces through its actual line-cut traversal. -/
private def transportedPairTag (a b c d : Canonical) : Nat :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let left : CoordinateTriangle := ⟨a, b, c⟩
  let right : CoordinateTriangle := ⟨b, a, d⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let faces := [surrounding, left, surrounding, right, surrounding]
  let original : EdgePair b a faces :=
    ⟨⟨[surrounding], left, [surrounding, right, surrounding], rfl, c, .inl rfl⟩,
      ⟨[surrounding], right, [surrounding], rfl, d, .inl rfl⟩⟩
  let work := LineCuts.build first last faces
  let selected := work.transportEdgePair original
  let ordered := selected.ordered
  if ordered.leftIndex == 1 && ordered.rightIndex == 3 then
    match selected.pairing with
    | .whole _ => 0
    | .split middle _ _ _ _ _ _ => if middle == (⟨1 / 2, 0⟩ : Canonical) then 1 else 4
    | .leftSplit _ _ _ _ _ _ _ _ _ _ => 2
    | .rightSplit _ _ _ _ _ _ _ _ _ _ => 3
  else 5

/-- Original paired occurrences retain their indices for strict, endpoint, reversed, and whole cuts. -/
private def transportedPairChecks : List Nat :=
  [transportedPairTag ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, -1⟩,
   transportedPairTag ⟨1, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1⟩ ⟨2, -1⟩,
   transportedPairTag ⟨1 / 2, 0⟩ ⟨1, 0⟩ ⟨2, -1⟩ ⟨0, 1⟩,
   transportedPairTag ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩ ⟨2, -1⟩]

/-- info: [1, 2, 3, 0] -/
#guard_msgs in
#eval transportedPairChecks

/-- An ordinary client reads both original source indices from transported paired cuts. -/
example {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (pair : EdgePair first last faces) :
    let retained := work.transportEdgePair pair
    retained.ordered.leftIndex = pair.left.before.length ∧
      retained.ordered.rightIndex = pair.left.before.length + (pair.right.before.length + 1) :=
  work.transportEdgePair_indices pair

/-- Count retained loop-transport stages without inspecting the hidden line-sequence builder. -/
private def loopTransportLength {vertex : Canonical} {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces} {loop : EdgeLocation vertex vertex faces} :
    LineSequence.LoopTransport vertex work loop → Nat
  | .nil _ => 0
  | .cons _ _ _ remaining => 1 + loopTransportLength remaining

/-- A degenerate original edge is carried through two actual cuts without losing its selected face. -/
private def retainedLoopSequenceCheck : Bool :=
  let vertex : Canonical := ⟨0, 0⟩
  let face : CoordinateTriangle := ⟨vertex, vertex, ⟨1, 0⟩⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let faces := [surrounding, face, surrounding]
  let source : EdgeLocation vertex vertex faces :=
    ⟨[surrounding], face, [surrounding], rfl, ⟨1, 0⟩, .inl rfl⟩
  let firstStart : Canonical := ⟨1 / 2, -1⟩
  let firstEnd : Canonical := ⟨1 / 2, 1⟩
  let secondStart : Canonical := ⟨-1 / 2, -1⟩
  let secondEnd : Canonical := ⟨-1 / 2, 1⟩
  let firstCut := LineCuts.build firstStart firstEnd faces
  let secondCut := LineCuts.build secondStart secondEnd firstCut.leaves
  let work : LineSequence [(firstStart, firstEnd), (secondStart, secondEnd)] faces :=
    .cons firstCut (.cons secondCut .nil)
  let firstStep := firstCut.transportLoop source
  let secondStep := secondCut.transportLoop firstStep.result
  let route := work.transportLoop source
  loopTransportLength route == 2 && firstStep.entry.index == 1 && secondStep.entry.index == 3 &&
    route.result.before.length == secondStep.result.before.length && route.result.before.length == 3 &&
    route.result.face.second == vertex && route.result.face.third == vertex

/- The retained loop passes both cuts at the original indexed occurrences. -/
/-- info: true -/
#guard_msgs in
#eval retainedLoopSequenceCheck

/-- The one-cut loop transport retains the original selected face occurrence index. -/
example {first last vertex : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loop : EdgeLocation vertex vertex faces) :
    (work.transportLoop loop).entry.index = loop.before.length := work.transportLoop_index loop

/-- Count the retained pair-transport stages in the same finite line sequence. -/
private def pairTransportLength {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)} :
    LineSequence.PairTransport work pairs loops → Nat
  | .nil _ _ => 0
  | .cons _ _ _ _ _ remaining => 1 + pairTransportLength remaining

/-- Run original edge pairs and an existing degenerate loop through two actual cuts. -/
private def pairSequenceResult (a b c d : Canonical) (repeatPair : Bool) :
    List Nat × List (Canonical × Canonical) × List Canonical :=
  let left : CoordinateTriangle := ⟨a, b, c⟩
  let right : CoordinateTriangle := ⟨b, a, d⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let vertex : Canonical := ⟨0, 0⟩
  let loopFace : CoordinateTriangle := ⟨vertex, vertex, ⟨1, 0⟩⟩
  let faces := [surrounding, left, surrounding, right, surrounding, loopFace]
  let original : EdgePair b a faces :=
    ⟨⟨[surrounding], left, [surrounding, right, surrounding, loopFace], rfl, c, .inl rfl⟩,
      ⟨[surrounding], right, [surrounding, loopFace], rfl, d, .inl rfl⟩⟩
  let loop : EdgeLocation vertex vertex faces :=
    ⟨[surrounding, left, surrounding, right, surrounding], loopFace, [], rfl, ⟨1, 0⟩, .inl rfl⟩
  let candidate : EdgeCandidate faces := ⟨b, a, original⟩
  let pairs := if repeatPair then [candidate, candidate] else [candidate]
  let lines : List (Canonical × Canonical) :=
    [(⟨1 / 2, -1⟩, ⟨1 / 2, 1⟩), (⟨-1 / 2, -1⟩, ⟨-1 / 2, 1⟩)]
  let work := LineSequence.build lines faces
  let route := work.transportPairs pairs [⟨vertex, loop⟩]
  ([route.resultPairs.length, route.resultLoops.length, pairTransportLength route],
    route.resultPairs.map (fun candidate => (candidate.first, candidate.last)),
    route.resultLoops.map (fun candidate => candidate.1))

/-- Read only the retained pair, loop and stage counts of the same sequence result. -/
private def pairSequenceCounts (a b c d : Canonical) (repeatPair : Bool) : List Nat :=
  (pairSequenceResult a b c d repeatPair).1

/-- Strict splits, both endpoint orientations, and repeated pairs retain all pair and loop occurrences. -/
private def pairSequenceChecks : List (List Nat) :=
  [pairSequenceCounts ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, -1⟩ false,
   pairSequenceCounts ⟨1, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1⟩ ⟨2, -1⟩ false,
   pairSequenceCounts ⟨1 / 2, 0⟩ ⟨1, 0⟩ ⟨2, -1⟩ ⟨0, 1⟩ false,
   pairSequenceCounts ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩ ⟨2, -1⟩ false,
   pairSequenceCounts ⟨1, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1⟩ ⟨2, -1⟩ true]

/-- info: [[2, 1, 2], [1, 2, 2], [1, 2, 2], [1, 1, 2], [2, 3, 2]] -/
#guard_msgs in
#eval pairSequenceChecks

/-- Ordered final endpoints and loops retain actual split coordinates and repeated source occurrences. -/
private def pairSequenceReadings : List Bool :=
  let strict := pairSequenceResult ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, -1⟩ false
  let endpoint := pairSequenceResult ⟨1, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1⟩ ⟨2, -1⟩ false
  let repeated := pairSequenceResult ⟨1, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1⟩ ⟨2, -1⟩ true
  [strict.2.1 == [(⟨1 / 2, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1 / 2, 0⟩)],
   strict.2.2 == [⟨0, 0⟩],
   endpoint.2.1 == [(⟨1 / 2, 0⟩, ⟨1, 0⟩)], endpoint.2.2 == [⟨0, 0⟩, ⟨1 / 2, 0⟩],
   repeated.2.1 == [(⟨1 / 2, 0⟩, ⟨1, 0⟩), (⟨1 / 2, 0⟩, ⟨1, 0⟩)],
   repeated.2.2 == [⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩]]

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval pairSequenceReadings

/-- Pair a selected endpoint-crossing cache with a later selected one-sided cut. -/
private def indexedEndpointUncutCheck : Bool :=
  let first : Canonical := ⟨1 / 2, -1⟩
  let last : Canonical := ⟨1 / 2, 1⟩
  let endpoint : Canonical := ⟨1 / 2, 0⟩
  let left : CoordinateTriangle := ⟨⟨1, 0⟩, endpoint, ⟨0, 1⟩⟩
  let right : CoordinateTriangle := ⟨endpoint, ⟨1, 0⟩, ⟨2, -1⟩⟩
  let surrounding : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  let work := LineCuts.build first last [surrounding, left, surrounding, right, surrounding]
  let leftEntry := work.select 1
  let rightEntry := work.select 3
  let ordered := work.selectOrdered 1 3 (by decide)
  match leftBranch : leftEntry.cut.classification, rightBranch : rightEntry.cut.classification with
  | .inr (.inr apex), .inr (.inl side) =>
      let cached := cutCrossingCache leftEntry.cut apex leftBranch
      if endpoints : cached.original.first = (⟨1, 0⟩ : Canonical) ∧ cached.original.second = endpoint then
        if atEnd : cached.time 0 = 1 then
          have cycle : CyclicFace rightEntry.face cached.original.second cached.original.first ⟨2, -1⟩ := by
            left
            have actual := work.select_face 3
            change rightEntry.face = right at actual
            rw [actual, endpoints.1, endpoints.2]
          let whole := cutFace_oneSide_leaves rightEntry.cut side rightBranch
          let result := ordered.crossingEndpointEdge apex leftBranch atEnd whole ⟨2, -1⟩ cycle
          work.leaves.length == 7 && result.1.left.before.length == 2 &&
            result.1.right.before.length == 2 && result.1.right.after.length == 1 &&
            result.2.before.length == 3 && result.2.face.first == result.2.face.second
        else false
      else false
  | _, _ => false

/- The actual one-sided cut keeps its original opposite edge and the crossing's degenerate child. -/
/-- info: true -/
#guard_msgs in
#eval indexedEndpointUncutCheck

/-- An ordinary client reads the original face at the selected finite occurrence index. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) :
    (work.select index).face = faces[index.val]'index.isLt := work.select_face index

/-- An ordinary client reads both original indices of the ordered cached selection. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (left right : Fin faces.length) (earlier : left.val < right.val) :
    (work.selectOrdered left right earlier).leftIndex = left.val ∧
      (work.selectOrdered left right earlier).rightIndex = right.val := work.selectOrdered_indices left right earlier

/-- An ordinary client recovers both exact child faces from the lifted pair. -/
example {lineFirst lineLast first last : Canonical} {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : EdgeLocation last first leftWork.val.1) (right : EdgeLocation first last rightWork.val.1) :
    (ordered.liftPair left right).left.face = left.face ∧
      (ordered.liftPair left right).right.face = right.face := by
  have retained := ordered.liftPair_same left right
  exact ⟨retained.1, retained.2.2.1⟩

/-- An ordinary client retains both original cached child lists in the edge-pair result. -/
example {first last : Canonical} {triangle otherTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {otherApex : AffineCut.Apex first last otherTriangle}
    (cached : AffineCut.CrossingCache first last triangle apex)
    (other : AffineCut.CrossingCache first last otherTriangle otherApex)
    (same : cached.original.first = other.original.first ∧ cached.original.second = other.original.third) :
    let faces := [cached.children.2.2, cached.children.1, cached.children.2.1] ++
      [other.children.2.2, other.children.1, other.children.2.1]
    EdgePair (cached.point 0) cached.original.first faces ×
      EdgePair cached.original.second (cached.point 0) faces := crossingSharedEdges cached other same

/-- An ordinary client pairs an endpoint cut with an unchanged opposite edge and keeps the loop. -/
example {first last : Canonical} {triangle : CoordinateTriangle} {apex : AffineCut.Apex first last triangle}
    (cached : AffineCut.CrossingCache first last triangle apex) {following : List CoordinateTriangle}
    (other : EdgeLocation cached.original.second cached.original.first following) (endpoint : cached.time 0 = 1) :
    EdgePair cached.original.second cached.original.first
      ([cached.children.2.2, cached.children.1, cached.children.2.1] ++ following) ×
      EdgeLocation cached.original.second cached.original.second
        [cached.children.2.2, cached.children.1, cached.children.2.1] := crossingEndpointEdge cached other endpoint

/-- An ordinary client locates the unchanged opposite side in the same retained children. -/
example {first last : Canonical} {triangle : CoordinateTriangle} {apex : AffineCut.Apex first last triangle}
    (cached : AffineCut.CrossingCache first last triangle apex) :
    EdgeLocation cached.original.second cached.original.third
      [cached.children.2.2, cached.children.1, cached.children.2.1] := crossingBaseEdge cached

/-- Build and splice the original unit triangle's actual vertical line cut. -/
private def unitLineCuts : LineCuts ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ [unitTriangle] :=
  LineCuts.build _ _ _

/-- Every actual cached leaf is classified against the same original cutting line. -/
example (face : CoordinateTriangle) (member : face ∈ unitLineCuts.leaves) :
    AffineCut.OnLine ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ face ∨
      ∃ side : Bool, AffineCut.InHalf side ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ face :=
  unitLineCuts.halves face member

/-- Its three cached leaves retain their actual ordered coordinates and local steps. -/
private def unitLineCutChecks : List Bool :=
  let refinement := unitLineCuts.refine [] [] .original
  [match unitLineCuts.leaves with
   | [first, second, third] =>
       first.first == (⟨1 / 2, 1 / 2⟩ : Canonical) && first.second == (⟨0, 0⟩ : Canonical) &&
         first.third == (⟨1 / 2, 0⟩ : Canonical) && second.first == (⟨1, 0⟩ : Canonical) &&
         second.second == first.first && second.third == first.third && third.first == first.first &&
         third.second == (⟨0, 1⟩ : Canonical) && third.third == first.second
   | _ => false,
   endsCyclic refinement]

/-- info: [true, true] -/
#guard_msgs in
#eval unitLineCutChecks

/-- The actual cut's ordered cached leaves cover exactly their original face. -/
example (query : Point Rational) :
    FaceContains unitTriangle query ↔ ∃ face ∈ unitLineCuts.leaves, FaceContains face query := by
  have same : [] ++ unitLineCuts.leaves ++ [] = unitLineCuts.leaves := List.append_nil _
  exact (congrArg (fun faces => FaceContains unitTriangle query ↔
    ∃ face ∈ faces, FaceContains face query) same).mp ((unitLineCuts.refine [] [] .original).cover query)

/-- Uncut and on-line occurrences remain distinct in the ordered output. -/
private def uncutLineLeaves : List CoordinateTriangle :=
  let onLine : CoordinateTriangle := ⟨⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩, ⟨1 / 2, 1⟩⟩
  let oneSide : CoordinateTriangle := ⟨⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩⟩
  (LineCuts.build ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ [unitTriangle, onLine, onLine, oneSide]).leaves

/-- info: 6 -/
#guard_msgs in
#eval uncutLineLeaves.length

/-- Four fixed lines are processed in order using the preceding cached leaves. -/
private def fourLineSequence : LineSequence
    [(⟨1 / 2, -1⟩, ⟨1 / 2, 1⟩), (⟨-1, 1 / 2⟩, ⟨1, 1 / 2⟩),
      (⟨2, -1⟩, ⟨2, 1⟩), (⟨-1, 2⟩, ⟨1, 2⟩)] [unitTriangle] :=
  LineSequence.build _ _

/- The second line splits one of the first line's actual three leaves. -/
/-- info: 5 -/
#guard_msgs in
#eval fourLineSequence.leaves.length

/-- The last retained line classifies every final occurrence, including boundary ties. -/
example (face : CoordinateTriangle) (member : face ∈ fourLineSequence.leaves) :
    AffineCut.OnLine ⟨-1, 2⟩ ⟨1, 2⟩ face ∨
      ∃ side : Bool, AffineCut.InHalf side ⟨-1, 2⟩ ⟨1, 2⟩ face :=
  LineSequence.last_halves [(⟨1 / 2, -1⟩, ⟨1 / 2, 1⟩), (⟨-1, 1 / 2⟩, ⟨1, 1 / 2⟩),
    (⟨2, -1⟩, ⟨2, 1⟩)] fourLineSequence face member

/-- Later cuts preserve the first line's independently selected half-plane on each final leaf. -/
example (face : CoordinateTriangle) (member : face ∈ fourLineSequence.leaves) :
    ∃ side : Bool, AffineCut.InHalf side ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ face :=
  fourLineSequence.all_halves _ (List.Mem.head _) face member

/-- Every original box-side line classifies each leaf of the computed four-cut sequence. -/
example (box : Box) (triangle : CoordinateTriangle) (line : Canonical × Canonical)
    (lineMember : line ∈ boxLines box) (face : CoordinateTriangle)
    (faceMember : face ∈ (boxLineSequence box triangle).leaves) :
    ∃ side : Bool, AffineCut.InHalf side line.1 line.2 face :=
  (boxLineSequence box triangle).all_halves line lineMember face faceMember

/-- The original unit triangle's three vertices lie in the same unit box. -/
private theorem unitTriangleInBox : ∀ face ∈ [unitTriangle],
    Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third := by
  intro face member
  cases member with
  | head => exact ⟨by decide, by decide, by decide⟩
  | tail _ impossible => nomatch impossible

/-- Every later cut retains the original box bound at all three actual face vertices. -/
example (face : CoordinateTriangle) (member : face ∈ fourLineSequence.leaves) :
    Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third :=
  fourLineSequence.preserves_box Box.unit unitTriangleInBox face member

/-- Every inside-box cut leaf containing a unit-box corner has that actual corner as a vertex. -/
example (side : Fin 4) (face : CoordinateTriangle) (member : face ∈ fourLineSequence.leaves)
    (inside : FaceContains face (point (Corners.sideStart Box.unit side))) :
    VertexAt face (Corners.sideStart Box.unit side) :=
  fourLineSequence.box_corner_vertex Box.unit unitTriangleInBox side face member inside

/- The finite floor ignores the actual zero-distance corner and retains the positive unit distances. -/
/-- info: true -/
#guard_msgs in
#eval cornerFloor Box.unit 0 [unitTriangle] == (1 : Rational)

/-- A retained cut leaf containing a sufficiently near point has the same actual unit-box corner. -/
example (side : Fin 4) (face : CoordinateTriangle) (member : face ∈ fourLineSequence.leaves)
    (query : Canonical) (inside : FaceContains face (point query))
    (near : cornerGap Box.unit side query < cornerFloor Box.unit side fourLineSequence.leaves) :
    VertexAt face (Corners.sideStart Box.unit side) :=
  corner_vertex_of_near member (fourLineSequence.preserves_box Box.unit unitTriangleInBox face member)
    query inside near

/-- The same corner rule includes coincident vertices and a zero-area face. -/
example : VertexAt (⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ : CoordinateTriangle) (Corners.sideStart Box.unit 0) := by
  apply box_corner_vertex Box.unit 0
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨0, 1, 0, by decide, by decide, by decide, by decide, by decide⟩

/-- The composed line sequence covers exactly the original unit triangle. -/
example (query : Point Rational) :
    FaceContains unitTriangle query ↔ ∃ face ∈ fourLineSequence.leaves, FaceContains face query := by
  have same : [] ++ fourLineSequence.leaves ++ [] = fourLineSequence.leaves := List.append_nil _
  exact (congrArg (fun faces => FaceContains unitTriangle query ↔
    ∃ face ∈ faces, FaceContains face query) same).mp ((fourLineSequence.refine [] [] .original).cover query)

/-- The unit box is cut into the original larger coordinate triangle. -/
private def enclosingTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩⟩

/-- The concrete original triangle has positive nonzero signed area. -/
private theorem enclosingAreaPositive :
    0 < coordinateTriangleArea enclosingTriangle.first enclosingTriangle.second enclosingTriangle.third := by
  decide

/-- The original unit box has both positive side lengths. -/
private theorem unitBoxProper : Box.unit.Proper := ⟨by decide, by decide⟩

/-- All four original unit-box corners have explicit weights in the enclosing triangle. -/
private theorem enclosingBoxCorners : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart Box.unit i))
    (point enclosingTriangle.first) (point enclosingTriangle.second) (point enclosingTriangle.third) := by
  intro i
  refine Fin.cases ?_ (fun first => Fin.cases ?_ (fun second =>
    Fin.cases ?_ (fun third => Fin.cases ?_ (fun empty => Fin.elim0 empty) third) second) first) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 1 / 3, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 3, 1 / 3, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 0, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩

/-- The concrete construction uses a proper box, nonzero parent and all four original corner witnesses. -/
example : Box.unit.Proper ∧
    0 < coordinateTriangleArea enclosingTriangle.first enclosingTriangle.second enclosingTriangle.third ∧
    ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart Box.unit i))
      (point enclosingTriangle.first) (point enclosingTriangle.second) (point enclosingTriangle.third) :=
  ⟨unitBoxProper, enclosingAreaPositive, enclosingBoxCorners⟩

/-- Insert the four actual box corners in the original enclosing triangle. -/
private def insertedBoxCorners : CornerInsertions enclosingTriangle Box.unit :=
  insertCorners enclosingTriangle Box.unit enclosingBoxCorners

/-- Cut the same retained corner-insertion leaves by the original four box lines. -/
private def cutsAfterCorners : LineSequence (boxLines Box.unit) insertedBoxCorners.leaves :=
  LineSequence.build (boxLines Box.unit) insertedBoxCorners.leaves

/-- Every actual box corner remains a vertex after the original four line cuts. -/
example : ∀ index : Fin 4, HasVertex cutsAfterCorners.leaves (Corners.sideStart Box.unit index) :=
  insertedBoxCorners.corners_after_lines cutsAfterCorners

/-- Every actual cut leaf after corner insertion lies in the box or misses its strict interior. -/
example (face : CoordinateTriangle) (member : face ∈ cutsAfterCorners.leaves) :
    (Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third) ∨
      BoxExterior Box.unit face :=
  cutsAfterCorners.classify_box Box.unit unitBoxProper face member

/-- Locate the actual box midpoint in the retained corner-insertion and line-cut leaves. -/
private def strictBoxLocation := cutsAfterCorners.locate_strict Box.unit unitBoxProper
  insertedBoxCorners.refinement enclosingBoxCorners ⟨1 / 2, 1 / 2⟩
    ⟨by decide, by decide, by decide, by decide⟩

/-- The selected occurrence retains its computed membership weights and original ordered list split. -/
example : cutsAfterCorners.leaves = strictBoxLocation.val.before ++
    strictBoxLocation.val.parent :: strictBoxLocation.val.after ∧
    FaceContains strictBoxLocation.val.parent (point ⟨1 / 2, 1 / 2⟩) :=
  ⟨strictBoxLocation.val.split_eq, strictBoxLocation.val.weights.contains⟩

/- The executed search chooses a leaf whose three actual vertices lie in the unit box. -/
/-- info: true -/
#guard_msgs in
#eval decide (Box.unit.Contains strictBoxLocation.val.parent.first ∧
  Box.unit.Contains strictBoxLocation.val.parent.second ∧ Box.unit.Contains strictBoxLocation.val.parent.third)

/-- Read literal coordinate vertices from the exact final cut occurrences. -/
private def containsVertex (faces : List CoordinateTriangle) (vertex : Canonical) : Bool :=
  faces.any (fun face => face.first == vertex || face.second == vertex || face.third == vertex)

/- The actual computed cut leaves contain all four original corner coordinates. -/
/-- info: [true, true, true, true] -/
#guard_msgs in
#eval let faces := cutsAfterCorners.leaves
  [containsVertex faces (Corners.sideStart Box.unit 0), containsVertex faces (Corners.sideStart Box.unit 1),
    containsVertex faces (Corners.sideStart Box.unit 2), containsVertex faces (Corners.sideStart Box.unit 3)]

/-- The original box-side sequence retains its actual computed local work. -/
private def actualBoxCuts := boxLineSequence Box.unit enclosingTriangle

/-- Select each actual box-corner incident face from the original enclosing triangle's cuts. -/
private def actualCornerLocation (side : Fin 4) :=
  actualBoxCuts.locate_corner Box.unit unitBoxProper .original enclosingBoxCorners side

/-- Select a nonzero-area corner-incident face using the retained finite barrier search. -/
private def actualRegularCorner :=
  actualBoxCuts.locate_corner_nondegenerate Box.unit unitBoxProper .original enclosingBoxCorners 0

/-- Retain both oriented edge occurrences of the actual selected corner face. -/
private def actualCornerEdges :=
  actualRegularCorner.2.val.cornerEdges (Corners.sideStart Box.unit 0) actualRegularCorner.2.property.2.1

/-- Both edge occurrences retain the same original face and original ordered prefix. -/
example : actualCornerEdges.2.1.face = actualRegularCorner.2.val.parent ∧
    actualCornerEdges.2.2.face = actualRegularCorner.2.val.parent ∧
    actualCornerEdges.2.1.before = actualRegularCorner.2.val.before ∧
    actualCornerEdges.2.2.before = actualRegularCorner.2.val.before := by
  have retained := actualRegularCorner.2.val.cornerEdges_same (Corners.sideStart Box.unit 0)
    actualRegularCorner.2.property.2.1
  exact ⟨retained.1, retained.2.1, retained.2.2.1, retained.2.2.2.1⟩

/-- The actual outgoing edge has distinct endpoints because the selected face has nonzero area. -/
example : Corners.sideStart Box.unit 0 ≠ actualCornerEdges.1.val.1 :=
  (actualCornerEdges.1.property.nonzero_distinct actualRegularCorner.2.property.2.2).1

/-- The actual regular search retains its exact corner vertex and nonzero original face area. -/
example : VertexAt actualRegularCorner.2.val.parent (Corners.sideStart Box.unit 0) ∧
    coordinateTriangleArea actualRegularCorner.2.val.parent.first actualRegularCorner.2.val.parent.second
      actualRegularCorner.2.val.parent.third ≠ 0 :=
  ⟨actualRegularCorner.2.property.2.1, actualRegularCorner.2.property.2.2⟩

/- The executed search checks the actual selected face has nonzero signed area. -/
/-- info: true -/
#guard_msgs in
#eval decide (coordinateTriangleArea actualRegularCorner.2.val.parent.first actualRegularCorner.2.val.parent.second
  actualRegularCorner.2.val.parent.third ≠ 0)

/-- Every strict point of the actual corner window is near that corner in the original unit box. -/
example (side : Fin 4) (query : Canonical)
    (inside : (cornerWindow Box.unit unitBoxProper side actualBoxCuts.leaves).val.StrictContains query) :
    Box.unit.StrictContains query ∧ cornerGap Box.unit side query < cornerFloor Box.unit side actualBoxCuts.leaves :=
  cornerWindow_bounds Box.unit unitBoxProper side actualBoxCuts.leaves query inside

/-- The selected actual occurrence retains its list split, box bounds and original corner vertex. -/
example (side : Fin 4) :
    actualBoxCuts.leaves = (actualCornerLocation side).val.before ++
      (actualCornerLocation side).val.parent :: (actualCornerLocation side).val.after ∧
    VertexAt (actualCornerLocation side).val.parent (Corners.sideStart Box.unit side) :=
  ⟨(actualCornerLocation side).val.split_eq, (actualCornerLocation side).property.2⟩

/- The executed original-coordinate searches select an incident leaf for all four original corners. -/
/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [containsVertex [(actualCornerLocation 0).val.parent] (Corners.sideStart Box.unit 0),
  containsVertex [(actualCornerLocation 1).val.parent] (Corners.sideStart Box.unit 1),
  containsVertex [(actualCornerLocation 2).val.parent] (Corners.sideStart Box.unit 2),
  containsVertex [(actualCornerLocation 3).val.parent] (Corners.sideStart Box.unit 3)]

/-- info: true -/
#guard_msgs in
#eval decide (actualBoxCuts.leaves.length > 2)

/-- The concrete box cut keeps a non-corner vertex on the actual top side. -/
private def hasTopMidpoint (face : CoordinateTriangle) : Bool :=
  face.first == (⟨1 / 2, 1⟩ : Canonical) || face.second == (⟨1 / 2, 1⟩ : Canonical) ||
    face.third == (⟨1 / 2, 1⟩ : Canonical)

/-- info: true -/
#guard_msgs in
#eval actualBoxCuts.leaves.any hasTopMidpoint

/-- The box-side cuts may retain more than two closed-box triangle occurrences. -/
private def enclosedFace (face : CoordinateTriangle) : Bool :=
  decide (Box.unit.Contains face.first) && decide (Box.unit.Contains face.second) &&
    decide (Box.unit.Contains face.third)

/-- info: 3 -/
#guard_msgs in
#eval (actualBoxCuts.leaves.filter enclosedFace).length

/-- The actual four-side cut steps still cover the original ordered triangle. -/
example (query : Point Rational) :
    FaceContains enclosingTriangle query ↔ ∃ face ∈ actualBoxCuts.leaves, FaceContains face query := by
  have same : [] ++ actualBoxCuts.leaves ++ [] = actualBoxCuts.leaves := List.append_nil _
  exact (congrArg (fun faces => FaceContains enclosingTriangle query ↔
    ∃ face ∈ faces, FaceContains face query) same).mp ((actualBoxCuts.refine [] [] .original).cover query)

/-- The unit triangle cut through both edge midpoints, retaining its actual two-split sequence. -/
private def twoEdgeCut : Refinement unitTriangle
    [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
     ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
     ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩] :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- The actual two-edge cut covers its original triangle, with the ordered cut leaves. -/
example (query : Point Rational) : FaceContains unitTriangle query ↔
    ∃ face ∈ [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
      ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
      ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩], FaceContains face query :=
  twoEdgeCut.cover query

/-- Cut the middle child of the first cut while retaining the surrounding original occurrences. -/
private def nestedCut : Refinement unitTriangle
    [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
     ⟨⟨1 / 4, 0⟩, ⟨0, 1 / 2⟩, ⟨0, 1 / 4⟩⟩,
     ⟨⟨0, 0⟩, ⟨1 / 4, 0⟩, ⟨0, 1 / 4⟩⟩,
     ⟨⟨1 / 4, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
     ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩] :=
  let inner := Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ ⟨1 / 4, 0⟩ ⟨0, 1 / 4⟩
    (1 / 2) (1 / 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original
  inner.splice [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩] [⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩] twoEdgeCut

/-- The nested actual cut retains exact original coverage. -/
example (query : Point Rational) : FaceContains unitTriangle query ↔
    ∃ face ∈ [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
      ⟨⟨1 / 4, 0⟩, ⟨0, 1 / 2⟩, ⟨0, 1 / 4⟩⟩,
      ⟨⟨0, 0⟩, ⟨1 / 4, 0⟩, ⟨0, 1 / 4⟩⟩,
      ⟨⟨1 / 4, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
      ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩], FaceContains face query :=
  nestedCut.cover query

/-- Split an actual face at the first endpoint of its first edge, retaining the degenerate child. -/
private def stationarySplit (triangle : CoordinateTriangle) : Σ leaves, Refinement triangle leaves := by
  let position : Insertion (point triangle.first) (point triangle.first) (point triangle.second)
      (point triangle.third) := .firstSecond 0 (by decide) (by decide) (by
        apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1)
  exact ⟨children triangle triangle.first position, .insert [] [] triangle triangle.first position .original⟩

/-- Apply the same executable split to each of the three actual ordered cut leaves. -/
private def batchSplit : Σ leaves, Refinement unitTriangle leaves :=
  let work := Refinement.batch stationarySplit [] [] _ (by
    simpa only [List.nil_append, List.append_nil] using twoEdgeCut)
  ⟨work.1, by simpa only [List.nil_append, List.append_nil] using work.2⟩

/- The traversal processes all three occurrences and retains both children of each. -/
/-- info: 6 -/
#guard_msgs in
#eval batchSplit.1.length

/-- The batched actual leaves cover the same original triangle. -/
example (query : Point Rational) :
    FaceContains unitTriangle query ↔ ∃ face ∈ batchSplit.1, FaceContains face query := batchSplit.2.cover query

/-- Endpoint cuts retain the literal degenerate child occurrences in the same construction. -/
private def endpointCut : Refinement unitTriangle
    [⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
     ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩] :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨0, 0⟩ ⟨0, 1⟩ 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- The degenerate endpoint cut retains the original signed area. -/
example : CoordinateFan.areaSum [⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩] =
    coordinateTriangleArea unitTriangle.first unitTriangle.second unitTriangle.third := endpointCut.area

/-- Retain a split at the first original edge endpoint. -/
private def endpointSite : Insertion (point (⟨0, 0⟩ : Canonical))
    (point unitTriangle.first) (point unitTriangle.second) (point unitTriangle.third) :=
  .firstSecond 0 (by decide) (by decide) (by decide)

/-- A strict positive star retains the actual quarter-quarter coordinate. -/
private def interiorSite : Insertion (point (⟨1 / 4, 1 / 4⟩ : Canonical))
    (point unitTriangle.first) (point unitTriangle.second) (point unitTriangle.third) :=
  .interior (InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Ordered endpoint and star leaves retain all literal original coordinate occurrences. -/
private def childrenChecks : List Bool :=
  [match children unitTriangle ⟨0, 0⟩ endpointSite with
   | [first, second] =>
       first.first == unitTriangle.first && first.second == unitTriangle.first &&
         first.third == unitTriangle.third && second.first == unitTriangle.first &&
         second.second == unitTriangle.second && second.third == unitTriangle.third
   | _ => false,
   match children unitTriangle ⟨1 / 4, 1 / 4⟩ interiorSite with
   | [first, second, third] =>
       first.first == unitTriangle.first && first.second == unitTriangle.second &&
         second.first == unitTriangle.second && second.second == unitTriangle.third &&
         third.first == unitTriangle.third && third.second == unitTriangle.first &&
         first.third == (⟨1 / 4, 1 / 4⟩ : Canonical) &&
         second.third == first.third && third.third == first.third
   | _ => false]

/-- info: [true, true] -/
#guard_msgs in
#eval childrenChecks

/-- The first original-edge child of the retained quarter-quarter star. -/
private def starFirst : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1 / 4, 1 / 4⟩⟩

/-- The second original-edge child of the retained quarter-quarter star. -/
private def starSecond : CoordinateTriangle := ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1 / 4, 1 / 4⟩⟩

/-- The third original-edge child of the retained quarter-quarter star. -/
private def starThird : CoordinateTriangle := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1 / 4, 1 / 4⟩⟩

/-- Insert the actual strict interior point into the original triangle. -/
private def starStep : Refinement unitTriangle [starFirst, starSecond, starThird] :=
  .insert [] [] unitTriangle ⟨1 / 4, 1 / 4⟩ interiorSite .original

/-- Locate the midpoint on the first retained star child's original first edge. -/
private def midpointSite : Insertion (point (⟨1 / 2, 0⟩ : Canonical))
    (point starFirst.first) (point starFirst.second) (point starFirst.third) :=
  .firstSecond (1 / 2) (by decide) (by decide) (by decide)

/-- Split one displayed star child while retaining the original two-child suffix. -/
private def twoSteps : Refinement unitTriangle
    (children starFirst ⟨1 / 2, 0⟩ midpointSite ++ [starSecond, starThird]) :=
  .insert [] [starSecond, starThird] starFirst ⟨1 / 2, 0⟩ midpointSite starStep

/-- The actual two-step construction covers exactly the original unit triangle. -/
example (query : Point Rational) :
    FaceContains unitTriangle query ↔
      ∃ face ∈ children starFirst ⟨1 / 2, 0⟩ midpointSite ++ [starSecond, starThird], FaceContains face query :=
  twoSteps.cover query

/-- The actual two-step children retain the original unit triangle's signed area. -/
example : CoordinateFan.areaSum (children starFirst ⟨1 / 2, 0⟩ midpointSite ++ [starSecond, starThird]) =
    coordinateTriangleArea unitTriangle.first unitTriangle.second unitTriangle.third :=
  twoSteps.area

/-- Four original corner insertions retain closed coverage of the same original triangle. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) (query : Point Rational) :
    let work := insertCorners triangle box inside
    FaceContains triangle query ↔ ∃ face ∈ work.leaves, FaceContains face query :=
  (insertCorners triangle box inside).refinement.cover query

/-- Four original corner insertions retain the same original signed coordinate area. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) :
    CoordinateFan.areaSum (insertCorners triangle box inside).leaves =
      coordinateTriangleArea triangle.first triangle.second triangle.third :=
  (insertCorners triangle box inside).refinement.area

/-- A containing triangle whose three sides each meet a unit-box corner. -/
private def containingTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The four literal unit-box corners have original barycentric containment witnesses. -/
private theorem unitCorners : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart Box.unit i))
    (point containingTriangle.first) (point containingTriangle.second) (point containingTriangle.third) := by
  intro i
  refine Fin.cases ?_ (fun first => Fin.cases ?_ (fun second =>
    Fin.cases ?_ (fun third => Fin.cases ?_ (fun empty => Fin.elim0 empty) third) second) first) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 1 / 2, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Check whether an ordered face list retains one literal coordinate as a vertex. -/
private def hasVertex (faces : List CoordinateTriangle) (vertex : Canonical) : Bool :=
  faces.any (fun face => face.first == vertex || face.second == vertex || face.third == vertex)

/-- A boundary-touching four-corner construction retains all four original corner coordinates. -/
private def fourCornerChecks : List Bool :=
  let work := insertCorners containingTriangle Box.unit unitCorners
  [hasVertex work.leaves (Corners.sideStart Box.unit 0),
   hasVertex work.leaves (Corners.sideStart Box.unit 1),
   hasVertex work.leaves (Corners.sideStart Box.unit 2),
   hasVertex work.leaves (Corners.sideStart Box.unit 3),
   work.leaves.length == 5]

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval fourCornerChecks

/-- Arbitrary original box-corner witnesses retain all four actual coordinates as leaf vertices. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) :
    ∀ i : Fin 4, HasVertex (insertCorners triangle box inside).leaves (Corners.sideStart box i) :=
  (insertCorners triangle box inside).corners

/-- The same containing triangle with its original orientation reversed. -/
private def reverseContainingTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩

/-- The four original unit-box corners remain contained after this vertex reversal. -/
private theorem reverseUnitCorners : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart Box.unit i))
    (point reverseContainingTriangle.first) (point reverseContainingTriangle.second)
      (point reverseContainingTriangle.third) := by
  intro i
  refine Fin.cases ?_ (fun first => Fin.cases ?_ (fun second =>
    Fin.cases ?_ (fun third => Fin.cases ?_ (fun empty => Fin.elim0 empty) third) second) first) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 1 / 2, 0, by decide, by decide, by decide, by decide, by decide⟩

/-- The reversed boundary-touching construction retains every same original box corner. -/
private def reversedCornerChecks : List Bool :=
  let work := insertCorners reverseContainingTriangle Box.unit reverseUnitCorners
  [hasVertex work.leaves (Corners.sideStart Box.unit 0),
   hasVertex work.leaves (Corners.sideStart Box.unit 1),
   hasVertex work.leaves (Corners.sideStart Box.unit 2),
   hasVertex work.leaves (Corners.sideStart Box.unit 3)]

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval reversedCornerChecks

/-- Every leaf of the four-corner chain has a nonnegative factor of the original signed area. -/
example (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) :
    ∀ face ∈ (insertCorners triangle box inside).leaves, ∃ factor : Rational, 0 ≤ factor ∧
      coordinateTriangleArea face.first face.second face.third =
        factor * coordinateTriangleArea triangle.first triangle.second triangle.third :=
  (insertCorners triangle box inside).refinement.factor

/-- The two crossing diagonals in the boundary-touching construction meet at the same midpoint. -/
private def firstFlip : DiagonalCrossing ⟨0, 2⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩ :=
  ⟨⟨1 / 2, 1⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

/-- The actual diagonal flip preserves closed coverage for every query. -/
example (query : Point Rational) :
    (LiesOnTriangle query (point (⟨0, 2⟩ : Canonical)) (point (⟨0, 1⟩ : Canonical))
        (point (⟨1, 0⟩ : Canonical)) ∨
      LiesOnTriangle query (point (⟨0, 2⟩ : Canonical)) (point (⟨1, 0⟩ : Canonical))
        (point (⟨1, 1⟩ : Canonical))) ↔
    (LiesOnTriangle query (point (⟨0, 2⟩ : Canonical)) (point (⟨0, 1⟩ : Canonical))
        (point (⟨1, 1⟩ : Canonical)) ∨
      LiesOnTriangle query (point (⟨0, 1⟩ : Canonical)) (point (⟨1, 0⟩ : Canonical))
        (point (⟨1, 1⟩ : Canonical))) :=
  firstFlip.cover query

/-- The actual diagonal flip also preserves the ordered signed-area sum. -/
example : CoordinateFan.areaSum [⟨⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩] =
    CoordinateFan.areaSum [⟨⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 1⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩] :=
  DiagonalCrossing.area ⟨0, 2⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩

/-- Coincident vertices and opposite endpoint fractions retain the same bounded crossing. -/
private def collapsedFlip : DiagonalCrossing ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ :=
  ⟨⟨0, 0⟩, ⟨0, by decide, by decide, by decide⟩, ⟨1, by decide, by decide, by decide⟩⟩

/-- A collapsed diagonal flip retains its exact coverage at every query. -/
example (query : Point Rational) := collapsedFlip.cover query

/-- The unit box diagonals meet at the same retained center. -/
private def boxFlip : DiagonalCrossing ⟨0, 1⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ :=
  ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

/-- The second flip exposes the two exact box-diagonal triangles while preserving coverage. -/
example (query : Point Rational) :
    (LiesOnTriangle query (point (⟨0, 1⟩ : Canonical)) (point (⟨0, 0⟩ : Canonical))
        (point (⟨1, 0⟩ : Canonical)) ∨
      LiesOnTriangle query (point (⟨0, 1⟩ : Canonical)) (point (⟨1, 0⟩ : Canonical))
        (point (⟨1, 1⟩ : Canonical))) ↔
    (LiesOnTriangle query (point (⟨0, 1⟩ : Canonical)) (point (⟨0, 0⟩ : Canonical))
        (point (⟨1, 1⟩ : Canonical)) ∨
      LiesOnTriangle query (point (⟨0, 0⟩ : Canonical)) (point (⟨1, 0⟩ : Canonical))
        (point (⟨1, 1⟩ : Canonical))) :=
  boxFlip.cover query

/-- An arbitrary bounded common crossing is usable by an ordinary-import client. -/
example {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) (query : Point Rational) :
    (LiesOnTriangle query (point a) (point b) (point c) ∨
      LiesOnTriangle query (point a) (point c) (point d)) ↔
    (LiesOnTriangle query (point a) (point b) (point d) ∨
      LiesOnTriangle query (point b) (point c) (point d)) := crossing.cover query

/-- Original lower-left box corner. -/
private def v0 : Canonical := ⟨0, 0⟩
/-- Original lower-right box corner. -/
private def v1 : Canonical := ⟨1, 0⟩
/-- Original upper-right box corner. -/
private def v2 : Canonical := ⟨1, 1⟩
/-- Original upper-left box corner. -/
private def v3 : Canonical := ⟨0, 1⟩
/-- Original triangle's second corner. -/
private def v4 : Canonical := ⟨2, 0⟩
/-- Original triangle's third corner. -/
private def v5 : Canonical := ⟨0, 2⟩

/-- Retain the literal three oriented coordinate occurrences. -/
private def face (a b c : Canonical) : CoordinateTriangle := ⟨a, b, c⟩

/-- Select the forward edge before its original opposite occurrence. -/
private def forwardBeforeOpposite : EdgeLocation v3 v1 [face v3 v1 v2, face v3 v0 v1] :=
  ⟨[], face v3 v1 v2, [face v3 v0 v1], rfl, v2, .inl rfl⟩

/-- Select the same forward edge after its original opposite occurrence. -/
private def forwardAfterOpposite : EdgeLocation v3 v1 [face v3 v0 v1, face v3 v1 v2] :=
  ⟨[face v3 v0 v1], face v3 v1 v2, [], rfl, v2, .inl rfl⟩

/-- Select one forward edge with no other occurrence. -/
private def forwardAlone : EdgeLocation v3 v1 [face v3 v1 v2] :=
  ⟨[], face v3 v1 v2, [], rfl, v2, .inl rfl⟩

/- The selected edge finds the actual later opposite occurrence and constructs the original ordered pair. -/
/-- info: true -/
#guard_msgs in
#eval match forwardBeforeOpposite.searchOpposite with
  | .later _ other =>
      let pair := forwardBeforeOpposite.laterPair other
      pair.left.opposite == v2 && pair.right.opposite == v0 && pair.right.before.length == 0
  | _ => false

/- The same selected edge also finds an earlier opposite occurrence without reordering the input. -/
/-- info: true -/
#guard_msgs in
#eval match forwardAfterOpposite.searchOpposite with
  | .earlier other =>
      let pair := forwardAfterOpposite.earlierPair other
      pair.left.opposite == v0 && pair.right.opposite == v2 && pair.right.before.length == 0
  | _ => false

/- An unpaired selected edge reports the finite absence case. -/
/-- info: true -/
#guard_msgs in
#eval match forwardAlone.searchOpposite with
  | .absent _ _ => true
  | _ => false

/-- The suffix proof identifies the second occurrence even when both face coordinates are equal. -/
example {faces : List CoordinateTriangle} (left : EdgeLocation v1 v3 faces)
    (split : left.after = [face v3 v1 v2, face v3 v1 v2]) :
    ∃ pair ∈ left.pairsAfter [] [face v3 v1 v2, face v3 v1 v2] (by simpa only [List.nil_append] using split),
      pair.right.before = [face v3 v1 v2] ∧ pair.right.face = face v3 v1 v2 ∧
        pair.right.after = [] ∧ pair.right.opposite = v2 := by
  have retained := left.pairsAfter_complete [] [face v3 v1 v2] (face v3 v1 v2) [] v2 (.inl rfl)
    (by simpa only [List.nil_append, List.cons_append] using split)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using retained

/-- The complete traversal retains both original positions of a displayed opposite-edge pair. -/
example (before between after : List CoordinateTriangle) :
    ∃ pair : EdgePair v3 v1 (before ++ face v3 v0 v1 :: (between ++ face v3 v1 v2 :: after)),
      (⟨v3, v1, pair⟩ : EdgeCandidate (before ++ face v3 v0 v1 :: (between ++ face v3 v1 v2 :: after))) ∈
        edgeCandidates (before ++ face v3 v0 v1 :: (between ++ face v3 v1 v2 :: after)) ∧
      pair.left.before = before ∧ pair.left.face = face v3 v0 v1 ∧
      pair.left.after = between ++ face v3 v1 v2 :: after ∧ pair.left.opposite = v0 ∧
      pair.right.before = between ∧ pair.right.face = face v3 v1 v2 ∧
      pair.right.after = after ∧ pair.right.opposite = v2 :=
  edgeCandidates_complete before (face v3 v0 v1) between (face v3 v1 v2) after v3 v1 v0 v2
    (.inr (.inl rfl)) (.inl rfl)

/-- A retained occurrence pair is also retained in the cached target-attempt list. -/
example (faces : List CoordinateTriangle) (a b : Canonical) (candidate : EdgeCandidate faces)
    (member : candidate ∈ edgeCandidates faces) :
    ∃ entry ∈ recoveryCandidates faces a b,
      (⟨entry.first, entry.last, entry.pair⟩ : EdgeCandidate faces) = candidate :=
  recoveryCandidates_contains faces a b candidate member

/-- Locate the original lower-left corner on its original closing edge. -/
private def site0 : Insertion (point v0) (point v0) (point v4) (point v5) :=
  .thirdFirst 1 (by decide) (by decide) (by decide)

/-- The first insertion retains its endpoint-degenerate second child. -/
private def step0 : Refinement (face v0 v4 v5) [face v5 v0 v4, face v0 v0 v4] :=
  .insert [] [] (face v0 v4 v5) v0 site0 .original

/-- Locate the lower-right corner on the displayed first child's original edge. -/
private def site1 : Insertion (point v1) (point v5) (point v0) (point v4) :=
  .secondThird (1 / 2) (by decide) (by decide) (by decide)

/-- Insert the lower-right corner and keep the degenerate suffix. -/
private def step1 : Refinement (face v0 v4 v5)
    [face v0 v1 v5, face v1 v4 v5, face v0 v0 v4] :=
  .insert [] [face v0 v0 v4] (face v5 v0 v4) v1 site1 step0

/-- Locate the upper-right corner on the displayed second child's original edge. -/
private def site2 : Insertion (point v2) (point v1) (point v4) (point v5) :=
  .secondThird (1 / 2) (by decide) (by decide) (by decide)

/-- Insert the upper-right corner at its retained face occurrence. -/
private def step2 : Refinement (face v0 v4 v5)
    [face v0 v1 v5, face v4 v2 v1, face v2 v5 v1, face v0 v0 v4] :=
  .insert [face v0 v1 v5] [face v0 v0 v4] (face v1 v4 v5) v2 site2 step1

/-- Locate the upper-left corner on the displayed first child's closing edge. -/
private def site3 : Insertion (point v3) (point v0) (point v1) (point v5) :=
  .thirdFirst (1 / 2) (by decide) (by decide) (by decide)

/-- All four original box corners have been inserted in their cyclic order. -/
private def step3 : Refinement (face v0 v4 v5)
    [face v5 v3 v1, face v3 v0 v1, face v4 v2 v1, face v2 v5 v1, face v0 v0 v4] :=
  .insert [] [face v4 v2 v1, face v2 v5 v1, face v0 v0 v4] (face v0 v1 v5) v3 site3 step2

/-- The first bounded diagonal flip introduces the original upper box side. -/
private def step4 : Refinement (face v0 v4 v5)
    [face v3 v2 v5, face v3 v0 v1, face v4 v2 v1, face v3 v1 v2, face v0 v0 v4] :=
  .flip [] [face v3 v0 v1, face v4 v2 v1] [face v0 v0 v4]
    (face v5 v3 v1) (face v2 v5 v1) (face v3 v2 v5) (face v3 v1 v2)
    ⟨v5, v3, v1, v2, .inl rfl, .inr (.inr rfl), .inr (.inl rfl), .inl rfl, firstFlip⟩ step3

/-- Search the two actual opposite edge occurrences and split both at the retained point. -/
private def synchronizedBoxEdge (middle : Canonical) : Option (Σ leaves, Refinement (face v0 v4 v5) leaves) :=
  match locateEdgePair v3 v1
      [face v3 v2 v5, face v3 v0 v1, face v4 v2 v1, face v3 v1 v2, face v0 v0 v4] with
  | .absent _ => none
  | .found pair =>
      match DiagonalCrossing.segmentPosition middle v3 v1 with
      | .outside _ => none
      | .inside position => some ⟨_, pair.split position step4⟩

/- Both sides of the actual common edge receive the same midpoint, with surrounding faces retained. -/
/-- info: true -/
#guard_msgs in
#eval let middle : Canonical := ⟨1 / 2, 1 / 2⟩
  match synchronizedBoxEdge middle with
  | none => false
  | some ⟨leaves, _⟩ => leaves.length == 7 &&
      leaves.any (fun f => f.first == v1 && f.second == middle && f.third == v0) &&
      leaves.any (fun f => f.first == middle && f.second == v3 && f.third == v0) &&
      leaves.any (fun f => f.first == v3 && f.second == middle && f.third == v2) &&
      leaves.any (fun f => f.first == middle && f.second == v1 && f.third == v2)

/- The original endpoint is accepted on both sides and retains the two degenerate child occurrences. -/
/-- info: true -/
#guard_msgs in
#eval match synchronizedBoxEdge v3 with
  | none => false
  | some ⟨leaves, _⟩ => leaves.length == 7 &&
      leaves.any (fun f => f.first == v3 && f.second == v3 && f.third == v0) &&
      leaves.any (fun f => f.first == v3 && f.second == v3 && f.third == v2)

/-- An ordinary client retains the original closed coverage after the synchronized split. -/
example {original : CoordinateTriangle} {faces : List CoordinateTriangle} {a c middle : Canonical}
    (pair : EdgePair a c faces) (position : DiagonalCrossing.SegmentPosition middle a c)
    (previous : Refinement original faces) (query : Point Rational) :=
  (pair.split position previous).cover query

/-- Search the original face occurrences, then replay the two located opposite edges. -/
private def searchedBoxFlip : Option (Σ leaves, Refinement (face v0 v4 v5) leaves) :=
  match locateEdgePair v3 v1
      [face v3 v2 v5, face v3 v0 v1, face v4 v2 v1, face v3 v1 v2, face v0 v0 v4] with
  | .absent _ => none
  | .found pair =>
      let prepared := pair.prepareRecovery v0 v2
      let checked := prepared.check
      letI := checked.readyDecision
      if ready : checked.Ready then
        some ⟨_, checked.refine ready step4⟩
      else none

/- The actual scan finds both box-diagonal faces and retains the three other occurrences. -/
/-- info: true -/
#guard_msgs in
#eval match searchedBoxFlip with
  | none => false
  | some ⟨leaves, _⟩ => leaves.length == 5 &&
      leaves.any (fun f => f.first == v3 && f.second == v0 && f.third == v2) &&
      leaves.any (fun f => f.first == v0 && f.second == v1 && f.third == v2)

/- A first edge without a later opposite edge proves no ordered pair exists. -/
/-- info: true -/
#guard_msgs in
#eval match locateEdgePair v3 v1 [face v3 v0 v1] with
  | .absent _ => true
  | _ => false

/- A forward occurrence before the only reverse occurrence is not an ordered pair. -/
/-- info: true -/
#guard_msgs in
#eval match locateEdgePair v3 v1 [face v3 v1 v2, face v3 v0 v1] with
  | .absent _ => true
  | _ => false

/-- The complete absence certificate excludes any pair retaining actual ordered positions. -/
example {faces : List CoordinateTriangle} {a c : Canonical}
    (none : ¬ OrderedEdgePair a c faces) (pair : EdgePair a c faces) : False :=
  none pair.ordered

/-- Ordinary clients can replay any two located opposite edges with their actual crossing. -/
example {original : CoordinateTriangle} {faces : List CoordinateTriangle} {a c : Canonical}
    (pair : EdgePair a c faces) (previous : Refinement original faces)
    (crossing : DiagonalCrossing a pair.left.opposite c pair.right.opposite) := pair.flip previous crossing

/-- Inspect the retained preparation of an actual selected opposite-edge pair. -/
private def preparedPairTag (a b c d : Canonical) : Nat :=
  match locateEdgePair a c [face a b c, face a c d] with
  | .absent _ => 4
  | .found pair =>
      let prepared := pair.prepareFlip
      match prepared.result with
      | .computed _ => 0
      | .disjoint _ => 1
      | .endpoint _ _ _ _ => 2
      | .unresolved _ _ _ _ _ _ _ => 3

/- Computed crossings, disjointness, endpoint overlap and unresolved collinearity remain distinct. -/
/-- info: [0, 1, 2, 3] -/
#guard_msgs in
#eval [preparedPairTag v5 v3 v1 v2, preparedPairTag v0 v3 v1 v2,
  preparedPairTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩,
  preparedPairTag ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩ ⟨3, 0⟩]

/-- The checked outcome is tied to the same retained attempt and original pair. -/
example {faces : List CoordinateTriangle} {a c : Canonical} (pair : EdgePair a c faces)
    (prepared : pair.FlipPreparation) :
    prepared.attempt = DiagonalCrossing.attempt a pair.left.opposite c pair.right.opposite ∧
      prepared.result = prepared.attempt.intersection := ⟨prepared.attempt_eq, prepared.result_eq⟩

/-- Inspect the retained target-crossing and flip decision for an actual edge pair. -/
private def recoveryTag (a b c d targetFirst targetLast : Canonical) : Nat :=
  match locateEdgePair a c [face a b c, face a c d] with
  | .absent _ => 5
  | .found pair =>
      let prepared := pair.prepareRecovery targetFirst targetLast
      match prepared.check with
      | .ready _ _ _ => 0
      | .targetBoundary _ _ => 1
      | .targetIncomplete _ =>
          match prepared.targetResult with
          | .disjoint _ => 2
          | .unresolved _ _ _ _ _ _ _ => 4
          | _ => 5
      | .flipIncomplete _ _ _ => 3

/- Strict crossing, boundary contact, disjointness, rejected flip and unresolved collinearity are retained. -/
/-- info: [0, 1, 2, 3, 4] -/
#guard_msgs in
#eval [recoveryTag v3 v0 v1 v2 v0 v2, recoveryTag v3 v0 v1 v2 v3 v0,
  recoveryTag v3 v0 v1 v2 v4 v5,
  recoveryTag v0 v3 v1 v2 ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩,
  recoveryTag ⟨2, 0⟩ ⟨2, 1⟩ ⟨3, 0⟩ ⟨3, 1⟩ ⟨0, 0⟩ ⟨1, 0⟩]

/-- Traverse the actual ordered occurrences, retain every check, and replay the first ready flip. -/
private def enumeratedBoxFlip : Option (Σ leaves, Refinement (face v0 v4 v5) leaves) :=
  let faces := [face v3 v2 v5, face v3 v0 v1, face v4 v2 v1, face v3 v1 v2, face v0 v0 v4]
  let candidates := recoveryCandidates faces v0 v2
  match locateRecovery candidates with
  | .exhausted _ => none
  | .found location =>
      let progress := location.selected.prepareProgress
      let checked := progress.check
      letI := checked.readyDecision
      if ready : checked.Ready then some ⟨_, checked.refine ready step4⟩ else none

/- The retained traversal selects a real ready occurrence and replays the actual box flip. -/
/-- info: true -/
#guard_msgs in
#eval match enumeratedBoxFlip with
  | none => false
  | some ⟨leaves, _⟩ => leaves.length == 5 &&
      leaves.any (fun f => f.first == v3 && f.second == v0 && f.third == v2) &&
      leaves.any (fun f => f.first == v0 && f.second == v1 && f.third == v2)

/-- A selected recovery location retains the complete original finite attempt list. -/
example {faces : List CoordinateTriangle} {a b : Canonical}
    {candidates : List (RecoveryCandidate faces a b)} (location : RecoveryLocation candidates) :
    candidates = location.before ++ location.selected :: location.after ∧ location.selected.checked.Ready :=
  ⟨location.split_eq, location.ready⟩

/-- Inspect the actual replacement-diagonal progress check for a selected box edge. -/
private def progressTag (targetFirst targetLast : Canonical) : Nat :=
  let faces := [face v3 v0 v1, face v3 v1 v2]
  let candidates := recoveryCandidates faces targetFirst targetLast
  match locateRecovery candidates with
  | .exhausted _ => 5
  | .found location =>
      let progress := location.selected.prepareProgress
      match progress.check with
      | .recovered _ _ => 0
      | .clear _ _ => 1
      | .crossed _ _ _ => 2
      | .unresolved _ _ => 3
      | .initialIncomplete _ => 4

/- Recovery, a clear replacement, another strict crossing, and collinear uncertainty stay distinct. -/
/-- info: [0, 1, 2, 3] -/
#guard_msgs in
#eval [progressTag v0 v2, progressTag ⟨1 / 10, 3 / 4⟩ ⟨2 / 5, 3 / 4⟩,
  progressTag ⟨-1, 1 / 3⟩ ⟨2, 1 / 3⟩, progressTag ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩]

/-- The second bounded diagonal flip retains both literal requested box triangle occurrences. -/
private def step5 : Refinement (face v0 v4 v5)
    [face v3 v2 v5, face v0 v2 v3, face v4 v2 v1, face v0 v1 v2, face v0 v0 v4] :=
  .flip [face v3 v2 v5] [face v4 v2 v1] [face v0 v0 v4]
    (face v3 v0 v1) (face v3 v1 v2) (face v0 v2 v3) (face v0 v1 v2)
    ⟨v3, v0, v1, v2, .inl rfl, .inl rfl, .inr (.inl rfl), .inl rfl, boxFlip⟩ step4

/-- Add a degenerate retained prefix before the face refined by the two actual flips. -/
private def outerForFlip : Refinement (face v0 v4 v5) [face v0 v0 v5, face v0 v4 v5] :=
  .insert [] [] (face v0 v4 v5) v0 (.firstSecond 0 (by decide) (by decide) (by decide)) .original

/-- Embed both actual flips after a nonempty prefix while preserving their ordered occurrences. -/
private def embeddedFlips : Refinement (face v0 v4 v5)
    [face v0 v0 v5, face v3 v2 v5, face v0 v2 v3, face v4 v2 v1, face v0 v1 v2, face v0 v0 v4] :=
  step5.splice [face v0 v0 v5] [] outerForFlip

/-- Count the actual flip constructors of a retained refinement sequence. -/
private def flipCount {original : CoordinateTriangle} {leaves : List CoordinateTriangle} :
    Refinement original leaves → Nat
  | .original => 0
  | .insert _ _ _ _ _ previous => flipCount previous
  | .cyclic _ _ _ _ _ _ _ _ _ previous => flipCount previous
  | .flip _ _ _ _ _ _ _ _ previous => 1 + flipCount previous

/-- The original farther right corner in the concrete box-line example. -/
private def farRight : Canonical := ⟨3, 0⟩

/-- The original farther upper corner in the concrete box-line example. -/
private def farTop : Canonical := ⟨0, 3⟩

/-- The actual first cut of the original slanted side. -/
private def rightTop : Canonical := ⟨1, 2⟩

/-- The actual second cut of the original slanted side. -/
private def topRight : Canonical := ⟨2, 1⟩

/-- The extra point on the original box top side produced by the two line cuts. -/
private def topMiddle : Canonical := ⟨1 / 2, 1⟩

/-- Present the original enclosing triangle from its right corner. -/
private def enclosingRotated : Refinement enclosingTriangle [face farRight farTop v0] :=
  .cyclic [] [] v0 farRight farTop enclosingTriangle (face farRight farTop v0)
    (.inl rfl) (.inr (.inl rfl)) .original

/-- Cut the original enclosing triangle on the same vertical box side. -/
private def enclosingVertical : Refinement enclosingTriangle
    [face rightTop v0 v1, face farRight rightTop v1, face rightTop farTop v0] :=
  Refinement.cutAtFirst [] [] farRight farTop v0 rightTop v1 (2 / 3) (2 / 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) enclosingRotated

/-- Cut the first vertical child on the same horizontal box side. -/
private def enclosingHorizontalFirst : Refinement enclosingTriangle
    [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face farRight rightTop v1, face rightTop farTop v0] :=
  Refinement.cutAtFirst [] [face farRight rightTop v1, face rightTop farTop v0]
    rightTop v0 v1 topMiddle v2 (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) enclosingVertical

/-- Present the second vertical child from its crossing apex. -/
private def enclosingSecondRotated : Refinement enclosingTriangle
    [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face rightTop v1 farRight, face rightTop farTop v0] :=
  .cyclic [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1]
    [face rightTop farTop v0] farRight rightTop v1 (face farRight rightTop v1)
    (face rightTop v1 farRight) (.inl rfl) (.inr (.inl rfl)) enclosingHorizontalFirst

/-- Cut the second vertical child on the original horizontal box side. -/
private def enclosingHorizontalSecond : Refinement enclosingTriangle
    [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
      face rightTop farTop v0] :=
  Refinement.cutAtFirst [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1]
    [face rightTop farTop v0] rightTop v1 farRight v2 topRight (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) enclosingSecondRotated

/-- Present the last vertical child from its crossing apex. -/
private def enclosingThirdRotated : Refinement enclosingTriangle
    [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
      face v0 rightTop farTop] :=
  .cyclic [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight] []
    rightTop farTop v0 (face rightTop farTop v0) (face v0 rightTop farTop)
    (.inl rfl) (.inr (.inr rfl)) enclosingHorizontalSecond

/-- All nine literal occurrences of the two original box-side cuts are retained. -/
private def enclosingHorizontalThird : Refinement enclosingTriangle
    [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
      face topMiddle farTop v3, face v0 topMiddle v3, face topMiddle rightTop farTop] :=
  Refinement.cutAtFirst [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight] []
    v0 rightTop farTop topMiddle v3 (1 / 2) (1 / 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) enclosingThirdRotated

/-- Compare the literal coordinates of two ordered face lists. -/
private def sameFaces : List CoordinateTriangle → List CoordinateTriangle → Bool
  | [], [] => true
  | first :: firstTail, second :: secondTail =>
      first.first == second.first && first.second == second.second && first.third == second.third &&
        sameFaces firstTail secondTail
  | _, _ => false

/- The independently replayed line cuts have the same nine concrete coordinate occurrences. -/
/-- info: true -/
#guard_msgs in
#eval sameFaces actualBoxCuts.leaves
  [face topMiddle v1 v2, face rightTop topMiddle v2, face topMiddle v0 v1,
    face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
    face topMiddle farTop v3, face v0 topMiddle v3, face topMiddle rightTop farTop]

/-- Two ordered interior occurrences on the original lower box side. -/
private def lowerThird : Canonical := ⟨1 / 3, 0⟩
private def lowerTwoThirds : Canonical := ⟨2 / 3, 0⟩

/-- Each stored position uses the same first original side endpoint and its actual successor. -/
private def lowerChain : BoundaryChain v0 lowerThird v1 [lowerTwoThirds, v1] :=
  .step lowerTwoThirds ⟨1 / 2, by decide, by decide, by decide⟩
    (.step v1 ⟨2 / 3, by decide, by decide, by decide⟩ (.done v1))

/-- Count the actual insertion steps in an ordered refinement. -/
private def insertionCount {original : CoordinateTriangle} {leaves : List CoordinateTriangle} :
    Refinement original leaves → Nat
  | .original => 0
  | .insert _ _ _ _ _ previous => 1 + insertionCount previous
  | .cyclic _ _ _ _ _ _ _ _ _ previous => insertionCount previous
  | .flip _ _ _ _ _ _ _ _ previous => insertionCount previous

/-- Count successful positions retained before the exact first invalid side point. -/
private def boundaryFailureDepth {first current : Canonical} {rest : List Canonical} :
    BoundaryChain.Failure first current rest → Nat
  | .head _ _ => 0
  | .tail _ _ failure => 1 + boundaryFailureDepth failure

/-- Execute the checked chain and consume its actual positions in the fan builder. -/
private def inspectBoundaryCheck (first current : Canonical) (rest : List Canonical) : Bool × Nat :=
  match BoundaryChain.check first current rest with
  | .ready _ chain => (true, insertionCount (chain.build v3))
  | .invalid failure => (false, boundaryFailureDepth failure)

/- Valid, immediately invalid, later invalid and repeated-endpoint lists keep their actual result. -/
/-- info: [(true, 2), (false, 0), (false, 1), (true, 2)] -/
#guard_msgs in
#eval [inspectBoundaryCheck v0 lowerThird [lowerTwoThirds, v1],
  inspectBoundaryCheck v0 lowerTwoThirds [lowerThird],
  inspectBoundaryCheck v0 lowerThird [lowerTwoThirds, v3],
  inspectBoundaryCheck v0 v0 [v0, v1]]

/-- An invalid attempt refutes only the same original ordered chain. -/
example {first current last : Canonical} {rest : List Canonical}
    (failure : BoundaryChain.Failure first current rest) : BoundaryChain first current last rest → False :=
  failure.reject

/-- Construct the fan directly from the retained bounded side positions. -/
private def lowerBuiltFan : Refinement (face v3 v0 v1)
    [face v3 v0 lowerThird, face v3 lowerThird lowerTwoThirds, face v3 lowerTwoThirds v1] := by
  simpa only [face, boundaryFanTail] using lowerChain.build v3

/-- info: 2 -/
#guard_msgs in
#eval insertionCount lowerBuiltFan

/-- The same retained chain constructs and then folds the actual bounded-split fan. -/
private def lowerBuiltFolded : Refinement (face v3 v0 v1)
    [face v3 v0 v1, face v0 lowerThird lowerTwoThirds, face v0 lowerTwoThirds v1] := by
  simpa only [face, boundaryFanTail, boundaryDebris, List.nil_append, List.append_nil] using
    lowerChain.refine v3 [] [] [] lowerBuiltFan

/-- info: (2, 2) -/
#guard_msgs in
#eval (insertionCount lowerBuiltFolded, flipCount lowerBuiltFolded)

/-- Repeated endpoint occurrences are retained as genuine bounded split steps. -/
private def endpointChain : BoundaryChain v0 v0 v1 [v0, v1] :=
  .step v0 ⟨0, by decide, by decide, by decide⟩
    (.step v1 ⟨0, by decide, by decide, by decide⟩ (.done v1))

/-- info: 2 -/
#guard_msgs in
#eval insertionCount (endpointChain.build v3)

/-- The same original chain builds an actual fan without a pre-existing refinement. -/
example {first current last apex : Canonical} {rest : List Canonical}
    (chain : BoundaryChain first current last rest) :
    Refinement ⟨apex, first, last⟩ (⟨apex, first, current⟩ :: boundaryFanTail apex current rest) :=
  chain.build apex

/-- Split the original lower side at the first retained third. -/
private def lowerFirstSplit : Refinement (face v3 v0 v1)
    [face v0 lowerThird v3, face lowerThird v1 v3] :=
  .insert [] [] (face v3 v0 v1) lowerThird (.secondThird (1 / 3) (by decide) (by decide) (by decide)) .original

/-- Present the first child from the original apex. -/
private def lowerFirstCyclic : Refinement (face v3 v0 v1)
    [face v3 v0 lowerThird, face lowerThird v1 v3] :=
  .cyclic [] [face lowerThird v1 v3] v0 lowerThird v3 (face v0 lowerThird v3) (face v3 v0 lowerThird)
    (.inl rfl) (.inr (.inr rfl)) lowerFirstSplit

/-- Present the second child from the same original apex. -/
private def lowerSecondCyclic : Refinement (face v3 v0 v1)
    [face v3 v0 lowerThird, face v3 lowerThird v1] :=
  .cyclic [face v3 v0 lowerThird] [] lowerThird v1 v3 (face lowerThird v1 v3) (face v3 lowerThird v1)
    (.inl rfl) (.inr (.inr rfl)) lowerFirstCyclic

/-- A bounded midpoint on the first edge of a collinear parent. -/
private def collinearMiddle : Canonical := ⟨1 / 2, 0⟩

/-- An actual bounded edge split of the collinear original face. -/
private def collinearSplit : Refinement (face v0 v1 v4)
    [face v0 collinearMiddle v4, face collinearMiddle v1 v4] :=
  .insert [] [] (face v0 v1 v4) collinearMiddle (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) .original

/-- The old vertex is initially saturated, but one actual child contains it without retaining it as a vertex.

The collinear parent and first child are both degenerate. The local split is
still bounded and preserves the original closed coverage; this refutes a
blanket saturation-preservation claim for arbitrary refinement steps.
-/
example : (∀ part ∈ [face v0 v1 v4], FaceContains part (point v1) → VertexAt part v1) ∧
    (∃ part ∈ [face v0 collinearMiddle v4, face collinearMiddle v1 v4],
      FaceContains part (point v1) ∧ ¬ VertexAt part v1) := by
  constructor
  · intro part member _
    cases member with
    | head => exact .inr (.inl rfl)
    | tail _ impossible => nomatch impossible
  · refine ⟨face v0 collinearMiddle v4, List.Mem.head _, ?_, ?_⟩
    · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
    · decide

/-- The same actual degenerate split still covers its original closed face. -/
example (query : Point Rational) : FaceContains (face v0 v1 v4) query ↔
    ∃ part ∈ [face v0 collinearMiddle v4, face collinearMiddle v1 v4], FaceContains part query :=
  collinearSplit.cover query

/-- The actual first sweep retains the original middle coordinate of a collinear face. -/
private def firstCollinearSweep := PointSweep.build v1 [face v0 v1 v4]

/-- The actual second sweep uses the same midpoint as the explicit local counterexample. -/
private def secondCollinearSweep := PointSweep.build collinearMiddle firstCollinearSweep.leaves

/-- Detect an actual leaf containing the old target without using it as a literal vertex. -/
private def missesOldVertex (part : CoordinateTriangle) : Bool :=
  match LiesOnTriangle.decideMembership (point v1) (point part.first) (point part.second) (point part.third) with
  | .outside _ => false
  | .inside _ => !(part.first == v1 || part.second == v1 || part.third == v1)

/- This particular computed second sweep does not reproduce the local obstruction. -/
/-- info: false -/
#guard_msgs in
#eval secondCollinearSweep.leaves.any missesOldVertex

/-- A point in the shared edge of the two actual lower-side children. -/
private def sharedMid : Canonical := ⟨1 / 6, 1 / 2⟩

/-- Split only one occurrence of the original shared edge at its bounded midpoint. -/
private def hangingRefinement : Refinement (face v3 v0 v1)
    [face lowerThird sharedMid v0, face sharedMid v3 v0, face v3 lowerThird v1] :=
  .insert [] [face v3 lowerThird v1] (face v3 v0 lowerThird) sharedMid
    (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) lowerSecondCyclic

/-- Select the unchanged occurrence of the original shared edge after the one-sided split. -/
private def hangingEdge : EdgeLocation v3 lowerThird
    [face lowerThird sharedMid v0, face sharedMid v3 v0, face v3 lowerThird v1] :=
  ⟨[face lowerThird sharedMid v0, face sharedMid v3 v0], face v3 lowerThird v1, [], rfl, v1, .inl rfl⟩

/-- The hanging point is strictly inside the original nondegenerate triangle. -/
private def hangingInterior : InteriorPoint (point v3) (point v0) (point v1) :=
  ⟨⟨1 / 2, by decide⟩, ⟨1 / 3, by decide⟩, ⟨1 / 6, by decide⟩, by decide, point sharedMid, by decide⟩

/-- The unpaired face and the original face both have nonzero signed area. -/
example : coordinateTriangleArea v3 v0 v1 ≠ 0 ∧ coordinateTriangleArea v3 lowerThird v1 ≠ 0 := by
  constructor <;> decide

/-- The strict interior witness retains the actual shared-edge midpoint. -/
example : hangingInterior.point = point sharedMid := rfl

/-- Neither face produced by the one-sided split carries the unsplit reverse edge. -/
example (opposite : Canonical) :
    ¬ CyclicFace (face lowerThird sharedMid v0) lowerThird v3 opposite ∧
    ¬ CyclicFace (face sharedMid v3 v0) lowerThird v3 opposite := by
  constructor
  · intro cycle
    rcases cycle with equal | equal | equal
    · have impossible : sharedMid = v3 := congrArg CoordinateTriangle.second equal
      exact (by decide : sharedMid ≠ v3) impossible
    · have impossible : lowerThird = v3 := congrArg CoordinateTriangle.first equal
      exact (by decide : lowerThird ≠ v3) impossible
    · have impossible : sharedMid = lowerThird := congrArg CoordinateTriangle.second equal
      exact (by decide : sharedMid ≠ lowerThird) impossible
  · intro cycle
    rcases cycle with equal | equal | equal
    · have impossible : sharedMid = lowerThird := congrArg CoordinateTriangle.first equal
      exact (by decide : sharedMid ≠ lowerThird) impossible
    · have impossible : sharedMid = v3 := congrArg CoordinateTriangle.first equal
      exact (by decide : sharedMid ≠ v3) impossible
    · have impossible : v3 = lowerThird := congrArg CoordinateTriangle.second equal
      exact (by decide : v3 ≠ lowerThird) impossible

/- A valid refinement can leave a nondegenerate internal edge without a literal reverse occurrence. -/
/-- info: true -/
#guard_msgs in
#eval match hangingEdge.searchOpposite with
  | .absent _ _ => true
  | _ => false

/-- The one-sided split retains exact closed coverage of the original face. -/
example (query : Point Rational) : FaceContains (face v3 v0 v1) query ↔
    ∃ part ∈ [face lowerThird sharedMid v0, face sharedMid v3 v0, face v3 lowerThird v1],
      FaceContains part query := hangingRefinement.cover query

/-- Sweep both actual shared-edge face occurrences using one decision per face. -/
private def sharedSweep : PointSweep sharedMid [face v3 v0 lowerThird, face v3 lowerThird v1] :=
  PointSweep.build sharedMid [face v3 v0 lowerThird, face v3 lowerThird v1]

/-- Splice the same cached shared-edge local steps into the original refinement. -/
private def sharedSweepRefinement : Refinement (face v3 v0 v1) sharedSweep.leaves := by
  simpa only [List.nil_append, List.append_nil] using sharedSweep.refine [] [] lowerSecondCyclic

/- Both faces sharing the edge are split into their actual ordered original-coordinate children. -/
/-- info: true -/
#guard_msgs in
#eval sameFaces sharedSweep.leaves
  [face lowerThird sharedMid v0, face sharedMid v3 v0, face v3 sharedMid v1, face sharedMid lowerThird v1]

/-- Every resulting occurrence containing the shared point has the same literal vertex. -/
example (part : CoordinateTriangle) (member : part ∈ sharedSweep.leaves)
    (inside : FaceContains part (point sharedMid)) : VertexAt part sharedMid :=
  sharedSweep.saturated part member inside

/-- Any retained edge spanning the swept midpoint strictly belongs to a zero-area face. -/
example (part : CoordinateTriangle) (member : part ∈ sharedSweep.leaves)
    {a b c : Canonical} (cycle : CyclicFace part a b c)
    (position : DiagonalCrossing.SegmentPosition sharedMid a b)
    (lower : 0 < position.time) (upper : position.time < 1) :
    coordinateTriangleArea part.first part.second part.third = 0 :=
  sharedSweep.strict_edge_area_zero part member cycle position lower upper

/-- The cached local sweep retains exact closed coverage of the original face. -/
example (query : Point Rational) : FaceContains (face v3 v0 v1) query ↔
    ∃ part ∈ sharedSweep.leaves, FaceContains part query := sharedSweepRefinement.cover query

/-- Split the actual remaining side at its retained two-thirds point. -/
private def lowerSecondSplit : Refinement (face v3 v0 v1)
    [face v3 v0 lowerThird, face lowerThird lowerTwoThirds v3, face lowerTwoThirds v1 v3] :=
  .insert [face v3 v0 lowerThird] [] (face v3 lowerThird v1) lowerTwoThirds
    (.secondThird (1 / 2) (by decide) (by decide) (by decide)) lowerSecondCyclic

/-- Retain the three original-apex fan occurrences from the two actual bounded splits. -/
private def lowerFan : Refinement (face v3 v0 v1)
    [face v3 v0 lowerThird, face v3 lowerThird lowerTwoThirds, face v3 lowerTwoThirds v1] := by
  have first := Refinement.cyclic [face v3 v0 lowerThird] [face lowerTwoThirds v1 v3]
    lowerThird lowerTwoThirds v3 (face lowerThird lowerTwoThirds v3) (face v3 lowerThird lowerTwoThirds)
    (.inl rfl) (.inr (.inr rfl)) lowerSecondSplit
  exact .cyclic [face v3 v0 lowerThird, face v3 lowerThird lowerTwoThirds] []
    lowerTwoThirds v1 v3 (face lowerTwoThirds v1 v3) (face v3 lowerTwoThirds v1)
    (.inl rfl) (.inr (.inr rfl)) first

/-- Replay the chain on the actual fan formed by both original bounded splits. -/
private def lowerFolded : Refinement (face v3 v0 v1)
    [face v3 v0 v1, face v0 lowerThird lowerTwoThirds, face v0 lowerTwoThirds v1] := by
  simpa only [face, boundaryFanTail, boundaryDebris, List.nil_append, List.append_nil] using
    lowerChain.refine v3 [] [] [] lowerFan

/-- info: 2 -/
#guard_msgs in
#eval flipCount lowerFolded

/-- Two successive flips retain the original fan and both ordered zero-area side occurrences. -/
example {original : CoordinateTriangle}
    (previous : Refinement original [face v3 v0 lowerThird, face v3 lowerThird lowerTwoThirds,
      face v3 lowerTwoThirds v1]) :
    Refinement original [face v3 v0 v1, face v0 lowerThird lowerTwoThirds, face v0 lowerTwoThirds v1] := by
  simpa only [face, boundaryFanTail, boundaryDebris, List.nil_append, List.append_nil] using
    lowerChain.refine v3 [] [] [] previous

/-- Both original boundary occurrences retained by the traversal have zero signed area. -/
example : ∀ part ∈ [face v0 lowerThird lowerTwoThirds, face v0 lowerTwoThirds v1],
    coordinateTriangleArea part.first part.second part.third = 0 := lowerChain.debris_zero

/-- The first fan flip uses the actual crossing of the two displayed diagonals. -/
private def topFanCrossing : DiagonalCrossing v0 v1 topMiddle v3 :=
  ⟨⟨1 / 3, 2 / 3⟩, ⟨2 / 3, by decide, by decide, by decide⟩, ⟨2 / 3, by decide, by decide, by decide⟩⟩

/-- The retained top midpoint lies on the original upper box side. -/
private def topMiddlePosition : DiagonalCrossing.SegmentPosition topMiddle v2 v3 :=
  ⟨1 / 2, by decide, by decide, by decide⟩

/-- The two bounded flips retain the two box-diagonal faces and the degenerate top occurrence. -/
private def enclosingBoundaryFan : Refinement enclosingTriangle
    [face v1 v2 v3, face rightTop topMiddle v2, face v0 v1 v3,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
      face topMiddle farTop v3, face v2 topMiddle v3, face topMiddle rightTop farTop] :=
  Refinement.boundaryFan [] [face rightTop topMiddle v2]
    [face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight, face topMiddle farTop v3]
    [face topMiddle rightTop farTop] v0 v1 v2 v3 topMiddle topFanCrossing topMiddlePosition
    enclosingHorizontalThird

/-- info: 2 -/
#guard_msgs in
#eval flipCount enclosingBoundaryFan

/-- The complete concrete refinement covers the original enclosing triangle. -/
example (query : Point Rational) : FaceContains enclosingTriangle query ↔
    ∃ leaf ∈ [face v1 v2 v3, face rightTop topMiddle v2, face v0 v1 v3,
      face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
      face topMiddle farTop v3, face v2 topMiddle v3, face topMiddle rightTop farTop],
      FaceContains leaf query := enclosingBoundaryFan.cover query

/-- Every final occurrence retains a nonnegative factor of the original signed area. -/
example : ∀ child ∈ [face v1 v2 v3, face rightTop topMiddle v2, face v0 v1 v3,
    face v2 farRight topRight, face rightTop v2 topRight, face v2 v1 farRight,
    face topMiddle farTop v3, face v2 topMiddle v3, face topMiddle rightTop farTop],
    ∃ factor : Rational, 0 ≤ factor ∧
      coordinateTriangleArea child.first child.second child.third =
        factor * coordinateTriangleArea enclosingTriangle.first enclosingTriangle.second enclosingTriangle.third :=
  enclosingBoundaryFan.factor

/-- The third replacement is the same retained zero-area original top-side occurrence. -/
example : coordinateTriangleArea v2 topMiddle v3 = 0 := topMiddlePosition.area_zero

/-- Original box-side bounds exclude a face from the actual strict box, even at a degenerate side. -/
example (query : Canonical) (strict : Box.unit.StrictContains query) :
    ¬ FaceContains (face v2 topMiddle v3) (point query) :=
  separated_exterior Box.unit (face v2 topMiddle v3)
    (.inr (.inr (.inr ⟨by decide, by decide, by decide⟩))) query strict

/-- The same ordinary-import API handles every original side without enlarging the box. -/
example (box : Box) (triangle : CoordinateTriangle)
    (left : triangle.first.re ≤ box.xLower ∧ triangle.second.re ≤ box.xLower ∧ triangle.third.re ≤ box.xLower)
    (query : Canonical) (strict : box.StrictContains query) : ¬ FaceContains triangle (point query) :=
  separated_exterior box triangle (.inl left) query strict

/-- A closed box above the unit box containing the actual upper exterior faces. -/
private def upperBoundingBox : Box := ⟨0, 3, 1, 3, by decide, by decide⟩

/-- A closed box to the right of the unit box containing the actual right exterior faces. -/
private def rightBoundingBox : Box := ⟨1, 3, 0, 3, by decide, by decide⟩

/-- A triangle whose vertices lie in the retained upper box misses the strict unit box. -/
private theorem upperBoxExterior (a b c query : Canonical) (strict : Box.unit.StrictContains query)
    (first : upperBoundingBox.Contains a) (second : upperBoundingBox.Contains b)
    (third : upperBoundingBox.Contains c) : ¬ FaceContains (face a b c) (point query) := by
  intro inside
  have member := box_triangleClosed upperBoundingBox (point a) (point b) (point c) (point query)
    first second third inside
  have bound : 1 ≤ query.im := member.2.2.1
  exact strict.2.2.2.not_ge bound

/-- A triangle whose vertices lie in the retained right box misses the strict unit box. -/
private theorem rightBoxExterior (a b c query : Canonical) (strict : Box.unit.StrictContains query)
    (first : rightBoundingBox.Contains a) (second : rightBoundingBox.Contains b)
    (third : rightBoundingBox.Contains c) : ¬ FaceContains (face a b c) (point query) := by
  intro inside
  have member := box_triangleClosed rightBoundingBox (point a) (point b) (point c) (point query)
    first second third inside
  have bound : 1 ≤ query.re := member.1
  exact strict.2.1.not_ge bound

/-- Every other actual occurrence in the concrete two-flip construction misses the strict box. -/
example (query : Canonical) (strict : Box.unit.StrictContains query) :
    ∀ exterior ∈ [face rightTop topMiddle v2, face v2 farRight topRight, face rightTop v2 topRight,
      face v2 v1 farRight, face topMiddle farTop v3, face v2 topMiddle v3,
      face topMiddle rightTop farTop], ¬ FaceContains exterior (point query) := by
  intro exterior member
  cases member with
  | head => exact upperBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
  | tail _ member =>
    cases member with
    | head => exact rightBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
    | tail _ member =>
      cases member with
      | head => exact rightBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
      | tail _ member =>
        cases member with
        | head => exact rightBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
        | tail _ member =>
          cases member with
          | head => exact upperBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
          | tail _ member =>
            cases member with
            | head => exact upperBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
            | tail _ member =>
              cases member with
              | head => exact upperBoxExterior _ _ _ query strict (by decide) (by decide) (by decide)
              | tail _ impossible => nomatch impossible

/-- info: 2 -/
#guard_msgs in
#eval flipCount embeddedFlips

/-- The complete fixed ordered refinement retains its original closed coverage. -/
example (query : Point Rational) :
    FaceContains (face v0 v4 v5) query ↔
      ∃ child ∈ [face v3 v2 v5, face v0 v2 v3, face v4 v2 v1, face v0 v1 v2, face v0 v0 v4],
        FaceContains child query := step5.cover query

/-- The complete fixed ordered refinement retains the original signed area. -/
example : CoordinateFan.areaSum
    [face v3 v2 v5, face v0 v2 v3, face v4 v2 v1, face v0 v1 v2, face v0 v0 v4] =
      coordinateTriangleArea v0 v4 v5 := step5.area

/-- The retained upper exterior child is disjoint from the strict original unit box. -/
private theorem upperExterior (query : Canonical) (strict : Box.unit.StrictContains query) :
    ¬ FaceContains (face v3 v2 v5) (point query) := by
  intro inside
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := inside
  have y := congrArg Point.y reading
  change a * 1 + b * 1 + c * 2 = query.im at y
  have difference : query.im - 1 = c := by
    calc
      _ = (a * 1 + b * 1 + c * 2) - 1 := by rw [y]
      _ = (a + b + c) - 1 + c := by ring1
      _ = c := by rw [sum]; ring1
  have bound : 1 ≤ query.im := Arithmetic.le_of_sub_nonneg_direct (by rw [difference]; exact hc)
  exact strict.2.2.2.not_ge bound

/-- The retained right exterior child is disjoint from the strict original unit box. -/
private theorem rightExterior (query : Canonical) (strict : Box.unit.StrictContains query) :
    ¬ FaceContains (face v4 v2 v1) (point query) := by
  intro inside
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := inside
  have x := congrArg Point.x reading
  change a * 2 + b * 1 + c * 1 = query.re at x
  have difference : query.re - 1 = a := by
    calc
      _ = (a * 2 + b * 1 + c * 1) - 1 := by rw [x]
      _ = (a + b + c) - 1 + a := by ring1
      _ = a := by rw [sum]; ring1
  have bound : 1 ≤ query.re := Arithmetic.le_of_sub_nonneg_direct (by rw [difference]; exact ha)
  exact strict.2.1.not_ge bound

/-- The retained collapsed bottom child is disjoint from the strict original unit box. -/
private theorem bottomExterior (query : Canonical) (strict : Box.unit.StrictContains query) :
    ¬ FaceContains (face v0 v0 v4) (point query) := by
  intro inside
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := inside
  have y := congrArg Point.y reading
  change a * 0 + b * 0 + c * 0 = query.im at y
  have zero : query.im = 0 := by rw [← y]; ring1
  have positive := strict.2.2.1
  rw [zero] at positive
  exact (lt_irrefl 0) positive

/-- The fixed two-flip refinement retains three exterior leaves disjoint from the strict box. -/
example (query : Canonical) (strict : Box.unit.StrictContains query) :
    ¬ FaceContains (face v3 v2 v5) (point query) ∧
    ¬ FaceContains (face v4 v2 v1) (point query) ∧
    ¬ FaceContains (face v0 v0 v4) (point query) :=
  ⟨upperExterior query strict, rightExterior query strict, bottomExterior query strict⟩

/-- Read the actual typed candidate-check branch for the first example's original diagonals. -/
private def crossingTag (firstTime secondTime : Rational) : Nat :=
  match DiagonalCrossing.check v5 v3 v1 v2 firstTime secondTime with
  | .accepted value _ _ => if value.crossing == (⟨1 / 2, 1⟩ : Canonical) then 0 else 6
  | .firstBelow _ => 1
  | .firstAbove _ => 2
  | .secondBelow _ => 3
  | .secondAbove _ => 4
  | .distinct _ _ _ _ _ _ _ _ _ => 5

/-- The checker retains the computed crossing or the first actual violated candidate condition. -/
private def crossingChecks : List Nat :=
  [crossingTag (1 / 2) (1 / 2), crossingTag (-1) 0, crossingTag 2 0,
    crossingTag 0 (-1), crossingTag 0 2, crossingTag 0 0]

/-- info: [0, 1, 2, 3, 4, 5] -/
#guard_msgs in
#eval crossingChecks

/-- Read the checked result of the same retained determinant-quotient attempt. -/
private def attemptTag (a b c d : Canonical) : Nat :=
  match (DiagonalCrossing.attempt a b c d).result with
  | .accepted _ _ _ => 0
  | .firstBelow _ => 1
  | .firstAbove _ => 2
  | .secondBelow _ => 3
  | .secondAbove _ => 4
  | .distinct _ _ _ _ _ _ _ _ _ => 5

/-- Crossing, out-of-range, parallel-disjoint and parallel-overlap attempts retain their actual outcomes. -/
private def attemptChecks : List Bool :=
  let crossing := DiagonalCrossing.attempt v5 v3 v1 v2
  let disjoint := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨2, -1⟩ ⟨1, 0⟩ ⟨2, 1⟩
  let parallel := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩
  let overlap := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩
  [crossing.parameters.denominator == 2, crossing.parameters.firstTime == 1 / 2,
    crossing.parameters.secondTime == 1 / 2, attemptTag v5 v3 v1 v2 == 0,
    disjoint.parameters.firstTime == 2, attemptTag ⟨0, 0⟩ ⟨2, -1⟩ ⟨1, 0⟩ ⟨2, 1⟩ == 2,
    parallel.parameters.denominator == 0, attemptTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩ == 5,
    overlap.parameters.denominator == 0, attemptTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ == 0]

/-- info: [true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval attemptChecks

/-- The nonparallel attempt returns its own checked crossing from a bounded-crossing existence proof. -/
example {a b c d : Canonical} (work : DiagonalCrossing.Attempt a b c d)
    (nonzero : work.parameters.denominator ≠ 0) (existsCrossing : Nonempty (DiagonalCrossing a b c d)) :
    { value : DiagonalCrossing a b c d //
      value.firstTime = work.parameters.firstTime ∧ value.secondTime = work.parameters.secondTime } :=
  work.crossing nonzero existsCrossing

/-- Construct the first example's crossing from its retained determinant computation and existence proof. -/
private def computedFirstFlip : DiagonalCrossing v5 v3 v1 v2 :=
  let work := DiagonalCrossing.attempt v5 v3 v1 v2
  have nonzero : work.parameters.denominator ≠ 0 := by
    rw [work.parameters.denominator_eq, work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.1]
    decide
  (work.crossing nonzero ⟨firstFlip⟩).val

/-- info: true -/
#guard_msgs in
#eval computedFirstFlip.crossing == (⟨1 / 2, 1⟩ : Canonical)

/-- The nonparallel decision uses the same attempt to decide a crossing and a disjoint pair. -/
private def nonparallelChecks : List Bool :=
  let crossing := DiagonalCrossing.attempt v5 v3 v1 v2
  let apart := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨2, -1⟩ ⟨1, 0⟩ ⟨2, 1⟩
  have crossingNonzero : crossing.parameters.denominator ≠ 0 := by
    rw [crossing.parameters.denominator_eq, crossing.parameters.vectors_eq.1, crossing.parameters.vectors_eq.2.1]
    decide
  have apartNonzero : apart.parameters.denominator ≠ 0 := by
    rw [apart.parameters.denominator_eq, apart.parameters.vectors_eq.1, apart.parameters.vectors_eq.2.1]
    decide
  [match crossing.decideNonparallel crossingNonzero with
    | .crossing result => result.val.crossing == (⟨1 / 2, 1⟩ : Canonical)
    | .disjoint _ => false,
   match apart.decideNonparallel apartNonzero with
    | .crossing _ => false
    | .disjoint _ => true]

/-- info: [true, true] -/
#guard_msgs in
#eval nonparallelChecks

/-- Read the three decision branches while retaining the actual input attempt. -/
private def decisionTag (a b c d : Canonical) : Nat :=
  match (DiagonalCrossing.attempt a b c d).decide with
  | .crossing _ => 0
  | .disjoint _ => 1
  | .parallel _ _ _ _ => 2

/-- Crossing, disjoint parallel, overlapping and degenerate pairs retain their actual statuses. -/
private def decisionChecks : List Nat :=
  [decisionTag v5 v3 v1 v2, decisionTag ⟨0, 0⟩ ⟨2, -1⟩ ⟨1, 0⟩ ⟨2, 1⟩,
    decisionTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩, decisionTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩,
    decisionTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩, decisionTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩]

/-- info: [0, 1, 1, 0, 2, 2] -/
#guard_msgs in
#eval decisionChecks

/-- Segment membership consumes the original coordinates and returns the computed parameter. -/
private def segmentTag (query first last : Canonical) : Option Rational :=
  match DiagonalCrossing.segmentPosition query first last with
  | .inside value => some value.time
  | .outside _ => none

/-- Midpoints, endpoints, outside points and coincident segments are checked by the same decision. -/
private def segmentChecks : List Bool :=
  [segmentTag ⟨1, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ == some (1 / 2),
   segmentTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ == some 0,
   segmentTag ⟨3, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ == none,
   (segmentTag ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩).isSome,
   segmentTag ⟨2, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩ == none]

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval segmentChecks

/-- Distinguish the actual endpoint used by the ordered segment search. -/
private def endpointTag (a b c d : Canonical) : Nat :=
  match DiagonalCrossing.endpointDecision a b c d with
  | .first _ => 0
  | .third _ => 1
  | .second _ => 2
  | .fourth _ => 3
  | .none _ _ _ _ => 4

/-- Overlaps, endpoint touches and an interior crossing exercise every endpoint-search branch. -/
private def endpointChecks : List Nat :=
  [endpointTag ⟨1, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩,
   endpointTag ⟨4, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩,
   endpointTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨3, 0⟩ ⟨2, 0⟩,
   endpointTag ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 0⟩ ⟨1, 0⟩,
   endpointTag ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩]

/-- info: [0, 1, 2, 3, 4] -/
#guard_msgs in
#eval endpointChecks

/-- The selected overlap endpoint produces an actual bounded crossing of the same input segments. -/
private def overlapCrossing : Option (DiagonalCrossing ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩) :=
  (DiagonalCrossing.endpointDecision ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩).crossing

/-- info: true -/
#guard_msgs in
#eval overlapCrossing.isSome

/-- Read the combined determinant and actual endpoint search. -/
private def intersectionTag (a b c d : Canonical) : Nat :=
  match (DiagonalCrossing.attempt a b c d).intersection with
  | .computed _ => 0
  | .disjoint _ => 1
  | .endpoint _ _ _ _ => 2
  | .unresolved _ _ _ _ _ _ _ => 3

/-- The combined computation resolves parallel separation and overlap without assuming completeness. -/
private def intersectionChecks : List Nat :=
  [intersectionTag v5 v3 v1 v2, intersectionTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩,
   intersectionTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩,
   intersectionTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
   intersectionTag ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
   intersectionTag ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩ ⟨3, 0⟩]

/-- info: [0, 1, 2, 1, 1, 3] -/
#guard_msgs in
#eval intersectionChecks

/-- The ordinary-import client consumes retained traversal pairs for crossingSharedLastEdges. -/
example
    {lineFirst lineLast : Canonical} {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.first ∧ left.original.third = right.original.second) →
      EdgePair (left.point 1) left.original.third work.leaves ×
        EdgePair left.original.first (left.point 1) work.leaves :=
  ordered.crossingSharedLastEdges leftApex leftBranch rightApex rightBranch

/-- The ordinary-import client consumes retained traversal pairs for crossingReverseEdges. -/
example
    {lineFirst lineLast : Canonical} {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.second ∧ left.original.second = right.original.first) →
      EdgePair (left.point 0) left.original.first work.leaves ×
        EdgePair left.original.second (left.point 0) work.leaves :=
  ordered.crossingReverseEdges leftApex leftBranch rightApex rightBranch

/-- The ordinary-import client consumes retained traversal pairs for crossingReverseLastEdges. -/
example
    {lineFirst lineLast : Canonical} {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.third ∧ left.original.third = right.original.first) →
      EdgePair (left.point 1) left.original.third work.leaves ×
        EdgePair left.original.first (left.point 1) work.leaves :=
  ordered.crossingReverseLastEdges leftApex leftBranch rightApex rightBranch

/-- Distinct retained cut entries preserve distinct output face occurrences. -/
example {first last : Canonical} {firstFace lastFace : CoordinateTriangle}
    {firstCut : AffineCut.Cut first last firstFace} {lastCut : AffineCut.Cut first last lastFace}
    {firstWork : {value : Σ leaves, Refinement firstFace leaves // value = cutFace firstCut}}
    {lastWork : {value : Σ leaves, Refinement lastFace leaves // value = cutFace lastCut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (firstEntry : LineCuts.Entry firstFace firstCut firstWork work)
    (lastEntry : LineCuts.Entry lastFace lastCut lastWork work)
    (different : firstEntry.index ≠ lastEntry.index)
    (firstIndex : Fin firstWork.val.1.length) (lastIndex : Fin lastWork.val.1.length) :
    (firstEntry.liftLeaf firstIndex).val ≠ (lastEntry.liftLeaf lastIndex).val :=
  firstEntry.liftLeaf_disjoint lastEntry different firstIndex lastIndex

/-- A whole cut retains the exact side occurrence selected by its original corner slot. -/
example {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face])
    (side : IndexedSide work.leaves)
    (sameFace : side.val.source = (entry.wholeSideSource whole 0).source) :
    side ∈ entry.sideSources side.val.first :=
  entry.wholeOutputSide_origin whole side sameFace

/-- Fresh indexed seam sides are separate from every input-side descendant of the same cut. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (pair : IndexedSeamPair work.leaves)
    (member : pair ∈ work.freshIndexedSeamPairs) (reverse : Bool) (parent : IndexedSide faces) :
    pair.side reverse ∉ work.sideDescendants parent :=
  work.freshIndexedSeamPair_not_descendant pair member reverse parent

/-- A retained pair step preserves distinct child side and endpoint-loop positions. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair}) :
    let result := seam.transportRetained work retained
    let sides := IndexedSeamPair.sideBank result.1 result.2
    ∀ first last : Fin sides.length, sides[first.val]'first.isLt = sides[last.val]'last.isLt → first = last :=
  seam.transportRetained_sideBank_position_unique work retained

/-- A retained batch preserves the complete multiplicity of its input side traces. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate)) :
    let result := IndexedSeamPair.transportBatch work seams batch
    List.Perm (seams.flatMap (fun seam => work.sideDescendants seam.reverseSide ++
      work.sideDescendants seam.forwardSide)) (IndexedSeamPair.sideBank result.1 result.2) :=
  IndexedSeamPair.transportBatch_sideBank_perm work seams batch

/-- A retained pair batch preserves distinct original indexed sides. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate))
    (distinct : (IndexedSeamPair.sideBank seams []).Nodup) :
    let result := IndexedSeamPair.transportBatch work seams batch
    (IndexedSeamPair.sideBank result.1 result.2).Nodup :=
  IndexedSeamPair.transportBatch_sideBank_nodup work seams batch distinct

/-- Retained loop output sides enumerate the original loop-side descendants. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loops : List (IndexedLoop faces))
    (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) :
    loops.flatMap (fun loop => work.sideDescendants loop.side) =
      (IndexedLoop.transportBatch work loops batch).map (fun loop => loop.side) :=
  IndexedLoop.transportBatch_sideDescendants_eq work loops batch

/-- A retained pair-and-loop step preserves every indexed descendant occurrence. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (distinct : (IndexedSeamPair.sideBank seams indexedLoops).Nodup) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    (IndexedSeamPair.sideBank result.1 result.2).Nodup :=
  cut.indexedPairStep_sideBank_nodup pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead distinct

/-- A cut adds distinct fresh seam sides to its retained pair-and-loop bank. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (distinct : (IndexedSeamPair.sideBank seams indexedLoops).Nodup) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    (IndexedSeamPair.sideBank (result.1 ++ cut.freshIndexedSeamPairs) result.2).Nodup :=
  cut.indexedPairStep_withFresh_sideBank_nodup pairs loops pairWork loopWork seams indexedLoops
    pairsRead loopsRead distinct

/-- The original retained cut sequence has distinct indexed pair and loop sides. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    (IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2).Nodup :=
  retained.indexedSeams_sideBank_nodup

/-- The actual original boundary and internal occurrences have unique indices. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves) :
    let bank := IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2
    (∃ original : Fin 3, side ∈ retained.boundarySides original ∧
      (∀ other : Fin 3, side ∈ retained.boundarySides other → original = other) ∧ side ∉ bank) ∨
    (∃ index : Fin bank.length, side = bank[index.val]'index.isLt ∧
      (∀ other : Fin bank.length, side = bank[other.val]'other.isLt → index = other) ∧
      ∀ original : Fin 3, side ∉ retained.boundarySides original) :=
  retained.classify_unique side

/-- An original retained seam side cannot also be a retained loop occurrence. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (pair : IndexedSeamPair work.leaves) (pairMember : pair ∈ retained.indexedSeams.1)
    (reverse : Bool) (loop : IndexedLoop work.leaves) (loopMember : loop ∈ retained.indexedSeams.2) :
    pair.side reverse ≠ loop.side :=
  retained.pairLoop_separate pair pairMember reverse loop loopMember

/-- A selected original pair side has an indexed opposite and no boundary or loop classification. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (index : Fin retained.indexedSeams.1.length) (reverse : Bool) :
    let side := (retained.indexedSeams.1[index.val]'index.isLt).side reverse
    (∀ original : Fin 3, side ∉ retained.boundarySides original) ∧
      (∀ loop ∈ retained.indexedSeams.2, side ≠ loop.side) ∧
      sourceCoordinates work.leaves (retained.oppositeSide index reverse).val =
        (sourceCoordinates work.leaves side.val).swap ∧
      side.val ≠ (retained.oppositeSide index reverse).val :=
  retained.indexedPair_classification index reverse

/-- A fresh indexed side determines its actual pair and direction. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (firstPair lastPair : IndexedSeamPair work.leaves)
    (firstMember : firstPair ∈ work.freshIndexedSeamPairs) (lastMember : lastPair ∈ work.freshIndexedSeamPairs)
    (firstReverse lastReverse : Bool) (same : firstPair.side firstReverse = lastPair.side lastReverse) :
    firstPair = lastPair ∧ firstReverse = lastReverse :=
  work.freshIndexedSeamPairs_side_unique firstPair lastPair firstMember lastMember firstReverse lastReverse same

/-- A fresh indexed side is separate from the original step's inherited pairs and loops. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (index : Fin cut.freshIndexedSeamPairs.length) (reverse : Bool) :
    let side := (cut.freshIndexedSeamPairs[index.val]'index.isLt).side reverse
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    ¬ ((∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side) :=
  cut.indexedPairStep_fresh_separate pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead
    index reverse

/-- A fresh side has its exact list position and no inherited side classification. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (boundary : List (IndexedSide faces)) (sideWork : cut.SideBatch boundary)
    (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (index : Fin cut.freshIndexedSeamPairs.length) (reverse : Bool) :
    let side := (cut.freshIndexedSeamPairs[index.val]'index.isLt).side reverse
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    side ∉ sideWork.sources ∧
      ¬ ((∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ result.2, side = loop.side) ∧
      ∀ (other : Fin cut.freshIndexedSeamPairs.length) (direction : Bool),
        side = (cut.freshIndexedSeamPairs[other.val]'other.isLt).side direction →
          index = other ∧ reverse = direction :=
  cut.indexedPairStep_fresh_classification boundary sideWork pairs loops pairWork loopWork seams indexedLoops
    pairsRead loopsRead index reverse

/-- Equal fresh sides determine the original pair-list position and direction. -/
example {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (firstIndex lastIndex : Fin work.freshIndexedSeamPairs.length)
    (firstReverse lastReverse : Bool)
    (same : (work.freshIndexedSeamPairs[firstIndex.val]'firstIndex.isLt).side firstReverse =
      (work.freshIndexedSeamPairs[lastIndex.val]'lastIndex.isLt).side lastReverse) :
    firstIndex = lastIndex ∧ firstReverse = lastReverse :=
  work.freshIndexedSeamPairs_position_unique firstIndex lastIndex firstReverse lastReverse same

/-- Independently triangulated squares have the same boundary before and after a common cut. -/
private def checkedAreaAlignment : Bool := Id.run do
  let first : Canonical := ⟨0, 0⟩
  let second : Canonical := ⟨1, 0⟩
  let third : Canonical := ⟨1, 1⟩
  let fourth : Canonical := ⟨0, 1⟩
  let native : List CoordinateTriangle := [⟨first, second, third⟩, ⟨first, third, fourth⟩]
  let common : List CoordinateTriangle := [⟨first, second, fourth⟩, ⟨second, third, fourth⟩]
  let incomplete : List CoordinateTriangle := [⟨first, second, fourth⟩]
  let cuts : List CoordinateBoundary.Edge := [(⟨1 / 2, -1⟩, ⟨1 / 2, 2⟩)]
  let ⟨uncut, .isTrue firstMatch⟩ := AreaAlignment.inspect [] native common | return false
  let ⟨cut, .isTrue cutMatch⟩ := AreaAlignment.inspect cuts native common | return false
  let ⟨failed, .isFalse _⟩ := AreaAlignment.inspect cuts native incomplete | return false
  have _area := uncut.area_eq firstMatch
  have _cutArea := cut.area_eq cutMatch
  let middle : Canonical := ⟨1 / 2, 1⟩
  let split : List CoordinateTriangle := [⟨first, second, fourth⟩, ⟨second, third, middle⟩,
    ⟨second, middle, fourth⟩]
  let ⟨actualCuts, solved, .isTrue matched⟩ := AreaAlignment.inspectBoundaries native split | return false
  have _automatic := solved.area_eq matched
  let automaticFailure := AreaAlignment.inspectBoundaries native [⟨first, second, fourth⟩, ⟨second, third, middle⟩]
  return decide (failed.residual.length = 5 ∧ CoordinateFan.areaSum native = 1 ∧
    CoordinateFan.areaSum common = 1 ∧ (AreaAlignment.build [] native split).residual.length = 3 ∧
    actualCuts.length = 15 ∧ automaticFailure.2.1.residual.length = 5)

#guard checkedAreaAlignment

end TestPurelib.Geometry.TriangleBoxRefinement
