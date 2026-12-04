module

public import Purelib.Geometry.Triangles.BoxRefinement.EdgeRecovery
-- The later dependent readbacks reduce the original retained cut data.
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.AffineCut
-- The corner search retains the existing finite-avoidance sample and caches.
public import Purelib.Geometry.Projective.Hermitian.Box.Sample
-- The original box-side coordinates require the affine-cut reading body.
-- The local source-index correspondence reduces the original triangle-cut source tables.
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Original boundary and seam incidence of line sequences

The ordered pair, loop and side transports retain their original indices.
Their readbacks cover the original triangle boundary and new seams.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle pairedEdgeOccurrences)
open Purelib.Topology.Surface.Sewing
open Purelib.Integration.Energy
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Projective.Hermitian (HermitianForm distanceSqForm)

set_option genInjectivity false in
/-- The exact retained one-cut transport of an ordered list of original opposite-edge pairs.

Each entry keeps the original pair and the same once-computed cut, pairing,
and endpoint-completion data. Repeated pairs remain separate occurrences.
-/
inductive LineCuts.PairBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (EdgeCandidate faces) → Type where
  /-- The empty input has no pair work. -/
  | nil : PairBatch work []
  /-- Retain one original pair's actual transport and the remaining ordered work. -/
  | cons (candidate : EdgeCandidate faces) {rest : List (EdgeCandidate faces)}
      (step : {value : work.PairStep candidate.pair // value = work.transportEdgePair candidate.pair})
      (remaining : PairBatch work rest) : PairBatch work (candidate :: rest)

constructive_injectivity LineCuts.PairBatch

/-- Transport each supplied opposite-edge occurrence once through the same retained line cut. -/
@[expose] def LineCuts.pairBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : (pairs : List (EdgeCandidate faces)) → work.PairBatch pairs
  | [] => .nil
  | candidate :: rest =>
      let step := work.transportEdgePair candidate.pair
      .cons candidate ⟨step, rfl⟩ (work.pairBatch rest)

/-- Read ordered child pairs from the exact retained pair batch. -/
@[expose] def LineCuts.PairBatch.childPairs {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {pairs : List (EdgeCandidate faces)} :
    work.PairBatch pairs → List (EdgeCandidate work.leaves)
  | .nil => []
  | .cons _ step rest => step.val.childPairs ++ rest.childPairs

/-- Read all endpoint loops from the exact retained pair batch. -/
@[expose] def LineCuts.PairBatch.childLoops {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {pairs : List (EdgeCandidate faces)} :
    work.PairBatch pairs → List (LoopCandidate work.leaves)
  | .nil => []
  | .cons _ step rest => step.val.childLoops ++ rest.childLoops

/-- Follow indexed seam occurrences through the exact retained pair batch.

Each original occurrence uses its stored pair step and contributes its pair
and loop children in the same order as the coordinate batch.
-/
@[expose] def IndexedSeamPair.transportBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) :
    (seams : List (IndexedSeamPair faces)) → work.PairBatch (seams.map IndexedSeamPair.candidate) →
      List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves)
  | [], .nil => ([], [])
  | seam :: rest, .cons _ step tail =>
      let first := seam.transportRetained work step
      let later := transportBatch work rest tail
      (first.1 ++ later.1, first.2 ++ later.2)

/-- Combining two side banks preserves every indexed occurrence.

The pair and loop blocks are regrouped without comparing their coordinates or
identifying equal-valued occurrences.
-/
theorem IndexedSeamPair.sideBank_append_perm {faces : List CoordinateTriangle}
    (firstPairs laterPairs : List (IndexedSeamPair faces))
    (firstLoops laterLoops : List (IndexedLoop faces)) :
    List.Perm (IndexedSeamPair.sideBank firstPairs firstLoops ++
        IndexedSeamPair.sideBank laterPairs laterLoops)
      (IndexedSeamPair.sideBank (firstPairs ++ laterPairs) (firstLoops ++ laterLoops)) := by
  unfold IndexedSeamPair.sideBank
  rw [Flatten.flatMap_append, Map.map_append]
  simp only [Append.append_assoc]
  apply Permutation.append_left
  simpa only [Append.append_assoc] using
    (Permutation.append_swap (firstLoops.map (fun loop => loop.side))
      (laterPairs.flatMap (fun pair => [pair.reverseSide, pair.forwardSide]))
      (laterLoops.map (fun loop => loop.side)))

/-- A retained pair batch preserves the multiplicity of every input side descendant.

Each input pair uses its actual retained step. The output bank groups all pair
sides before endpoint loops, so the two lists agree up to a finite permutation.
-/
theorem IndexedSeamPair.transportBatch_sideBank_perm {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate)) :
    let result := IndexedSeamPair.transportBatch work seams batch
    List.Perm (seams.flatMap (fun seam => work.sideDescendants seam.reverseSide ++
      work.sideDescendants seam.forwardSide)) (IndexedSeamPair.sideBank result.1 result.2) := by
  induction seams with
  | nil => cases batch; exact .nil
  | cons head rest ih =>
      cases batch with
      | cons candidate step tail =>
          let firstResult := head.transportRetained work step
          let laterResult := IndexedSeamPair.transportBatch work rest tail
          have one := head.transportRetained_sideBank_perm work step
          have later := ih tail
          have pieces : List.Perm
              ((work.sideDescendants head.reverseSide ++ work.sideDescendants head.forwardSide) ++
                rest.flatMap (fun seam => work.sideDescendants seam.reverseSide ++
                  work.sideDescendants seam.forwardSide))
              (IndexedSeamPair.sideBank firstResult.1 firstResult.2 ++
                IndexedSeamPair.sideBank laterResult.1 laterResult.2) :=
            (Permutation.append_right _ one).trans (Permutation.append_left _ later)
          exact pieces.trans (IndexedSeamPair.sideBank_append_perm _ _ _ _)

/-- A retained pair batch preserves distinctness of all its indexed input sides.

The hypothesis concerns the concrete input bank and makes no assumption about
coordinate values. The original side batch supplies the descendant uniqueness.
-/
theorem IndexedSeamPair.transportBatch_sideBank_nodup {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate))
    (distinct : (IndexedSeamPair.sideBank seams []).Nodup) :
    let result := IndexedSeamPair.transportBatch work seams batch
    (IndexedSeamPair.sideBank result.1 result.2).Nodup := by
  let sides := IndexedSeamPair.sideBank seams []
  let sources := work.sideBatch sides
  have sourceEq : sources.sources = seams.flatMap (fun seam =>
      work.sideDescendants seam.reverseSide ++ work.sideDescendants seam.forwardSide) := by
    rw [sources.sources_eq]
    change ((seams.flatMap (fun (pair : IndexedSeamPair faces) => [pair.reverseSide, pair.forwardSide]) ++ []).flatMap
      work.sideDescendants) = _
    rw [Append.append_nil, Flatten.flatMap_assoc_direct]
    apply Flatten.flatMap_congr_direct
    intro seam _
    change work.sideDescendants seam.reverseSide ++ (work.sideDescendants seam.forwardSide ++ []) = _
    exact congrArg (List.append (work.sideDescendants seam.reverseSide))
      (Append.append_nil (work.sideDescendants seam.forwardSide))
  have outputDistinct : (seams.flatMap (fun seam =>
      work.sideDescendants seam.reverseSide ++ work.sideDescendants seam.forwardSide)).Nodup :=
    Eq.mp (congrArg List.Nodup sourceEq) (sources.sources_nodup distinct)
  exact Permutation.nodup (IndexedSeamPair.transportBatch_sideBank_perm work seams batch) outputDistinct

/-- A retained pair batch covers all descendants of either side of each input seam.

The output witness is drawn from the same batch's indexed pair or endpoint
loop lists. Repeated input entries remain possible and are not identified.
-/
theorem IndexedSeamPair.transportBatch_sideDescendants {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate)) (seam : IndexedSeamPair faces)
    (seamMember : seam ∈ seams) (side : IndexedSide work.leaves)
    (sideMember : side ∈ work.sideDescendants seam.reverseSide ∨
      side ∈ work.sideDescendants seam.forwardSide) :
    let result := IndexedSeamPair.transportBatch work seams batch
    (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side := by
  induction seams with
  | nil => cases seamMember
  | cons head rest ih =>
      cases batch with
      | cons candidate step tail =>
          cases seamMember with
          | head =>
              cases seam.transportRetained_sideDescendants work step side sideMember with
              | inl paired =>
                  rcases paired with ⟨pair, member, same⟩
                  exact Or.inl ⟨pair, Membership.mem_append.mpr (Or.inl member), same⟩
              | inr looped =>
                  rcases looped with ⟨loop, member, same⟩
                  exact Or.inr ⟨loop, Membership.mem_append.mpr (Or.inl member), same⟩
          | tail _ seamMember =>
              cases ih tail seamMember with
              | inl paired =>
                  rcases paired with ⟨pair, member, same⟩
                  exact Or.inl ⟨pair, Membership.mem_append.mpr (Or.inr member), same⟩
              | inr looped =>
                  rcases looped with ⟨loop, member, same⟩
                  exact Or.inr ⟨loop, Membership.mem_append.mpr (Or.inr member), same⟩

/-- Every retained pair-batch child side descends from a supplied indexed seam side. -/
theorem IndexedSeamPair.transportBatch_origin {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate)) (side : IndexedSide work.leaves)
    (member : let result := IndexedSeamPair.transportBatch work seams batch
      (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ result.2, side = loop.side) :
    ∃ seam ∈ seams, side ∈ work.sideDescendants seam.reverseSide ∨
      side ∈ work.sideDescendants seam.forwardSide := by
  induction seams with
  | nil =>
      cases batch
      cases member with
      | inl paired => obtain ⟨_, impossible, _⟩ := paired; cases impossible
      | inr looped => obtain ⟨_, impossible, _⟩ := looped; cases impossible
  | cons head rest ih =>
      cases batch with
      | cons candidate step tail =>
          change (∃ pair ∈ (head.transportRetained work step).1 ++ (transportBatch work rest tail).1,
              side = pair.reverseSide ∨ side = pair.forwardSide) ∨
            ∃ loop ∈ (head.transportRetained work step).2 ++ (transportBatch work rest tail).2,
              side = loop.side at member
          cases member with
          | inl paired =>
              obtain ⟨pair, pairMember, same⟩ := paired
              cases Membership.mem_append.mp pairMember with
              | inl firstMember =>
                  exact ⟨head, List.Mem.head _, head.transportRetained_origin work step side
                    (Or.inl ⟨pair, firstMember, same⟩)⟩
              | inr laterMember =>
                  obtain ⟨seam, seamMember, origin⟩ := ih tail (Or.inl ⟨pair, laterMember, same⟩)
                  exact ⟨seam, List.Mem.tail _ seamMember, origin⟩
          | inr looped =>
              obtain ⟨loop, loopMember, same⟩ := looped
              cases Membership.mem_append.mp loopMember with
              | inl firstMember =>
                  exact ⟨head, List.Mem.head _, head.transportRetained_origin work step side
                    (Or.inr ⟨loop, firstMember, same⟩)⟩
              | inr laterMember =>
                  obtain ⟨seam, seamMember, origin⟩ := ih tail (Or.inr ⟨loop, laterMember, same⟩)
                  exact ⟨seam, List.Mem.tail _ seamMember, origin⟩

/-- Indexed pair-batch children read back the actual ordered pair and loop outputs. -/
theorem IndexedSeamPair.transportBatch_readback {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (seams : List (IndexedSeamPair faces))
    (batch : work.PairBatch (seams.map IndexedSeamPair.candidate)) :
    let result := IndexedSeamPair.transportBatch work seams batch
    result.1.map IndexedSeamPair.candidate = batch.childPairs ∧
      result.2.map IndexedLoop.candidate = batch.childLoops := by
  induction seams with
  | nil => cases batch; exact ⟨rfl, rfl⟩
  | cons seam rest ih =>
      cases batch with
      | cons candidate step tail =>
        have first := seam.transportRetained_readback work step
        have later := ih tail
        change ((seam.transportRetained work step).1 ++ (transportBatch work rest tail).1).map
            IndexedSeamPair.candidate = step.val.childPairs ++ tail.childPairs ∧
          ((seam.transportRetained work step).2 ++ (transportBatch work rest tail).2).map
            IndexedLoop.candidate = step.val.childLoops ++ tail.childLoops
        rw [Map.map_append, Map.map_append, first.1, first.2, later.1, later.2]
        exact ⟨rfl, rfl⟩

set_option genInjectivity false in
/-- The exact retained one-cut transport of an ordered list of original loops. -/
inductive LineCuts.LoopBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (LoopCandidate faces) → Type where
  /-- The empty input has no loop work. -/
  | nil : LoopBatch work []
  /-- Retain one original loop's actual cut and the remaining ordered work. -/
  | cons (candidate : LoopCandidate faces) {rest : List (LoopCandidate faces)}
      (step : {value : work.LoopStep candidate.2 // value = work.transportLoop candidate.2})
      (remaining : LoopBatch work rest) : LoopBatch work (candidate :: rest)

constructive_injectivity LineCuts.LoopBatch

/-- Carry each supplied loop occurrence once through the same retained line cut. -/
@[expose] def LineCuts.loopBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : (loops : List (LoopCandidate faces)) → work.LoopBatch loops
  | [] => .nil
  | candidate :: rest =>
      let step := work.transportLoop candidate.2
      .cons candidate ⟨step, rfl⟩ (work.loopBatch rest)

/-- Read the ordered resulting loops from the exact retained loop batch. -/
@[expose] def LineCuts.LoopBatch.childLoops {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {loops : List (LoopCandidate faces)} :
    work.LoopBatch loops → List (LoopCandidate work.leaves)
  | .nil => []
  | .cons candidate step rest => ⟨candidate.1, step.val.result⟩ :: rest.childLoops

/-- Follow an ordered indexed loop list through its original retained loop batch.

Every child uses the stored loop step of the corresponding original occurrence;
repeated loop values remain separate list positions.
-/
@[expose] def IndexedLoop.transportBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) :
    (loops : List (IndexedLoop faces)) → work.LoopBatch (loops.map IndexedLoop.candidate) →
      List (IndexedLoop work.leaves)
  | [], .nil => []
  | loop :: rest, .cons _ step tail => loop.transportRetained work step :: transportBatch work rest tail

/-- A retained loop batch enumerates precisely the descendants of its input sides.

The equality retains every list position, including repeated input loops, and
uses the actual retained step rather than looking up loops by coordinates.
-/
theorem IndexedLoop.transportBatch_sideDescendants_eq {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (loops : List (IndexedLoop faces))
    (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) :
    loops.flatMap (fun loop => work.sideDescendants loop.side) =
      (IndexedLoop.transportBatch work loops batch).map (fun loop => loop.side) := by
  induction loops with
  | nil => cases batch; rfl
  | cons head rest ih =>
      cases batch with
      | cons candidate step tail =>
          have same : head.transportRetained work step = head.transport work := by
            unfold IndexedLoop.transport
            exact congrArg (head.transportRetained work) (Subtype.ext step.property)
          change work.sideDescendants head.side ++
              rest.flatMap (fun loop => work.sideDescendants loop.side) =
            (head.transportRetained work step).side ::
              (IndexedLoop.transportBatch work rest tail).map (fun loop => loop.side)
          rw [head.sideDescendants_transport work, same, ih tail]
          rfl

/-- Each supplied indexed loop's side descendants are covered by its retained batch output.

The output is selected from the actual loop batch and retains the original
indexed side. Membership does not assert uniqueness of repeated list entries.
-/
theorem IndexedLoop.transportBatch_sideDescendants {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loops : List (IndexedLoop faces))
    (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) (loop : IndexedLoop faces)
    (member : loop ∈ loops) :
    ∃ child ∈ IndexedLoop.transportBatch work loops batch,
      work.sideDescendants loop.side = [child.side] := by
  induction loops with
  | nil => cases member
  | cons head rest ih =>
      cases batch with
      | cons candidate step tail =>
          cases member with
          | head =>
              refine ⟨loop.transportRetained work step, List.Mem.head _, ?_⟩
              have same : loop.transportRetained work step = loop.transport work := by
                unfold IndexedLoop.transport
                exact congrArg (loop.transportRetained work) (Subtype.ext step.property)
              rw [same]
              exact loop.sideDescendants_transport work
          | tail _ member =>
              rcases ih tail member with ⟨child, inTail, same⟩
              exact ⟨child, List.Mem.tail _ inTail, same⟩

/-- Each retained loop-batch child descends from an input indexed loop side. -/
theorem IndexedLoop.transportBatch_origin {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loops : List (IndexedLoop faces))
    (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) (child : IndexedLoop work.leaves)
    (member : child ∈ IndexedLoop.transportBatch work loops batch) :
    ∃ loop ∈ loops, child.side ∈ work.sideDescendants loop.side := by
  induction loops with
  | nil => cases batch; cases member
  | cons head rest ih =>
      cases batch with
      | cons candidate step tail =>
          change child ∈ head.transportRetained work step :: transportBatch work rest tail at member
          cases member with
          | head =>
              have same : head.transportRetained work step = head.transport work := by
                unfold IndexedLoop.transport
                exact congrArg (head.transportRetained work) (Subtype.ext step.property)
              refine ⟨head, List.Mem.head _, ?_⟩
              rw [same, head.sideDescendants_transport work]
              exact List.Mem.head _
          | tail _ later =>
              obtain ⟨loop, loopMember, origin⟩ := ih tail later
              exact ⟨loop, List.Mem.tail _ loopMember, origin⟩

/-- Indexed batch outputs read back the same ordered coordinate-loop batch. -/
theorem IndexedLoop.transportBatch_candidates {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (loops : List (IndexedLoop faces))
    (batch : work.LoopBatch (loops.map IndexedLoop.candidate)) :
    (IndexedLoop.transportBatch work loops batch).map IndexedLoop.candidate = batch.childLoops := by
  induction loops with
  | nil => cases batch; rfl
  | cons loop rest ih =>
      cases batch with
      | cons candidate step tail =>
        change (loop.transportRetained work step).candidate ::
          (IndexedLoop.transportBatch work rest tail).map IndexedLoop.candidate =
          ⟨loop.vertex, step.val.result⟩ :: tail.childLoops
        rw [loop.transportRetained_candidate work step, ih tail]

set_option genInjectivity false in
/-- Cached propagation of supplied pairs and endpoint loops through a finite line sequence.

Each stage retains both ordered input batches, their exact computed work, and
their child occurrences. Existing loops precede the new endpoint loops in the
next stage; no duplicate occurrence is removed.
-/
inductive LineSequence.PairTransport :
    {lines : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
      (work : LineSequence lines faces) → List (EdgeCandidate faces) → List (LoopCandidate faces) → Type where
  /-- With no remaining cut, retain the current pair and loop banks. -/
  | nil {faces : List CoordinateTriangle} (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces)) :
      PairTransport .nil pairs loops
  /-- Pass the cached pair and loop outputs to the exact remaining line sequence. -/
  | cons {first last : Canonical} {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
      (work : LineCuts first last faces) {tail : LineSequence lines work.leaves}
      (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
      (pairWork : {value : work.PairBatch pairs // value = work.pairBatch pairs})
      (loopWork : {value : work.LoopBatch loops // value = work.loopBatch loops})
      (remaining : PairTransport tail pairWork.val.childPairs (loopWork.val.childLoops ++ pairWork.val.childLoops)) :
      PairTransport (.cons work tail) pairs loops

constructive_injectivity LineSequence.PairTransport

/-- Build the full finite transport using the same stored pair and loop batches at each stage. -/
@[expose] def LineSequence.transportPairs {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces)) :
    LineSequence.PairTransport work pairs loops :=
  match work with
  | .nil => .nil pairs loops
  | .cons cut tail =>
      let pairWork := cut.pairBatch pairs
      let loopWork := cut.loopBatch loops
      .cons cut pairs loops ⟨pairWork, rfl⟩ ⟨loopWork, rfl⟩
        (tail.transportPairs pairWork.childPairs (loopWork.childLoops ++ pairWork.childLoops))
termination_by structural work

/-- Read the final pair bank from the same retained transport. -/
@[expose] def LineSequence.PairTransport.resultPairs {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport work pairs loops) : List (EdgeCandidate work.leaves) :=
  match transport with
  | .nil pairs _ => pairs
  | .cons _ _ _ _ _ remaining => remaining.resultPairs

/-- Read the final loop bank from the same retained transport. -/
@[expose] def LineSequence.PairTransport.resultLoops {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport work pairs loops) : List (LoopCandidate work.leaves) :=
  match transport with
  | .nil _ loops => loops
  | .cons _ _ _ _ _ remaining => remaining.resultLoops

/-- Carry indexed pairs and loops through the two supplied original cut batches.

The output keeps inherited loops before new endpoint loops. Its certificate
identifies the exact ordered coordinate outputs of those retained batches.
-/
@[expose] def LineCuts.indexedPairStep {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) :
    {result : List (IndexedSeamPair cut.leaves) × List (IndexedLoop cut.leaves) //
      result.1.map IndexedSeamPair.candidate = pairWork.childPairs ∧
        result.2.map IndexedLoop.candidate = loopWork.childLoops ++ pairWork.childLoops} := by
  let pairBatch : cut.PairBatch (seams.map IndexedSeamPair.candidate) :=
    Eq.mpr (congrArg cut.PairBatch pairsRead) pairWork
  let loopBatch : cut.LoopBatch (indexedLoops.map IndexedLoop.candidate) :=
    Eq.mpr (congrArg cut.LoopBatch loopsRead) loopWork
  let nextPairs := IndexedSeamPair.transportBatch cut seams pairBatch
  let nextLoops := IndexedLoop.transportBatch cut indexedLoops loopBatch
  have pairRead := IndexedSeamPair.transportBatch_readback cut seams pairBatch
  have loopRead := IndexedLoop.transportBatch_candidates cut indexedLoops loopBatch
  have actualPairs : pairBatch.childPairs = pairWork.childPairs := by
    cases pairsRead
    rfl
  have actualNewLoops : pairBatch.childLoops = pairWork.childLoops := by
    cases pairsRead
    rfl
  have actualOldLoops : loopBatch.childLoops = loopWork.childLoops := by
    cases loopsRead
    rfl
  have nextPairsRead : nextPairs.1.map IndexedSeamPair.candidate = pairWork.childPairs :=
    pairRead.1.trans actualPairs
  have nextLoopsRead : (nextLoops ++ nextPairs.2).map IndexedLoop.candidate =
      loopWork.childLoops ++ pairWork.childLoops :=
    (Map.map_append IndexedLoop.candidate nextLoops nextPairs.2).trans
      (congrArg₂ List.append (loopRead.trans actualOldLoops) (pairRead.2.trans actualNewLoops))
  exact ⟨(nextPairs.1, nextLoops ++ nextPairs.2), nextPairsRead, nextLoopsRead⟩

/-- Move the retained old loops before the new endpoint-loop block.

This rearrangement preserves the indexed sides and all their multiplicities.
-/
theorem IndexedSeamPair.sideBank_prependLoops_perm {faces : List CoordinateTriangle}
    (pairs : List (IndexedSeamPair faces)) (oldLoops newLoops : List (IndexedLoop faces)) :
    List.Perm (IndexedSeamPair.sideBank pairs newLoops ++ oldLoops.map (fun loop => loop.side))
      (IndexedSeamPair.sideBank pairs (oldLoops ++ newLoops)) := by
  unfold IndexedSeamPair.sideBank
  rw [Map.map_append, Append.append_assoc]
  apply Permutation.append_left
  simpa only [Append.append_assoc, Append.append_nil, -eq_self] using
    (Permutation.append_swap (newLoops.map (fun loop => loop.side))
      (oldLoops.map (fun loop => loop.side)) [])

/-- The exact retained pair and loop step preserves every input side descendant.

The side bank groups pair sides before loop sides. Old loops and new endpoint
loops are reordered exactly as in the stored step, without collapsing any
indexed occurrence or requiring distinct input values.
-/
theorem LineCuts.indexedPairStep_sideBank_perm {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    List.Perm ((IndexedSeamPair.sideBank seams indexedLoops).flatMap cut.sideDescendants)
      (IndexedSeamPair.sideBank result.1 result.2) := by
  let pairBatch : cut.PairBatch (seams.map IndexedSeamPair.candidate) :=
    Eq.mpr (congrArg cut.PairBatch pairsRead) pairWork
  let loopBatch : cut.LoopBatch (indexedLoops.map IndexedLoop.candidate) :=
    Eq.mpr (congrArg cut.LoopBatch loopsRead) loopWork
  let nextPairs := IndexedSeamPair.transportBatch cut seams pairBatch
  let nextLoops := IndexedLoop.transportBatch cut indexedLoops loopBatch
  change List.Perm ((IndexedSeamPair.sideBank seams indexedLoops).flatMap cut.sideDescendants)
    (IndexedSeamPair.sideBank nextPairs.1 (nextLoops ++ nextPairs.2))
  have inputEq : (IndexedSeamPair.sideBank seams indexedLoops).flatMap cut.sideDescendants =
      seams.flatMap (fun seam => cut.sideDescendants seam.reverseSide ++ cut.sideDescendants seam.forwardSide) ++
        indexedLoops.flatMap (fun loop => cut.sideDescendants loop.side) := by
    unfold IndexedSeamPair.sideBank
    rw [Flatten.flatMap_append, Flatten.flatMap_assoc_direct, Flatten.flatMap_map]
    apply congrArg (fun sides => sides ++ indexedLoops.flatMap (fun loop => cut.sideDescendants loop.side))
    apply Flatten.flatMap_congr_direct
    intro seam _
    change cut.sideDescendants seam.reverseSide ++ (cut.sideDescendants seam.forwardSide ++ []) = _
    exact congrArg (List.append (cut.sideDescendants seam.reverseSide))
      (Append.append_nil (cut.sideDescendants seam.forwardSide))
  have joined := Permutation.append_right
    (indexedLoops.flatMap (fun loop => cut.sideDescendants loop.side))
    (IndexedSeamPair.transportBatch_sideBank_perm cut seams pairBatch)
  have loopEq := IndexedLoop.transportBatch_sideDescendants_eq cut indexedLoops loopBatch
  have output : List.Perm
      (seams.flatMap (fun seam => cut.sideDescendants seam.reverseSide ++ cut.sideDescendants seam.forwardSide) ++
        indexedLoops.flatMap (fun loop => cut.sideDescendants loop.side))
      (IndexedSeamPair.sideBank nextPairs.1 nextPairs.2 ++ nextLoops.map (fun loop => loop.side)) :=
    Eq.mp (congrArg (fun sides => List.Perm
      (seams.flatMap (fun seam => cut.sideDescendants seam.reverseSide ++ cut.sideDescendants seam.forwardSide) ++
        indexedLoops.flatMap (fun loop => cut.sideDescendants loop.side))
      (IndexedSeamPair.sideBank nextPairs.1 nextPairs.2 ++ sides)) loopEq) joined
  exact Eq.mpr (congrArg (fun sides => List.Perm sides
    (IndexedSeamPair.sideBank nextPairs.1 (nextLoops ++ nextPairs.2))) inputEq)
    (output.trans (IndexedSeamPair.sideBank_prependLoops_perm nextPairs.1 nextLoops nextPairs.2))

/-- A retained pair and loop step preserves a distinct input side bank. -/
theorem LineCuts.indexedPairStep_sideBank_nodup {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (distinct : (IndexedSeamPair.sideBank seams indexedLoops).Nodup) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    (IndexedSeamPair.sideBank result.1 result.2).Nodup := by
  let batch := cut.sideBatch (IndexedSeamPair.sideBank seams indexedLoops)
  have descendants : ((IndexedSeamPair.sideBank seams indexedLoops).flatMap cut.sideDescendants).Nodup :=
    Eq.mp (congrArg List.Nodup batch.sources_eq) (batch.sources_nodup distinct)
  exact Permutation.nodup
    (cut.indexedPairStep_sideBank_perm pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead)
    descendants

/-- Every pair or loop output of the retained step originates at an input indexed side.

The input is either one side of a supplied seam or the side of a supplied
loop. The two original batches and their exact retained outputs are used.
-/
theorem LineCuts.indexedPairStep_origin {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) (side : IndexedSide cut.leaves)
    (member : let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops
        pairsRead loopsRead).val
      (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ result.2, side = loop.side) :
    (∃ seam ∈ seams, side ∈ cut.sideDescendants seam.reverseSide ∨
      side ∈ cut.sideDescendants seam.forwardSide) ∨
      ∃ loop ∈ indexedLoops, side ∈ cut.sideDescendants loop.side := by
  let pairBatch : cut.PairBatch (seams.map IndexedSeamPair.candidate) :=
    Eq.mpr (congrArg cut.PairBatch pairsRead) pairWork
  let loopBatch : cut.LoopBatch (indexedLoops.map IndexedLoop.candidate) :=
    Eq.mpr (congrArg cut.LoopBatch loopsRead) loopWork
  change (∃ pair ∈ (IndexedSeamPair.transportBatch cut seams pairBatch).1,
      side = pair.reverseSide ∨ side = pair.forwardSide) ∨
    ∃ loop ∈ IndexedLoop.transportBatch cut indexedLoops loopBatch ++
      (IndexedSeamPair.transportBatch cut seams pairBatch).2, side = loop.side at member
  cases member with
  | inl paired =>
      exact Or.inl (IndexedSeamPair.transportBatch_origin cut seams pairBatch side (Or.inl paired))
  | inr looped =>
      obtain ⟨loop, loopMember, same⟩ := looped
      cases Membership.mem_append.mp loopMember with
      | inl oldLoop =>
          obtain ⟨original, originalMember, origin⟩ :=
            IndexedLoop.transportBatch_origin cut indexedLoops loopBatch loop oldLoop
          exact Or.inr ⟨original, originalMember, Eq.mpr (congrArg (fun x => x ∈ cut.sideDescendants original.side)
            same) origin⟩
      | inr pairLoop =>
          exact Or.inl (IndexedSeamPair.transportBatch_origin cut seams pairBatch side
            (Or.inr ⟨loop, pairLoop, same⟩))

/-- A fresh side is separate from all inherited pair and loop outputs of the same cut.

The fresh pair is selected by its original bounded list position. Every
inherited output uses the supplied retained pair and loop batches and is
traced back to its actual input side before applying fresh-side separation.
-/
theorem LineCuts.indexedPairStep_fresh_separate {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (index : Fin cut.freshIndexedSeamPairs.length) (reverse : Bool) :
    let side := (cut.freshIndexedSeamPairs[index.val]'index.isLt).side reverse
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    ¬ ((∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side) := by
  dsimp only
  intro member
  let fresh := cut.freshIndexedSeamPairs[index.val]'index.isLt
  have freshMember : fresh ∈ cut.freshIndexedSeamPairs := List.getElem_mem index.isLt
  cases cut.indexedPairStep_origin pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead
      (fresh.side reverse) member with
  | inl paired =>
      obtain ⟨seam, _, fromReverse | fromForward⟩ := paired
      · exact cut.freshIndexedSeamPair_not_descendant fresh freshMember reverse seam.reverseSide fromReverse
      · exact cut.freshIndexedSeamPair_not_descendant fresh freshMember reverse seam.forwardSide fromForward
  | inr looped =>
      obtain ⟨loop, _, fromLoop⟩ := looped
      exact cut.freshIndexedSeamPair_not_descendant fresh freshMember reverse loop.side fromLoop

/-- The actual cut appends fresh seams to a distinct inherited side bank.

The inherited pair and loop steps retain their original caches. Fresh sides
are separated from every inherited side through their indexed parent, and the
fresh bank retains each pair and direction exactly once.
-/
theorem LineCuts.indexedPairStep_withFresh_sideBank_nodup
    {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (distinct : (IndexedSeamPair.sideBank seams indexedLoops).Nodup) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    (IndexedSeamPair.sideBank (result.1 ++ cut.freshIndexedSeamPairs) result.2).Nodup := by
  let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
  have inherited := cut.indexedPairStep_sideBank_nodup pairs loops pairWork loopWork seams indexedLoops
    pairsRead loopsRead distinct
  have cross : ∀ old ∈ IndexedSeamPair.sideBank result.1 result.2,
      ∀ fresh ∈ IndexedSeamPair.sideBank cut.freshIndexedSeamPairs [], old ≠ fresh := by
    intro old oldMember fresh freshMember same
    have oldOrigin := cut.indexedPairStep_origin pairs loops pairWork loopWork seams indexedLoops
      pairsRead loopsRead old (IndexedSeamPair.sideBank_origin result.1 result.2 old oldMember)
    change fresh ∈ (cut.freshIndexedSeamPairs.flatMap
      (fun pair => [pair.reverseSide, pair.forwardSide])) ++ [] at freshMember
    rw [Append.append_nil] at freshMember
    obtain ⟨pair, pairMember, sideMember⟩ := Flatten.mem_flatMap.mp freshMember
    obtain ⟨direction, sideRead⟩ := pair.side_choice fresh sideMember
    have oldRead : old = pair.side direction := same.trans sideRead
    cases oldOrigin with
    | inl seamOrigin =>
        obtain ⟨seam, _, reverse | forward⟩ := seamOrigin
        · exact cut.freshIndexedSeamPair_not_descendant pair pairMember direction seam.reverseSide
            (Eq.mp (congrArg (fun side => side ∈ cut.sideDescendants seam.reverseSide) oldRead) reverse)
        · exact cut.freshIndexedSeamPair_not_descendant pair pairMember direction seam.forwardSide
            (Eq.mp (congrArg (fun side => side ∈ cut.sideDescendants seam.forwardSide) oldRead) forward)
    | inr loopOrigin =>
        obtain ⟨loop, _, fromLoop⟩ := loopOrigin
        exact cut.freshIndexedSeamPair_not_descendant pair pairMember direction loop.side
          (Eq.mp (congrArg (fun side => side ∈ cut.sideDescendants loop.side) oldRead) fromLoop)
  have combined := Nodup.nodup_append inherited cut.freshIndexedSeamPairs_sideBank_nodup cross
  have rearrange := IndexedSeamPair.sideBank_append_perm result.1 cut.freshIndexedSeamPairs result.2 []
  rw [Append.append_nil] at rearrange
  exact Permutation.nodup rearrange combined

/-- A selected fresh side has a unique fresh position and no inherited classification.

The side batch and both pair/loop batches are the supplied retained work of
this cut. The final clause distinguishes original list positions and
directions, even when coordinate values coincide.
-/
theorem LineCuts.indexedPairStep_fresh_classification {first last : Canonical} {faces : List CoordinateTriangle}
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
          index = other ∧ reverse = direction := by
  let fresh := cut.freshIndexedSeamPairs[index.val]'index.isLt
  have freshMember : fresh ∈ cut.freshIndexedSeamPairs := List.getElem_mem index.isLt
  refine ⟨?_, cut.indexedPairStep_fresh_separate pairs loops pairWork loopWork seams indexedLoops pairsRead
    loopsRead index reverse, ?_⟩
  · intro boundaryMember
    rw [sideWork.sources_eq] at boundaryMember
    obtain ⟨parent, _, descendant⟩ := Flatten.mem_flatMap.mp boundaryMember
    exact cut.freshIndexedSeamPair_not_descendant fresh freshMember reverse parent descendant
  · intro other direction same
    exact cut.freshIndexedSeamPairs_position_unique index other reverse direction same

/-- A retained input loop's whole side trace occurs among the actual indexed step's loops.

The step consumes its supplied original loop batch and retains old loop
outputs before new endpoint loops. This says nothing about pair coverage or
uniqueness of repeated loop occurrences.
-/
theorem LineCuts.indexedPairStep_loop_sideDescendants {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (loop : IndexedLoop faces) (member : loop ∈ indexedLoops) :
    ∃ child ∈ (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val.2,
      cut.sideDescendants loop.side = [child.side] := by
  let batch : cut.LoopBatch (indexedLoops.map IndexedLoop.candidate) :=
    Eq.mpr (congrArg cut.LoopBatch loopsRead) loopWork
  obtain ⟨child, childMember, descendants⟩ :=
    IndexedLoop.transportBatch_sideDescendants cut indexedLoops batch loop member
  refine ⟨child, ?_, descendants⟩
  change child ∈ IndexedLoop.transportBatch cut indexedLoops batch ++ _
  exact Membership.mem_append.mpr (Or.inl childMember)

/-- The actual indexed pair step covers descendants of both original sides of each input seam. -/
theorem LineCuts.indexedPairStep_seam_sideDescendants {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (seam : IndexedSeamPair faces) (seamMember : seam ∈ seams) (side : IndexedSide cut.leaves)
    (sideMember : side ∈ cut.sideDescendants seam.reverseSide ∨ side ∈ cut.sideDescendants seam.forwardSide) :
    let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
    (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side := by
  let batch : cut.PairBatch (seams.map IndexedSeamPair.candidate) :=
    Eq.mpr (congrArg cut.PairBatch pairsRead) pairWork
  cases IndexedSeamPair.transportBatch_sideDescendants cut seams batch seam seamMember side sideMember with
  | inl paired => exact Or.inl paired
  | inr looped =>
      rcases looped with ⟨loop, member, same⟩
      refine Or.inr ⟨loop, ?_, same⟩
      change loop ∈ _ ++ (IndexedSeamPair.transportBatch cut seams batch).2
      exact Membership.mem_append.mpr (Or.inr member)

/-- An indexed side occurs in a displayed boundary, seam or collapsed-loop list.

The alternatives express coverage only. They do not assert that the lists
are disjoint or that repeated list values name the same occurrence.
-/
def IndexedSide.CoveredBy {faces : List CoordinateTriangle} (side : IndexedSide faces)
    (boundary : List (IndexedSide faces)) (seams : List (IndexedSeamPair faces))
    (loops : List (IndexedLoop faces)) : Prop :=
  side ∈ boundary ∨ (∃ seam ∈ seams, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
    ∃ loop ∈ loops, side = loop.side

/-- Read the exact placement alternatives of an original covered side. -/
theorem IndexedSide.coveredBy_iff {faces : List CoordinateTriangle} (side : IndexedSide faces)
    (boundary : List (IndexedSide faces)) (seams : List (IndexedSeamPair faces))
    (loops : List (IndexedLoop faces)) :
    side.CoveredBy boundary seams loops ↔
      side ∈ boundary ∨ (∃ seam ∈ seams, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ loop ∈ loops, side = loop.side := Iff.rfl

/-- One retained cut preserves separation of boundary sides from pairs and loops.

Inherited outputs use their unique original indexed parent; fresh pair sides
are disjoint from all inherited sides of the same actual cut. This statement
does not assert separation between individual pairs or loops.
-/
theorem LineCuts.indexedPairStep_preservesBoundarySeparation
    {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (boundary : List (IndexedSide faces))
    (sideWork : cut.SideBatch boundary) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (separated : ∀ parent ∈ boundary,
      ¬ ((∃ seam ∈ seams, parent = seam.reverseSide ∨ parent = seam.forwardSide) ∨
        ∃ loop ∈ indexedLoops, parent = loop.side)) :
    ∀ side ∈ sideWork.sources,
      ¬ ((∃ seam ∈ (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val.1 ++
          cut.freshIndexedSeamPairs, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ loop ∈ (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val.2,
          side = loop.side) := by
  intro side boundaryMember internal
  rw [sideWork.sources_eq] at boundaryMember
  obtain ⟨parent, parentMember, descendant⟩ := Flatten.mem_flatMap.mp boundaryMember
  let result := (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val
  have inherited : (∃ seam ∈ result.1, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side := by
    cases internal with
    | inl paired =>
        obtain ⟨seam, seamMember, same⟩ := paired
        cases Membership.mem_append.mp seamMember with
        | inl old => exact Or.inl ⟨seam, old, same⟩
        | inr fresh =>
            cases same with
            | inl reverse =>
                have absent := cut.freshIndexedSeamPair_not_descendant seam fresh true parent
                exact (absent (Eq.mp (congrArg (fun value => value ∈ cut.sideDescendants parent) reverse)
                  descendant)).elim
            | inr forward =>
                have absent := cut.freshIndexedSeamPair_not_descendant seam fresh false parent
                exact (absent (Eq.mp (congrArg (fun value => value ∈ cut.sideDescendants parent) forward)
                  descendant)).elim
    | inr looped => exact Or.inr looped
  cases cut.indexedPairStep_origin pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead side
      inherited with
  | inl seamOrigin =>
      obtain ⟨seam, seamMember, reverse | forward⟩ := seamOrigin
      · have same := cut.sideDescendants_uniqueParent parent seam.reverseSide side descendant reverse
        exact separated parent parentMember (Or.inl ⟨seam, seamMember, Or.inl same⟩)
      · have same := cut.sideDescendants_uniqueParent parent seam.forwardSide side descendant forward
        exact separated parent parentMember (Or.inl ⟨seam, seamMember, Or.inr same⟩)
  | inr loopOrigin =>
      obtain ⟨loop, loopMember, loopDescendant⟩ := loopOrigin
      have same := cut.sideDescendants_uniqueParent parent loop.side side descendant loopDescendant
      exact separated parent parentMember (Or.inr ⟨loop, loopMember, same⟩)

/-- A retained cut step carries indexed side coverage to its actual cached outputs.

The boundary list uses the supplied retained side batch. The pair and loop
lists use the supplied retained pair and loop batches; this cut's actual fresh
seams are appended. The hypothesis states coverage of the original input
sides, and no disjointness or global coverage is assumed or concluded.
-/
theorem LineCuts.indexedPairStep_preservesCoverage {first last : Canonical} {faces : List CoordinateTriangle}
    (cut : LineCuts first last faces) (boundary : List (IndexedSide faces))
    (sideWork : cut.SideBatch boundary) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (pairWork : cut.PairBatch pairs) (loopWork : cut.LoopBatch loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (covered : ∀ side : IndexedSide faces, side.CoveredBy boundary seams indexedLoops) :
    ∀ side : IndexedSide cut.leaves,
      side.CoveredBy sideWork.sources
        ((cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val.1 ++
          cut.freshIndexedSeamPairs)
        (cut.indexedPairStep pairs loops pairWork loopWork seams indexedLoops pairsRead loopsRead).val.2 := by
  intro side
  cases cut.outputSide_descendant_or_freshPair side with
  | inl inherited =>
      rcases inherited with ⟨parent, descendant⟩
      cases covered parent with
      | inl boundaryMember =>
          apply Or.inl
          rw [sideWork.sources_eq]
          exact Flatten.mem_flatMap.mpr ⟨parent, boundaryMember, descendant⟩
      | inr other =>
          cases other with
          | inl paired =>
              rcases paired with ⟨seam, seamMember, same | same⟩
              · have member : side ∈ cut.sideDescendants seam.reverseSide :=
                  Eq.mp (congrArg (fun parent => side ∈ cut.sideDescendants parent) same) descendant
                cases cut.indexedPairStep_seam_sideDescendants pairs loops pairWork loopWork seams indexedLoops
                    pairsRead loopsRead seam seamMember side (Or.inl member) with
                | inl paired =>
                    rcases paired with ⟨pair, member, same⟩
                    exact Or.inr (Or.inl ⟨pair, Membership.mem_append.mpr (Or.inl member), same⟩)
                | inr looped => exact Or.inr (Or.inr looped)
              · have member : side ∈ cut.sideDescendants seam.forwardSide :=
                  Eq.mp (congrArg (fun parent => side ∈ cut.sideDescendants parent) same) descendant
                cases cut.indexedPairStep_seam_sideDescendants pairs loops pairWork loopWork seams indexedLoops
                    pairsRead loopsRead seam seamMember side (Or.inr member) with
                | inl paired =>
                    rcases paired with ⟨pair, member, same⟩
                    exact Or.inr (Or.inl ⟨pair, Membership.mem_append.mpr (Or.inl member), same⟩)
                | inr looped => exact Or.inr (Or.inr looped)
          | inr looped =>
              rcases looped with ⟨loop, loopMember, same⟩
              have member : side ∈ cut.sideDescendants loop.side :=
                Eq.mp (congrArg (fun parent => side ∈ cut.sideDescendants parent) same) descendant
              rcases cut.indexedPairStep_loop_sideDescendants pairs loops pairWork loopWork seams indexedLoops
                pairsRead loopsRead loop loopMember with ⟨child, childMember, sides⟩
              rw [sides] at member
              cases member with
              | head => exact Or.inr (Or.inr ⟨child, childMember, rfl⟩)
              | tail _ impossible => cases impossible
  | inr fresh =>
      rcases fresh with ⟨pair, member, same | same⟩
      · exact Or.inr (Or.inl ⟨pair, Membership.mem_append.mpr (Or.inr member),
          Or.inr (Subtype.ext same)⟩)
      · exact Or.inr (Or.inl ⟨pair, Membership.mem_append.mpr (Or.inr member),
          Or.inl (Subtype.ext same)⟩)

/-- Carry indexed pairs and loops through the exact retained pair transport.

Each stage consumes the stored pair and loop batches, preserving order and
repeated occurrences, and the result reads back the original transport.
-/
@[expose] def LineSequence.PairTransport.indexedOutputs {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport work pairs loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) :
    {result : List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves) //
      result.1.map IndexedSeamPair.candidate = transport.resultPairs ∧
        result.2.map IndexedLoop.candidate = transport.resultLoops} :=
  match transport with
  | .nil _ _ => ⟨(seams, indexedLoops), pairsRead, loopsRead⟩
  | .cons cut pairs loops pairWork loopWork remaining =>
      let next := cut.indexedPairStep pairs loops pairWork.val loopWork.val seams indexedLoops pairsRead loopsRead
      remaining.indexedOutputs next.val.1 next.val.2 next.property.1 next.property.2
termination_by structural transport

/-- Distinct indexed side views can produce the same entire retained pair transport.

For two coincident face occurrences, the original coordinate-only candidate
and its actual `PairTransport` are identical for two different certified
side indices. This is a representation obstruction for recovering arbitrary
input side identity from that transport alone; it makes no claim that these
particular faces arise from a given original triangle or cut sequence.
-/
theorem IndexedSeamPair.pairTransport_side_ambiguity {lines : List (Canonical × Canonical)}
    (vertex : Canonical)
    (work : LineSequence lines [⟨vertex, vertex, vertex⟩, ⟨vertex, vertex, vertex⟩]) :
    let faces : List CoordinateTriangle := [⟨vertex, vertex, vertex⟩, ⟨vertex, vertex, vertex⟩]
    ∃ first second : IndexedSeamPair faces,
      (⟨⟨first.first, first.last, first.pair⟩, work.transportPairs [⟨first.first, first.last, first.pair⟩] []⟩ :
          Σ input : EdgeCandidate faces, work.PairTransport [input] []) =
        ⟨⟨second.first, second.last, second.pair⟩, work.transportPairs [⟨second.first, second.last, second.pair⟩] []⟩ ∧
      first.seam.val.1.first ≠ second.seam.val.1.first := by
  dsimp only
  obtain ⟨first, second, same, different⟩ := IndexedSeamPair.forgetful_side_ambiguity vertex
  let retained (candidate : EdgeCandidate [⟨vertex, vertex, vertex⟩, ⟨vertex, vertex, vertex⟩]) :
      Σ input : EdgeCandidate [⟨vertex, vertex, vertex⟩, ⟨vertex, vertex, vertex⟩],
        work.PairTransport [input] [] := ⟨candidate, work.transportPairs [candidate] []⟩
  exact ⟨first, second, congrArg retained same, different⟩

/-- A one-cut sequence has exactly the leaves retained by that cut traversal. -/
theorem LineSequence.single_leaves {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : (LineSequence.cons work .nil).leaves = work.leaves := (rfl)

/-- Read one-cut pair results in the same retained cut's leaf type. -/
@[expose] def LineSequence.PairTransport.singleResultPairs {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport (.cons work .nil) pairs loops) : List (EdgeCandidate work.leaves) :=
  Eq.mp (congrArg (fun leaves => List (EdgeCandidate leaves)) (LineSequence.single_leaves work))
    transport.resultPairs

/-- Read one-cut loop results in the same retained cut's leaf type. -/
@[expose] def LineSequence.PairTransport.singleResultLoops {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport (.cons work .nil) pairs loops) : List (LoopCandidate work.leaves) :=
  Eq.mp (congrArg (fun leaves => List (LoopCandidate leaves)) (LineSequence.single_leaves work))
    transport.resultLoops

/-- Reindexing indexed seam lists preserves their coordinate-candidate readback. -/
theorem indexedSeamPairs_reindex {faces other : List CoordinateTriangle} (same : faces = other)
    (seams : List (IndexedSeamPair faces)) :
    (Eq.mp (congrArg (fun value => List (IndexedSeamPair value)) same) seams).map IndexedSeamPair.candidate =
      Eq.mp (congrArg (fun value => List (EdgeCandidate value)) same) (seams.map IndexedSeamPair.candidate) := by
  cases same
  rfl

/-- Reindexing indexed loop lists preserves their coordinate-candidate readback. -/
theorem indexedLoops_reindex {faces other : List CoordinateTriangle} (same : faces = other)
    (loops : List (IndexedLoop faces)) :
    (Eq.mp (congrArg (fun value => List (IndexedLoop value)) same) loops).map IndexedLoop.candidate =
      Eq.mp (congrArg (fun value => List (LoopCandidate value)) same) (loops.map IndexedLoop.candidate) := by
  cases same
  rfl

/-- Read indexed one-cut pair transport in the retained cut's leaf type. -/
@[expose] def LineSequence.PairTransport.singleIndexedOutputs {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport (.cons work .nil) pairs loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) :
    {result : List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves) //
      result.1.map IndexedSeamPair.candidate = transport.singleResultPairs ∧
        result.2.map IndexedLoop.candidate = transport.singleResultLoops} := by
  let retained := transport.indexedOutputs seams indexedLoops pairsRead loopsRead
  let same := LineSequence.single_leaves work
  let newPairs := Eq.mp (congrArg (fun value => List (IndexedSeamPair value)) same) retained.val.1
  let newLoops := Eq.mp (congrArg (fun value => List (IndexedLoop value)) same) retained.val.2
  have pairsEqual : newPairs.map IndexedSeamPair.candidate = transport.singleResultPairs :=
    (indexedSeamPairs_reindex same retained.val.1).trans
      (congrArg (Eq.mp (congrArg (fun value => List (EdgeCandidate value)) same)) retained.property.1)
  have loopsEqual : newLoops.map IndexedLoop.candidate = transport.singleResultLoops :=
    (indexedLoops_reindex same retained.val.2).trans
      (congrArg (Eq.mp (congrArg (fun value => List (LoopCandidate value)) same)) retained.property.2)
  exact ⟨(newPairs, newLoops), pairsEqual, loopsEqual⟩

/-- A retained single-cut pair transport preserves indexed side coverage. -/
theorem LineSequence.PairTransport.singleIndexedOutputs_preservesCoverage
    {first last : Canonical} {faces : List CoordinateTriangle} (cut : LineCuts first last faces)
    (boundary : List (IndexedSide faces)) (sideWork : cut.SideBatch boundary)
    (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (transport : LineSequence.PairTransport (.cons cut .nil) pairs loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (covered : ∀ side : IndexedSide faces, side.CoveredBy boundary seams indexedLoops) :
    ∀ side : IndexedSide cut.leaves,
      side.CoveredBy sideWork.sources
        ((transport.singleIndexedOutputs seams indexedLoops pairsRead loopsRead).val.1 ++ cut.freshIndexedSeamPairs)
        (transport.singleIndexedOutputs seams indexedLoops pairsRead loopsRead).val.2 := by
  cases transport with
  | cons cut pairs loops pairWork loopWork remaining =>
      cases remaining with
      | nil _ _ =>
          exact cut.indexedPairStep_preservesCoverage boundary sideWork pairs loops pairWork.val loopWork.val
            seams indexedLoops pairsRead loopsRead covered

/-- A retained single-cut pair transport preserves boundary separation. -/
theorem LineSequence.PairTransport.singleIndexedOutputs_preservesBoundarySeparation
    {first last : Canonical} {faces : List CoordinateTriangle} (cut : LineCuts first last faces)
    (boundary : List (IndexedSide faces)) (sideWork : cut.SideBatch boundary)
    (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (transport : LineSequence.PairTransport (.cons cut .nil) pairs loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (separated : ∀ side ∈ boundary,
      ¬ ((∃ seam ∈ seams, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ loop ∈ indexedLoops, side = loop.side)) :
    ∀ side ∈ sideWork.sources,
      ¬ ((∃ seam ∈ (transport.singleIndexedOutputs seams indexedLoops pairsRead loopsRead).val.1 ++
          cut.freshIndexedSeamPairs, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ loop ∈ (transport.singleIndexedOutputs seams indexedLoops pairsRead loopsRead).val.2,
          side = loop.side) := by
  cases transport with
  | cons cut pairs loops pairWork loopWork remaining =>
      cases remaining with
      | nil _ _ =>
          exact cut.indexedPairStep_preservesBoundarySeparation boundary sideWork pairs loops pairWork.val loopWork.val
            seams indexedLoops pairsRead loopsRead separated

/-- A retained single-cut pair transport preserves side uniqueness with fresh seams. -/
theorem LineSequence.PairTransport.singleIndexedOutputs_withFresh_sideBank_nodup
    {first last : Canonical} {faces : List CoordinateTriangle} (cut : LineCuts first last faces)
    (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
    (transport : LineSequence.PairTransport (.cons cut .nil) pairs loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops)
    (distinct : (IndexedSeamPair.sideBank seams indexedLoops).Nodup) :
    let result := (transport.singleIndexedOutputs seams indexedLoops pairsRead loopsRead).val
    (IndexedSeamPair.sideBank (result.1 ++ cut.freshIndexedSeamPairs) result.2).Nodup := by
  cases transport with
  | cons cut pairs loops pairWork loopWork remaining =>
      cases remaining with
      | nil _ _ =>
          exact cut.indexedPairStep_withFresh_sideBank_nodup pairs loops pairWork.val loopWork.val
            seams indexedLoops pairsRead loopsRead distinct

set_option genInjectivity false in
/-- Retained pair transport augmented with the fresh indexed seams from every actual cut.

Each stage consumes the existing one-cut `PairTransport`, retains its exact
computed result and the current cut's fresh indexed seam pairs, and passes
both sets of pairs to the remaining cuts. This construction does not claim
that the accumulated pairs classify all sides or exterior boundaries.
-/
inductive LineSequence.SeamPairTransport :
    {lines : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
      (work : LineSequence lines faces) → List (EdgeCandidate faces) → List (LoopCandidate faces) → Type where
  /-- The empty sequence retains the current pair and loop lists. -/
  | nil {faces : List CoordinateTriangle} (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces)) :
      SeamPairTransport .nil pairs loops
  /-- Reuse the original one-cut pair transport and add that cut's retained fresh seams. -/
  | cons {first last : Canonical} {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
      (work : LineCuts first last faces) {tail : LineSequence lines work.leaves}
      (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces))
      (pairWork : {value : LineSequence.PairTransport (.cons work .nil) pairs loops //
        value = (LineSequence.cons work .nil).transportPairs pairs loops})
      (fresh : {value : List (IndexedSeamPair work.leaves) // value = work.freshIndexedSeamPairs})
      (remaining : SeamPairTransport tail
        (pairWork.val.singleResultPairs ++ fresh.val.map (fun seam => ⟨seam.first, seam.last, seam.pair⟩))
        pairWork.val.singleResultLoops) :
      SeamPairTransport (.cons work tail) pairs loops

constructive_injectivity LineSequence.SeamPairTransport

/-- Build the stagewise pair and fresh-seam work from the same retained finite line sequence. -/
@[expose] def LineSequence.transportSeamPairs {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (pairs : List (EdgeCandidate faces)) (loops : List (LoopCandidate faces)) :
    LineSequence.SeamPairTransport work pairs loops :=
  match work with
  | .nil => .nil pairs loops
  | .cons cut tail =>
      let pairWork := (LineSequence.cons cut .nil).transportPairs pairs loops
      let fresh := cut.freshIndexedSeamPairs
      .cons cut pairs loops ⟨pairWork, rfl⟩ ⟨fresh, rfl⟩
        (tail.transportSeamPairs
          (pairWork.singleResultPairs ++ fresh.map (fun seam => ⟨seam.first, seam.last, seam.pair⟩))
          pairWork.singleResultLoops)
termination_by structural work

/-- Read the final ordered coordinate pairs from the retained stagewise transport. -/
@[expose] def LineSequence.SeamPairTransport.resultPairs {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.SeamPairTransport work pairs loops) : List (EdgeCandidate work.leaves) :=
  match transport with
  | .nil pairs _ => pairs
  | .cons _ _ _ _ _ remaining => remaining.resultPairs

/-- Read the final retained degenerate-loop occurrences from the same stagewise transport. -/
@[expose] def LineSequence.SeamPairTransport.resultLoops {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.SeamPairTransport work pairs loops) : List (LoopCandidate work.leaves) :=
  match transport with
  | .nil _ loops => loops
  | .cons _ _ _ _ _ remaining => remaining.resultLoops

/-- Carry indexed occurrences through the retained sequence and each cut's fresh seams.

The original pair transport and fresh seam caches are consumed at every
stage. The certified readbacks are the same ordered final coordinate lists;
this alone does not assert that these lists exhaust all output sides.
-/
@[expose] def LineSequence.SeamPairTransport.indexedOutputs {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.SeamPairTransport work pairs loops)
    (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
    (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
    (loopsRead : indexedLoops.map IndexedLoop.candidate = loops) :
    {result : List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves) //
      result.1.map IndexedSeamPair.candidate = transport.resultPairs ∧
        result.2.map IndexedLoop.candidate = transport.resultLoops} :=
  match transport with
  | .nil _ _ => ⟨(seams, indexedLoops), pairsRead, loopsRead⟩
  | .cons _ _ _ pairWork fresh remaining =>
      let old := pairWork.val.singleIndexedOutputs seams indexedLoops pairsRead loopsRead
      let next := old.val.1 ++ fresh.val
      have nextRead : next.map IndexedSeamPair.candidate = pairWork.val.singleResultPairs ++
          fresh.val.map (fun seam => ⟨seam.first, seam.last, seam.pair⟩) :=
        (Map.map_append IndexedSeamPair.candidate old.val.1 fresh.val).trans
          (congrArg₂ List.append old.property.1 rfl)
      remaining.indexedOutputs next old.val.2 nextRead old.property.2
termination_by structural transport

/-- Start the retained indexed seam transport with no supplied pair or loop bank. -/
@[expose] def LineSequence.originalIndexedSeams {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) : List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves) :=
  let retained := work.transportSeamPairs [] []
  (retained.indexedOutputs [] [] rfl rfl).val

set_option genInjectivity false in
/-- The exact ordered side-selection batches retained through a finite line sequence. -/
inductive LineSequence.SideTransport :
    {lines : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
      (work : LineSequence lines faces) → List (IndexedSide faces) → Type where
  /-- With no remaining cut, retain the current indexed sides. -/
  | nil {faces : List CoordinateTriangle} (sides : List (IndexedSide faces)) : SideTransport .nil sides
  /-- Pass the same computed child sides to the remaining line sequence. -/
  | cons {first last : Canonical} {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
      (work : LineCuts first last faces) {tail : LineSequence lines work.leaves}
      (sides : List (IndexedSide faces))
      (batch : {value : work.SideBatch sides // value = work.sideBatch sides})
      (remaining : SideTransport tail batch.val.sources) : SideTransport (.cons work tail) sides

constructive_injectivity LineSequence.SideTransport

/-- Build the retained side batches using the same cut sequence and selected caches. -/
@[expose] def LineSequence.transportSides {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (sides : List (IndexedSide faces)) : work.SideTransport sides :=
  match work with
  | .nil => .nil sides
  | .cons cut tail =>
      let batch := cut.sideBatch sides
      .cons cut sides ⟨batch, rfl⟩ (tail.transportSides batch.sources)
termination_by structural work

/-- Read final indexed sides from the same retained sequence transport. -/
@[expose] def LineSequence.SideTransport.sources {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces} {sides : List (IndexedSide faces)}
    (transport : work.SideTransport sides) : List (IndexedSide work.leaves) :=
  match transport with
  | .nil sides => sides
  | .cons _ _ _ remaining => remaining.sources

/-- A retained finite side transport preserves distinct original occurrences. -/
theorem LineSequence.SideTransport.sources_nodup {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces} {sides : List (IndexedSide faces)}
    (transport : work.SideTransport sides) : sides.Nodup → transport.sources.Nodup := by
  induction transport with
  | nil sides =>
      intro distinct
      exact distinct
  | cons cut sides batch remaining ih =>
      intro distinct
      exact ih (batch.val.sources_nodup distinct)

/-- A retained sequence preserves distinct indexed pair and loop side occurrences.

Every stage consumes its original one-cut pair transport and the actual fresh
seam cache. The induction retains the same indexed output bank at each stage.
-/
theorem LineSequence.SeamPairTransport.sideBank_nodup {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.SeamPairTransport work pairs loops) :
    ∀ (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
      (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
      (loopsRead : indexedLoops.map IndexedLoop.candidate = loops),
      (IndexedSeamPair.sideBank seams indexedLoops).Nodup →
      let result := (transport.indexedOutputs seams indexedLoops pairsRead loopsRead).val
      (IndexedSeamPair.sideBank result.1 result.2).Nodup := by
  induction transport with
  | nil pairs loops =>
      intro seams indexedLoops pairsRead loopsRead distinct
      exact distinct
  | cons cut pairs loops pairWork fresh remaining ih =>
      intro seams indexedLoops pairsRead loopsRead distinct
      let old := pairWork.val.singleIndexedOutputs seams indexedLoops pairsRead loopsRead
      let next := old.val.1 ++ fresh.val
      have nextRead : next.map IndexedSeamPair.candidate = pairWork.val.singleResultPairs ++
          fresh.val.map (fun seam => ⟨seam.first, seam.last, seam.pair⟩) :=
        (Map.map_append IndexedSeamPair.candidate old.val.1 fresh.val).trans
          (congrArg₂ List.append old.property.1 rfl)
      have nextDistinct : (IndexedSeamPair.sideBank next old.val.2).Nodup := by
        dsimp only [next]
        rw [fresh.property]
        exact pairWork.val.singleIndexedOutputs_withFresh_sideBank_nodup cut pairs loops
          seams indexedLoops pairsRead loopsRead distinct
      exact ih next old.val.2 nextRead old.property.2 nextDistinct

/-- Retained side and seam transports preserve indexed side coverage through every cut.

The starting coverage is an explicit hypothesis for this general transport
theorem. Each step uses the retained side batch, pair transport, loop batch
and fresh-seam cache; no disjointness or uniqueness is asserted.
-/
theorem LineSequence.SeamPairTransport.preservesCoverage {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.SeamPairTransport work pairs loops) :
    ∀ (boundary : List (IndexedSide faces)) (sideTransport : work.SideTransport boundary)
      (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
      (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
      (loopsRead : indexedLoops.map IndexedLoop.candidate = loops),
      (∀ side : IndexedSide faces, side.CoveredBy boundary seams indexedLoops) →
      ∀ side : IndexedSide work.leaves,
        side.CoveredBy sideTransport.sources (transport.indexedOutputs seams indexedLoops pairsRead loopsRead).val.1
          (transport.indexedOutputs seams indexedLoops pairsRead loopsRead).val.2 := by
  induction transport with
  | nil pairs loops =>
      intro boundary sideTransport seams indexedLoops pairsRead loopsRead covered
      cases sideTransport
      exact covered
  | cons cut pairs loops pairWork fresh remaining ih =>
      intro boundary sideTransport seams indexedLoops pairsRead loopsRead covered
      cases sideTransport with
      | cons _ _ batch sideRemaining =>
          let old := pairWork.val.singleIndexedOutputs seams indexedLoops pairsRead loopsRead
          let next := old.val.1 ++ fresh.val
          have nextRead : next.map IndexedSeamPair.candidate = pairWork.val.singleResultPairs ++
              fresh.val.map (fun seam => ⟨seam.first, seam.last, seam.pair⟩) :=
            (Map.map_append IndexedSeamPair.candidate old.val.1 fresh.val).trans
              (congrArg₂ List.append old.property.1 rfl)
          have nextCovered : ∀ side : IndexedSide cut.leaves,
              side.CoveredBy batch.val.sources next old.val.2 := by
            dsimp only [next]
            rw [fresh.property]
            exact pairWork.val.singleIndexedOutputs_preservesCoverage cut boundary batch.val pairs loops
              seams indexedLoops pairsRead loopsRead covered
          exact ih batch.val.sources sideRemaining next old.val.2 nextRead old.property.2 nextCovered

/-- Retained side and seam transports preserve boundary separation through every cut. -/
theorem LineSequence.SeamPairTransport.preservesBoundarySeparation {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.SeamPairTransport work pairs loops) :
    ∀ (boundary : List (IndexedSide faces)) (sideTransport : work.SideTransport boundary)
      (seams : List (IndexedSeamPair faces)) (indexedLoops : List (IndexedLoop faces))
      (pairsRead : seams.map IndexedSeamPair.candidate = pairs)
      (loopsRead : indexedLoops.map IndexedLoop.candidate = loops),
      (∀ side ∈ boundary, ¬ ((∃ seam ∈ seams, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ loop ∈ indexedLoops, side = loop.side)) →
      ∀ side ∈ sideTransport.sources,
        ¬ ((∃ seam ∈ (transport.indexedOutputs seams indexedLoops pairsRead loopsRead).val.1,
            side = seam.reverseSide ∨ side = seam.forwardSide) ∨
          ∃ loop ∈ (transport.indexedOutputs seams indexedLoops pairsRead loopsRead).val.2, side = loop.side) := by
  induction transport with
  | nil pairs loops =>
      intro boundary sideTransport seams indexedLoops pairsRead loopsRead separated
      cases sideTransport
      exact separated
  | cons cut pairs loops pairWork fresh remaining ih =>
      intro boundary sideTransport seams indexedLoops pairsRead loopsRead separated
      cases sideTransport with
      | cons _ _ batch sideRemaining =>
          let old := pairWork.val.singleIndexedOutputs seams indexedLoops pairsRead loopsRead
          let next := old.val.1 ++ fresh.val
          have nextRead : next.map IndexedSeamPair.candidate = pairWork.val.singleResultPairs ++
              fresh.val.map (fun seam => ⟨seam.first, seam.last, seam.pair⟩) :=
            (Map.map_append IndexedSeamPair.candidate old.val.1 fresh.val).trans
              (congrArg₂ List.append old.property.1 rfl)
          have nextSeparated : ∀ side ∈ batch.val.sources,
              ¬ ((∃ seam ∈ next, side = seam.reverseSide ∨ side = seam.forwardSide) ∨
                ∃ loop ∈ old.val.2, side = loop.side) := by
            dsimp only [next]
            rw [fresh.property]
            exact pairWork.val.singleIndexedOutputs_preservesBoundarySeparation cut boundary batch.val pairs loops
              seams indexedLoops pairsRead loopsRead separated
          exact ih batch.val.sources sideRemaining next old.val.2 nextRead old.property.2 nextSeparated

/-- Follow ordered indexed sides through the actual finite line sequence.

The result reads the retained side batches and keeps every ordered child,
including loops and endpoint ties. No pair or boundary classification is
inferred here.
-/
@[expose] def LineSequence.sideDescendants {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (sides : List (IndexedSide faces)) : List (IndexedSide work.leaves) :=
  (work.transportSides sides).sources

/-- Read the sequence descendants from the same actual retained side transport. -/
theorem LineSequence.sideDescendants_eq_sources {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces)
    (sides : List (IndexedSide faces)) :
    work.sideDescendants sides = (work.transportSides sides).sources := (rfl)

/-- A sequence retains the ordered concatenation of each original side's descendants. -/
theorem LineSequence.sideDescendants_flatMap {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces) :
    ∀ sides : List (IndexedSide faces),
      work.sideDescendants sides = sides.flatMap (fun side => work.sideDescendants [side]) := by
  induction work with
  | nil =>
      intro sides
      induction sides with
      | nil => rfl
      | cons side rest ih =>
          change side :: rest = side :: rest.flatMap (fun item => [item])
          exact congrArg (List.cons side) ih
  | cons cut tail ih =>
      intro sides
      change tail.sideDescendants (cut.sideBatch sides).sources =
        sides.flatMap (fun side => (LineSequence.cons cut tail).sideDescendants [side])
      rw [(cut.sideBatch sides).sources_eq, ih, Flatten.flatMap_assoc_direct]
      apply Flatten.flatMap_congr_direct
      intro side _
      rw [← ih]
      change tail.sideDescendants (cut.sideDescendants side) =
        tail.sideDescendants (cut.sideBatch [side]).sources
      rw [(cut.sideBatch [side]).sources_eq]
      change tail.sideDescendants (cut.sideDescendants side) =
        tail.sideDescendants (cut.sideDescendants side ++ [])
      exact congrArg tail.sideDescendants (Append.append_nil _).symm

/-- A final side has at most one original indexed ancestor in the actual cut sequence. -/
theorem LineSequence.sideDescendants_uniqueParent {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces) :
    ∀ (firstParent lastParent : IndexedSide faces) (side : IndexedSide work.leaves),
      side ∈ work.sideDescendants [firstParent] → side ∈ work.sideDescendants [lastParent] →
        firstParent = lastParent := by
  induction work with
  | nil =>
      intro firstParent lastParent side firstMember lastMember
      change side ∈ [firstParent] at firstMember
      change side ∈ [lastParent] at lastMember
      exact (Membership.mem_singleton.mp firstMember).symm.trans (Membership.mem_singleton.mp lastMember)
  | cons cut tail ih =>
      intro firstParent lastParent side firstMember lastMember
      have firstSources : (cut.sideBatch [firstParent]).sources = cut.sideDescendants firstParent := by
        rw [(cut.sideBatch [firstParent]).sources_eq]
        change cut.sideDescendants firstParent ++ [] = cut.sideDescendants firstParent
        exact Append.append_nil _
      have lastSources : (cut.sideBatch [lastParent]).sources = cut.sideDescendants lastParent := by
        rw [(cut.sideBatch [lastParent]).sources_eq]
        change cut.sideDescendants lastParent ++ [] = cut.sideDescendants lastParent
        exact Append.append_nil _
      change side ∈ tail.sideDescendants (cut.sideBatch [firstParent]).sources at firstMember
      change side ∈ tail.sideDescendants (cut.sideBatch [lastParent]).sources at lastMember
      rw [firstSources, tail.sideDescendants_flatMap] at firstMember
      rw [lastSources, tail.sideDescendants_flatMap] at lastMember
      obtain ⟨firstChild, firstIn, firstTrace⟩ := Flatten.mem_flatMap.mp firstMember
      obtain ⟨lastChild, lastIn, lastTrace⟩ := Flatten.mem_flatMap.mp lastMember
      have sameChild := ih firstChild lastChild side firstTrace lastTrace
      rw [sameChild] at firstIn
      exact cut.sideDescendants_uniqueParent firstParent lastParent lastChild firstIn lastIn

/-- Enumerate the original single triangle's three indexed oriented boundary sides. -/
def originalBoundarySides (triangle : CoordinateTriangle) : List (IndexedSide [triangle]) :=
  List.ofFn (originalBoundarySide triangle)

/-- The three original oriented boundary occurrences have distinct side slots. -/
theorem originalBoundarySides_distinct (triangle : CoordinateTriangle) : (originalBoundarySides triangle).Nodup := by
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro first last same
  exact congrArg (fun side : IndexedSide [triangle] => side.val.first) same

/-- All boundary descendants retain distinct face and side occurrences through the cut sequence. -/
theorem LineSequence.originalBoundarySides_nodup {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} (work : LineSequence lines [triangle]) :
    (work.sideDescendants (originalBoundarySides triangle)).Nodup :=
  (work.transportSides (originalBoundarySides triangle)).sources_nodup (originalBoundarySides_distinct triangle)

/-- Every indexed side of the original triangle is one of its three boundary occurrences. -/
theorem originalBoundarySides_cover (triangle : CoordinateTriangle) (side : IndexedSide [triangle]) :
    side ∈ originalBoundarySides triangle := by
  apply OfFn.Basic.mem_ofFn.mpr
  refine ⟨side.val.first, ?_⟩
  have face : side.val.source = (originalBoundarySide triangle side.val.first).val.source := by
    change side.val.source = 0
    exact Fin.cases rfl (fun impossible => Fin.elim0 impossible) side.val.source
  apply Subtype.ext
  exact indexedSide_eq_of_indices _ _ face.symm rfl

/-- The actual cuts cover every final side by an original boundary, retained pair or loop.

The starting boundary list is the original triangle's three indexed sides,
and the initial seam and loop lists are empty. The proof uses the actual
side and seam transports of this line sequence. It establishes coverage,
not disjointness or uniqueness of repeated occurrences.
-/
theorem LineSequence.originalSideCoverage {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} (work : LineSequence lines [triangle]) :
    ∀ side : IndexedSide work.leaves,
      side.CoveredBy (work.sideDescendants (originalBoundarySides triangle))
        work.originalIndexedSeams.1 work.originalIndexedSeams.2 := by
  have base : ∀ side : IndexedSide [triangle], side.CoveredBy (originalBoundarySides triangle) [] [] := by
    intro side
    exact Or.inl (originalBoundarySides_cover triangle side)
  exact (work.transportSeamPairs [] []).preservesCoverage (originalBoundarySides triangle)
    (work.transportSides (originalBoundarySides triangle)) [] [] rfl rfl base

/-- Retain all cut selections and branch traces for one original triangle boundary occurrence. -/
@[expose] def LineSequence.originalBoundaryTransport {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (side : Fin 3) :
    work.SideTransport [originalBoundarySide triangle side] :=
  work.transportSides [originalBoundarySide triangle side]

/-- Follow one indexed original boundary occurrence of a triangle through its actual cuts.

The original side is an explicit index, so equal coordinate sides remain
separate owners of their ordered descendant lists.
-/
@[expose] def LineSequence.originalBoundaryDescendants {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (side : Fin 3) : List (IndexedSide work.leaves) :=
  (work.originalBoundaryTransport side).sources

set_option genInjectivity false in
/-- Retained boundary and fresh-seam work rooted at one original triangle.

The three boundary traces keep their original `Fin 3` owner. The seam work
starts with no supplied pair or loop bank and retains every cut's fresh seam
cache. Coverage and disjointness are not included in this work record.
-/
structure LineSequence.OriginalIncidenceWork {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} (work : LineSequence lines [triangle]) where
  /-- Each original indexed boundary side retains its actual sequence transport. -/
  boundary : (side : Fin 3) → {value : work.SideTransport [originalBoundarySide triangle side] //
    value = work.originalBoundaryTransport side}
  /-- All inherited and fresh seams use the original stagewise transport with empty initial banks. -/
  seams : {value : work.SeamPairTransport [] [] // value = work.transportSeamPairs [] []}

constructive_injectivity LineSequence.OriginalIncidenceWork

/-- Retain the actual indexed boundary and fresh-seam work from one original triangle. -/
@[expose] def LineSequence.originalIncidenceWork {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) : work.OriginalIncidenceWork :=
  ⟨fun side => ⟨work.originalBoundaryTransport side, rfl⟩, ⟨work.transportSeamPairs [] [], rfl⟩⟩

/-- Read the ordered descendants of the named original boundary occurrence. -/
@[expose] def LineSequence.OriginalIncidenceWork.boundarySides {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (side : Fin 3) : List (IndexedSide work.leaves) :=
  (retained.boundary side).val.sources

/-- Read the ordered indexed pairs and loops from the same retained fresh-seam work. -/
@[expose] def LineSequence.OriginalIncidenceWork.indexedSeams {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) : List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves) :=
  (retained.seams.val.indexedOutputs [] [] rfl rfl).val

/-- Enumerate the three original indexed boundary occurrences and their descendants. -/
@[expose] def LineSequence.OriginalIncidenceWork.boundaries {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) : List (Fin 3 × List (IndexedSide work.leaves)) :=
  List.ofFn fun side => (side, retained.boundarySides side)

/-- The retained original boundary work reads the actual original-side descendants. -/
theorem LineSequence.OriginalIncidenceWork.boundarySides_eq {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (side : Fin 3) :
    retained.boundarySides side = work.originalBoundaryDescendants side := by
  unfold LineSequence.OriginalIncidenceWork.boundarySides LineSequence.originalBoundaryDescendants
  rw [(retained.boundary side).property]

/-- One original boundary occurrence has distinct retained descendants. -/
theorem LineSequence.OriginalIncidenceWork.boundarySides_nodup {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (original : Fin 3) : (retained.boundarySides original).Nodup :=
  (retained.boundary original).val.sources_nodup (Nodup.nodup_singleton _)

/-- A final boundary side retains a unique original triangle-side occurrence. -/
theorem LineSequence.OriginalIncidenceWork.boundarySides_unique {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (first last : Fin 3) (side : IndexedSide work.leaves)
    (firstMember : side ∈ retained.boundarySides first) (lastMember : side ∈ retained.boundarySides last) :
    first = last := by
  rw [retained.boundarySides_eq] at firstMember lastMember
  change side ∈ work.sideDescendants [originalBoundarySide triangle first] at firstMember
  change side ∈ work.sideDescendants [originalBoundarySide triangle last] at lastMember
  have same := work.sideDescendants_uniqueParent (originalBoundarySide triangle first)
    (originalBoundarySide triangle last) side firstMember lastMember
  exact congrArg (fun item : IndexedSide [triangle] => item.val.first) same

/-- Each original boundary trace is disjoint from the retained pair sides and loops.

This uses the three separate original indexed-side transports and the actual
stagewise seam transport started from empty pair and loop banks. It does not
assert uniqueness or disjointness within the pair and loop outputs themselves.
-/
theorem LineSequence.OriginalIncidenceWork.boundarySides_separate {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (original : Fin 3) (side : IndexedSide work.leaves)
    (member : side ∈ retained.boundarySides original) :
    ¬ ((∃ pair ∈ retained.indexedSeams.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ retained.indexedSeams.2, side = loop.side) := by
  have initial : ∀ parent ∈ [originalBoundarySide triangle original],
      ¬ ((∃ pair ∈ ([] : List (IndexedSeamPair [triangle])),
          parent = pair.reverseSide ∨ parent = pair.forwardSide) ∨
        ∃ loop ∈ ([] : List (IndexedLoop [triangle])), parent = loop.side) := by
    intro parent _ other
    cases other with
    | inl paired => obtain ⟨_, impossible, _⟩ := paired; cases impossible
    | inr looped => obtain ⟨_, impossible, _⟩ := looped; cases impossible
  exact retained.seams.val.preservesBoundarySeparation [originalBoundarySide triangle original]
    (retained.boundary original).val [] [] rfl rfl initial side member

/-- The retained indexed seams read the actual original stagewise pair and loop outputs. -/
theorem LineSequence.OriginalIncidenceWork.indexedSeams_readback {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) :
    retained.indexedSeams.1.map IndexedSeamPair.candidate = retained.seams.val.resultPairs ∧
      retained.indexedSeams.2.map IndexedLoop.candidate = retained.seams.val.resultLoops :=
  (retained.seams.val.indexedOutputs [] [] rfl rfl).property

/-- The original empty-bank transport has distinct indexed pair and loop sides. -/
theorem LineSequence.OriginalIncidenceWork.indexedSeams_sideBank_nodup {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) :
    (IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2).Nodup :=
  retained.seams.val.sideBank_nodup [] [] rfl rfl .nil

/-- Every final side occurs in a retained original boundary, seam pair or collapsed loop.

The boundary alternative names one of the original triangle's three side
indices and reads that side's own retained transport. The seam and loop
alternatives read the original empty-bank stagewise transport. This is a
coverage theorem; disjointness and uniqueness of occurrences remain separate.
-/
theorem LineSequence.OriginalIncidenceWork.cover {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (side : IndexedSide work.leaves) :
    (∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
      (∃ pair ∈ retained.indexedSeams.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ retained.indexedSeams.2, side = loop.side := by
  have seamsEqual : retained.indexedSeams = work.originalIndexedSeams := by
    unfold LineSequence.OriginalIncidenceWork.indexedSeams LineSequence.originalIndexedSeams
    rw [retained.seams.property]
  cases work.originalSideCoverage side with
  | inl boundary =>
      rw [work.sideDescendants_flatMap] at boundary
      rcases Flatten.mem_flatMap.mp boundary with ⟨parent, parentMember, descendant⟩
      rcases OfFn.Basic.mem_ofFn.mp parentMember with ⟨original, parentEqual⟩
      apply Or.inl
      refine ⟨original, ?_⟩
      rw [retained.boundarySides_eq]
      change side ∈ work.sideDescendants [originalBoundarySide triangle original]
      exact Eq.mpr (congrArg (fun item => side ∈ work.sideDescendants [item]) parentEqual) descendant
  | inr other =>
      cases other with
      | inl paired =>
          rcases paired with ⟨pair, member, same⟩
          refine Or.inr (Or.inl ⟨pair, ?_, same⟩)
          rw [seamsEqual]
          exact member
      | inr looped =>
          rcases looped with ⟨loop, member, same⟩
          refine Or.inr (Or.inr ⟨loop, ?_, same⟩)
          rw [seamsEqual]
          exact member

/-- Classify a final side using bounded positions in the actual retained banks.

The returned pair or loop position reads the original ordered list, so the
witness retains a particular occurrence even if list values repeat.
-/
theorem LineSequence.OriginalIncidenceWork.cover_indexed {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (side : IndexedSide work.leaves) :
    (∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
      (∃ index : Fin retained.indexedSeams.1.length,
        let pair := retained.indexedSeams.1[index.val]'index.isLt
        side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ index : Fin retained.indexedSeams.2.length,
        side = (retained.indexedSeams.2[index.val]'index.isLt).side := by
  cases retained.cover side with
  | inl boundary => exact Or.inl boundary
  | inr internal =>
      cases internal with
      | inl paired =>
          obtain ⟨pair, member, same⟩ := paired
          obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem member
          refine Or.inr (Or.inl ⟨⟨index, bound⟩, ?_⟩)
          rw [read]
          exact same
      | inr looped =>
          obtain ⟨loop, member, same⟩ := looped
          obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem member
          refine Or.inr (Or.inr ⟨⟨index, bound⟩, ?_⟩)
          rw [read]
          exact same

/-- Each final indexed side has exactly one original boundary or internal bank occurrence.

The boundary alternative retains its original triangle-side index and excludes
all internal occurrences. The internal alternative retains a bounded position
in the actual combined pair-and-loop bank and excludes all boundary traces.
The uniqueness is of face/side occurrence slots, not coordinate values.
-/
theorem LineSequence.OriginalIncidenceWork.classify_unique
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves) :
    let bank := IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2
    (∃ original : Fin 3, side ∈ retained.boundarySides original ∧
      (∀ other : Fin 3, side ∈ retained.boundarySides other → original = other) ∧ side ∉ bank) ∨
    (∃ index : Fin bank.length, side = bank[index.val]'index.isLt ∧
      (∀ other : Fin bank.length, side = bank[other.val]'other.isLt → index = other) ∧
      ∀ original : Fin 3, side ∉ retained.boundarySides original) := by
  let bank := IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2
  have boundarySeparate : ∀ original : Fin 3, side ∈ retained.boundarySides original → side ∉ bank := by
    intro original member bankMember
    exact retained.boundarySides_separate original side member
      (IndexedSeamPair.sideBank_origin retained.indexedSeams.1 retained.indexedSeams.2 side bankMember)
  cases retained.cover side with
  | inl boundary =>
      obtain ⟨original, member⟩ := boundary
      exact Or.inl ⟨original, member,
        (fun other otherMember => retained.boundarySides_unique original other side member otherMember),
        boundarySeparate original member⟩
  | inr internal =>
      have bankMember : side ∈ bank :=
        IndexedSeamPair.sideBank_mem retained.indexedSeams.1 retained.indexedSeams.2 side internal
      obtain ⟨position, bound, read⟩ := Membership.getElem_of_mem bankMember
      refine Or.inr ⟨⟨position, bound⟩, read.symm, ?_, ?_⟩
      · intro other same
        exact Fin.ext (Nodup.getElem_index_injective retained.indexedSeams_sideBank_nodup
          bound other.isLt (read.trans same))
      · intro original member
        exact boundarySeparate original member bankMember

/-- Retained pair sides and collapsed-loop sides are distinct indexed occurrences.

The proof uses uniqueness of the actual combined original side bank, including
its ordered pair and loop positions. Coordinates may nevertheless coincide.
-/
theorem LineSequence.OriginalIncidenceWork.pairLoop_separate
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (pair : IndexedSeamPair work.leaves) (pairMember : pair ∈ retained.indexedSeams.1)
    (reverse : Bool) (loop : IndexedLoop work.leaves) (loopMember : loop ∈ retained.indexedSeams.2) :
    pair.side reverse ≠ loop.side := by
  have cross : ∀ (left right : List (IndexedSide work.leaves)), (left ++ right).Nodup →
      ∀ side ∈ left, side ∉ right := by
    intro left
    induction left with
    | nil =>
        intro right distinct side member
        cases member
    | cons head tail ih =>
        intro right distinct side member other
        have headFresh := (List.pairwise_cons.mp distinct).1
        have tailDistinct := (List.pairwise_cons.mp distinct).2
        cases member with
        | head => exact headFresh head (Membership.mem_append.mpr (Or.inr other)) rfl
        | tail _ inTail => exact ih right tailDistinct side inTail other
  have pairSide : pair.side reverse ∈ retained.indexedSeams.1.flatMap
      (fun seam => [seam.reverseSide, seam.forwardSide]) := by
    apply Flatten.mem_flatMap.mpr
    refine ⟨pair, pairMember, ?_⟩
    cases reverse with
    | false => exact List.Mem.tail _ (List.Mem.head _)
    | true => exact List.Mem.head _
  have loopSide : loop.side ∈ retained.indexedSeams.2.map (fun item => item.side) :=
    Map.mem_map_of_mem loopMember
  intro same
  exact cross _ _ retained.indexedSeams_sideBank_nodup (pair.side reverse) pairSide
    (Eq.mpr (congrArg (fun side => side ∈ retained.indexedSeams.2.map (fun item => item.side)) same) loopSide)

/-- A non-boundary side is either a retained loop or has a distinct reversed seam occurrence.

The result uses the actual original boundary transports and empty-bank seam
transport. Collapsed loops are returned separately; no distinct neighbor is
claimed for a loop, and pair-versus-loop disjointness is not assumed.
-/
theorem LineSequence.OriginalIncidenceWork.neighbor_or_loop {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (side : IndexedSide work.leaves)
    (notBoundary : ∀ original : Fin 3, side ∉ retained.boundarySides original) :
    (∃ loop ∈ retained.indexedSeams.2, side = loop.side) ∨
      ∃ pair ∈ retained.indexedSeams.1, ∃ reverse : Bool,
        side = pair.side reverse ∧
          sourceCoordinates work.leaves (pair.oppositeSide reverse).val =
            (sourceCoordinates work.leaves side.val).swap ∧
          side.val ≠ (pair.oppositeSide reverse).val := by
  cases retained.cover side with
  | inl boundary =>
      rcases boundary with ⟨original, member⟩
      exact (notBoundary original member).elim
  | inr other =>
      cases other with
      | inl paired =>
          rcases paired with ⟨pair, member, reverse | forward⟩
          · refine Or.inr ⟨pair, member, true, reverse, ?_⟩
            rw [reverse]
            exact pair.oppositeSide_spec true
          · refine Or.inr ⟨pair, member, false, forward, ?_⟩
            rw [forward]
            exact pair.oppositeSide_spec false
      | inr looped => exact Or.inl looped

/-- A non-boundary, non-loop side has an actual distinct reversed seam occurrence. -/
theorem LineSequence.OriginalIncidenceWork.opposite_of_notBoundary_notLoop
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves)
    (notBoundary : ∀ original : Fin 3, side ∉ retained.boundarySides original)
    (notLoop : ∀ loop ∈ retained.indexedSeams.2, side ≠ loop.side) :
    ∃ pair ∈ retained.indexedSeams.1, ∃ reverse : Bool,
      side = pair.side reverse ∧
        sourceCoordinates work.leaves (pair.oppositeSide reverse).val =
          (sourceCoordinates work.leaves side.val).swap ∧
        side.val ≠ (pair.oppositeSide reverse).val := by
  cases retained.neighbor_or_loop side notBoundary with
  | inl looped =>
      rcases looped with ⟨loop, member, same⟩
      exact (notLoop loop member same).elim
  | inr paired => exact paired

/-- Select the actual opposite side of a retained indexed seam occurrence. -/
def LineSequence.OriginalIncidenceWork.oppositeSide {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (index : Fin retained.indexedSeams.1.length)
    (reverse : Bool) : IndexedSide work.leaves :=
  (retained.indexedSeams.1[index.val]'index.isLt).oppositeSide reverse

/-- A selected retained seam has a distinct opposite oriented side occurrence. -/
theorem LineSequence.OriginalIncidenceWork.oppositeSide_spec {lines : List (Canonical × Canonical)}
    {triangle : CoordinateTriangle} {work : LineSequence lines [triangle]}
    (retained : work.OriginalIncidenceWork) (index : Fin retained.indexedSeams.1.length) (reverse : Bool) :
    let selected := retained.indexedSeams.1[index.val]'index.isLt
    sourceCoordinates work.leaves (retained.oppositeSide index reverse).val =
        (sourceCoordinates work.leaves (selected.side reverse).val).swap ∧
      (selected.side reverse).val ≠ (retained.oppositeSide index reverse).val :=
  (retained.indexedSeams.1[index.val]'index.isLt).oppositeSide_spec reverse

/-- Classify a non-boundary side by an actual loop or indexed seam occurrence.

For a seam the bounded position selects its opposite side from the same
retained pair. A collapsed loop is returned separately and carries no
assertion that a distinct reversed occurrence exists.
-/
theorem LineSequence.OriginalIncidenceWork.neighbor_or_loop_indexed
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves)
    (notBoundary : ∀ original : Fin 3, side ∉ retained.boundarySides original) :
    (∃ index : Fin retained.indexedSeams.2.length,
      side = (retained.indexedSeams.2[index.val]'index.isLt).side) ∨
    ∃ (index : Fin retained.indexedSeams.1.length) (reverse : Bool),
      side = (retained.indexedSeams.1[index.val]'index.isLt).side reverse ∧
      sourceCoordinates work.leaves (retained.oppositeSide index reverse).val =
        (sourceCoordinates work.leaves side.val).swap ∧
      side.val ≠ (retained.oppositeSide index reverse).val := by
  cases retained.cover_indexed side with
  | inl boundary =>
      obtain ⟨original, member⟩ := boundary
      exact (notBoundary original member).elim
  | inr internal =>
      cases internal with
      | inl paired =>
          obtain ⟨index, reverse | forward⟩ := paired
          · refine Or.inr ⟨index, true, reverse, ?_⟩
            rw [reverse]
            exact retained.oppositeSide_spec index true
          · refine Or.inr ⟨index, false, forward, ?_⟩
            rw [forward]
            exact retained.oppositeSide_spec index false
      | inr looped => exact Or.inl looped

/-- A selected original seam side is internal, distinct from loops and has its opposite occurrence. -/
theorem LineSequence.OriginalIncidenceWork.indexedPair_classification
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (index : Fin retained.indexedSeams.1.length) (reverse : Bool) :
    let pair := retained.indexedSeams.1[index.val]'index.isLt
    let side := pair.side reverse
    (∀ original : Fin 3, side ∉ retained.boundarySides original) ∧
      (∀ loop ∈ retained.indexedSeams.2, side ≠ loop.side) ∧
      sourceCoordinates work.leaves (retained.oppositeSide index reverse).val =
        (sourceCoordinates work.leaves side.val).swap ∧
      side.val ≠ (retained.oppositeSide index reverse).val := by
  let pair := retained.indexedSeams.1[index.val]'index.isLt
  have member : pair ∈ retained.indexedSeams.1 := List.getElem_mem index.isLt
  refine ⟨?_, ?_, retained.oppositeSide_spec index reverse⟩
  · intro original boundary
    apply retained.boundarySides_separate original (pair.side reverse) boundary
    apply Or.inl
    refine ⟨pair, member, ?_⟩
    cases reverse with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl
  · intro loop loopMember
    exact retained.pairLoop_separate pair member reverse loop loopMember

/-- A selected original loop occurrence is internal and distinct from all retained seam sides. -/
theorem LineSequence.OriginalIncidenceWork.indexedLoop_classification
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (index : Fin retained.indexedSeams.2.length) :
    let loop := retained.indexedSeams.2[index.val]'index.isLt
    (∀ original : Fin 3, loop.side ∉ retained.boundarySides original) ∧
      ∀ pair ∈ retained.indexedSeams.1, ∀ reverse : Bool, loop.side ≠ pair.side reverse := by
  let loop := retained.indexedSeams.2[index.val]'index.isLt
  have member : loop ∈ retained.indexedSeams.2 := List.getElem_mem index.isLt
  refine ⟨?_, ?_⟩
  · intro original boundary
    exact retained.boundarySides_separate original loop.side boundary (Or.inr ⟨loop, member, rfl⟩)
  · intro pair pairMember reverse same
    exact retained.pairLoop_separate pair pairMember reverse loop member same.symm

end Purelib.Geometry.Triangles.BoxRefinement
