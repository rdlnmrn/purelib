module

public import Purelib.Geometry.Triangles.BoxRefinement
-- The transport proof follows the original cached batch and pairing bodies.
import Purelib.Data.List.Membership
import Purelib.Data.List.Map

/-! # Original line support for retained loop occurrences -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Every loop created by one pairing lies on the line of its cut. -/
private theorem CutEdgePairing.childLoops_onLine {first last a b : Canonical}
    {left right leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing first last a b left right leaves)
    (completion : pairing.Completion) (loop : LoopCandidate leaves)
    (member : loop ∈ pairing.childLoops completion) :
    AffineCut.level first last loop.1 = 0 := by
  cases pairing with
  | whole pair => cases member
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair => cases member
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      cases member with
      | head => exact onLine
      | tail _ impossible => cases impossible
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      cases member with
      | head => exact onLine
      | tail _ impossible => cases impossible

/-- Each loop from an ordered pair batch lies on the batch's cut line. -/
private theorem LineCuts.PairBatch.childLoops_onLine {first last : Canonical}
    {faces : List CoordinateTriangle} {cut : LineCuts first last faces}
    {pairs : List (EdgeCandidate faces)} (batch : cut.PairBatch pairs)
    (loop : LoopCandidate cut.leaves) (member : loop ∈ batch.childLoops) :
    AffineCut.level first last loop.1 = 0 := by
  induction batch with
  | nil => cases member
  | cons candidate step rest ih =>
      change loop ∈ step.val.childLoops ++ rest.childLoops at member
      cases Membership.mem_append.mp member with
      | inl h => exact step.val.pairing.childLoops_onLine step.val.completion loop h
      | inr h => exact ih h

/-- Loop batches preserve each retained loop vertex. -/
private theorem LineCuts.LoopBatch.childLoops_vertex {first last : Canonical}
    {faces : List CoordinateTriangle} {cut : LineCuts first last faces}
    {loops : List (LoopCandidate faces)} (batch : cut.LoopBatch loops)
    (child : LoopCandidate cut.leaves) (member : child ∈ batch.childLoops) :
    ∃ loop ∈ loops, child.1 = loop.1 := by
  induction batch with
  | nil => cases member
  | cons candidate step rest ih =>
      change child ∈ ⟨candidate.1, step.val.result⟩ :: rest.childLoops at member
      cases member with
      | head => exact ⟨candidate, List.Mem.head _, rfl⟩
      | tail _ h =>
          obtain ⟨loop, h, eq⟩ := ih h
          exact ⟨loop, List.Mem.tail _ h, eq⟩

/-- One cut carries old loop support and adds only loops on its own line. -/
private theorem LineSequence.PairTransport.singleResultLoops_support
    {first last : Canonical} {faces : List CoordinateTriangle} {cut : LineCuts first last faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport (.cons cut .nil) pairs loops)
    (prior : List (Canonical × Canonical))
    (support : ∀ loop ∈ loops, ∃ line ∈ prior, AffineCut.level line.1 line.2 loop.1 = 0)
    (child : LoopCandidate cut.leaves) (member : child ∈ transport.singleResultLoops) :
    ∃ line ∈ prior ++ [(first, last)], AffineCut.level line.1 line.2 child.1 = 0 := by
  cases transport with
  | cons _ _ _ pairWork loopWork remaining =>
      cases remaining with
      | nil =>
          change child ∈ loopWork.val.childLoops ++ pairWork.val.childLoops at member
          cases Membership.mem_append.mp member with
          | inl old =>
              obtain ⟨loop, loopMember, same⟩ := loopWork.val.childLoops_vertex child old
              obtain ⟨line, lineMember, onLine⟩ := support loop loopMember
              refine ⟨line, Membership.mem_append.mpr (Or.inl lineMember), ?_⟩
              rw [same]
              exact onLine
          | inr fresh =>
              exact ⟨(first, last), Membership.mem_append.mpr (Or.inr (List.Mem.head _)),
                pairWork.val.childLoops_onLine child fresh⟩

/-- The retained sequence preserves supplied support and attributes each new loop to its cut. -/
private theorem LineSequence.SeamPairTransport.resultLoops_support
    {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {pairs : List (EdgeCandidate faces)}
    {loops : List (LoopCandidate faces)} (transport : work.SeamPairTransport pairs loops)
    (prior : List (Canonical × Canonical))
    (support : ∀ loop ∈ loops, ∃ line ∈ prior, AffineCut.level line.1 line.2 loop.1 = 0)
    (child : LoopCandidate work.leaves) (member : child ∈ transport.resultLoops) :
    ∃ line ∈ prior ++ lines, AffineCut.level line.1 line.2 child.1 = 0 := by
  induction transport generalizing prior with
  | nil pairs loops =>
      obtain ⟨line, lineMember, onLine⟩ := support child member
      exact ⟨line, Membership.mem_append.mpr (Or.inl lineMember), onLine⟩
  | @cons first last lines faces cut tail pairs loops pairWork fresh remaining ih =>
      have nextSupport := pairWork.val.singleResultLoops_support prior support
      obtain ⟨line, lineMember, onLine⟩ := ih (prior ++ [(first, last)]) nextSupport child member
      refine ⟨line, ?_, onLine⟩
      cases Membership.mem_append.mp lineMember with
      | inl earlier =>
          cases Membership.mem_append.mp earlier with
          | inl inPrior => exact Membership.mem_append.mpr (Or.inl inPrior)
          | inr current =>
              cases current with
              | head => exact Membership.mem_append.mpr (Or.inr (List.Mem.head _))
              | tail _ impossible => cases impossible
      | inr later => exact Membership.mem_append.mpr (Or.inr (List.Mem.tail _ later))

/-- Every retained indexed loop vertex lies on an original cut line.

The line is selected from the original ordered sequence. The loop is the
actual indexed occurrence in the retained incidence work, including endpoint
loops subsequently carried through later cuts.
-/
public theorem LineSequence.OriginalIncidenceWork.loop_on_original_line
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (loop : IndexedLoop work.leaves) (member : loop ∈ retained.indexedSeams.2) :
    ∃ line ∈ lines, AffineCut.level line.1 line.2 loop.vertex = 0 := by
  have candidateMember : loop.candidate ∈ retained.seams.val.resultLoops := by
    rw [← retained.indexedSeams_readback.2]
    exact Map.mem_map.mpr ⟨loop, member, rfl⟩
  have support := retained.seams.val.resultLoops_support [] (by intro loop member; cases member)
    loop.candidate candidateMember
  exact support

end Purelib.Geometry.Triangles.BoxRefinement
