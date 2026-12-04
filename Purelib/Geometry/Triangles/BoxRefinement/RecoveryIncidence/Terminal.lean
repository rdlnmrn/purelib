module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Data.List.Membership

/-! # Indexed final recovery sides

Search the actual ordered final faces for cyclic sides with the requested
coordinates. Equal coordinates retain their face and cyclic-slot indices.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The indexed side at a face and cyclic slot, read in the original face list. -/
@[expose] def indexedCoordinates (faces : List CoordinateTriangle)
    (index : Fin faces.length × Fin 3) : Canonical × Canonical :=
  coordinateSide (faces[index.1.val]'index.1.isLt) index.2

/-- A matching indexed occurrence or a proof that all actual indices are absent. -/
abbrev IndexedCoordinateResult (faces : List CoordinateTriangle) (edge : Canonical × Canonical) :=
  {index : Fin faces.length × Fin 3 // indexedCoordinates faces index = edge} ⊕
    {_unit : Unit // ∀ index : Fin faces.length × Fin 3, indexedCoordinates faces index ≠ edge}

/-- Search faces and their three cyclic slots in order, retaining a finite absence proof. -/
def findIndexedCoordinates (edge : Canonical × Canonical) :
    (faces : List CoordinateTriangle) → IndexedCoordinateResult faces edge
  | [] => .inr ⟨(), by intro index; exact Fin.elim0 index.1⟩
  | face :: rest =>
    if first : (face.first, face.second) = edge then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, 0), first⟩
    else if second : (face.second, face.third) = edge then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, 1), second⟩
    else if third : (face.third, face.first) = edge then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, 2), third⟩
    else
      match findIndexedCoordinates edge rest with
      | .inl ⟨⟨faceIndex, slot⟩, found⟩ => .inl ⟨(faceIndex.succ, slot), found⟩
      | .inr ⟨_, absent⟩ => .inr ⟨(), by
        intro ⟨faceIndex, slot⟩
        refine Fin.cases ?_ (fun later => absent (later, slot)) faceIndex
        exact Fin.cases first (Fin.cases second (Fin.cases third (fun empty => Fin.elim0 empty))) slot⟩

/-- Each indexed coordinate reading occurs in the flattened directed-edge list. -/
theorem indexedCoordinates_mem (faces : List CoordinateTriangle)
    (index : Fin faces.length × Fin 3) : indexedCoordinates faces index ∈ faceEdges faces := by
  induction faces with
  | nil => exact Fin.elim0 index.1
  | cons face rest ih =>
    rcases index with ⟨faceIndex, slot⟩
    refine Fin.cases ?_ (fun later => ?_) faceIndex
    · apply Membership.mem_append.mpr
      apply Or.inl
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) slot
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    · exact Membership.mem_append.mpr (Or.inr (ih (later, slot)))

/-- A coordinate membership is witnessed by an actual face index and cyclic slot. -/
theorem indexedCoordinates_exists (faces : List CoordinateTriangle) (edge : Canonical × Canonical)
    (member : edge ∈ faceEdges faces) : ∃ index : Fin faces.length × Fin 3,
      indexedCoordinates faces index = edge := by
  induction faces with
  | nil => cases member
  | cons face rest ih =>
    cases Membership.mem_append.mp member with
    | inl head =>
      change edge ∈ [(face.first, face.second), (face.second, face.third), (face.third, face.first)] at head
      rcases Membership.mem_cons.mp head with first | head
      · exact ⟨(⟨0, Nat.zero_lt_succ _⟩, 0), first.symm⟩
      · rcases Membership.mem_cons.mp head with second | head
        · exact ⟨(⟨0, Nat.zero_lt_succ _⟩, 1), second.symm⟩
        · rcases Membership.mem_cons.mp head with third | impossible
          · exact ⟨(⟨0, Nat.zero_lt_succ _⟩, 2), third.symm⟩
          · exact False.elim (List.not_mem_nil impossible)
    | inr tail =>
      obtain ⟨⟨faceIndex, slot⟩, found⟩ := ih tail
      exact ⟨(faceIndex.succ, slot), found⟩

/-- Membership excludes the finite absence branch of the executable search. -/
theorem findIndexedCoordinates_found (faces : List CoordinateTriangle) (edge : Canonical × Canonical)
    (member : edge ∈ faceEdges faces) :
    ∃ found, findIndexedCoordinates edge faces = .inl found := by
  cases result : findIndexedCoordinates edge faces with
  | inl found => exact ⟨found, rfl⟩
  | inr absent =>
    obtain ⟨index, same⟩ := indexedCoordinates_exists faces edge member
    exact False.elim (absent.property index same)

/-- Select the first matching face and slot when membership excludes absence. -/
def selectIndexedCoordinates (faces : List CoordinateTriangle) (edge : Canonical × Canonical)
    (member : edge ∈ faceEdges faces) :
    {index : Fin faces.length × Fin 3 // indexedCoordinates faces index = edge} :=
  match findIndexedCoordinates edge faces with
  | .inl found => found
  | .inr absent => False.elim (by
      obtain ⟨index, same⟩ := indexedCoordinates_exists faces edge member
      exact absent.property index same)

/-- The cyclic indexed side selected by a successful coordinate search. -/
@[expose] def indexedCoordinateSide {faces : List CoordinateTriangle} {edge : Canonical × Canonical}
    (found : {index : Fin faces.length × Fin 3 // indexedCoordinates faces index = edge}) : IndexedSide faces :=
  indexedSideAt found.val.1 found.val.2

/-- The selected original side reads the searched coordinates. -/
theorem indexedCoordinateSide_coordinates {faces : List CoordinateTriangle} {edge : Canonical × Canonical}
    (found : {index : Fin faces.length × Fin 3 // indexedCoordinates faces index = edge}) :
    sourceCoordinates faces (indexedCoordinateSide found).val = edge :=
  (indexedCoordinateSide found).coordinates.trans found.property

/-- Search both orientations in the exact final faces of a retained sequence. -/
def RecoverySequence.finalCoordinateSearch {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (sequence : RecoverySequence original targets faces previous)
    (first last : Canonical) :
    IndexedCoordinateResult sequence.faces (first, last) × IndexedCoordinateResult sequence.faces (last, first) :=
  (findIndexedCoordinates (first, last) sequence.faces, findIndexedCoordinates (last, first) sequence.faces)

/-- Both searches succeed after a recovered head and any retained noncrossing tail. -/
theorem RecoverySequence.recovered_head_indexed {original : CoordinateTriangle}
    {first last : Canonical} {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (run : RecoveryIteration original first last faces previous)
    (terminal : RecoveryIteration.Terminal original first last) (same : terminal = run.terminal)
    (recovered : terminal.IsRecovered)
    (tail : RecoverySequence original targets terminal.faces terminal.refinement)
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 first last) :
    (∃ found, ((RecoverySequence.cons run terminal same recovered tail).finalCoordinateSearch
      first last).1 = .inl found) ∧
    (∃ found, ((RecoverySequence.cons run terminal same recovered tail).finalCoordinateSearch
      first last).2 = .inl found) := by
  have members := RecoverySequence.recovered_head_mem run terminal same recovered tail clear
  exact ⟨findIndexedCoordinates_found _ _ members.1, findIndexedCoordinates_found _ _ members.2⟩

/-- Select both actual final indexed occurrences of a recovered head.

The executable searches use the final faces of the retained tail, including a
later zero or exhausted outcome. The memberships only exclude search failure.
-/
def RecoverySequence.recoveredHeadIndices {original : CoordinateTriangle}
    {first last : Canonical} {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (run : RecoveryIteration original first last faces previous)
    (terminal : RecoveryIteration.Terminal original first last) (same : terminal = run.terminal)
    (recovered : terminal.IsRecovered)
    (tail : RecoverySequence original targets terminal.faces terminal.refinement)
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 first last) :
    let final := (RecoverySequence.cons run terminal same recovered tail).faces
    {index : Fin final.length × Fin 3 // indexedCoordinates final index = (first, last)} ×
    {index : Fin final.length × Fin 3 // indexedCoordinates final index = (last, first)} :=
  let members := RecoverySequence.recovered_head_mem run terminal same recovered tail clear
  (selectIndexedCoordinates tail.faces (first, last) members.1,
    selectIndexedCoordinates tail.faces (last, first) members.2)

/-- Search the exact final bank from a supplied sequence trace for two indexed sides.

A missing final bank retains the trace's finite obstruction. Each present
bank search separately retains its original success or finite absence; neither
coordinate equality nor a successful search identifies a seam partner.
-/
def RecoverySequence.BankTrace.finalOriginalSearches
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} (sequence : RecoverySequence triangle targets faces previous)
    (bank : retained.CurrentBank faces) (trace : sequence.BankTrace retained bank)
    (first second : IndexedSide sequence.faces) :
    Option (Σ output : {output : retained.CurrentBank sequence.faces //
      RecoverySequence.BankTrace.finalBank retained sequence bank trace = some output},
      output.val.OriginalResult first × output.val.OriginalResult second) :=
  match RecoverySequence.BankTrace.finalBank retained sequence bank trace with
  | none => none
  | some output => some ⟨⟨output, rfl⟩, output.findOriginalSide first, output.findOriginalSide second⟩

/-- Compare the two selected recovered-head sides with the same trace's final bank.

When the trace has a final bank, its two original-side searches retain their
independent success or finite absence. No bank is constructed on failure.
-/
def RecoverySequence.BankTrace.recoveredHeadOriginalSearches
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {targets : List (Canonical × Canonical)}
    {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous)
    (terminal : RecoveryIteration.Terminal triangle first last) (same : terminal = run.terminal)
    (recovered : terminal.IsRecovered)
    (tail : RecoverySequence triangle targets terminal.faces terminal.refinement)
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 first last)
    (bank : retained.CurrentBank work.leaves)
    (trace : (RecoverySequence.cons run terminal same recovered tail).BankTrace retained bank) :
    let sequence := RecoverySequence.cons run terminal same recovered tail
    let indices := RecoverySequence.recoveredHeadIndices run terminal same recovered tail clear
    Option (Σ output : {output : retained.CurrentBank sequence.faces //
      RecoverySequence.BankTrace.finalBank retained sequence bank trace = some output},
      output.val.OriginalResult (indexedCoordinateSide indices.1) ×
        output.val.OriginalResult (indexedCoordinateSide indices.2)) :=
  let indices := RecoverySequence.recoveredHeadIndices run terminal same recovered tail clear
  RecoverySequence.BankTrace.finalOriginalSearches retained
    (RecoverySequence.cons run terminal same recovered tail) bank trace
    (indexedCoordinateSide indices.1) (indexedCoordinateSide indices.2)

end Purelib.Geometry.Triangles.BoxRefinement
