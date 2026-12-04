module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionTiling
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Field

/-! # Original interface vertex names of projected common-mesh seam endpoints -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.PairBank

open Purelib.Data.Fin (Check casesDependent)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}
  {seams : PairBank bank ready rightMesh} {resolved : ∀ pair, (seams.get pair).Resolved}

/-- An endpoint on the original target graph has an original vertex or an original edge and clock. -/
public abbrev VertexKey (rightMesh : SectionMesh nextProposal) :=
  Sum (Fin nextProposal.vertexCount) (Fin rightMesh.owner.internalEdges.length × Rational)

namespace Piece

/-- Read an actual source endpoint in the stored positive orientation of the target edge. -/
public def endpointVertex (piece : Piece seams) (last : Bool) : Fin stage.vertexCount :=
  let source := stage.incidence.corner (.interior piece.pair piece.store.reversed)
  if last then source.next.vertex else source.vertex

/-- Read the actual projected endpoint as an original target vertex or a clock on its original edge. -/
public def endpointKey (piece : Piece seams) (last : Bool) : VertexKey rightMesh :=
  let target := rightMesh.manifold.incidence.corner (.interior piece.store.edge false)
  let clock := if last then piece.store.span.finish else piece.store.span.start
  if clock = 0 then .inl target.vertex
  else if clock = 1 then .inl target.next.vertex
  else .inr (piece.store.edge, clock)

/-- Read the exact target name using the original right corner and the actual endpoint clock. -/
public theorem endpointKey_eq (piece : Piece seams) (last : Bool) :
    piece.endpointKey last =
      let target := rightMesh.manifold.incidence.corner (.interior piece.store.edge false)
      let clock := if last then piece.store.span.finish else piece.store.span.start
      if clock = 0 then .inl target.vertex
      else if clock = 1 then .inl target.next.vertex
      else .inr (piece.store.edge, clock) :=
  (rfl)

/-- Read the exact source name using the corner at its original oriented source slot. -/
public theorem endpointVertex_eq (piece : Piece seams) (last : Bool) :
    piece.endpointVertex last =
      let source := stage.incidence.corner (.interior piece.pair piece.store.reversed)
      if last then source.next.vertex else source.vertex :=
  (rfl)

/-- Keep both actual normalized endpoint occurrences of the same original crossing piece. -/
public def endpoints (piece : Piece seams) : List (Fin stage.vertexCount × VertexKey rightMesh) :=
  [(piece.endpointVertex false, piece.endpointKey false), (piece.endpointVertex true, piece.endpointKey true)]

end Piece

namespace Projected

/-- The actual source endpoint and target name of both ends of every original crossing pair. -/
public def endpoints (projected : Projected seams resolved) : List (Fin stage.vertexCount × VertexKey rightMesh) :=
  projected.val.flatMap Piece.endpoints

/-- The two endpoint occurrences name the same original vertex exactly when they have the same target key. -/
@[expose] public def EndpointNamesAgree (projected : Projected seams resolved)
    (first last : Fin projected.endpoints.length) : Prop :=
  let firstEntry := projected.endpoints.get first
  let lastEntry := projected.endpoints.get last
  firstEntry.1 = lastEntry.1 ↔ firstEntry.2 = lastEntry.2

/-- Decide the exact source name equality and exact target key equality of two actual endpoints. -/
public instance (projected : Projected seams resolved) (first last : Fin projected.endpoints.length) :
    Decidable (projected.EndpointNamesAgree first last) := by
  unfold EndpointNamesAgree
  infer_instance

set_option genInjectivity false in
/-- An exact comparison of the source vertex names and projected target endpoint names. -/
public inductive EndpointOutcome (projected : Projected seams resolved) where
  /-- The indicated actual occurrences disagree on whether they name the same vertex. -/
  | conflicting (first last : Fin projected.endpoints.length) (failed : ¬ projected.EndpointNamesAgree first last)
  /-- All original endpoint occurrences identify the same vertices in both inventories. -/
  | coherent (all : ∀ first last, projected.EndpointNamesAgree first last)

/-- Check one row by consuming the original stored entries in their original order. -/
private def checkEndpointRow {Entry : Type} (agrees : Entry → Prop) [DecidablePred agrees] :
    (entries : List Entry) → Check (fun index : Fin entries.length => agrees (entries.get index))
  | [] => .valid (fun index => Fin.elim0 index)
  | entry :: remaining =>
    if accepted : agrees entry then
      match checkEndpointRow agrees remaining with
      | .valid later => .valid (casesDependent accepted later)
      | .invalid index failed => .invalid index.succ failed
    else .invalid 0 accepted

set_option genInjectivity false in
/-- The structural scan checks the original row and column names directly. -/
private inductive EndpointScan {Entry : Type} (agrees : Entry → Entry → Prop) (rows columns : List Entry) where
  | conflicting (first : Fin rows.length) (last : Fin columns.length)
      (failed : ¬ agrees (rows.get first) (columns.get last))
  | coherent (all : ∀ first last, agrees (rows.get first) (columns.get last))

/-- Check every pair in row-major order by walking each cached endpoint spine directly. -/
private def checkEndpointRows {Entry : Type} (agrees : Entry → Entry → Prop)
    [∀ first, DecidablePred (agrees first)] (columns : List Entry) :
    (rows : List Entry) → EndpointScan agrees rows columns
  | [] => .coherent (fun index => Fin.elim0 index)
  | row :: remaining =>
    match checkEndpointRow (agrees row) columns with
    | .invalid index failed => .conflicting 0 index failed
    | .valid accepted =>
      match checkEndpointRows agrees columns remaining with
      | .conflicting first last failed => .conflicting first.succ last failed
      | .coherent later => .coherent (casesDependent accepted later)

/-- Compare the two actual finite endpoint equivalences in their original occurrence order.

Materialize the matched endpoint names once. The two structural scans
read those same values directly and retain the bounded original pair
indices if the two name equivalences disagree.
-/
public def inspectEndpoints (projected : Projected seams resolved) : EndpointOutcome projected :=
  let entries := projected.endpoints
  let sameNames (first last : Fin stage.vertexCount × VertexKey rightMesh) :=
    first.1 = last.1 ↔ first.2 = last.2
  letI : ∀ first, DecidablePred (sameNames first) := fun _ _ => by
    unfold sameNames
    infer_instance
  match checkEndpointRows sameNames entries entries with
  | .conflicting first last failed => .conflicting first last failed
  | .coherent all => .coherent all

/-- A coherent actual endpoint scan identifies source and target names at any two original occurrences. -/
public theorem endpointNamesAgree_of_mem (projected : Projected seams resolved)
    (all : ∀ first last, projected.EndpointNamesAgree first last)
    {first last : Fin stage.vertexCount × VertexKey rightMesh}
    (firstIn : first ∈ projected.endpoints) (lastIn : last ∈ projected.endpoints) :
    first.1 = last.1 ↔ first.2 = last.2 := by
  obtain ⟨firstIndex, firstBound, firstRead⟩ := Membership.getElem_of_mem firstIn
  obtain ⟨lastIndex, lastBound, lastRead⟩ := Membership.getElem_of_mem lastIn
  have matched := all ⟨firstIndex, firstBound⟩ ⟨lastIndex, lastBound⟩
  change (projected.endpoints[firstIndex]'firstBound).1 = (projected.endpoints[lastIndex]'lastBound).1 ↔
    (projected.endpoints[firstIndex]'firstBound).2 = (projected.endpoints[lastIndex]'lastBound).2 at matched
  rw [firstRead, lastRead] at matched
  exact matched

/-- The exact source interface vertex names, in original first occurrence order. -/
public def sourceVertexNames (projected : Projected seams resolved) : List (Fin stage.vertexCount) :=
  Deduplicate.firstOccurrences (projected.endpoints.map Prod.fst)

/-- The exact target endpoint names, in original first occurrence order. -/
public def targetVertexNames (projected : Projected seams resolved) : List (VertexKey rightMesh) :=
  Deduplicate.firstOccurrences (projected.endpoints.map Prod.snd)

/-- Naming the exact two endpoints of each piece enumerates every projected name. -/
private theorem mem_vertexNames {Name : Type} [DecidableEq Name] (projected : Projected seams resolved)
    (read : Fin stage.vertexCount × VertexKey rightMesh → Name) (name : Name) :
    name ∈ Deduplicate.firstOccurrences (projected.endpoints.map read) ↔
      ∃ piece ∈ projected.val, ∃ last : Bool, read (piece.endpointVertex last, piece.endpointKey last) = name := by
  constructor
  · intro included
    have seen := (Deduplicate.mem_firstOccurrences name _).mp included
    obtain ⟨entry, occurs, exactName⟩ := Map.mem_map.mp seen
    obtain ⟨piece, retained, endpoint⟩ := Flatten.mem_flatMap.mp occurs
    unfold Piece.endpoints at endpoint
    rcases Membership.mem_cons.mp endpoint with first | last
    · exact ⟨piece, retained, false, (congrArg read first).symm.trans exactName⟩
    · exact ⟨piece, retained, true, (congrArg read (Membership.mem_singleton.mp last)).symm.trans exactName⟩
  · rintro ⟨piece, retained, last, exactName⟩
    apply (Deduplicate.mem_firstOccurrences name _).mpr
    refine Map.mem_map.mpr ⟨(piece.endpointVertex last, piece.endpointKey last), ?_, exactName⟩
    refine Flatten.mem_flatMap.mpr ⟨piece, retained, ?_⟩
    cases last
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Each distinct source vertex occurs at an actual original source seam endpoint. -/
public theorem mem_sourceVertexNames (projected : Projected seams resolved) (vertex : Fin stage.vertexCount) :
    vertex ∈ projected.sourceVertexNames ↔
      ∃ piece ∈ projected.val, ∃ last : Bool, piece.endpointVertex last = vertex :=
  projected.mem_vertexNames Prod.fst vertex

/-- Each distinct target name occurs at an actual original projected seam endpoint. -/
public theorem mem_targetVertexNames (projected : Projected seams resolved) (key : VertexKey rightMesh) :
    key ∈ projected.targetVertexNames ↔
      ∃ piece ∈ projected.val, ∃ last : Bool, piece.endpointKey last = key :=
  projected.mem_vertexNames Prod.snd key

/-- The actual source endpoint census retains each original interface vertex name once. -/
public theorem sourceVertexNames_nodup (projected : Projected seams resolved) : projected.sourceVertexNames.Nodup :=
  Deduplicate.firstOccurrences_nodup _

/-- The actual target endpoint census retains each exact name once. -/
public theorem targetVertexNames_nodup (projected : Projected seams resolved) : projected.targetVertexNames.Nodup :=
  Deduplicate.firstOccurrences_nodup _

/-- A finite list projection retains distinctness when it identifies only the same actual entries. -/
private theorem projected_nodup {Item Key : Type} (read : Item → Key) :
    ∀ entries : List Item, entries.Nodup →
      (∀ first ∈ entries, ∀ last ∈ entries, read first = read last → first = last) → (entries.map read).Nodup
  | [], _, _ => List.Pairwise.nil
  | item :: rest, unique, same => by
    have checked := List.pairwise_cons.mp unique
    apply List.pairwise_cons.mpr
    refine ⟨?_, projected_nodup read rest checked.2 (fun first included last present =>
      same first (List.Mem.tail item included) last (List.Mem.tail item present))⟩
    intro key included equal
    obtain ⟨last, present, published⟩ := Map.mem_map.mp included
    exact checked.1 last present
      (same item List.mem_cons_self last (List.Mem.tail item present) (equal.trans published.symm))

/-- Coherent endpoint names give the same number of distinct original interface vertices on both sides.

The proof deduplicates only the exact matched pairs, then uses the
checked two implications to compare their projected inventories.
-/
public theorem vertexNames_length_eq (projected : Projected seams resolved)
    (all : ∀ first last, projected.EndpointNamesAgree first last) :
    projected.sourceVertexNames.length = projected.targetVertexNames.length := by
  let entries := projected.endpoints
  let paired := Deduplicate.firstOccurrences entries
  have unique : paired.Nodup := Deduplicate.firstOccurrences_nodup entries
  have members (item : Fin stage.vertexCount × VertexKey rightMesh) : item ∈ paired ↔ item ∈ entries :=
    Deduplicate.mem_firstOccurrences item entries
  have agrees {first last : Fin stage.vertexCount × VertexKey rightMesh}
      (firstIn : first ∈ paired) (lastIn : last ∈ paired) : first.1 = last.1 ↔ first.2 = last.2 :=
    projected.endpointNamesAgree_of_mem all ((members first).mp firstIn) ((members last).mp lastIn)
  have fstUnique : (paired.map Prod.fst).Nodup := by
    apply projected_nodup _ paired unique
    intro first firstIn last lastIn same
    exact Prod.ext same ((agrees firstIn lastIn).mp same)
  have sndUnique : (paired.map Prod.snd).Nodup := by
    apply projected_nodup _ paired unique
    intro first firstIn last lastIn same
    exact Prod.ext ((agrees firstIn lastIn).mpr same) same
  have sameMembers {Key : Type} (get : Fin stage.vertexCount × VertexKey rightMesh → Key) (key : Key) :
      key ∈ paired.map get ↔ key ∈ entries.map get := by
    constructor <;> intro included
    · obtain ⟨item, occurrence, exactKey⟩ := Map.mem_map.mp included
      exact Map.mem_map.mpr ⟨item, (members item).mp occurrence, exactKey⟩
    · obtain ⟨item, occurrence, exactKey⟩ := Map.mem_map.mp included
      exact Map.mem_map.mpr ⟨item, (members item).mpr occurrence, exactKey⟩
  have fromSource : List.Perm projected.sourceVertexNames (paired.map Prod.fst) :=
    Permutation.of_nodup_mem_iff (Deduplicate.firstOccurrences_nodup _) fstUnique (fun key =>
      (Deduplicate.mem_firstOccurrences key _).trans (sameMembers Prod.fst key).symm)
  have fromTarget : List.Perm projected.targetVertexNames (paired.map Prod.snd) :=
    Permutation.of_nodup_mem_iff (Deduplicate.firstOccurrences_nodup _) sndUnique (fun key =>
      (Deduplicate.mem_firstOccurrences key _).trans (sameMembers Prod.snd key).symm)
  exact (Permutation.length_eq fromSource).trans
    ((Map.length_map _ _).trans ((Map.length_map _ _).symm.trans (Permutation.length_eq fromTarget).symm))

end Projected
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.PairBank
