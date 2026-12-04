module

public import Purelib.Topology.Surface.Triangulation.StarPatch
import Purelib.Topology.Surface.Word.Selection
import Purelib.Data.Fin.Check
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checked proper-arc requests on original star patches

Requests contain only original vertex indices and positions. Preparation
retains the actual original old-frontier/new-star cuts once and returns
specific failed conditions or a certificate that constructs the actual next
patch. Replaying a finite candidate list retains every result in order; a
rejected list says nothing about unrequested cuts or global contractibility.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.StarPatch

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Triangulation.Contraction
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open scoped Purelib.Topology.Surface.Triangulation.StarPatch

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

set_option genInjectivity false in
/-- A proper-arc request selects an original new vertex and four positions in the actual original word banks.

Offsets and lengths are requests awaiting bounds and incidence checks. They
are not a desired boundary, contraction, signed balance or metric observation.
-/
structure ArcRequest (vertexCount : Nat) where
  /-- Original vertex whose exhaustive star is requested. -/
  vertex : Fin vertexCount
  /-- Original old-frontier position at which the shared block starts. -/
  oldOffset : Nat
  /-- Requested number of actual shared original occurrences. -/
  sharedLength : Nat
  /-- Original new-star position at which its complement starts. -/
  newOffset : Nat
  /-- Requested number of retained original complementary occurrences. -/
  complementLength : Nat

constructive_injectivity ArcRequest

set_option genInjectivity false in
/-- Retain both computed cuts of the same original frontier and original exhaustive new star.

The complete original cut values are cached, including their retained prefix,
block, suffix and decomposition proofs. Their equations bind these caches to
the exact requested take/drop operations; later construction consumes them.
-/
structure ArcCuts (surface : Manifold gluing orders)
    (word : List (SignedGenerator owner.internalEdges.length)) (request : ArcRequest vertexCount) where
  /-- The requested original vertex has its same exhaustive closed link. -/
  closed : (orders request.vertex).closed = true
  /-- Cached contiguous cut of the same original old frontier. -/
  oldCut : Σ' shared : List (SignedGenerator owner.internalEdges.length), Selection.WordBlock shared word
  /-- This exact old cut was computed from the retained request. -/
  old_eq : oldCut = Selection.WordBlock.cut word request.oldOffset request.sharedLength
  /-- Cached complementary cut of the same original new star. -/
  newCut : Σ' complement : List (SignedGenerator owner.internalEdges.length),
    Selection.WordBlock complement (starWord surface request.vertex closed false)
  /-- This exact new cut was computed from the retained request and original closed star. -/
  new_eq : newCut = Selection.WordBlock.cut (starWord surface request.vertex closed false)
    request.newOffset request.complementLength

constructive_injectivity ArcCuts

/-- Compute each actual original cut once after the requested original closed link has been certified. -/
@[expose] def ArcCuts.build (surface : Manifold gluing orders)
    (word : List (SignedGenerator owner.internalEdges.length)) (request : ArcRequest vertexCount)
    (closed : (orders request.vertex).closed = true) : ArcCuts surface word request :=
  let oldCut := Selection.WordBlock.cut word request.oldOffset request.sharedLength
  let original := starWord surface request.vertex closed false
  let newCut := Selection.WordBlock.cut original request.newOffset request.complementLength
  ⟨closed, oldCut, rfl, newCut, rfl⟩

set_option genInjectivity false in
/-- A precise failed condition for the requested original proper-arc attachment.

Failures concern the same original request and retain every completed cut.
They do not assert that another cut, another anchor or another geometric
contraction cannot succeed.
-/
inductive ArcInvalid (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (word : List (SignedGenerator owner.internalEdges.length)) (request : ArcRequest vertexCount) where
  /-- The old requested bounded occurrence block extends past the same original frontier. -/
  | oldBound (failed : ¬ request.oldOffset + request.sharedLength ≤ word.length)
  /-- The requested new vertex already belongs to the retained original region. -/
  | repeated (member : request.vertex ∈ vertices)
  /-- The requested original link is not closed. -/
  | openLink (failed : (orders request.vertex).closed ≠ true)
  /-- The new requested complementary block extends past the same exhaustive original star. -/
  | newBound (closed : (orders request.vertex).closed = true)
      (failed : ¬ request.newOffset + request.complementLength ≤
        (starWord surface request.vertex closed false).length)
  /-- The actual retained old shared block is empty. -/
  | sharedEmpty (cuts : ArcCuts surface word request) (empty : cuts.oldCut.1 = [])
  /-- The actual retained new complementary block is empty. -/
  | complementEmpty (cuts : ArcCuts surface word request) (empty : cuts.newCut.1 = [])
  /-- The retained new-star outside pieces are not the exact reverse of the retained shared arc. -/
  | orientation (cuts : ArcCuts surface word request)
      (failed : cuts.newCut.2.after ++ cuts.newCut.2.before ≠ SignedWord.reverse cuts.oldCut.1)
  /-- Some original oriented cell contact differs from the retained requested shared arc. -/
  | cells (cuts : ArcCuts surface word request) (index : Fin owner.internalEdges.length) (reversed : Bool)
      (failed : ¬ ((inner surface ⟨index, reversed⟩ ∈ vertices ∧
        outer surface ⟨index, reversed⟩ = request.vertex) ↔
          (⟨index, reversed⟩ : SignedGenerator owner.internalEdges.length) ∈ cuts.oldCut.1))
  /-- Some original face contact lies outside the retained shared cells' actual cached face parents. -/
  | faces (cuts : ArcCuts surface word request) (face : Fin faceCount)
      (newContact : Touches (owner := owner) [request.vertex] face)
      (oldContact : Touches (owner := owner) vertices face)
      (missing : face ∉ arcFaces surface cuts.oldCut.1)

constructive_injectivity ArcInvalid

set_option genInjectivity false in
/-- A checked original proper-arc request retains both cuts and every condition needed by the actual patch constructor.

The certificate retains the original request and word, rather than replacing
them by a successful owner. Construction adopts the same cuts directly.
-/
structure PreparedArc (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (word : List (SignedGenerator owner.internalEdges.length)) (request : ArcRequest vertexCount) where
  /-- Same original retained old/new cuts. -/
  cuts : ArcCuts surface word request
  /-- The full requested old block lies in the original frontier. -/
  old_bound : request.oldOffset + request.sharedLength ≤ word.length
  /-- The full requested complement lies in the original new star. -/
  new_bound : request.newOffset + request.complementLength ≤
    (starWord surface request.vertex cuts.closed false).length
  /-- Actual original region/cell/face contact checked against those same retained cuts. -/
  contact : ArcAttachment surface vertices request.vertex cuts.oldCut.1
  /-- The retained shared arc is nonempty. -/
  shared_nonempty : cuts.oldCut.1 ≠ []
  /-- The retained new-star complement is nonempty. -/
  complement_nonempty : cuts.newCut.1 ≠ []
  /-- The new-star outside pieces are the exact reversed original shared arc. -/
  aligned : cuts.newCut.2.after ++ cuts.newCut.2.before = SignedWord.reverse cuts.oldCut.1

constructive_injectivity PreparedArc

/-- Check original cell occurrences and retain the exact first original cell/orientation at which contact differs. -/
@[expose] def checkCells (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) :
    PSum (Σ' index : Fin owner.internalEdges.length, Σ' reversed : Bool,
      ¬ ((inner surface ⟨index, reversed⟩ ∈ vertices ∧ outer surface ⟨index, reversed⟩ = vertex) ↔
        (⟨index, reversed⟩ : SignedGenerator owner.internalEdges.length) ∈ shared))
      (ArcCells surface vertices vertex shared) :=
  let predicate := fun (index : Fin owner.internalEdges.length) (reversed : Bool) =>
    (inner surface ⟨index, reversed⟩ ∈ vertices ∧ outer surface ⟨index, reversed⟩ = vertex) ↔
      (⟨index, reversed⟩ : SignedGenerator owner.internalEdges.length) ∈ shared
  match Check.check (fun index : Fin owner.internalEdges.length => predicate index false ∧ predicate index true) with
  | .invalid index failed =>
      if first : predicate index false then
        .inl ⟨index, true, fun last => failed ⟨first, last⟩⟩
      else .inl ⟨index, false, first⟩
  | .valid all => .inr (fun index reversed => by cases reversed; exact (all index).1; exact (all index).2)

/-- Check every original face and retain the first actual new/old contact outside the shared cached face parents. -/
@[expose] def checkFaces (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) :
    PSum (Σ' face : Fin faceCount, Touches (owner := owner) [vertex] face ×'
      Touches (owner := owner) vertices face ×' (face ∉ arcFaces surface shared))
      (ArcFaces surface vertices vertex shared) :=
  match Check.check (fun face : Fin faceCount => Touches (owner := owner) [vertex] face →
      Touches (owner := owner) vertices face → face ∈ arcFaces surface shared) with
  | .invalid face failed =>
      if first : Touches (owner := owner) [vertex] face then
        if last : Touches (owner := owner) vertices face then
          .inl ⟨face, first, last, fun member => failed (fun _ _ => member)⟩
        else False.elim (failed (fun _ contact => False.elim (last contact)))
      else False.elim (failed (fun contact _ => False.elim (first contact)))
  | .valid all => .inr all

/-- Check a specified finite original proper-arc request, returning precise invalidity or retained constructive success.

No cut is searched again after it is computed. Complete original cell and
face predicates are checked against those caches; the successful certificate
then supplies the original geometric patch constructor.
-/
@[expose] def prepareArc (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (word : List (SignedGenerator owner.internalEdges.length)) (request : ArcRequest vertexCount) :
    Except (ArcInvalid surface vertices word request) (PreparedArc surface vertices word request) :=
  if oldBound : request.oldOffset + request.sharedLength ≤ word.length then
    if fresh : request.vertex ∉ vertices then
      if closed : (orders request.vertex).closed = true then
        if newBound : request.newOffset + request.complementLength ≤
            (starWord surface request.vertex closed false).length then
          let cuts := ArcCuts.build surface word request closed
          if sharedNonempty : cuts.oldCut.1 ≠ [] then
            if complementNonempty : cuts.newCut.1 ≠ [] then
              if aligned : cuts.newCut.2.after ++ cuts.newCut.2.before = SignedWord.reverse cuts.oldCut.1 then
                match checkCells surface vertices request.vertex cuts.oldCut.1 with
                | .inl ⟨index, reversed, failed⟩ => .error (.cells cuts index reversed failed)
                | .inr cells =>
                    match checkFaces surface vertices request.vertex cuts.oldCut.1 with
                    | .inl ⟨face, first, last, missing⟩ => .error (.faces cuts face first last missing)
                    | .inr faces => .ok ⟨cuts, oldBound, newBound, ⟨fresh, closed, cells, faces⟩,
                        sharedNonempty, complementNonempty, aligned⟩
              else .error (.orientation cuts aligned)
            else .error (.complementEmpty cuts (by
              by_cases empty : cuts.newCut.1 = []
              · exact empty
              · exact False.elim (complementNonempty empty)))
          else .error (.sharedEmpty cuts (by
            by_cases empty : cuts.oldCut.1 = []
            · exact empty
            · exact False.elim (sharedNonempty empty)))
        else .error (.newBound closed newBound)
      else .error (.openLink closed)
    else .error (.repeated (by
      by_cases member : request.vertex ∈ vertices
      · exact member
      · exact False.elim (fresh member)))
  else .error (.oldBound oldBound)

/-- Build the actual next original patch by adopting the successful request's exact retained cuts. -/
@[expose] def PreparedArc.patch {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    {request : ArcRequest vertexCount} (prepared : PreparedArc surface vertices word request)
    (original : StarPatch surface vertices word base) :
    Σ' boundary : List (SignedGenerator owner.internalEdges.length),
      StarPatch surface (request.vertex :: vertices) boundary base :=
  attachArc original request.vertex prepared.contact prepared.cuts.oldCut.2 prepared.cuts.newCut.2
    prepared.shared_nonempty prepared.complement_nonempty prepared.aligned

/-- The actual prepared construction computes its outer boundary directly from its same retained cut caches. -/
theorem PreparedArc.patch_boundary {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    {request : ArcRequest vertexCount} (prepared : PreparedArc surface vertices word request)
    (original : StarPatch surface vertices word base) :
    (prepared.patch original).1 = prepared.cuts.oldCut.2.before ++
      (prepared.cuts.newCut.1 ++ prepared.cuts.oldCut.2.after) := rfl

/-- The actual prepared contraction derives the requested positive original vertex followed by the old region. -/
theorem PreparedArc.patch_occurrences {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    {request : ArcRequest vertexCount} (prepared : PreparedArc surface vertices word request)
    (original : StarPatch surface vertices word base) :
    (prepared.patch original).2.schedule.occurrences =
      (request.vertex :: vertices).map (fun vertex => (vertex, false)) :=
  (prepared.patch original).2.schedule_occurrences

/-- Check every retained finite request once, keeping its typed result alongside the same original request in order. -/
@[expose] def prepareArcs (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (word : List (SignedGenerator owner.internalEdges.length)) : (requests : List (ArcRequest vertexCount)) →
    List (Σ' request : ArcRequest vertexCount,
      Except (ArcInvalid surface vertices word request) (PreparedArc surface vertices word request))
  | [] => []
  | request :: remaining =>
      let checked := prepareArc surface vertices word request
      ⟨request, checked⟩ :: prepareArcs surface vertices word remaining

/-- Finite preparation retains every original candidate request in its supplied order, including failed attempts. -/
theorem prepareArcs_requests (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (word : List (SignedGenerator owner.internalEdges.length)) (requests : List (ArcRequest vertexCount)) :
    (prepareArcs surface vertices word requests).map (fun entry => entry.1) = requests := by
  induction requests with
  | nil => rfl
  | cons request remaining retained => exact congrArg (List.cons request) retained

end Purelib.Topology.Surface.Triangulation.StarPatch
