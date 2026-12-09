module

public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.SewingSearch
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation

/-!
# Completing a retained partial sewing

The initial patch bank may contain patches already assembled from many
faces. Only the supplied patches are normalized, retaining their original
cut realizations and all face occurrences.
-/

public section

namespace Purelib.Topology.Surface.Sewing.SewingForest

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact sourceContacts)
open Purelib.Topology.Surface.Sewing.SewingSearch (SeamSearch)

/-- Complete an exact supplied patch bank by sewing its remaining exposed seams.

Coverage refers to the supplied original patches. Normalization starts
from those values, so previously assembled patches are consumed directly
instead of being reconstructed from their triangle leaves.
-/
def ofPatches {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount) (patches : List (SewnPatch faces))
    (coverage : List.Perm (patches.flatMap SewnPatch.faceIndices) (List.ofFn fun index : Fin faceCount => index)) :
    SewingForest faces :=
  let normalized := normalizeFuel patches.length patches (Nat.le_refl _)
  { patches := normalized.patches
    coverage := normalized.coverage.symm.trans coverage
    maximal := normalized.maximal }

/-- Append untouched triangle patches to one retained original assembled patch.

The index list contains exactly the remaining original faces, and the
coverage certificate accounts for every face once. The original patch is
passed as a value to normalization with that same triangle tail.
-/
def extend {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount) (patch : SewnPatch faces)
    (remaining : List (Fin faceCount))
    (coverage : List.Perm (patch.faceIndices ++ remaining) (List.ofFn fun index : Fin faceCount => index)) :
    SewingForest faces :=
  ofPatches faces (patch :: remaining.map (SewnPatch.triangle faces)) (by
    change List.Perm (patch.faceIndices ++
      ((remaining.map (SewnPatch.triangle faces)).flatMap SewnPatch.faceIndices)) _
    rewrite [initial_indices]
    exact coverage)

/-- Complete a retained first face block by appending the original second-block triangles.

The supplied patch already covers the complete first block exactly once.
Its cut realization enters normalization unchanged, followed by the
original second-block indices in their bounded order.
-/
def extendBlocks {vertexCount firstCount lastCount : Nat}
    (faces : Fin (firstCount + lastCount) → OrientedTriangle vertexCount) (patch : SewnPatch faces)
    (coverage : List.Perm patch.faceIndices (List.ofFn (Fin.castAdd lastCount))) : SewingForest faces :=
  extend faces patch (List.ofFn (Fin.natAdd firstCount)) (by
    have blocks := coverage.append_right (List.ofFn (Fin.natAdd firstCount))
    apply blocks.trans
    apply List.Perm.of_eq
    have split := (OfFn.Basic.ofFn_add (function := fun index : Fin (firstCount + lastCount) => index)).symm
    have left : (List.ofFn (Fin.castAdd lastCount) : List (Fin (firstCount + lastCount))) =
        List.ofFn (fun index : Fin firstCount => index.castLE (Nat.le_add_right firstCount lastCount)) :=
      OfFn.Basic.ofFn_congr (fun _ => Fin.ext rfl)
    exact (congrArg (fun values => values ++ List.ofFn (Fin.natAdd firstCount)) left).trans split)

section

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Each original contact list occurs as a contiguous block in one current patch. -/
private def RetainsContacts (original current : List (SewnPatch faces)) : Prop :=
  ∀ old ∈ original, ∃ next ∈ current, (sourceContacts old.assembly).IsInfix (sourceContacts next.assembly)

/-- An unchanged patch list retains each of its contact lists. -/
private theorem retains_refl (patches : List (SewnPatch faces)) : RetainsContacts patches patches :=
  fun patch member => ⟨patch, member, List.infix_rfl⟩

/-- Exact contiguous contact blocks persist through two extensions. -/
private theorem retains_trans {original middle current : List (SewnPatch faces)}
    (first : RetainsContacts original middle) (last : RetainsContacts middle current) :
    RetainsContacts original current := by
  intro old member
  obtain ⟨next, nextMember, firstBlock⟩ := first old member
  obtain ⟨final, finalMember, lastBlock⟩ := last next nextMember
  obtain ⟨beforeFirst, afterFirst, firstRead⟩ := firstBlock
  obtain ⟨beforeLast, afterLast, lastRead⟩ := lastBlock
  refine ⟨final, finalMember, beforeLast ++ beforeFirst, afterFirst ++ afterLast, ?_⟩
  have read := (congrArg (fun entries => beforeLast ++ entries ++ afterLast) firstRead).trans lastRead
  simpa only [Append.append_assoc, -eq_self, -iff_self] using read

/-- Retaining an untouched leading patch preserves both its own and its tail's contact blocks. -/
private theorem retains_cons (head : SewnPatch faces) {original current : List (SewnPatch faces)}
    (tail : RetainsContacts original current) : RetainsContacts (head :: original) (head :: current) := by
  intro old member
  rcases Membership.mem_cons.mp member with same | member
  · subst old
    exact ⟨head, List.mem_cons_self, List.infix_rfl⟩
  · obtain ⟨next, nextMember, block⟩ := tail old member
    exact ⟨next, List.mem_cons_of_mem _ nextMember, block⟩

/-- Joining two original patches inserts one new contact before their ordered contact blocks. -/
private theorem sew_retains (first second : SewnPatch faces) (tail : List (SewnPatch faces))
    (firstSplit : PolygonSewing.PolygonStokes.BoundarySplit first.boundary)
    (secondSplit : PolygonSewing.PolygonStokes.BoundarySplit second.boundary)
    (opposite : secondSplit.edge = firstSplit.edge.reverse) :
    RetainsContacts (first :: second :: tail) (first.sew second firstSplit secondSplit opposite :: tail) := by
  intro old member
  let joined := first.sew second firstSplit secondSplit opposite
  rcases Membership.mem_cons.mp member with same | member
  · subst old
    exact ⟨joined, List.mem_cons_self, List.infix_cons List.infix_append_left⟩
  · rcases Membership.mem_cons.mp member with same | member
    · subst old
      exact ⟨joined, List.mem_cons_self, List.infix_cons
        ⟨sourceContacts first.assembly, [], Append.append_nil _⟩⟩
    · exact ⟨old, List.mem_cons_of_mem _ member, List.infix_rfl⟩

/-- The exact partner search retains every old patch's contact block in its selected merge. -/
private theorem findMate_retains (first : SewnPatch faces) :
    ∀ (tail : List (SewnPatch faces)) (merge : ForestMerge (first :: tail)),
      findMate first tail = .found merge → RetainsContacts (first :: tail) merge.remaining
  | [], _, found => by cases found
  | second :: tail, merge, found => by
      rw [findMate] at found
      split at found
      · rename_i firstSplit secondSplit opposite splitRead
        cases found
        exact sew_retains first second tail firstSplit secondSplit opposite
      · split at found
        · cases found
        · rename_i later laterRead
          cases found
          have kept := retains_cons second (findMate_retains first tail later laterRead)
          intro old member
          rcases Membership.mem_cons.mp member with same | member
          · subst old
            exact kept first (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases Membership.mem_cons.mp member with same | member
            · subst old
              exact kept second List.mem_cons_self
            · exact kept old (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))

/-- One exact forest merge retains each original patch's whole ordered contact block. -/
private theorem findMerge_retains : ∀ (patches : List (SewnPatch faces)) (merge : ForestMerge patches),
    findMerge patches = .found merge → RetainsContacts patches merge.remaining
  | [], _, found => by cases found
  | first :: tail, merge, found => by
      rw [findMerge] at found
      split at found
      · rename_i selected selectedRead
        have kept := findMate_retains first tail selected selectedRead
        cases found
        exact kept
      · split at found
        · cases found
        · rename_i selected selectedRead
          cases found
          exact retains_cons first (findMerge_retains tail selected selectedRead)

/-- Every completed normalization retains the exact contact block of each supplied patch. -/
private theorem normalize_retains : ∀ (fuel : Nat) (original : List (SewnPatch faces))
    (bound : original.length ≤ fuel), RetainsContacts original (normalizeFuel fuel original bound).patches
  | 0, [], _ => retains_refl []
  | 0, _ :: _, bound => (Nat.not_succ_le_zero _ bound).elim
  | fuel + 1, original, bound => by
      rw [normalizeFuel]
      split
      · exact retains_refl original
      · rename_i merge found
        exact retains_trans (findMerge_retains original merge found) (normalize_retains fuel merge.remaining _)

/-- The original supplied patch's contacts occur together in the retained sole extended patch.

Each selected merge retains both complete child assemblies. Reading the old
contacts therefore preserves their order and both original corners, regardless
of the newly selected seams or the positions of other intermediate patches.
-/
theorem contacts_infix_extend (patch : SewnPatch faces) (remaining : List (Fin faceCount))
    (coverage : List.Perm (patch.faceIndices ++ remaining) (List.ofFn fun index : Fin faceCount => index))
    (closed : SewingConnected.SewingForest.SinglePolygon (extend faces patch remaining coverage)) :
    (sourceContacts patch.assembly).IsInfix (sourceContacts closed.patch.assembly) := by
  let initial := patch :: remaining.map (SewnPatch.triangle faces)
  have original := normalize_retains initial.length initial (Nat.le_refl _)
  have saved : (normalizeFuel initial.length initial (Nat.le_refl _)).patches = [closed.patch] := closed.equation
  obtain ⟨next, member, block⟩ := original patch List.mem_cons_self
  rw [saved] at member
  have same : next = closed.patch := Membership.mem_singleton.mp member
  exact same ▸ block

/-- A patch contains one of the marked original face occurrences. -/
private def ContainsMarked (marked : Fin faceCount → Prop) (patch : SewnPatch faces) : Prop :=
  ∃ face ∈ patch.faceIndices, marked face

/-- The marked faces occupy at most one patch and its marked contacts are all original.

A new seam between two different current patches cannot have two marked
sources. The existing patch assemblies account for every such contact.
-/
private structure MarkedContacts (marked : Fin faceCount → Prop)
    (original : List (SourceContact faces)) (patches : List (SewnPatch faces)) : Prop where
  separate : patches.Pairwise (fun first last => ContainsMarked marked first → ContainsMarked marked last → False)
  source : ∀ patch ∈ patches, ∀ contact ∈ sourceContacts patch.assembly,
    marked contact.left.source → marked contact.right.source → contact ∈ original

/-- Removing an unchanged leading patch preserves both marked-contact conditions in the tail. -/
private theorem marked_tail {marked : Fin faceCount → Prop} {original : List (SourceContact faces)}
    {head : SewnPatch faces} {tail : List (SewnPatch faces)}
    (prior : MarkedContacts marked original (head :: tail)) : MarkedContacts marked original tail :=
  ⟨(List.pairwise_cons.mp prior.separate).2,
    fun patch member => prior.source patch (List.mem_cons_of_mem _ member)⟩

/-- A skipped patch remains separate from the merged tail by its preserved face coverage. -/
private theorem marked_cons_merge {marked : Fin faceCount → Prop} {original : List (SourceContact faces)}
    {head : SewnPatch faces} {tail : List (SewnPatch faces)} (merge : ForestMerge tail)
    (prior : MarkedContacts marked original (head :: tail))
    (rest : MarkedContacts marked original merge.remaining) :
    MarkedContacts marked original (head :: merge.remaining) := by
  constructor
  · refine .cons ?_ rest.separate
    rintro other member headMarked ⟨face, otherFace, selected⟩
    have after := Flatten.mem_flatMap.mpr ⟨other, member, otherFace⟩
    have before := (Permutation.mem_iff merge.coverage face).mpr after
    obtain ⟨owner, ownerMember, ownerFace⟩ := Flatten.mem_flatMap.mp before
    exact (List.pairwise_cons.mp prior.separate).1 owner ownerMember headMarked ⟨face, ownerFace, selected⟩
  · intro patch member
    rcases Membership.mem_cons.mp member with same | member
    · subst patch
      exact prior.source head List.mem_cons_self
    · exact rest.source patch member

/-- Swapping the first two patches retains the marked-face separation and source membership. -/
private theorem marked_swap {marked : Fin faceCount → Prop} {original : List (SourceContact faces)}
    {first second : SewnPatch faces} {tail : List (SewnPatch faces)}
    (prior : MarkedContacts marked original (first :: second :: tail)) :
    MarkedContacts marked original (second :: first :: tail) := by
  refine ⟨?_, fun patch member => prior.source patch ((Permutation.mem_iff (.swap second first tail) patch).mpr
    member)⟩
  exact (Pairwise.pairwise_middle (R := fun left right : SewnPatch faces =>
    ContainsMarked marked left → ContainsMarked marked right → False)
    (middle := second) (left := [first]) (right := tail)
    (fun apart left right => apart right left)).mp prior.separate

/-- The retained local triangle position selects a face in that patch's original list. -/
private theorem source_mem {indices : List (Fin faceCount)} {boundary : List (Polygon.Stokes.OrientedEdge vertexCount)}
    {patch : Cut.Patch.CutPatch faces indices boundary} {edge : Polygon.Stokes.OrientedEdge patch.count}
    (owner : SewnPrimitiveBoundary.TriangleEdgeOwner patch.triangles edge) :
    (SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge owner).source ∈ indices :=
  List.getElem_mem _

/-- Sewing distinct current patches adds no contact with two marked sources. -/
private theorem marked_sew {marked : Fin faceCount → Prop} {original : List (SourceContact faces)}
    (first second : SewnPatch faces) (tail : List (SewnPatch faces))
    (firstSplit : PolygonSewing.PolygonStokes.BoundarySplit first.boundary)
    (secondSplit : PolygonSewing.PolygonStokes.BoundarySplit second.boundary)
    (opposite : secondSplit.edge = firstSplit.edge.reverse)
    (prior : MarkedContacts marked original (first :: second :: tail)) :
    MarkedContacts marked original (first.sew second firstSplit secondSplit opposite :: tail) := by
  let seam := Cut.Patch.CutPatch.Seam.build first.cut second.cut firstSplit secondSplit
  have firstApart := List.pairwise_cons.mp prior.separate
  have secondApart := List.pairwise_cons.mp firstApart.2
  constructor
  · refine .cons ?_ secondApart.2
    rintro other member ⟨face, faceMember, selected⟩ otherSelected
    change face ∈ first.faceIndices ++ second.faceIndices at faceMember
    rcases Membership.mem_append.mp faceMember with leftMember | rightMember
    · exact firstApart.1 other (List.mem_cons_of_mem _ member) ⟨face, leftMember, selected⟩ otherSelected
    · exact secondApart.1 other member ⟨face, rightMember, selected⟩ otherSelected
  · intro patch patchMember contact contactMember leftMarked rightMarked
    rcases Membership.mem_cons.mp patchMember with same | later
    · subst patch
      change contact ∈ SourceContact.ofSeam seam opposite ::
        (sourceContacts first.assembly ++ sourceContacts second.assembly) at contactMember
      rcases Membership.mem_cons.mp contactMember with same | child
      · subst contact
        let leftOwner := SewnPrimitiveBoundary.boundaryOwner first.cut
          seam.firstLift.split.edge seam.firstLift.split.edge_mem
        let rightOwner := SewnPrimitiveBoundary.boundaryOwner second.cut
          seam.secondLift.split.edge seam.secondLift.split.edge_mem
        exact (firstApart.1 second List.mem_cons_self
          ⟨_, source_mem leftOwner, leftMarked⟩ ⟨_, source_mem rightOwner, rightMarked⟩).elim
      · rcases Membership.mem_append.mp child with leftMember | rightMember
        · exact prior.source first List.mem_cons_self contact leftMember leftMarked rightMarked
        · exact prior.source second (List.mem_cons_of_mem _ List.mem_cons_self)
            contact rightMember leftMarked rightMarked
    · exact prior.source patch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
        contact contactMember leftMarked rightMarked

/-- The actual partner search retains the marked-contact conditions. -/
private theorem findMate_marked {marked : Fin faceCount → Prop} {original : List (SourceContact faces)}
    (first : SewnPatch faces) :
    ∀ (tail : List (SewnPatch faces)) (merge : ForestMerge (first :: tail)),
      findMate first tail = .found merge → MarkedContacts marked original (first :: tail) →
        MarkedContacts marked original merge.remaining
  | [], _, found, _ => by cases found
  | second :: tail, merge, found, prior => by
      rw [findMate] at found
      split at found
      · rename_i firstSplit secondSplit opposite splitRead
        cases found
        exact marked_sew first second tail firstSplit secondSplit opposite prior
      · split at found
        · cases found
        · rename_i later laterRead
          cases found
          have swapped := marked_swap prior
          exact marked_cons_merge later swapped (findMate_marked first tail later laterRead (marked_tail swapped))

/-- The exact selected merge retains the marked-contact conditions across the whole list. -/
private theorem findMerge_marked {marked : Fin faceCount → Prop} {original : List (SourceContact faces)} :
    ∀ (patches : List (SewnPatch faces)) (merge : ForestMerge patches),
      findMerge patches = .found merge → MarkedContacts marked original patches →
        MarkedContacts marked original merge.remaining
  | [], _, found, _ => by cases found
  | first :: tail, merge, found, prior => by
      rw [findMerge] at found
      split at found
      · rename_i selected selectedRead
        have retained := findMate_marked first tail selected selectedRead prior
        cases found
        exact retained
      · split at found
        · cases found
        · rename_i selected selectedRead
          cases found
          exact marked_cons_merge selected prior (findMerge_marked tail selected selectedRead (marked_tail prior))

/-- Normalization retains separation of marked faces and the exact origin of every fully marked contact. -/
private theorem normalize_marked {marked : Fin faceCount → Prop} {original : List (SourceContact faces)} :
    ∀ (fuel : Nat) (patches : List (SewnPatch faces)) (bound : patches.length ≤ fuel),
      MarkedContacts marked original patches →
        MarkedContacts marked original (normalizeFuel fuel patches bound).patches
  | 0, [], _, prior => prior
  | 0, _ :: _, bound, _ => (Nat.not_succ_le_zero _ bound).elim
  | fuel + 1, patches, bound, prior => by
      rw [normalizeFuel]
      split
      · exact prior
      · rename_i merge found
        exact normalize_marked fuel merge.remaining _ (findMerge_marked patches merge found prior)

/-- Patches without any marked faces are pairwise separated in the marked-face relation. -/
private theorem unmarked_pairwise (marked : Fin faceCount → Prop) :
    ∀ (patches : List (SewnPatch faces)),
      (∀ patch ∈ patches, ¬ContainsMarked marked patch) →
      patches.Pairwise (fun first last => ContainsMarked marked first → ContainsMarked marked last → False)
  | [], _ => .nil
  | head :: tail, clean => .cons (fun _ _ first _ => clean head List.mem_cons_self first)
      (unmarked_pairwise marked tail (fun patch member => clean patch (List.mem_cons_of_mem _ member)))

/-- A retained extension introduces no contact with both sources in the original marked face block.

Only the initial patch can contain a marked face. Each appended triangle
has no contact of its own, and every new seam joins distinct current
patches, so its two source faces cannot both be marked.
-/
theorem sourceContact_mem_extend (patch : SewnPatch faces) (remaining : List (Fin faceCount))
    (coverage : List.Perm (patch.faceIndices ++ remaining) (List.ofFn fun index : Fin faceCount => index))
    (closed : SewingConnected.SewingForest.SinglePolygon (extend faces patch remaining coverage))
    (marked : Fin faceCount → Prop) (outside : ∀ face ∈ remaining, ¬marked face)
    (contact : SourceContact faces) (member : contact ∈ sourceContacts closed.patch.assembly)
    (left : marked contact.left.source) (right : marked contact.right.source) :
    contact ∈ sourceContacts patch.assembly := by
  let tail := remaining.map (SewnPatch.triangle faces)
  let initial := patch :: tail
  have none : ∀ next ∈ tail, ¬ContainsMarked marked next := by
    intro next member
    obtain ⟨index, indexMember, same⟩ := Map.mem_map.mp member
    subst next
    rintro ⟨face, faceMember, selected⟩
    have sameFace : face = index := Membership.mem_singleton.mp faceMember
    exact outside index indexMember (sameFace ▸ selected)
  have start : MarkedContacts marked (sourceContacts patch.assembly) initial := by
    constructor
    · exact .cons (fun other member _ selected => none other member selected) (unmarked_pairwise marked tail none)
    · intro next member candidate candidateMember
      rcases Membership.mem_cons.mp member with same | later
      · subst next
        exact fun _ _ => candidateMember
      · obtain ⟨index, _, same⟩ := Map.mem_map.mp later
        subst next
        contradiction
  have saved : (normalizeFuel initial.length initial (Nat.le_refl _)).patches = [closed.patch] := closed.equation
  have result := normalize_marked initial.length initial (Nat.le_refl _) start
  rw [saved] at result
  exact result.source closed.patch List.mem_cons_self contact member left right

end

end Purelib.Topology.Surface.Sewing.SewingForest
