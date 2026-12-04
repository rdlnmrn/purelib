module

public import Purelib.Topology.Surface.Triangulation.Link
public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Append
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.QuotientFreeOmega
-- Reduce the original cyclic vertex selector at each of its three bounded positions.

/-! # Finite dual face connectivity from checked incidence -/

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Mesh.DualWalks (DualConnection DualWalk)
open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {root : Fin faceCount}

/-- The outgoing corner edge occurs in the boundary of its original face. -/
private theorem corner_edge_mem (corner : Corner owner) : corner.edge ∈ (owner.faces corner.face).boundary := by
  obtain ⟨face, position⟩ := corner
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

set_option genInjectivity false in
/-- A face walk retains the actual paired corners used by every step.

The two original corner occurrences distinguish different slots with
equal geometric endpoints. Each step is certified by the given incidence.
-/
public inductive MateWalk (checked : Incidence gluing) : Fin faceCount → Fin faceCount → Type where
  /-- The empty walk at the original face. -/
  | nil (face : Fin faceCount) : MateWalk checked face face
  /-- Cross the actual original internal cell, then follow the remaining face walk. -/
  | cons {last : Fin faceCount} (original paired : Corner owner)
      (matched : checked.mate original = some paired) (tail : MateWalk checked paired.face last) :
      MateWalk checked original.face last

namespace MateWalk

variable {checked : Incidence gluing}

/-- Concatenate two walks at their common original face. -/
public def append : {first middle last : Fin faceCount} →
    MateWalk checked first middle → MateWalk checked middle last → MateWalk checked first last
  | _, _, _, .nil _, second => second
  | _, _, _, .cons original paired matched tail, second => .cons original paired matched (tail.append second)

/-- Reverse a walk by crossing back through the same retained internal cells. -/
public def reverse : {first last : Fin faceCount} → MateWalk checked first last → MateWalk checked last first
  | _, _, .nil face => .nil face
  | _, _, .cons original paired matched tail =>
    tail.reverse.append (.cons paired original (checked.mate_twice original paired matched) (.nil original.face))

/-- Read the existing shared-edge walk from the actual mate occurrences. -/
public def dualWalk : {first last : Fin faceCount} →
    MateWalk checked first last → DualWalk owner.faces first last
  | _, _, .nil face => .nil face
  | _, _, .cons original paired matched tail => .cons original.edge (corner_edge_mem original)
    (by rw [← checked.mate_edge original paired matched]; exact corner_edge_mem paired) tail.dualWalk

/-- A walk preserves any predicate closed under the original mate steps. -/
public theorem preserves (predicate : Fin faceCount → Prop)
    (step : ∀ original paired, checked.mate original = some paired → predicate original.face → predicate paired.face) :
    {first last : Fin faceCount} → MateWalk checked first last → predicate first → predicate last
  | _, _, .nil _, initial => initial
  | _, _, .cons original paired matched tail, initial =>
    tail.preserves predicate step (step original paired matched initial)

end MateWalk

/-- A reached original face and a verified dual walk from the selected root. -/
public abbrev Reached (owner : Stokes.Triangulation vertexCount faceCount) (root : Fin faceCount) :=
  (face : Fin faceCount) × DualWalk owner.faces root face

/-- A reached original face and a witness using its actual paired corner occurrences. -/
public abbrev MateReached (checked : Incidence gluing) (root : Fin faceCount) :=
  (face : Fin faceCount) × MateWalk checked root face

/-- An actual opposite edge extends the retained walk to its original neighboring face. -/
private def extend (checked : Incidence gluing) (current : MateReached checked root) (position : Fin 3) :
    Option (MateReached checked root) :=
  let corner : Corner owner := ⟨current.1, position⟩
  match matched : checked.mate corner with
  | none => none
  | some next =>
    let final : MateWalk checked corner.face next.face := .cons corner next matched (.nil next.face)
    some ⟨next.face, current.2.append final⟩

/-- Read an original face's stored walk if the finite search reached it. -/
private def findWalk (checked : Incidence gluing) (face : Fin faceCount) :
    List (MateReached checked root) → Option (MateWalk checked root face)
  | [] => none
  | current :: remaining =>
    if same : current.1 = face then some (same ▸ current.2) else findWalk checked face remaining

set_option genInjectivity false in
/-- An original dual traversal retains actual mate walks and its exact bounded stopping state. -/
public structure MateConnectionAttempt (checked : Incidence gluing) (root : Fin faceCount) where
  /-- The retained original face visits in reverse order of discovery. -/
  reached : List (MateReached checked root)
  /-- The original queued face occurrences whose exploration remains pending. -/
  pending : List (MateReached checked root)
  /-- The unused portion of the original search allowance. -/
  remaining : Nat
  /-- The original allowance was exhausted if an occurrence still awaits exploration. -/
  exhausted : pending ≠ [] → remaining = 0

/-- Visit the original paired edges in cyclic corner order with a bounded worklist. -/
private def search (checked : Incidence gluing) : Nat → List (MateReached checked root) →
    List (MateReached checked root) → MateConnectionAttempt checked root
  | 0, pending, reached => ⟨reached, pending, 0, fun _ => rfl⟩
  | fuel + 1, [], reached => ⟨reached, [], fuel + 1, fun pending => (pending rfl).elim⟩
  | fuel + 1, current :: pending, reached =>
    if (findWalk checked current.1 reached).isSome then
      search checked fuel pending reached
    else
      let neighbors := ([0, 1, 2] : List (Fin 3)).filterMap (extend checked current)
      search checked fuel (neighbors ++ pending) (current :: reached)

/-- Run the original bounded traversal from one face and retain its actual mate occurrences. -/
public def traverseMates (checked : Incidence gluing) (root : Fin faceCount) (fuel : Nat := 3 * faceCount + 1) :
    MateConnectionAttempt checked root :=
  search checked fuel [⟨root, .nil root⟩] []

/-- The original walk lookup reports exactly the original face labels already reached. -/
private theorem findWalk_some_iff (checked : Incidence gluing) (face : Fin faceCount) :
    ∀ reached : List (MateReached checked root),
      (findWalk checked face reached).isSome = true ↔ face ∈ reached.map (fun item => item.1)
  | [] => ⟨(fun impossible => by cases impossible), (fun impossible => by cases impossible)⟩
  | current :: rest => by
    change ((if same : current.1 = face then some (same ▸ current.2)
      else findWalk checked face rest).isSome = true) ↔ face ∈ current.1 :: rest.map (fun item => item.1)
    by_cases same : current.1 = face
    · rw [dite_eq_left same]
      exact ⟨fun _ => Membership.mem_cons.mpr (Or.inl same.symm), fun _ => rfl⟩
    · rw [dite_eq_right same]
      exact ⟨fun present => Membership.mem_cons.mpr (Or.inr ((findWalk_some_iff checked face rest).mp present)),
        fun present => (Membership.mem_cons.mp present).elim
          (fun different => (same different.symm).elim) (findWalk_some_iff checked face rest).mpr⟩

/-- A list of distinct original face labels has length at most the complete original face bank. -/
private theorem reached_length_le {checked : Incidence gluing} (reached : List (MateReached checked root))
    (unique : (reached.map (fun item => item.1)).Nodup) : reached.length ≤ faceCount := by
  let original := List.ofFn (fun face : Fin faceCount => face)
  have originalUnique : original.Nodup := OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)
  have bounded := Nodup.nodup_length_le_of_mem unique originalUnique
    (fun face _ => OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩)
  change (reached.map (fun item => item.1)).length ≤ (List.ofFn (fun face : Fin faceCount => face)).length at bounded
  rw [Map.length_map, OfFn.Basic.length_ofFn] at bounded
  exact bounded

/-- Each pop spends one unit, and each fresh original face contributes at most three queued mates.

The retained queue length plus three times the original face count fits
the remaining fuel plus three times the number of distinct visits.
-/
private theorem search_drained (checked : Incidence gluing) :
    ∀ (fuel : Nat) (pending reached : List (MateReached checked root)),
      (reached.map (fun item => item.1)).Nodup →
      pending.length + 3 * faceCount ≤ fuel + 3 * reached.length →
      (search checked fuel pending reached).pending = []
  | 0, pending, reached, unique, fits => by
    have bounded := reached_length_le reached unique
    cases pending with
    | nil => rfl
    | cons current rest =>
      change rest.length + 1 + 3 * faceCount ≤ 0 + 3 * reached.length at fits
      exact False.elim (by omega0)
  | fuel + 1, [], _, _, _ => rfl
  | fuel + 1, current :: pending, reached, unique, fits => by
    let neighbors := ([0, 1, 2] : List (Fin 3)).filterMap (extend checked current)
    change pending.length + 1 + 3 * faceCount ≤ (fuel + 1) + 3 * reached.length at fits
    change (if (findWalk checked current.1 reached).isSome then search checked fuel pending reached
      else search checked fuel (neighbors ++ pending) (current :: reached)).pending = []
    split
    · exact search_drained checked fuel pending reached unique (by omega0)
    · rename_i fresh
      have distinct : ((current :: reached).map (fun item => item.1)).Nodup :=
        List.pairwise_cons.mpr ⟨fun face present same =>
          fresh ((findWalk_some_iff checked current.1 reached).mpr (by
            change current.1 = face at same
            rw [same]
            exact present)), unique⟩
      have count : neighbors.length ≤ 3 := FilterMap.length_filterMap_le (extend checked current) [0, 1, 2]
      apply search_drained checked fuel (neighbors ++ pending) (current :: reached) distinct
      rw [Append.length_append]
      change neighbors.length + pending.length + 3 * faceCount ≤ fuel + 3 * (reached.length + 1)
      omega0

/-- The actual default worklist allowance always drains every queued face occurrence. -/
public theorem traverseMates_pending_eq_nil (checked : Incidence gluing) (root : Fin faceCount) :
    (checked.traverseMates root).pending = [] := by
  change (search checked (3 * faceCount + 1) [⟨root, .nil root⟩] []).pending = []
  apply search_drained checked (3 * faceCount + 1) [⟨root, .nil root⟩] [] List.Pairwise.nil
  change 1 + 3 * faceCount ≤ (3 * faceCount + 1) + 3 * 0
  omega0

/-- Read the original labels from their retained verified visit entries. -/
private abbrev labels {checked : Incidence gluing} (visits : List (MateReached checked root)) :
    List (Fin faceCount) := visits.map (fun visit => visit.1)

/-- The actual new worklist contains the paired face at this original outgoing corner. -/
private theorem neighbor_present (checked : Incidence gluing) (current : MateReached checked root)
    (original paired : Corner owner) (selected : original.face = current.1)
    (matched : checked.mate original = some paired) :
    paired.face ∈ labels (([0, 1, 2] : List (Fin 3)).filterMap (extend checked current)) := by
  have corner : (⟨current.1, original.position⟩ : Corner owner) = original := by
    cases original
    cases selected
    rfl
  let origin : Corner owner := ⟨current.1, original.position⟩
  have readMate : checked.mate origin = some paired := by
    change checked.mate (⟨current.1, original.position⟩ : Corner owner) = some paired
    rw [corner]
    exact matched
  let next : MateReached checked root :=
    ⟨paired.face, current.2.append (.cons origin paired readMate (.nil paired.face))⟩
  have computed : extend checked current original.position = some next := by
    unfold extend
    dsimp only
    split
    · rename_i absent
      rw [corner, matched] at absent
      cases absent
    · rename_i found read
      rw [corner, matched] at read
      cases Option.some.inj read
      rfl
  have cyclic (slot : Fin 3) : slot ∈ ([0, 1, 2] : List (Fin 3)) := by
    rcases Purelib.Data.Fin.Cases.three slot with rfl | rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  exact Map.mem_map.mpr ⟨next, FilterMap.mem_filterMap.mpr ⟨original.position, cyclic _, computed⟩, rfl⟩

/-- A represented original face is already visited or still queued. -/
private abbrev Represented {checked : Incidence gluing} (pending reached : List (MateReached checked root))
    (face : Fin faceCount) : Prop :=
  face ∈ labels reached ∨ face ∈ labels pending

/-- Every actual mate of an already visited face is still represented by the search state. -/
private abbrev Frontier (checked : Incidence gluing) (pending reached : List (MateReached checked root)) : Prop :=
  ∀ original paired, checked.mate original = some paired → original.face ∈ labels reached →
    Represented pending reached paired.face

/-- Retain the initiating root and the full original mate frontier at any finite stopping state. -/
private abbrev Tracks (checked : Incidence gluing) (attempt : MateConnectionAttempt checked root) : Prop :=
  Represented attempt.pending attempt.reached root ∧ Frontier checked attempt.pending attempt.reached

/-- The exact original worklist traversal keeps the root and every processed face's actual mate frontier. -/
private theorem search_tracks (checked : Incidence gluing) :
    ∀ (fuel : Nat) (pending reached : List (MateReached checked root)),
      Represented pending reached root → Frontier checked pending reached →
      Tracks checked (search checked fuel pending reached)
  | 0, _, _, initiated, covered => ⟨initiated, covered⟩
  | _ + 1, [], _, initiated, covered => ⟨initiated, covered⟩
  | fuel + 1, current :: pending, reached, initiated, covered => by
    let neighbors := ([0, 1, 2] : List (Fin 3)).filterMap (extend checked current)
    change Tracks checked (if (findWalk checked current.1 reached).isSome then search checked fuel pending reached
      else search checked fuel (neighbors ++ pending) (current :: reached))
    split
    · rename_i found
      have seen := (findWalk_some_iff checked current.1 reached).mp found
      have retains (face : Fin faceCount) (represented : Represented (current :: pending) reached face) :
          Represented pending reached face :=
        represented.elim Or.inl fun queued =>
          (Membership.mem_cons.mp queued).elim (fun same => Or.inl (same.symm ▸ seen)) Or.inr
      exact search_tracks checked fuel pending reached (retains root initiated)
        (fun original paired matched visited => retains paired.face (covered original paired matched visited))
    · have retains (face : Fin faceCount) (represented : Represented (current :: pending) reached face) :
          Represented (neighbors ++ pending) (current :: reached) face := by
        cases represented with
        | inl visited => exact Or.inl (List.Mem.tail _ visited)
        | inr queued =>
          cases Membership.mem_cons.mp queued with
          | inl selected => exact Or.inl (Membership.mem_cons.mpr (Or.inl selected))
          | inr remaining =>
            right
            change face ∈ (neighbors ++ pending).map _
            rw [Map.map_append]
            exact Membership.mem_append.mpr (Or.inr remaining)
      apply search_tracks checked fuel (neighbors ++ pending) (current :: reached) (retains root initiated)
      intro original paired matched visited
      cases Membership.mem_cons.mp visited with
      | inl selected =>
        right
        change paired.face ∈ (neighbors ++ pending).map _
        rw [Map.map_append]
        exact Membership.mem_append.mpr (Or.inl (neighbor_present checked current original paired selected matched))
      | inr previous => exact retains paired.face (covered original paired matched previous)

/-- The original singleton worklist starts with its supplied root and no visited faces. -/
private theorem traverse_tracks (checked : Incidence gluing) (root : Fin faceCount) (fuel : Nat) :
    Tracks checked (checked.traverseMates root fuel) :=
  search_tracks checked fuel [⟨root, .nil root⟩] [] (Or.inr (.head _))
    (fun _ _ _ impossible => by cases impossible)

/-- Read the original face indices visited by this exact retained traversal. -/
public def MateConnectionAttempt.reachedFaces {checked : Incidence gluing}
    (attempt : MateConnectionAttempt checked root) : List (Fin faceCount) :=
  attempt.reached.map (fun visit => visit.1)

/-- The visited face bank reads the actual retained visits in their original order. -/
public theorem MateConnectionAttempt.reachedFaces_eq {checked : Incidence gluing}
    (attempt : MateConnectionAttempt checked root) :
    attempt.reachedFaces = attempt.reached.map (fun visit => visit.1) := (rfl)

/-- The default actual traversal visits its initiating original root. -/
public theorem traverseMates_root_mem (checked : Incidence gluing) (root : Fin faceCount) :
    root ∈ (checked.traverseMates root).reachedFaces := by
  have retained := (traverse_tracks checked root (3 * faceCount + 1)).1
  change root ∈ labels (checked.traverseMates root).reached ∨
    root ∈ labels (checked.traverseMates root).pending at retained
  rw [checked.traverseMates_pending_eq_nil root] at retained
  exact retained.elim (fun seen => seen) (fun impossible => by cases impossible)

/-- Every actual mate of a face reached by the default traversal is also reached. -/
public theorem traverseMates_mate_closed (checked : Incidence gluing) (root : Fin faceCount)
    (original paired : Corner owner) (matched : checked.mate original = some paired)
    (reached : original.face ∈ (checked.traverseMates root).reachedFaces) :
    paired.face ∈ (checked.traverseMates root).reachedFaces := by
  have retained := (traverse_tracks checked root (3 * faceCount + 1)).2 original paired matched reached
  change paired.face ∈ labels (checked.traverseMates root).reached ∨
    paired.face ∈ labels (checked.traverseMates root).pending at retained
  rw [checked.traverseMates_pending_eq_nil root] at retained
  exact retained.elim (fun seen => seen) (fun impossible => by cases impossible)

/-- Every original face joined to the root by an actual mate walk is visited by the default traversal. -/
public theorem traverseMates_reaches (checked : Incidence gluing) (root face : Fin faceCount)
    (walk : MateWalk checked root face) : face ∈ (checked.traverseMates root).reachedFaces :=
  walk.preserves (fun visit => visit ∈ (checked.traverseMates root).reachedFaces)
    (checked.traverseMates_mate_closed root) (checked.traverseMates_root_mem root)

/-- The visited original faces are exactly those joined to the root by an actual mate walk. -/
public theorem traverseMates_reached_iff (checked : Incidence gluing) (root face : Fin faceCount) :
    face ∈ (checked.traverseMates root).reachedFaces ↔ Nonempty (MateWalk checked root face) := by
  constructor
  · intro reached
    change face ∈ labels (checked.traverseMates root).reached at reached
    obtain ⟨visit, _, same⟩ := Map.mem_map.mp reached
    exact ⟨same ▸ visit.2⟩
  · intro connected
    obtain ⟨walk⟩ := connected
    exact checked.traverseMates_reaches root face walk

set_option genInjectivity false in
/-- The admitted root walks, unresolved worklist, and remaining fuel of a finite dual search. -/
public structure ConnectionAttempt (owner : Stokes.Triangulation vertexCount faceCount) (root : Fin faceCount) where
  /-- An admitted root walk for each original face reached by the search. -/
  walked : DependentVector fun face => Option (DualWalk owner.faces root face)
  /-- Original faces awaiting exploration, with their already certified root walks. -/
  pending : List (Reached owner root)
  /-- The unused portion of the search allowance. -/
  remaining : Nat

/-- Read the original shared-edge certificate from the same retained traversal. -/
private def ConnectionAttempt.ofMates (checked : Incidence gluing) (attempt : MateConnectionAttempt checked root) :
    ConnectionAttempt owner root :=
  ⟨DependentVector.ofFn (fun face => (findWalk checked face attempt.reached).map MateWalk.dualWalk),
    attempt.pending.map (fun next => ⟨next.1, next.2.dualWalk⟩), attempt.remaining⟩

set_option genInjectivity false in
/-- A finite search stops with either an original root-to-face bank or an unreached original face. -/
public inductive ConnectionOutcome (owner : Stokes.Triangulation vertexCount faceCount) (root : Fin faceCount) where
  /-- Every original face has an admitted dual walk from the requested root. -/
  | connected (connection : DualConnection owner.faces) (root_eq : connection.root = root)
  /-- A particular original face has no stored walk in this finite attempt. -/
  | unresolved (attempt : ConnectionAttempt owner root) (face : Fin faceCount)
      (missing : ¬ (attempt.walked.get face).isSome = true)

/-- Enumerate all original faces without a root walk in this exact finite attempt. -/
public def ConnectionAttempt.unreached (attempt : ConnectionAttempt owner root) : List (Fin faceCount) :=
  (List.ofFn fun face : Fin faceCount => face).filter fun face => !(attempt.walked.get face).isSome

/-- Find a checked root-to-face walk for each original face along its actual paired edge slots.

Each visited face contributes at most three worklist entries. The default
allowance covers the root plus that many entries for each original face.
An unresolved result retains all computed walks and the pending worklist.
-/
public def prepareConnection (checked : Incidence gluing) (root : Fin faceCount)
    (fuel : Nat := 3 * faceCount + 1) : ConnectionOutcome owner root :=
  let attempt := ConnectionAttempt.ofMates checked (traverseMates checked root fuel)
  match Check.check (fun face => (attempt.walked.get face).isSome = true) with
  | .invalid face missing => .unresolved attempt face missing
  | .valid reached => .connected ⟨root, fun face => (attempt.walked.get face).get (reached face)⟩ rfl

end Purelib.Topology.Surface.Triangulation.Incidence
