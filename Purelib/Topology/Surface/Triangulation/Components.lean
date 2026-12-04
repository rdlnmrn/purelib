module

public import Purelib.Topology.Surface.Triangulation.DualConnection
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Data.List.Membership
import Purelib.Data.Fin.Check
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup

/-! # Components of the original paired-edge surface triangulation -/

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.List.Filter (mem_filter)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing}

/-- The selected original root and the actual mate walk to a given original face. -/
public abbrev RootWalk (checked : Incidence gluing) (face : Fin faceCount) :=
  (root : Fin faceCount) × MateWalk checked root face

set_option genInjectivity false in
/-- An exhaustive assignment of original faces to exactly their paired-edge components.

Every face has a retained walk from its root, and every original paired
corner stays in one root group. These conditions characterize membership
by a finite walk through the actual gluing.
-/
public structure ComponentPartition (checked : Incidence gluing) where
  /-- Exactly one selected root and original walk at every original face index. -/
  assignments : DependentVector (RootWalk checked)
  /-- Crossing an actual paired edge preserves the assigned root. -/
  closed : ∀ original paired, checked.mate original = some paired →
    (assignments.get original.face).1 = (assignments.get paired.face).1

/-- Read the same actual paired edges along the retained corner path. -/
private def pathMateWalk (checked : Incidence gluing) :
    {first last : Corner owner} → Path checked first last → MateWalk checked first.face last.face
  | _, _, .nil corner => .nil corner.face
  | first, last, .cons (next := next) crossing tail => by
    let paired := checked.corner (.interior crossing.cell (!crossing.reversed))
    have matched := checked.mate_of_internal first crossing.cell crossing.reversed crossing.slot_eq
    have target : paired.next = next := crossing.target_eq
    have nextFace := congrArg (fun corner : Corner owner => corner.face) target
    change paired.face = next.face at nextFace
    let rest : MateWalk checked paired.face last.face := nextFace.symm ▸ pathMateWalk checked tail
    exact .cons first paired matched rest

/-- Read the checked path from the first link corner to any incident occurrence. -/
private def pathInLink {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (corner : Corner owner) (atVertex : corner.vertex = vertex) :
    Path checked link.first corner := by
  if final : corner = link.last then
    exact link.path.cast rfl final.symm
  else
    have member := link.member_of_vertex corner atVertex
    have word := link.path.sources_targets
    rw [link.path_targets, ← link.corners_eq_first_cons_tail] at word
    have listed : corner ∈ link.path.sources ++ [link.last] := word ▸ member
    have starts : corner ∈ link.path.sources :=
      (Membership.mem_append.mp listed).resolve_right
        (fun lone => final (Membership.mem_singleton.mp lone))
    exact (link.path.cutAtSource corner starts).before

namespace ComponentPartition

variable (partition : ComponentPartition checked)

/-- Read the component's root for a selected original face. -/
public def root (face : Fin faceCount) : Fin faceCount := (partition.assignments.get face).1

/-- Read the retained actual root-to-face walk at its original face index. -/
public def walk (face : Fin faceCount) : MateWalk checked (partition.root face) face :=
  (partition.assignments.get face).2

/-- Every actual opposite corner stays in the same original face component. -/
public theorem root_eq_of_mate (original paired : Corner owner) (matched : checked.mate original = some paired) :
    partition.root original.face = partition.root paired.face :=
  partition.closed original paired matched

/-- Original faces incident to the same retained vertex have the same component root.

The checked vertex order gives paths from its first original corner to
both incident occurrences. Each path uses the actual paired edge cells.
-/
public theorem root_eq_of_vertex
    {orders : VectorData (LinkOrder owner) vertexCount} (surface : Manifold gluing orders)
    (first last : Corner owner) (same : first.vertex = last.vertex) :
    partition.root first.face = partition.root last.face := by
  let link := surface.links first.vertex
  let outgoing := pathMateWalk surface.incidence (pathInLink link first rfl)
  let incoming := pathMateWalk surface.incidence (pathInLink link last same.symm)
  let walk : MateWalk checked first.face last.face := outgoing.reverse.append incoming
  exact walk.preserves (fun face => partition.root first.face = partition.root face)
    (fun source target matched previous => previous.trans (partition.root_eq_of_mate source target matched)) rfl

/-- Any original mate walk preserves the root of its starting face. -/
public theorem root_eq_of_walk {first last : Fin faceCount} (walk : MateWalk checked first last) :
    partition.root first = partition.root last :=
  walk.preserves (fun face => partition.root first = partition.root face)
    (fun original paired matched previous => previous.trans (partition.root_eq_of_mate original paired matched)) rfl

/-- The selected component root itself reads back to that same root. -/
public theorem root_root (face : Fin faceCount) : partition.root (partition.root face) = partition.root face :=
  partition.root_eq_of_walk (partition.walk face)

/-- Two faces with the same root are joined by the two retained root walks. -/
public def connect (first last : Fin faceCount) (same : partition.root first = partition.root last) :
    MateWalk checked first last :=
  (partition.walk first).reverse.append (same.symm ▸ partition.walk last)

/-- Root equality is equivalent to actual mate-walk connectivity. -/
public theorem root_eq_iff_walk (first last : Fin faceCount) :
    partition.root first = partition.root last ↔ Nonempty (MateWalk checked first last) :=
  ⟨fun same => ⟨partition.connect first last same⟩, fun ⟨walk⟩ => partition.root_eq_of_walk walk⟩

/-- Enumerate the distinct original root face indices in original index order. -/
public def roots : List (Fin faceCount) :=
  (List.ofFn fun face : Fin faceCount => face).filter fun face => decide (partition.root face = face)

/-- The root list contains exactly the original representatives of the assigned groups. -/
public theorem mem_roots (face : Fin faceCount) : face ∈ partition.roots ↔ partition.root face = face := by
  change face ∈ (List.ofFn fun f : Fin faceCount => f).filter _ ↔ _
  exact ⟨fun member => of_decide_eq_true (mem_filter.mp member).2,
    fun fixed => mem_filter.mpr ⟨mem_ofFn.mpr ⟨face, rfl⟩, decide_eq_true fixed⟩⟩

/-- Every assigned face has its component representative in the distinct original root list. -/
public theorem assigned_root_mem (face : Fin faceCount) : partition.root face ∈ partition.roots :=
  (partition.mem_roots _).mpr (partition.root_root face)

/-- Each distinct component representative occurs only once in the ordered root list. -/
public theorem roots_nodup : partition.roots.Nodup := by
  unfold roots
  exact Purelib.Data.List.Nodup.filter _
    (Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

end ComponentPartition

/-- The actual candidate assignment at each original face index before checking coverage. -/
public abbrev PartialComponents (checked : Incidence gluing) :=
  DependentVector fun face => Option (RootWalk checked face)

set_option genInjectivity false in
/-- The checked original component partition or the exact stopping condition of its finite construction. -/
public inductive ComponentOutcome (checked : Incidence gluing) where
  /-- One search used its allowance with the displayed original mate walks still pending. -/
  | exhausted (candidate : PartialComponents checked) (root : Fin faceCount) (allowance : Nat)
      (attempt : MateConnectionAttempt checked root) (pending : attempt.pending ≠ [])
  /-- The displayed original face has no assigned root in the actual candidate construction. -/
  | uncovered (candidate : PartialComponents checked) (face : Fin faceCount)
      (missing : ¬ (candidate.get face).isSome = true)
  /-- The actual mate crosses two different submitted root assignments. -/
  | openMate (assignments : DependentVector (RootWalk checked)) (original paired : Corner owner)
      (matched : checked.mate original = some paired)
      (different : (assignments.get original.face).1 ≠ (assignments.get paired.face).1)
  /-- The original faces are exactly covered by checked mate-closed components. -/
  | certified (partition : ComponentPartition checked)

/-- The closure condition of one original corner under the supplied root lookup. -/
private def mateClosed (checked : Incidence gluing) (roots : Fin faceCount → Fin faceCount)
    (original : Corner owner) : Prop :=
  match checked.mate original with
  | none => True
  | some paired => roots original.face = roots paired.face

/-- Test the original mate's two roots, accepting an original boundary slot without a mate. -/
private instance mateClosedDecidable (checked : Incidence gluing) (roots : Fin faceCount → Fin faceCount)
    (original : Corner owner) : Decidable (mateClosed checked roots original) := by
  unfold mateClosed
  split
  · exact isTrue True.intro
  · infer_instance

/-- Verify total root coverage and close every submitted group under actual original mates. -/
public def checkComponents (checked : Incidence gluing) (candidate : PartialComponents checked) :
    ComponentOutcome checked :=
  match Check.check (fun face => (candidate.get face).isSome = true) with
  | .invalid face missing => .uncovered candidate face missing
  | .valid covered =>
    let assignments := DependentVector.ofFn fun face => (candidate.get face).get (covered face)
    let roots := fun face => (assignments.get face).1
    match Check.check (fun index => mateClosed checked roots (Corner.ofCode owner index)) with
    | .invalid index openEdge =>
      let original := Corner.ofCode owner index
      match matched : checked.mate original with
      | none => False.elim (openEdge (by change mateClosed checked roots original; rw [mateClosed, matched]; trivial))
      | some paired =>
        .openMate assignments original paired matched (fun same => openEdge (by
          change mateClosed checked roots original
          rw [mateClosed, matched]
          exact same))
    | .valid closed => .certified ⟨assignments, fun original paired matched => by
        have retained := closed original.code
        rw [Corner.ofCode_code, mateClosed, matched] at retained
        exact retained⟩

/-- One original face and the retained root walk indexed by that face. -/
private abbrev Assigned (checked : Incidence gluing) := (face : Fin faceCount) × RootWalk checked face

/-- Look up the original root walk stored for a face in the candidate assignment. -/
private def assignment (checked : Incidence gluing) (face : Fin faceCount) :
    List (Assigned checked) → Option (RootWalk checked face)
  | [] => none
  | next :: rest =>
    if same : next.1 = face then some (same ▸ next.2) else assignment checked face rest

/-- Retain newly reached faces without replacing an earlier original root assignment. -/
private def assignReached (checked : Incidence gluing) (root : Fin faceCount)
    (reached : List (MateReached checked root)) (assigned : List (Assigned checked)) : List (Assigned checked) :=
  reached.foldl (fun retained current =>
    if (assignment checked current.1 retained).isSome then retained
    else ⟨current.1, root, current.2⟩ :: retained) assigned

/-- Materialize the computed assignments for the original face checker. -/
private def pack (checked : Incidence gluing) (assigned : List (Assigned checked)) : PartialComponents checked :=
  DependentVector.ofFn fun face => assignment checked face assigned

/-- Visit each original face once as a root candidate and traverse only when it remains unassigned. -/
private def discover (checked : Incidence gluing) (fuel : Nat) :
    List (Fin faceCount) → List (Assigned checked) → ComponentOutcome checked
  | [], assigned => checkComponents checked (pack checked assigned)
  | root :: rest, assigned =>
    if (assignment checked root assigned).isSome then
      discover checked fuel rest assigned
    else
      let attempt := checked.traverseMates root fuel
      let next := assignReached checked root attempt.reached assigned
      match pending : attempt.pending with
      | [] => discover checked fuel rest next
      | first :: remaining => .exhausted (pack checked next) root fuel attempt (fun empty => by
          have impossible : first :: remaining = [] := pending.symm.trans empty
          cases impossible)

/-- Construct the original component partition with a bounded traversal per first uncovered face.

The supplied allowance is per component root. The completed assignment
is kept only with full face coverage and closure under every actual mate.
A stopped traversal keeps its reached and pending original walks.
-/
public def prepareComponents (checked : Incidence gluing) (fuel : Nat := 3 * faceCount + 1) :
    ComponentOutcome checked :=
  discover checked fuel (List.ofFn fun face : Fin faceCount => face) []

namespace ComponentOutcome

/-- A successful component outcome retains a partition of the original incidence. -/
public def Accepted : ComponentOutcome checked → Prop
  | .certified _ => True
  | _ => False

/-- Read the same original component partition from a certified outcome. -/
public def value : (outcome : ComponentOutcome checked) → outcome.Accepted → ComponentPartition checked
  | .certified partition, _ => partition
  | .exhausted .., impossible => False.elim impossible
  | .uncovered .., impossible => False.elim impossible
  | .openMate .., impossible => False.elim impossible

/-- The accepted outcome is exactly certification of its retained partition. -/
public theorem eq_certified : (outcome : ComponentOutcome checked) → (accepted : outcome.Accepted) →
    outcome = .certified (outcome.value accepted)
  | .certified _, _ => rfl
  | .exhausted .., impossible => False.elim impossible
  | .uncovered .., impossible => False.elim impossible
  | .openMate .., impossible => False.elim impossible

end ComponentOutcome

/-- An assigned face reads the actual stored root, while an uncovered face has no label. -/
private def rootAt (checked : Incidence gluing) (assigned : List (Assigned checked)) (face : Fin faceCount) :
    Option (Fin faceCount) :=
  (assignment checked face assigned).map (fun row => row.1)

/-- The root label is present exactly when the original walk is present. -/
private theorem rootAt_isSome (checked : Incidence gluing) (assigned : List (Assigned checked)) (face : Fin faceCount) :
    (rootAt checked assigned face).isSome = (assignment checked face assigned).isSome := by
  unfold rootAt
  cases assignment checked face assigned <;> rfl

/-- One insertion changes only the selected face and retains any earlier assignment there. -/
private theorem rootAt_assignVisit (checked : Incidence gluing) (root : Fin faceCount)
    (visit : MateReached checked root) (assigned : List (Assigned checked)) (face : Fin faceCount) :
    rootAt checked (if (assignment checked visit.1 assigned).isSome then assigned
      else ⟨visit.1, root, visit.2⟩ :: assigned) face =
      if face = visit.1 then (rootAt checked assigned face).orElse (fun _ => some root)
      else rootAt checked assigned face := by
  by_cases same : face = visit.1
  · subst face
    unfold rootAt
    rw [ite_eq_left rfl]
    cases current : assignment checked visit.1 assigned with
    | none =>
      change ((if equal : visit.1 = visit.1 then some (equal ▸ (⟨root, visit.2⟩ : RootWalk checked visit.1))
        else assignment checked visit.1 assigned).map (fun row => row.1)) = _
      rw [dite_eq_left rfl]
      rfl
    | some row =>
      change (assignment checked visit.1 assigned).map (fun row => row.1) = _
      rw [current]
      rfl
  · rw [ite_eq_right same]
    split
    · rfl
    · unfold rootAt
      change ((if equal : visit.1 = face then some (equal ▸ (⟨root, visit.2⟩ : RootWalk checked visit.1))
        else assignment checked face assigned).map (fun row => row.1)) = _
      rw [dite_eq_right (fun equal => same equal.symm)]

/-- Compare original face labels using their finite equality and the existing lawful membership scan. -/
local instance (priority := 1002) decidableFaceMem (face : Fin faceCount) (labels : List (Fin faceCount)) :
    Decidable (face ∈ labels) := by
  let : DecidableEq (Fin faceCount) := instDecidableEqFin faceCount
  let : BEq (Fin faceCount) := instBEqOfDecidableEq
  let : LawfulBEq (Fin faceCount) :=
    { eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _ }
  exact Membership.decidableMem face labels

/-- The actual insertion fold retains previous labels and otherwise adds the reached root. -/
private theorem rootAt_assignReached (checked : Incidence gluing) (root : Fin faceCount) :
    ∀ (reached : List (MateReached checked root)) (assigned : List (Assigned checked)) (face : Fin faceCount),
      rootAt checked (assignReached checked root reached assigned) face =
        (rootAt checked assigned face).orElse (fun _ =>
          if face ∈ reached.map (fun visit => visit.1) then some root else none)
  | [], assigned, face => by
    change rootAt checked assigned face = (rootAt checked assigned face).orElse
      (fun _ => if face ∈ ([] : List (Fin faceCount)) then some root else none)
    rw [ite_eq_right (fun impossible => by cases impossible)]
    cases rootAt checked assigned face <;> rfl
  | visit :: remaining, assigned, face => by
    let next := if (assignment checked visit.1 assigned).isSome then assigned else ⟨visit.1, root, visit.2⟩ :: assigned
    change rootAt checked (assignReached checked root remaining next) face =
      (rootAt checked assigned face).orElse
        (fun _ => if face ∈ visit.1 :: remaining.map (fun row => row.1) then some root else none)
    rw [rootAt_assignReached checked root remaining next]
    change (rootAt checked (if (assignment checked visit.1 assigned).isSome then assigned
      else ⟨visit.1, root, visit.2⟩ :: assigned) face).orElse _ = _
    rw [rootAt_assignVisit]
    by_cases same : face = visit.1
    · rw [ite_eq_left same, ite_eq_left (Membership.mem_cons.mpr (Or.inl same))]
      cases rootAt checked assigned face <;> rfl
    · rw [ite_eq_right same]
      by_cases tail : face ∈ remaining.map (fun row => row.1)
      · rw [ite_eq_left tail, ite_eq_left (Membership.mem_cons.mpr (Or.inr tail))]
      · have missing : ¬ face ∈ visit.1 :: remaining.map (fun row => row.1) :=
          fun found => (Membership.mem_cons.mp found).elim same tail
        rw [ite_eq_right tail, ite_eq_right missing]

/-- A partial assignment stays constant across each actual original mate, including missing labels. -/
private abbrev ClosedAssignment (checked : Incidence gluing) (assigned : List (Assigned checked)) : Prop :=
  ∀ first last, checked.mate first = some last →
    rootAt checked assigned first.face = rootAt checked assigned last.face

/-- A default traversal from an uncovered root reaches no previously assigned face. -/
private theorem fresh_traversal (checked : Incidence gluing) (assigned : List (Assigned checked))
    (closed : ClosedAssignment checked assigned) (root : Fin faceCount) (fresh : rootAt checked assigned root = none)
    (face : Fin faceCount) (reached : face ∈ (checked.traverseMates root).reachedFaces) :
    rootAt checked assigned face = none := by
  obtain ⟨walk⟩ := (checked.traverseMates_reached_iff root face).mp reached
  exact walk.preserves (fun atFace => rootAt checked assigned atFace = none)
    (fun first last matched vacant => (closed first last matched).symm.trans vacant) fresh

/-- Read exactly the root chosen by the insertion fold for a complete traversal from an uncovered face. -/
private theorem rootAt_assignTraversal (checked : Incidence gluing) (assigned : List (Assigned checked))
    (closed : ClosedAssignment checked assigned) (root : Fin faceCount) (fresh : rootAt checked assigned root = none)
    (face : Fin faceCount) :
    rootAt checked (assignReached checked root (checked.traverseMates root).reached assigned) face =
      if face ∈ (checked.traverseMates root).reachedFaces then some root else rootAt checked assigned face := by
  rw [rootAt_assignReached, ← (checked.traverseMates root).reachedFaces_eq]
  by_cases reached : face ∈ (checked.traverseMates root).reachedFaces
  · rw [ite_eq_left reached, ite_eq_left reached, fresh_traversal checked assigned closed root fresh face reached]
    rfl
  · rw [ite_eq_right reached, ite_eq_right reached]
    cases rootAt checked assigned face <;> rfl

/-- Adding the completed traversal of an uncovered root preserves actual mate-closure. -/
private theorem closed_assignTraversal (checked : Incidence gluing) (assigned : List (Assigned checked))
    (closed : ClosedAssignment checked assigned) (root : Fin faceCount) (fresh : rootAt checked assigned root = none) :
    ClosedAssignment checked (assignReached checked root (checked.traverseMates root).reached assigned) := by
  intro first last matched
  rw [rootAt_assignTraversal checked assigned closed root fresh,
    rootAt_assignTraversal checked assigned closed root fresh]
  by_cases reached : first.face ∈ (checked.traverseMates root).reachedFaces
  · rw [ite_eq_left reached, ite_eq_left (checked.traverseMates_mate_closed root first last matched reached)]
  · have missing : ¬ last.face ∈ (checked.traverseMates root).reachedFaces := fun found =>
      reached (checked.traverseMates_mate_closed root last first (checked.mate_twice first last matched) found)
    rw [ite_eq_right reached, ite_eq_right missing]
    exact closed first last matched

/-- The original checker certifies a total candidate whose assigned root labels are closed under actual mates. -/
private theorem checkComponents_accepted (checked : Incidence gluing) (candidate : PartialComponents checked)
    (covered : ∀ face, (candidate.get face).isSome = true)
    (closed : ∀ first last, checked.mate first = some last →
      (candidate.get first.face).map (fun row => row.1) = (candidate.get last.face).map (fun row => row.1)) :
    (checkComponents checked candidate).Accepted := by
  unfold checkComponents
  split
  · rename_i face missing _retained
    exact (missing (covered face)).elim
  · rename_i checkedCoverage _retained
    dsimp only
    split
    · rename_i code openEdge _retained
      refine (openEdge ?_).elim
      let original := Corner.ofCode owner code
      let assignments := DependentVector.ofFn fun face => (candidate.get face).get (checkedCoverage face)
      let roots := fun face => (assignments.get face).1
      change mateClosed checked roots original
      have read (face : Fin faceCount) : some (roots face) = (candidate.get face).map (fun row => row.1) := by
        change some ((assignments.get face).1) = _
        unfold assignments
        rw [DependentVector.ofFn_get]
        have readOption : (entry : Option (RootWalk checked face)) → (present : entry.isSome = true) →
            some (entry.get present).1 = entry.map (fun row => row.1)
          | none, impossible => by cases impossible
          | some _, _ => rfl
        exact readOption (candidate.get face) (checkedCoverage face)
      unfold mateClosed
      split
      · exact True.intro
      · rename_i paired matched
        exact Option.some.inj ((read original.face).trans ((closed original paired matched).trans
          (read paired.face).symm))
    · exact True.intro

/-- Default discovery preserves the original root labels of all completed components.

All other faces are either still on the original root schedule or are
covered by a completed traversal. The actual final checker therefore
accepts the complete assignment.
-/
private theorem discover_accepted (checked : Incidence gluing) :
    ∀ (scheduled : List (Fin faceCount)) (assigned : List (Assigned checked)),
      ClosedAssignment checked assigned →
      (∀ face, (rootAt checked assigned face).isSome = true ∨ face ∈ scheduled) →
      (discover checked (3 * faceCount + 1) scheduled assigned).Accepted
  | [], assigned, closed, covered => by
    change (checkComponents checked (pack checked assigned)).Accepted
    apply checkComponents_accepted checked (pack checked assigned)
    · intro face
      rw [pack, DependentVector.ofFn_get, ← rootAt_isSome]
      exact (covered face).elim (fun present => present) (fun impossible => by cases impossible)
    · intro first last matched
      rw [pack, DependentVector.ofFn_get, DependentVector.ofFn_get]
      exact closed first last matched
  | root :: remaining, assigned, closed, covered => by
    rw [discover]
    split
    · rename_i already
      apply discover_accepted checked remaining assigned closed
      intro face
      cases covered face with
      | inl earlier => exact Or.inl earlier
      | inr later =>
        cases Membership.mem_cons.mp later with
        | inl same =>
          rw [same, rootAt_isSome]
          exact Or.inl already
        | inr found => exact Or.inr found
    · rename_i unassigned
      have fresh : rootAt checked assigned root = none := by
        unfold rootAt
        cases found : assignment checked root assigned with
        | none => rfl
        | some row => exact (unassigned (by rw [found]; rfl)).elim
      dsimp only
      split
      · apply discover_accepted checked remaining
          (assignReached checked root (checked.traverseMates root).reached assigned)
          (closed_assignTraversal checked assigned closed root fresh)
        intro face
        rw [rootAt_assignTraversal checked assigned closed root fresh]
        by_cases reached : face ∈ (checked.traverseMates root).reachedFaces
        · rw [ite_eq_left reached]
          exact Or.inl rfl
        · rw [ite_eq_right reached]
          cases covered face with
          | inl earlier => exact Or.inl earlier
          | inr later =>
            cases Membership.mem_cons.mp later with
            | inl same => exact (reached (same.symm ▸ checked.traverseMates_root_mem root)).elim
            | inr found => exact Or.inr found
      · rename_i first remaining pending
        rw [checked.traverseMates_pending_eq_nil root] at pending
        cases pending

/-- The original default component preparation always certifies any checked incidence. -/
public theorem prepareComponents_accepted (checked : Incidence gluing) : (checked.prepareComponents).Accepted :=
  discover_accepted checked (List.ofFn fun face : Fin faceCount => face) []
    (fun _ _ _ => rfl) (fun face => Or.inr (mem_ofFn.mpr ⟨face, rfl⟩))

/-- Construct the actual component partition without requiring a caller-supplied fuel or success proof. -/
public def components (checked : Incidence gluing) : ComponentPartition checked :=
  checked.prepareComponents.value checked.prepareComponents_accepted

/-- The original default outcome is exactly certification of the returned component partition. -/
public theorem prepareComponents_eq_certified (checked : Incidence gluing) :
    checked.prepareComponents = .certified checked.components :=
  checked.prepareComponents.eq_certified checked.prepareComponents_accepted

end Purelib.Topology.Surface.Triangulation.Incidence
