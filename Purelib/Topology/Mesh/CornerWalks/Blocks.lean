module

public import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Data.Fin

/-! Ordinary vertex-star connectivity of two retained face blocks joined
along their actual opposite sides. Finite route witnesses are assembled
only inside Prop, without producing a new executable topology owner. -/

namespace Purelib.Topology.Mesh.CornerWalks

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Data.Fin (addCases_split)

/-- A retained route crossing only seams incident to its fixed vertex. -/
private abbrev VertexWalk {vertices faces : Nat} (table : Fin faces → OrientedTriangle vertices)
    (vertex : Fin vertices) (first last : Fin faces) :=
  {path : DualWalk table first last // DualWalk.AtVertex vertex path}

/-- Pointwise ordinary vertex-star routes inhabit the original complete vertex-connection interface.

Three bounded inductions assemble the original route type. The incidence
proof arguments are handled by their finite corner equality decisions;
the construction is used only under Nonempty, so no new retained route
bank or executable selection operation is introduced.
-/
public theorem connection_exists {vertices faces : Nat} (table : Fin faces → OrientedTriangle vertices)
    (paths : ∀ vertex first last, OrientedTriangle.ContainsVertex (table first) vertex →
      OrientedTriangle.ContainsVertex (table last) vertex →
        Nonempty {path : DualWalk table first last // DualWalk.AtVertex vertex path}) :
    Nonempty (VertexConnection table) := by
  have finite_product : ∀ count (family : Fin count → Type), (∀ index, Nonempty (family index)) →
      Nonempty ((index : Fin count) → family index) := by
    intro count
    induction count with
    | zero =>
        intro family _available
        exact ⟨fun index => Fin.elim0 index⟩
    | succ count ih =>
        intro family available
        obtain ⟨head⟩ := available 0
        obtain ⟨tail⟩ := ih (fun index => family index.succ) (fun index => available index.succ)
        exact ⟨Fin.cases head tail⟩
  apply finite_product vertices
  intro vertex
  apply finite_product faces
  intro first
  apply finite_product faces
  intro last
  have firstDecision : Decidable (OrientedTriangle.ContainsVertex (table first) vertex) :=
    inferInstanceAs (Decidable (vertex = (table first).first ∨ vertex = (table first).second ∨
      vertex = (table first).third))
  cases firstDecision with
  | isFalse absent => exact ⟨fun firstAt _lastAt => (absent firstAt).elim⟩
  | isTrue firstPresent =>
      have lastDecision : Decidable (OrientedTriangle.ContainsVertex (table last) vertex) :=
        inferInstanceAs (Decidable (vertex = (table last).first ∨ vertex = (table last).second ∨
          vertex = (table last).third))
      cases lastDecision with
      | isFalse absent => exact ⟨fun _firstAt lastAt => (absent lastAt).elim⟩
      | isTrue lastPresent =>
          obtain ⟨route⟩ := paths vertex first last firstPresent lastPresent
          exact ⟨fun _firstAt _lastAt => route⟩

/-- Opposite retained side occurrences connect the original vertex stars of two complete face blocks.

Every original right-bank corner has an actual first/last side pair with
that same projected source label. Source corners are recovered from the
displayed right face, and ordinary existential side owners are used only
inside the route-existence proof. No finder or seam procedure is run.
-/
public theorem paths_of_blocks {vertices sourceCount firstCount lastCount : Nat}
    (firstFaces : Fin firstCount → OrientedTriangle vertices)
    (lastFaces : Fin lastCount → OrientedTriangle vertices)
    (sourceFaces : Fin lastCount → OrientedTriangle sourceCount) (labels : Fin sourceCount → Fin vertices)
    (sourceRead : ∀ index, lastFaces index = VertexSewing.OrientedTriangle.map labels (sourceFaces index))
    (target : Fin (firstCount + lastCount) → OrientedTriangle vertices)
    (firstRead : ∀ index, target (Fin.castAdd lastCount index) = firstFaces index)
    (lastRead : ∀ index, target (Fin.natAdd firstCount index) = lastFaces index)
    (firstPaths : ∀ vertex first last, OrientedTriangle.ContainsVertex (firstFaces first) vertex →
      OrientedTriangle.ContainsVertex (firstFaces last) vertex →
        Nonempty {path : DualWalk firstFaces first last // DualWalk.AtVertex vertex path})
    (lastPaths : ∀ vertex first last, OrientedTriangle.ContainsVertex (lastFaces first) vertex →
      OrientedTriangle.ContainsVertex (lastFaces last) vertex →
        Nonempty {path : DualWalk lastFaces first last // DualWalk.AtVertex vertex path})
    (shared : ∀ vertex : Fin sourceCount,
      ∃ (first : Fin firstCount) (last : Fin lastCount) (edge : OrientedEdge vertices),
        edge.start = labels vertex ∧ edge ∈ (firstFaces first).boundary ∧ edge.reverse ∈ (lastFaces last).boundary) :
    ∀ vertex first last, OrientedTriangle.ContainsVertex (target first) vertex →
      OrientedTriangle.ContainsVertex (target last) vertex →
      Nonempty {path : DualWalk target first last // DualWalk.AtVertex vertex path} := by
  have liftFirst (vertex : Fin vertices) {first last : Fin firstCount}
      (route : VertexWalk firstFaces vertex first last) :
      VertexWalk target vertex (Fin.castAdd lastCount first) (Fin.castAdd lastCount last) :=
    ⟨route.val.map target (fun vertex => vertex) (Fin.castAdd lastCount) firstRead,
      route.property.map target (fun vertex => vertex) (Fin.castAdd lastCount) firstRead⟩
  have liftLast (vertex : Fin vertices) {first last : Fin lastCount}
      (route : VertexWalk lastFaces vertex first last) :
      VertexWalk target vertex (Fin.natAdd firstCount first) (Fin.natAdd firstCount last) :=
    ⟨route.val.map target (fun vertex => vertex) (Fin.natAdd firstCount) lastRead,
      route.property.map target (fun vertex => vertex) (Fin.natAdd firstCount) lastRead⟩
  have mixed (vertex : Fin vertices) (first : Fin firstCount) (last : Fin lastCount)
      (firstAt : OrientedTriangle.ContainsVertex (firstFaces first) vertex)
      (lastAt : OrientedTriangle.ContainsVertex (lastFaces last) vertex) :
      Nonempty (VertexWalk target vertex (Fin.castAdd lastCount first) (Fin.natAdd firstCount last)) := by
    have mappedAt : OrientedTriangle.ContainsVertex
        (VertexSewing.OrientedTriangle.map labels (sourceFaces last)) vertex :=
      Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (sourceRead last)) lastAt
    let original := OrientedTriangle.ContainsVertex.preimage labels (sourceFaces last) vertex mappedAt
    obtain ⟨firstHost, lastHost, edge, starts, firstMember, lastMember⟩ := shared original.1
    have sourceEq : edge.start = vertex := starts.trans original.2.val
    have firstHostAt := OrientedTriangle.edge_contains firstMember (Or.inl sourceEq.symm)
    have lastHostAt := OrientedTriangle.edge_contains lastMember (Or.inr sourceEq.symm)
    obtain ⟨before⟩ := firstPaths vertex first firstHost firstAt firstHostAt
    obtain ⟨after⟩ := lastPaths vertex lastHost last lastHostAt lastAt
    have firstMapped : edge ∈ (target (Fin.castAdd lastCount firstHost)).boundary :=
      Eq.mpr (congrArg (fun triangle : OrientedTriangle vertices => edge ∈ triangle.boundary)
        (firstRead firstHost)) firstMember
    have lastMapped : edge.reverse ∈ (target (Fin.natAdd firstCount lastHost)).boundary :=
      Eq.mpr (congrArg (fun triangle : OrientedTriangle vertices => edge.reverse ∈ triangle.boundary)
        (lastRead lastHost)) lastMember
    let crossing : DualWalk target (Fin.castAdd lastCount firstHost) (Fin.natAdd firstCount lastHost) :=
      .cons edge firstMapped lastMapped (.nil _)
    have crossingAt : DualWalk.AtVertex vertex crossing := ⟨Or.inl sourceEq.symm, trivial⟩
    have beforeMapped := liftFirst vertex before
    have afterMapped := liftLast vertex after
    exact ⟨⟨beforeMapped.val.append (crossing.append afterMapped.val),
      beforeMapped.property.append (crossingAt.append afterMapped.property)⟩⟩
  intro vertex first last
  rcases addCases_split first with ⟨first, rfl⟩ | ⟨first, rfl⟩
  · rcases addCases_split last with ⟨last, rfl⟩ | ⟨last, rfl⟩
    · intro firstAt lastAt
      obtain ⟨route⟩ := firstPaths vertex first last
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (firstRead first)) firstAt)
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (firstRead last)) lastAt)
      exact ⟨liftFirst vertex route⟩
    · intro firstAt lastAt
      exact mixed vertex first last
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (firstRead first)) firstAt)
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (lastRead last)) lastAt)
  · rcases addCases_split last with ⟨last, rfl⟩ | ⟨last, rfl⟩
    · intro firstAt lastAt
      obtain ⟨route⟩ := mixed vertex last first
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (firstRead last)) lastAt)
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (lastRead first)) firstAt)
      exact ⟨⟨route.val.reverse, route.property.reverse⟩⟩
    · intro firstAt lastAt
      obtain ⟨route⟩ := lastPaths vertex first last
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (lastRead first)) firstAt)
        (Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex) (lastRead last)) lastAt)
      exact ⟨liftLast vertex route⟩

end Purelib.Topology.Mesh.CornerWalks
