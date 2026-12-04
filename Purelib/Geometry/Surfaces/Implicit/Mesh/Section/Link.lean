module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
public import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Data.List.Membership
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Original directed side occurrences at a retained implicit edge-root vertex -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.List (mem_flatten_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}
  {source : Fin faceCount → Fin 3 → EdgeRoot values} {proposal : MeshProposal source}

set_option genInjectivity false in
/-- One directed side incidence at a retained section vertex.

The rooted corner retains its actual original face and cyclic position.
The two possible sides are read directly in that original face.
-/
public structure RootSide (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) where
  /-- An actual original corner incident to the selected vertex. -/
  root : Corner mesh.owner
  /-- The corner has the selected checked root label. -/
  root_eq : root.vertex = vertex
  /-- True when the directed side finishes at that root. -/
  exit : Bool

namespace RootSide

variable {mesh : SectionMesh proposal} {vertex : Fin proposal.vertexCount}

/-- Read the actual original directed edge occurrence at this root. -/
@[expose] public def edge (saved : RootSide mesh vertex) : Corner mesh.owner :=
  if saved.exit then saved.root.previous else saved.root

/-- The other actual corner of this side in the same original face. -/
@[expose] public def inward (saved : RootSide mesh vertex) : Corner mesh.owner :=
  if saved.exit then saved.root.previous else saved.root.next

/-- The rooted corner is the actual start or end of the displayed directed edge. -/
public theorem edge_root (saved : RootSide mesh vertex) :
    (if saved.exit then saved.edge.next else saved.edge) = saved.root := by
  unfold edge
  cases saved.exit
  · exact rfl
  · exact saved.root.next_previous

/-- The inward corner is the opposite endpoint from the root. -/
public theorem edge_inward (saved : RootSide mesh vertex) :
    (if saved.exit then saved.edge else saved.edge.next) = saved.inward := by
  unfold edge inward
  cases saved.exit <;> rfl

/-- The original corner at the other end still uses the same original face. -/
public theorem inward_face (saved : RootSide mesh vertex) : saved.inward.face = saved.root.face := by
  unfold inward
  cases saved.exit <;> rfl

/-- The exact source key of the original root corner is the global edge-root key. -/
public theorem root_key (saved : RootSide mesh vertex) :
    source saved.root.face saved.root.position = proposal.keys vertex := by
  have same := (MeshProposal.sameKey_eq (mesh.corner_key saved.root)).symm
  exact same.trans (congrArg proposal.keys saved.root_eq)

/-- An original side incidence is determined by its original directed slot and end selection. -/
public theorem eq_of_edge (first last : RootSide mesh vertex) (slot : first.edge = last.edge)
    (exit : first.exit = last.exit) : first = last := by
  have root : first.root = last.root := calc
    _ = (if first.exit then first.edge.next else first.edge) := first.edge_root.symm
    _ = (if last.exit then last.edge.next else last.edge) := by rw [slot, exit]
    _ = _ := last.edge_root
  cases first
  cases last
  cases root
  cases exit
  rfl

/-- Read the actual opposite directed side of the same checked vertex.

Closed incidence supplies the original paired occurrence. Its edge
direction is reversed, so the same root is at the opposite end.
-/
public def mate (saved : RootSide mesh vertex) :
    { other : RootSide mesh vertex // mesh.manifold.incidence.mate saved.edge = some other.edge ∧
      other.exit = !saved.exit } := by
  let incidence := mesh.manifold.incidence
  match selected : incidence.slot saved.edge with
  | .boundary index =>
    have impossible := Eq.mp (congrArg (fun length => index.val < length) mesh.closed) index.isLt
    exact (Nat.not_lt_zero _ impossible).elim
  | .interior index reversed =>
    let other := incidence.corner (.interior index (!reversed))
    have paired : incidence.mate saved.edge = some other :=
      incidence.mate_of_internal saved.edge index reversed selected
    by_cases exit : saved.exit = true
    · have root : saved.edge.next.vertex = vertex := by
        have reads := saved.edge_root
        rw [ite_eq_left exit] at reads
        exact (congrArg Corner.vertex reads).trans saved.root_eq
      have otherRoot : other.vertex = vertex :=
        (congrArg Stokes.OrientedEdge.start (incidence.mate_edge saved.edge other paired)).trans root
      refine ⟨⟨other, otherRoot, false⟩, paired, ?_⟩
      rw [exit]
      rfl
    · have enters : saved.exit = false :=
        Bool.eq_false_iff.mpr exit
      have root : saved.edge.vertex = vertex := by
        have reads := saved.edge_root
        rw [enters] at reads
        exact (congrArg Corner.vertex reads).trans saved.root_eq
      have otherRoot : other.next.vertex = vertex :=
        (incidence.mate_next_vertex saved.edge other paired).trans root
      have reads : (⟨other.next, otherRoot, true⟩ : RootSide mesh vertex).edge = other :=
        other.previous_next
      refine ⟨⟨other.next, otherRoot, true⟩, paired.trans (congrArg some reads.symm), ?_⟩
      rw [enters]
      rfl

/-- Crossing both actual directed sides returns the original occurrence at the same root. -/
public theorem mate_twice (saved : RootSide mesh vertex) : saved.mate.val.mate.val = saved := by
  apply eq_of_edge
  · have first := saved.mate.property.1
    have last := saved.mate.val.mate.property.1
    have actual := mesh.manifold.incidence.mate_twice saved.edge saved.mate.val.edge first
    exact Option.some.inj (last.symm.trans actual)
  · exact saved.mate.val.mate.property.2.trans
      ((congrArg Bool.not saved.mate.property.2).trans (Bool.not_not _))

end RootSide

/-- Either original side of the retained corner at this checked link index. -/
public def linkSide (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount)
    (index : Fin (mesh.orders vertex).corners.length) (exit : Bool) : RootSide mesh vertex :=
  ⟨(mesh.orders vertex).corners.get index, (mesh.manifold.links vertex).atVertex index, exit⟩

/-- Enumerating both sides at every retained link corner covers every original side incidence. -/
public theorem linkSide_covers (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount)
    (saved : RootSide mesh vertex) :
    ∃ index : Fin (mesh.orders vertex).corners.length, mesh.linkSide vertex index saved.exit = saved := by
  have member := (mesh.manifold.links vertex).member_of_vertex saved.root saved.root_eq
  obtain ⟨index, bound, reads⟩ := Purelib.Data.List.Membership.getElem_of_mem member
  refine ⟨⟨index, bound⟩, ?_⟩
  cases saved
  dsimp only [linkSide] at *
  cases reads
  rfl

/-- Materialize both original side incidences at each retained link row in link order. -/
public def linkSides (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    List (mesh.RootSide vertex) :=
  (List.ofFn fun index => [mesh.linkSide vertex index false, mesh.linkSide vertex index true]).flatten

/-- Every actual original rooted side occurs in the generated finite side list. -/
public theorem linkSides_mem (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount)
    (saved : RootSide mesh vertex) : saved ∈ mesh.linkSides vertex := by
  obtain ⟨index, read⟩ := mesh.linkSide_covers vertex saved
  let left := mesh.linkSide vertex index false
  let right := mesh.linkSide vertex index true
  apply mem_flatten_of_mem (word := [left, right]) (mem_ofFn.mpr ⟨index, rfl⟩)
  cases selected : saved.exit
  · unfold left
    rw [selected] at read
    exact read ▸ List.mem_cons_self
  · unfold right
    rw [selected] at read
    exact read ▸ List.mem_cons_of_mem left List.mem_cons_self

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
