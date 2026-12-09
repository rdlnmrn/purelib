module

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original bounded side occurrences of finite triangle banks

Boundary membership retains the actual face and its original bounded side.
Injectivity of those readings certifies that the complete original edge
spine has no duplicate oriented occurrences.
-/

public section

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data.List

/-- Pointwise equal original face tables have the same complete ordered edge-occurrence spine. -/
theorem triangleEdgeOccurrences_congr {vertexCount faceCount : Nat}
    {first last : Fin faceCount → OrientedTriangle vertexCount} (same : ∀ index, first index = last index) :
    triangleEdgeOccurrences first = triangleEdgeOccurrences last :=
  congrArg (fun table : List (OrientedTriangle vertexCount) => table.flatMap OrientedTriangle.boundary)
    (OfFn.Basic.ofFn_congr same)

/-- A triangle's boundary members are precisely its three original bounded side readings. -/
theorem OrientedTriangle.boundary_mem_iff {count : Nat} (triangle : OrientedTriangle count)
    (edge : OrientedEdge count) : edge ∈ triangle.boundary ↔ ∃ side, triangle.edge side = edge := by
  constructor
  · intro member
    rcases Membership.mem_cons.mp member with same | member
    · exact ⟨0, same.symm⟩
    rcases Membership.mem_cons.mp member with same | member
    · exact ⟨1, same.symm⟩
    rcases Membership.mem_cons.mp member with same | member
    · exact ⟨2, same.symm⟩
    · exact (List.not_mem_nil member).elim
  · rintro ⟨side, same⟩
    cases same
    unfold OrientedTriangle.edge
    split
    · exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every complete triangle-edge occurrence retains an original face and its bounded side position. -/
theorem triangleEdgeOccurrences_mem_iff {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount) (edge : OrientedEdge vertexCount) :
    edge ∈ triangleEdgeOccurrences faces ↔ ∃ face side, (faces face).edge side = edge := by
  constructor
  · intro member
    rcases Flatten.mem_flatMap.mp member with ⟨triangle, member, boundary⟩
    rcases OfFn.Basic.mem_ofFn.mp member with ⟨face, same⟩
    cases same
    rcases (OrientedTriangle.boundary_mem_iff _ _).mp boundary with ⟨side, same⟩
    exact ⟨face, side, same⟩
  · rintro ⟨face, side, same⟩
    exact Flatten.mem_flatMap.mpr ⟨faces face, OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩,
      (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, same⟩⟩

namespace Triangulation

/-- Every original directed boundary edge occurs at a bounded side of an actual retained face.

The retained incidence transports the same edge to the complete original
face-occurrence list. Its original bounded face and side identify the
directed occurrence without reconstructing a triangle or choosing a new
face table.
-/
theorem boundary_edge_occurs {vertexCount faceCount : Nat}
    (mesh : Triangulation vertexCount faceCount) (edge : OrientedEdge vertexCount)
    (member : edge ∈ mesh.boundary) :
    ∃ face : Fin faceCount, ∃ side : Fin 3, (mesh.faces face).edge side = edge := by
  have occurrence := (EdgeReordering.mem_iff mesh.incidence edge).mpr
    (Membership.mem_append.mpr (.inl member))
  exact (triangleEdgeOccurrences_mem_iff mesh.faces edge).mp occurrence

end Triangulation

/-- Distinct original bounded face-side readings give a duplicate-free complete oriented edge spine.

Both the face order and each triangle's three side positions remain fixed.
The supplied scalar injectivity distinguishes sides within a face and
excludes repeats between different original faces.
-/
theorem triangleEdgeOccurrences_nodup {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount)
    (unique : ∀ first firstSide last lastSide,
      (faces first).edge firstSide = (faces last).edge lastSide → first = last ∧ firstSide = lastSide) :
    (triangleEdgeOccurrences faces).Nodup := by
  unfold triangleEdgeOccurrences
  rewrite [Flatten.flatMap_eq, OfFn.Basic.map_ofFn]
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro face
    change (faces face).boundary.Nodup
    have table : (faces face).boundary = List.ofFn (faces face).edge := rfl
    rewrite [table]
    exact OfFn.Nodup.nodup_ofFn_of_injective fun first last same => (unique face first face last same).2
  · intro first last different left leftMember right rightMember equal
    rcases (OrientedTriangle.boundary_mem_iff _ _).mp leftMember with ⟨firstSide, firstEq⟩
    rcases (OrientedTriangle.boundary_mem_iff _ _).mp rightMember with ⟨lastSide, lastEq⟩
    exact different (unique first firstSide last lastSide (firstEq.trans (equal.trans lastEq.symm))).1

/-- The complete original triangle spine retains three side occurrences per original bounded face. -/
theorem triangleEdgeOccurrences_length {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount) :
    (triangleEdgeOccurrences faces).length = faceCount * 3 :=
  (Flatten.flatMap_length_of_constant (List.ofFn faces) OrientedTriangle.boundary 3 (fun _ _ => rfl)).trans
    (congrArg (fun size => size * 3) (OfFn.Basic.length_ofFn (function := faces)))

/-- The original internal-pair spine retains both orientations of each stored representative. -/
theorem pairedEdgeOccurrences_length {vertexCount : Nat} (edges : List (OrientedEdge vertexCount)) :
    (pairedEdgeOccurrences edges).length = 2 * edges.length := by
  induction edges with
  | nil => rfl
  | cons head tail ih =>
      change (pairedEdgeOccurrences tail).length + 1 + 1 = 2 * (tail.length + 1)
      omega0

end Purelib.Topology.Polygon.Stokes
