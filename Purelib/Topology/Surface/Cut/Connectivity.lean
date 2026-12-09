module

public import Purelib.Topology.Surface.Cut.Patch
public import Purelib.Topology.Mesh.DualWalks
import Purelib.Topology.Surface.Cut.VertexGluing
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-! Original assembly seams connect their actual face occurrences. These
ordinary existence proofs inspect the same retained assembly, without
materializing a second path bank or looking up old seam owners again. -/

public section

namespace Purelib.Topology.Surface.Cut.Patch.CutPatch

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}

/-- Every original boundary occurrence belongs to an actual retained original face occurrence. -/
theorem boundary_face (patch : CutPatch faces indices boundary) (edge : OrientedEdge vertexCount)
    (member : edge ∈ boundary) : ∃ index ∈ indices, edge ∈ (faces index).boundary := by
  have mapped : edge ∈ patch.boundary.map (VertexSewing.OrientedEdge.map patch.vertexLabels) :=
    Eq.mpr (congrArg (fun edges => edge ∈ edges) patch.boundary_eq) member
  obtain ⟨original, originalMember, reading⟩ := Map.mem_map.mp mapped
  have occurrence := (SewingProjection.EdgeReordering.mem_iff patch.incidence original).mpr
    (Membership.mem_append.mpr (.inl originalMember))
  have projected : edge ∈ (patch.triangles.flatMap OrientedTriangle.boundary).map
      (VertexSewing.OrientedEdge.map patch.vertexLabels) := Map.mem_map.mpr ⟨original, occurrence, reading⟩
  exact Flatten.mem_flatMap.mp (Eq.mp (congrArg (fun edges => edge ∈ edges)
    (VertexGluing.CutPatch.projected_edges patch)) projected)

/-- Any two original face occurrences of the same retained assembly admit an original dual walk.

Each actual seam has a supporting face on both retained sides by original
incidence. Induction connects through those same opposite occurrences;
all witness extraction stays in Prop, with no executable owner search.
-/
theorem Assembly.paths_between {patch : CutPatch faces indices boundary} (assembly : Assembly faces patch) :
    ∀ first ∈ indices, ∀ last ∈ indices, Nonempty (DualWalk faces first last) := by
  induction assembly with
  | triangle index =>
      intro first firstMember last lastMember
      have firstEq := Membership.mem_singleton.mp firstMember
      have lastEq := Membership.mem_singleton.mp lastMember
      subst first
      subst last
      exact ⟨.nil index⟩
  | @sew firstIndices secondIndices firstBoundary secondBoundary first second left right firstBase secondBase
      opposite seam ihLeft ihRight =>
      intro start startMember finish finishMember
      obtain ⟨firstHost, firstOn, firstAt⟩ := boundary_face first firstBase.edge firstBase.edge_mem
      obtain ⟨secondHost, secondOn, secondAt⟩ := boundary_face second secondBase.edge secondBase.edge_mem
      have reversed : firstBase.edge.reverse ∈ (faces secondHost).boundary :=
        Eq.mp (congrArg (fun edge => edge ∈ (faces secondHost).boundary) opposite) secondAt
      have crossing : DualWalk faces firstHost secondHost := .cons firstBase.edge firstAt reversed (.nil _)
      rcases Membership.mem_append.mp startMember with startLeft | startRight
      · rcases Membership.mem_append.mp finishMember with finishLeft | finishRight
        · exact ihLeft start startLeft finish finishLeft
        · obtain ⟨toSeam⟩ := ihLeft start startLeft firstHost firstOn
          obtain ⟨fromSeam⟩ := ihRight secondHost secondOn finish finishRight
          exact ⟨toSeam.append (crossing.append fromSeam)⟩
      · rcases Membership.mem_append.mp finishMember with finishLeft | finishRight
        · obtain ⟨toSeam⟩ := ihRight start startRight secondHost secondOn
          obtain ⟨fromSeam⟩ := ihLeft firstHost firstOn finish finishLeft
          exact ⟨toSeam.append (crossing.reverse.append fromSeam)⟩
        · exact ihRight start startRight finish finishRight

end Purelib.Topology.Surface.Cut.Patch.CutPatch
