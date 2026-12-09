module

public import Purelib.Topology.Surface.Cut.VertexGluing
public import Purelib.Topology.Surface.Cut.PairedBoundary
import Purelib.Topology.Surface.Cut.BoundaryVertices
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-! A sole retained cut pair and its two nonempty paths identify every
active vertex fibre when projected residual sources are distinct. The
proof follows original occurrence incidence, without another mesh walk. -/

public section

namespace Purelib.Topology.Surface.Cut.VertexGluing

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Word.ProjectedEdgePairs

namespace PairVertexJoin

/-- Every original boundary source is residual or the source of one of the same two paired occurrences. -/
private theorem source_cases {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} (pairing : ProjectedEdgePairing labels edges)
    (pair : ProjectedEdgePair labels) (single : pairing.pairs = [pair])
    (vertex : Fin source) (member : vertex ∈ edges.map OrientedEdge.start) :
    vertex ∈ pairing.boundary.map OrientedEdge.start ∨ vertex = pair.first.start ∨ vertex = pair.second.start := by
  obtain ⟨edge, original, source_eq⟩ := Map.mem_map.mp member
  have accounted := (SewingProjection.EdgeReordering.mem_iff pairing.incidence edge).mp original
  rcases Membership.mem_append.mp accounted with residual | paired
  · exact Or.inl (Map.mem_map.mpr ⟨edge, residual, source_eq⟩)
  · have occurrences := Eq.mp
      (congrArg (fun pairs => edge ∈ ProjectedEdgePair.occurrences pairs) single) paired
    change edge ∈ [pair.first, pair.second] at occurrences
    rcases Membership.mem_cons.mp occurrences with first | last
    · exact Or.inr (Or.inl (source_eq.symm.trans (congrArg OrientedEdge.start first)))
    · exact Or.inr (Or.inr (source_eq.symm.trans
        (congrArg OrientedEdge.start (Membership.mem_singleton.mp last))))

/-- A nonempty actual path contains its original starting vertex as a source. -/
private theorem path_source_mem {count : Nat} {word : List (OrientedEdge count)} {first last : Fin count}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish word first last) (positive : 0 < word.length) :
    first ∈ word.map OrientedEdge.start := by
  cases path with
  | nil => exact (Nat.not_lt_zero _ positive).elim
  | cons => exact List.mem_cons_self

/-- Both matched endpoint representatives are sources on the same actual residual boundary. -/
private theorem matched_sources {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} {pairing : ProjectedEdgePairing labels edges}
    {pair : ProjectedEdgePair labels} (paths : PairedBoundary.Split pairing pair) :
    pair.first.finish ∈ pairing.boundary.map OrientedEdge.start ∧
      pair.second.finish ∈ pairing.boundary.map OrientedEdge.start := by
  constructor
  · obtain ⟨edge, member, reading⟩ := Map.mem_map.mp
      (path_source_mem paths.before_path paths.before_positive)
    exact Map.mem_map.mpr ⟨edge,
      (SewingProjection.EdgeReordering.mem_iff paths.ordering edge).mpr
        (Membership.mem_append.mpr (Or.inl member)), reading⟩
  · obtain ⟨edge, member, reading⟩ := Map.mem_map.mp
      (path_source_mem paths.after_path paths.after_positive)
    exact Map.mem_map.mpr ⟨edge,
      (SewingProjection.EdgeReordering.mem_iff paths.ordering edge).mpr
        (Membership.mem_append.mpr (Or.inr member)), reading⟩

/-- Every same original cut-boundary source joins a representative on the retained residual boundary.

Complete singleton incidence accounts for every source. The two paired
sources use their original matched endpoints, which are residual sources
on the two nonempty saved paths; every residual source represents itself.
-/
theorem residual_representative {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} (pairing : ProjectedEdgePairing labels edges)
    (pair : ProjectedEdgePair labels) (single : pairing.pairs = [pair])
    (paths : PairedBoundary.Split pairing pair) (vertex : Fin source)
    (member : vertex ∈ edges.map OrientedEdge.start) :
    ∃ residual, residual ∈ pairing.boundary.map OrientedEdge.start ∧
      PairVertexJoin pairing.pairs vertex residual := by
  have matched := matched_sources paths
  have pairMember : pair ∈ pairing.pairs :=
    Eq.mpr (congrArg (fun pairs => pair ∈ pairs) single) List.mem_cons_self
  rcases source_cases pairing pair single vertex member with residual | first | second
  · exact ⟨vertex, residual, .refl vertex⟩
  · cases first
    exact ⟨pair.second.finish, matched.2, .start pair pairMember⟩
  · cases second
    exact ⟨pair.first.finish, matched.1, .symm (.finish pair pairMember)⟩

/-- Distinct projected residual sources make the same sole cut pair generate exactly all boundary-source label fibres.

The two nonempty actual paths supply residual representatives of the
paired endpoints. Original incidence excludes any additional source case,
and residual source uniqueness identifies all representatives with the
same projected label. No complete face-star connection is assumed.
-/
theorem iff_projected_of_split {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} (pairing : ProjectedEdgePairing labels edges)
    (pair : ProjectedEdgePair labels) (single : pairing.pairs = [pair])
    (paths : PairedBoundary.Split pairing pair)
    (unique : ((pairing.boundary.map (VertexSewing.OrientedEdge.map labels)).map OrientedEdge.start).Nodup)
    {first last : Fin source} (firstMember : first ∈ edges.map OrientedEdge.start)
    (lastMember : last ∈ edges.map OrientedEdge.start) :
    PairVertexJoin pairing.pairs first last ↔ labels first = labels last := by
  constructor
  · exact PairVertexJoin.projected
  · intro same
    obtain ⟨left, leftMember, leftJoin⟩ := residual_representative pairing pair single paths first firstMember
    obtain ⟨right, rightMember, rightJoin⟩ := residual_representative pairing pair single paths last lastMember
    have sourceUnique : ((pairing.boundary.map OrientedEdge.start).map labels).Nodup :=
      Eq.mp (congrArg (fun values => values.Nodup) (SewingProjection.edgeStarts_map labels pairing.boundary)) unique
    have readings : labels left = labels right :=
      (PairVertexJoin.projected leftJoin).symm.trans (same.trans (PairVertexJoin.projected rightJoin))
    have representatives := Nodup.eq_of_map_eq_of_mem labels sourceUnique leftMember rightMember readings
    have tail : PairVertexJoin pairing.pairs left last :=
      Eq.mpr (congrArg (fun vertex => PairVertexJoin pairing.pairs vertex last) representatives) rightJoin.symm
    exact leftJoin.trans tail

end PairVertexJoin

namespace CutPatch

/-- Every active original cut label occurs at a source on the same retained physical residual.

The original assembly accounts for every active source. Its same matched
pair and two nonempty paths provide a residual representative without
requiring unused labels in the complete target carrier to occur.
-/
theorem residual_source_of_active {vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount} {indices : List (Fin faceCount)}
    {boundary : List (OrientedEdge vertexCount)} (patch : Patch.CutPatch faces indices boundary)
    (assembly : Patch.CutPatch.Assembly faces patch)
    (pairing : ProjectedEdgePairing patch.vertexLabels patch.boundary)
    (pair : ProjectedEdgePair patch.vertexLabels) (single : pairing.pairs = [pair])
    (paths : PairedBoundary.Split pairing pair) (vertex : Fin patch.count) (active : ActiveVertex patch vertex) :
    ∃ edge ∈ pairing.boundary, patch.vertexLabels edge.start = patch.vertexLabels vertex := by
  have source := (BoundaryVertices.CutPatch.Assembly.active_iff_boundary assembly vertex).mp active
  obtain ⟨residual, member, joined⟩ := PairVertexJoin.residual_representative pairing pair single paths vertex source
  obtain ⟨edge, edgeMember, source_eq⟩ := Map.mem_map.mp member
  exact ⟨edge, edgeMember, (congrArg patch.vertexLabels source_eq).trans (PairVertexJoin.projected joined).symm⟩

/-- The same original assembled cut and sole paired paths have exactly their active projected vertex fibres.

The retained assembly places every active vertex on its original cut
boundary. Boundary-source classification then uses only the same pair,
nonempty saved paths and distinct projected residual sources.
-/
theorem vertexJoin_iff_of_split {vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount} {indices : List (Fin faceCount)}
    {boundary : List (OrientedEdge vertexCount)} (patch : Patch.CutPatch faces indices boundary)
    (assembly : Patch.CutPatch.Assembly faces patch)
    (pairing : ProjectedEdgePairing patch.vertexLabels patch.boundary)
    (pair : ProjectedEdgePair patch.vertexLabels) (single : pairing.pairs = [pair])
    (paths : PairedBoundary.Split pairing pair)
    (unique : ((pairing.boundary.map (VertexSewing.OrientedEdge.map patch.vertexLabels)).map
      OrientedEdge.start).Nodup)
    {first last : Fin patch.count} (firstActive : ActiveVertex patch first) (lastActive : ActiveVertex patch last) :
    PairVertexJoin pairing.pairs first last ↔ patch.vertexLabels first = patch.vertexLabels last :=
  PairVertexJoin.iff_projected_of_split pairing pair single paths unique
    ((BoundaryVertices.CutPatch.Assembly.active_iff_boundary assembly first).mp firstActive)
    ((BoundaryVertices.CutPatch.Assembly.active_iff_boundary assembly last).mp lastActive)

end CutPatch

end Purelib.Topology.Surface.Cut.VertexGluing
