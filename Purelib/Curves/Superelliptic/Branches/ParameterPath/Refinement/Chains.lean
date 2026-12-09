module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coverage
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle.Link
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Joins
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Hosts
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-!
# Actual host paths of the same saved inward packet

The supplied fine words keep their original coarse source occurrences,
return orbit and cached triangle hosts. Their full source/native table is
an actual fine edge path, with literal cyclic joins and zero pointwise
vertex boundary. The original occurrence reordering remains separate.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterPath

variable {overlaps : BranchOverlaps cycle start}

namespace SpatialRefinement

namespace SourceWord

variable {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {intervals : List Subdivision.ParameterEdge} {count : Nat} {index : Fin cycle.edges.length}

/-- One same saved host block is the complete actual fine path between its own first and last host endpoints.

The original subdivision path and host edge readbacks identify the complete
ordered table. Both endpoint indices remain the actual supplied host slots;
no exterior lookup, sheet propagation or triangle finder is repeated.
-/
theorem host_block_path (prepared : SourceWord common fine fineExteriors intervals count index)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (first last : Fin count)
    (first_eq : first.val = 0) (last_eq : last.val + 1 = count) :
    let selected := prepared.source
    let read := VertexSewing.OrientedEdge.map (fineIdentified.cellMap (boundary.occurrence selected.position).face)
    let edgeAt := fun native : Fin count => read (prepared.hosts.get
      (Fin.cast prepared.hosts_count.symm native)).edge
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (List.ofFn edgeAt)
      (edgeAt first).start (edgeAt last).finish := by
  intro selected read edgeAt
  let word := prepared.subdivision
  have extent : count = word.edges.length := prepared.hosts_count.symm.trans prepared.hosts.count_eq
  have table : List.ofFn edgeAt = word.edges.map read :=
    (OfFn.Basic.ofFn_congr (fun native : Fin count =>
      congrArg read (prepared.hosts.get_edge (Fin.cast prepared.hosts_count.symm native)))).trans
        (OfFn.Basic.ofFn_map_cast word.edges extent read)
  obtain ⟨firstMember, lastMember, original, _firstCache, _lastCache⟩ := word.endpoints retains
  let firstVertex := fineIdentified.cellMap (boundary.occurrence selected.position).face
    ((fine.mesh (boundary.occurrence selected.position).face).vertices.index
      (boundary.occurrence selected.position).key.1 firstMember selected.sheet)
  let lastVertex := fineIdentified.cellMap (boundary.occurrence selected.position).face
    ((fine.mesh (boundary.occurrence selected.position).face).vertices.index
      (boundary.occurrence selected.position).key.2 lastMember
      ((EdgeBank.signedMatching
        (boundary.occurrence selected.position).entry.1
        (boundary.occurrence selected.position).entry.2).forward selected.sheet))
  have mapped : PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (word.edges.map read) firstVertex lastVertex :=
    SewingProjection.pathEndpoints_map (fineIdentified.cellMap (boundary.occurrence selected.position).face) original
  have actual : PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (List.ofFn edgeAt) firstVertex lastVertex :=
    Eq.mpr (congrArg (fun edges => PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      edges firstVertex lastVertex) table) mapped
  have length : (List.ofFn edgeAt).length = count := OfFn.Basic.length_ofFn
  let firstIndex : Fin (List.ofFn edgeAt).length := Fin.cast length.symm first
  let lastIndex : Fin (List.ofFn edgeAt).length := Fin.cast length.symm last
  have firstRead := OfFn.Basic.getElem_ofFn edgeAt first firstIndex.isLt
  have lastRead := OfFn.Basic.getElem_ofFn edgeAt last lastIndex.isLt
  have starts : firstVertex = (edgeAt first).start :=
    (actual.get_first firstIndex first_eq).symm.trans (congrArg Stokes.OrientedEdge.start firstRead)
  have finishes : lastVertex = (edgeAt last).finish :=
    (actual.get_last lastIndex (last_eq.trans length.symm)).symm.trans
      (congrArg Stokes.OrientedEdge.finish lastRead)
  exact (actual.castStart starts).castFinish finishes

end SourceWord

namespace FineWords

variable {path : ParameterPath overlaps requested} {common : Nat}
  {retained : SpatialRefinement path (common - path.sampling.depth)}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

/-- The saved fine source bank is the same original return-orbit link's ordered occurrence blocks. -/
theorem sources_link (prepared : FineWords path common retained fine fineExteriors) :
    List.ofFn (fun source : Fin cycle.edges.length => (prepared.get source).source) =
      (List.ofFn (fun position : Fin cycle.orbit.labels.length =>
        lifted.sources (cycle.linkLabel position))).flatten :=
  prepared.source_word.trans cycle.link_sources_eq

/-- Every cyclic coarse source-position path maps to its same complete saved fine host blocks.

The source path uses the original packet indices. Each block reads only
its saved fine hosts, and the existing hosts_cyclic law joins those same
actual endpoints, including the complete packet's return.
-/
theorem host_path (prepared : FineWords path common retained fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (positive : 0 < cycle.edges.length)
    {positions : List (Fin cycle.edges.length)} {firstSource lastSource : Fin cycle.edges.length}
    (sourcePath : PathEndpoints (fun source => source) (Successor.cyclicSuccessor positive)
      positions firstSource lastSource) :
    let first : Fin prepared.count := ⟨0, prepared.count_pos⟩
    let read := fun source : Fin cycle.edges.length =>
      let selected := prepared.get source
      fineIdentified.cellMap (boundary.occurrence selected.source.position).face
        (selected.hosts.get (Fin.cast selected.hosts_count.symm first)).edge.start
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (positions.flatMap fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))
      (read firstSource) (read lastSource) := by
  intro first read
  let block := fun source : Fin cycle.edges.length =>
    List.ofFn (fun native : Fin prepared.count =>
      let selected := prepared.get source
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
      VertexSewing.OrientedEdge.map
        (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge)
  let last : Fin prepared.count := ⟨prepared.count - 1,
    Nat.sub_lt prepared.count_pos (Nat.zero_lt_succ 0)⟩
  have last_eq : last.val + 1 = prepared.count := Nat.sub_add_cancel (Nat.succ_le_of_lt prepared.count_pos)
  have blocks : ∀ source, PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (block source) (read source) (read (Successor.cyclicSuccessor positive source)) := by
    intro source
    have localPath := (prepared.get source).host_block_path retains fineIdentified first last rfl last_eq
    have join := prepared.hosts_cyclic retains fineIdentified positive source first last rfl last_eq
    exact localPath.castFinish join
  exact sourcePath.flatMap read block blocks

/-- The complete literal source/native host word closes at its same first actual common vertex.

The proof concatenates the original cyclic packet-position path. The
host table keeps its original source and native child order; no edge
reordering or membership argument is used to establish closure.
-/
theorem host_word_closed (prepared : FineWords path common retained fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (positive : 0 < cycle.edges.length) :
    let selected := prepared.get ⟨0, positive⟩
    let first : Fin prepared.count := ⟨0, prepared.count_pos⟩
    let anchor := fineIdentified.cellMap (boundary.occurrence selected.source.position).face
      (selected.hosts.get (Fin.cast selected.hosts_count.symm first)).edge.start
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten
      anchor anchor := by
  intro selected first anchor
  let block := fun source : Fin cycle.edges.length =>
    List.ofFn (fun native : Fin prepared.count =>
      let selected := prepared.get source
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
      VertexSewing.OrientedEdge.map
        (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge)
  have original := prepared.host_path retains fineIdentified positive (PathEndpoints.cyclic_indices positive)
  have complete : (List.ofFn (fun source : Fin cycle.edges.length => source)).flatMap block =
      (List.ofFn block).flatten :=
    (Flatten.flatMap_eq _ block).trans
      (congrArg List.flatten (OfFn.Basic.map_ofFn
        (function := fun source : Fin cycle.edges.length => source) (transform := block)))
  exact Eq.mp (congrArg (fun edges => PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
    edges anchor anchor) complete) original

/-- The complete same saved source/native host word has zero pointwise integral vertex boundary. -/
theorem host_word_boundary (prepared : FineWords path common retained fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (vertex : Fin fineVertices.count) :
    PathBoundary.wordBoundaryAt Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten
      vertex = 0 := by
  have positive : 0 < cycle.edges.length :=
    (Nat.mul_pos cycle.orbit.labels_positive boundary.positive).trans_eq cycle.length.symm
  exact (PathBoundary.wordBoundaryAt_eq_endpoints
    (prepared.host_word_closed retains fineIdentified positive) vertex).trans
      (Int.Arithmetic.sub_eq_zero_of_eq rfl)

/-- Each same saved source/native host is its actual original directed triangle occurrence in the common assembly.

The retained local owner supplies its bounded triangle and side. The
original assembly encoding reads those same indices; no host finder,
face table or common vertex assignment is reconstructed.
-/
theorem host_face (prepared : FineWords path common retained fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices) {meshes : fineIdentified.Meshes}
    (assembly : CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence meshes)
    (source : Fin cycle.edges.length) (native : Fin prepared.count) :
    let selected := prepared.get source
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
    (assembly.triangulation.faces
      (assembly.encode (boundary.occurrence selected.source.position).face host.owner.position)).edge
        host.owner.first = VertexSewing.OrientedEdge.map
          (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge := by
  intro selected host
  exact (assembly.edge_encode (boundary.occurrence selected.source.position).face
    host.owner.position host.owner.first).trans
      (congrArg (VertexSewing.OrientedEdge.map
        (fineIdentified.cellMap (boundary.occurrence selected.source.position).face)) host.face_side)

/-- The complete ordered saved host table is the same ordered table of actual directed triangle occurrences.

Each source and native child keeps its original host's face and side. The
pointwise original face law is transported through the two finite tables;
repeated images preserve their separate original occurrences.
-/
theorem host_faces (prepared : FineWords path common retained fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices) {meshes : fineIdentified.Meshes}
    (assembly : CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence meshes) :
    (List.ofFn (fun source : Fin cycle.edges.length =>
      List.ofFn (fun native : Fin prepared.count =>
        let selected := prepared.get source
        let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
        (assembly.triangulation.faces
          (assembly.encode (boundary.occurrence selected.source.position).face host.owner.position)).edge
            host.owner.first))).flatten =
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten :=
  congrArg List.flatten (OfFn.Basic.ofFn_congr (fun source =>
    OfFn.Basic.ofFn_congr (fun native => prepared.host_face fineIdentified assembly source native)))

end FineWords

end SpatialRefinement

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
