module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Chains
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle.Link
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Chain.PathBoundary

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-!
# The same saved cap's actual ordinary host chain

The cap's original subdivision suffix retains its FineWords bank. Reading
that bank links its same coarse return orbit to actual fine host paths,
without constructing another subdivision, source word or triangle owner.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Fin.Cyclic
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

open ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle base} {start : Nat} {overlaps : BranchOverlaps cycle start}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

open ParameterPath.SpatialRefinement (FineWords)

/-- Read the same fine source-word and triangle-host bank stored in the supplied cap's original subdivision suffix. -/
@[expose] def words
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    FineWords path common prepared.subdivisionTail.spatial fine fineExteriors :=
  prepared.subdivisionTail.words

/-- The cap's saved fine sources are the exact ordered blocks of its same original coarse return orbit. -/
theorem coarse_link
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    List.ofFn (fun source : Fin cycle.edges.length => (prepared.words.get source).source) =
      (List.ofFn (fun position : Fin cycle.orbit.labels.length =>
        lifted.sources (cycle.linkLabel position))).flatten :=
  prepared.words.sources_link

/-- The actual saved cap host word has its same original common vertex as both endpoints.

The witness is the first retained host's actual start vertex. The original
refinement-retention fact is consumed as supplied, and every ordered
source/native occurrence remains in the exact word displayed below.
-/
theorem host_closed
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (retains : CellMeshes.Refinement.Retains refined fine) :
    ∃ anchor : Fin fineVertices.count,
      PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
        (List.ofFn (fun source : Fin cycle.edges.length =>
          List.ofFn (fun native : Fin prepared.words.count =>
            let selected := prepared.words.get source
            let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
            VertexSewing.OrientedEdge.map
              (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten
        anchor anchor := by
  have positive : 0 < cycle.edges.length :=
    (Nat.mul_pos cycle.orbit.labels_positive boundary.positive).trans_eq cycle.length.symm
  let selected := prepared.words.get ⟨0, positive⟩
  let first : Fin prepared.words.count := ⟨0, prepared.words.count_pos⟩
  let anchor := fineIdentified.cellMap (boundary.occurrence selected.source.position).face
    (selected.hosts.get (Fin.cast selected.hosts_count.symm first)).edge.start
  exact ⟨anchor, prepared.words.host_word_closed retains fineIdentified positive⟩

/-- The same cap's complete actual ordinary host word has zero pointwise integral vertex boundary. -/
theorem host_boundary
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (retains : CellMeshes.Refinement.Retains refined fine) (vertex : Fin fineVertices.count) :
    PathBoundary.wordBoundaryAt Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.words.count =>
          let selected := prepared.words.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten
      vertex = 0 :=
  prepared.words.host_word_boundary retains fineIdentified vertex

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
