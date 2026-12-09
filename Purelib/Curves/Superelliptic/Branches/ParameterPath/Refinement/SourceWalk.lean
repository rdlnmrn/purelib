module

import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Chains
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Joins
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The retained branch host walk in the original ordinary face assembly -/

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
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
namespace ParameterPath.SpatialRefinement.FineWords

open CellMeshes.Refinement

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested} {common : Nat}
  {retained : SpatialRefinement path (common - path.sampling.depth)}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing} {fineVertices : VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}

variable (words : FineWords path common retained fine fineExteriors)
  (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence meshes)

/-- Read the original ordinary source address of one actual fine host occurrence.

The coarse source and bounded child select the existing retained host.
Its exact local face and ordered corners are injected into the same
ordinary face assembly.
-/
@[expose] def ordinarySource (source : Fin cycle.edges.length) (child : Fin words.count) :
    SourceEdge assembly.count :=
  let selected := words.get source
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm child)
  let cell := (boundary.occurrence selected.source.position).face
  Coordinates.sourceOfHost fine assembly cell host

/-- The complete original signed source word, in the same coarse and child order as the cap's host bank. -/
def ordinarySources : List (SourceEdge assembly.count) :=
  (List.ofFn fun source => List.ofFn (ordinarySource words assembly source)).flatten

/-- The source word projects pointwise to the exact complete original common host edge word. -/
theorem ordinarySources_project :
    (ordinarySources words assembly).map (fun source => source.project assembly.triangulation.faces) =
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun child : Fin words.count =>
          let selected := words.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm child)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten := by
  let project := fun edge : SourceEdge assembly.count => edge.project assembly.triangulation.faces
  let block := fun source : Fin cycle.edges.length => List.ofFn (ordinarySource words assembly source)
  change (List.ofFn block).flatten.map project = _
  refine (Flatten.map_flatten project (List.ofFn block)).trans (congrArg List.flatten ?_)
  refine (OfFn.Basic.map_ofFn (function := block) (transform := List.map project)).trans ?_
  apply OfFn.Basic.ofFn_congr
  intro source
  refine (OfFn.Basic.map_ofFn (function := ordinarySource words assembly source) (transform := project)).trans ?_
  apply OfFn.Basic.ofFn_congr
  intro child
  exact Coordinates.sourceOfHost_project fine assembly
    (boundary.occurrence (words.get source).source.position).face
    ((words.get source).hosts.get (Fin.cast (words.get source).hosts_count.symm child))

/-- The original ordered ordinary sources of a branch cap form a closed projected walk.

Its anchor is the projected start of the very first saved host.
The proof uses the existing cyclic host joins of the retained fine bank.
-/
theorem ordinarySources_closed (retains : CellMeshes.Refinement.Retains refined fine)
    (positive : 0 < cycle.edges.length) :
    let first := ordinarySource words assembly ⟨0, positive⟩ ⟨0, words.count_pos⟩
    let anchor := (first.project assembly.triangulation.faces).start
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      ((ordinarySources words assembly).map (fun source => source.project assembly.triangulation.faces))
      anchor anchor := by
  let selected := words.get ⟨0, positive⟩
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm ⟨0, words.count_pos⟩)
  let cell := (boundary.occurrence selected.source.position).face
  let anchor := fineIdentified.cellMap cell host.edge.start
  let start := ((ordinarySource words assembly ⟨0, positive⟩ ⟨0, words.count_pos⟩).project
    assembly.triangulation.faces).start
  have same : start = anchor :=
    congrArg OrientedEdge.start (Coordinates.sourceOfHost_project fine assembly cell host)
  have closed := words.host_word_closed retains fineIdentified positive
  let read := fun edges : List (OrientedEdge fineVertices.count) =>
    PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor
  have sourced := Eq.mpr (congrArg read (ordinarySources_project words assembly)) closed
  exact (sourced.castStart same.symm).castFinish same.symm

end ParameterPath.SpatialRefinement.FineWords
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
