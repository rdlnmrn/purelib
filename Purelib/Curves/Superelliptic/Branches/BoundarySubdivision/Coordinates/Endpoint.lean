module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Endpoints of the original signed outer child and its saved fine host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Framed (ChartDomains)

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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
  {polygon : Polygon path}

namespace RefinedEntry

variable {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- Read the initial lifted vertex of the same retained fine child. -/
@[expose] public def hostStart
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) :
    let selected := words.get (row polygon entry.parent.index)
    Fin (fine.mesh (boundary.occurrence selected.source.position).face).vertices.count :=
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  host.edge.start

/-- The saved host's zero clock is its actual original initial coordinate. -/
public theorem hostPoint_zero
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) :
    let selected := words.get (row polygon entry.parent.index)
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    entry.hostPoint fine spatial words 0 = mesh.vertices.coordinate (entry.hostStart spatial words) := by
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  let base := (fine.mesh (boundary.occurrence selected.source.position).face).vertices.coordinate
  exact Affine.line_zero (base host.edge.start) (base host.edge.finish - base host.edge.start)

set_option cleanup.letToHave false in
/-- The actual signed zero sample agrees with the same retained host's initial root program.

The original sample family keeps its actual inverse and incoming label.
The saved host readback identifies the same indexed signed edge, and its
initial vertex uses that retained label at the exact original coordinate.
-/
public def fineValue_zero_equivalent
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (coordinates : entry.FineCoordinates spatial words)
    (unit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (samples : entry.FineSamples spatial words coordinates 0 unit) :
    let selected := words.get (row polygon entry.parent.index)
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    NamedEquivalent (entry.fineValue fine spatial words coordinates 0 unit samples).name
      (mesh.vertices.value (entry.hostStart spatial words)).name := by
  let source := words.get (row polygon entry.parent.index)
  let word := source.subdivision
  let pos := entry.finePosition spatial words
  let child := word.selected pos
  let sheet := word.incoming pos
  let occurrence := boundary.occurrence source.source.position
  let mesh := fine.mesh occurrence.face
  let moves := fine.moves occurrence.face
  let budget := (cells.get occurrence.face).budget.withDepthFloor (cells.get occurrence.face).comparison.floor
    |>.withDepthFloor (cells.depth + common)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast source.hosts_count.symm globalPosition
  let host := source.hosts.get hostPosition
  have samePosition : Fin.cast source.hosts.count_eq.symm pos = hostPosition := Fin.ext rfl
  have indexed := (congrArg (fun index => (source.hosts.get index).edge) samePosition).symm.trans
    (source.host_edge_at pos)
  let point := (EdgeBank.signedKey child.1 child.2).1
  let member := child.1.signedFirstMember child.2
  have start : host.edge.start = mesh.vertices.index point member sheet :=
    (congrArg OrientedEdge.start indexed).trans (child.1.indexedEdge_endpoints child.2 sheet).1
  have target := (congrArg mesh.vertices.value start).trans (mesh.vertices.value_index point member sheet)
  let image := EdgeBank.Entry.SignedSamples.source_equivalent budget mesh moves child.1
    (word.selected_member pos) coordinates child.2 sheet samples
  exact image.transport rfl (congrArg CoherentNamed.name target).symm

end RefinedEntry

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
