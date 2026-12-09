module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges

/-! # Ambient membership of the retained fine subdivision host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.BoundaryCurve
namespace RefinedEntry

open ParameterPath.SpatialRefinement (FineWords)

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
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

variable {fineSewing : fineExteriors.Sewing} {fineVertices : VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}

set_option cleanup.letToHave false in
/-- The original host at a unit clock lies in the grid ambient of its own assembled query.

The source query reads the same native host and directed point. Its
original leaf and grid-cell inclusions pay ambient membership.
-/
public theorem hostPoint_inside_ambient_of_query
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retained : CellMeshes.Refinement.Coordinates fine) (assembly : Incidence meshes)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let selected := words.get (row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    CellMeshes.Refinement.Coordinates.SourceQuery fine retained assembly
      (CellMeshes.Refinement.Coordinates.sourceOfHost fine assembly cell host) time unit →
      domains.val.bank.ambient.Contains (entry.hostPoint fine spatial words time) := by
  intro selected globalPosition cell host query
  have read : query.get.input.sample 0 = entry.hostPoint fine spatial words time :=
    CellMeshes.Refinement.Coordinates.sourceOfHost_input_sample fine (retained := retained) (assembly := assembly)
      (cell := cell) (host := host) (unit := unit) query 0
  have inside := CellMeshes.Refinement.Coordinates.source_input_inside_ambient fine query 0
  exact (congrArg domains.val.bank.ambient.Contains read).mp inside

end RefinedEntry
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
