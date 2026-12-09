module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.HostImages
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Transport

/-! # Restage a retained ordinary query at its exact host and clock -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open PuncturedFaces
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.SpatialRefinement (FineWords)
open Collar.SeparatedBalancedPreparation (AnnularQuery PreparedCap)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.RefinedEntry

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
/-- Read the exact same whole-face query at the selected host and display clock.

The equality of native source occurrences includes both directed
corners. Transport preserves the original input and root programs.
-/
def restageHost
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retained : CellMeshes.Refinement.Coordinates fine) (assembly : Incidence meshes)
    {source : SourceEdge assembly.count} {time later : Fraction.Rational}
    {unit : 0 ≤ time ∧ time ≤ 1} {laterUnit : 0 ≤ later ∧ later ≤ 1}
    (actual : Coordinates.SourceQuery fine retained assembly source time unit)
    (same : source = entry.hostSource spatial words assembly)
    (clock : time = later) :
    {query : entry.HostQuery spatial words retained assembly later laterUnit //
      query.get.input = actual.get.input ∧ query.get.geometric = actual.get.geometric} :=
  Coordinates.SourceQuery.transport fine (last := entry.hostSource spatial words assembly)
    (laterUnit := laterUnit) actual same clock

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
