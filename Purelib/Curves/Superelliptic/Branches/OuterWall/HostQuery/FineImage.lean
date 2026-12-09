module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild


public import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Ordinary
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.HostImages
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges

/-! # Named images of the attached cap and its original ordinary outer side -/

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

universe u

/-- Read the same payload at equal original image pairs. -/
private def transport_image_payload {left right : CoherentNamed × CoherentNamed}
    (payload : CoherentNamed × CoherentNamed → Type u) (readback : left = right)
    (value : payload right) : payload left :=
  Eq.mpr (congrArg payload readback) value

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
/-- Compare both original ordinary images to the same supplied signed samples. -/
def compare_fine_image
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retained : CellMeshes.Refinement.Coordinates fine) (assembly : Incidence meshes)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (initial : CoherentNamed × CoherentNamed)
    (ordinary : {query : entry.HostQuery spatial words retained assembly time unit //
      initial = (CoherentNamed.ofApproximation query.get.input.toApproximation,
        CoherentNamed.ofApproximation query.get.geometric.toApproximation)})
    (coordinates : entry.FineCoordinates spatial words)
    (samples : entry.FineSamples spatial words coordinates time unit) :
    NamedEquivalent initial.1.name (Named.exact (entry.hostPoint fine spatial words time)) ×
      NamedEquivalent initial.2.name (entry.fineValue fine spatial words coordinates time unit samples).name := by
  obtain ⟨query, readback⟩ := ordinary
  let payload (images : CoherentNamed × CoherentNamed) : Type _ :=
    NamedEquivalent images.1.name (Named.exact (entry.hostPoint fine spatial words time)) ×
      NamedEquivalent images.2.name (entry.fineValue fine spatial words coordinates time unit samples).name
  let compared : payload (CoherentNamed.ofApproximation query.get.input.toApproximation,
      CoherentNamed.ofApproximation query.get.geometric.toApproximation) :=
    entry.ordinary_host_images spatial words retained assembly time unit query coordinates samples
  exact (show payload initial from transport_image_payload (left := initial)
    (right := (CoherentNamed.ofApproximation query.get.input.toApproximation,
      CoherentNamed.ofApproximation query.get.geometric.toApproximation)) payload readback compared)

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
