module

public import Purelib.Curves.Superelliptic.Branches.Collars

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource.Readback

public import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Ordinary
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.HostImages
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Images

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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

namespace CollarPreparation

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole} {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {start : Nat} {requested : Fraction.Rational}
  {square : Purelib.Geometry.Rational.Box} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount}

/-- The original cap face and corresponding ordinary host selected by this retained collar row. -/
@[expose] def OuterSourcePositions
    (row : CollarPreparation boundary identified start requested square)
    {blockSize_eq : row.geometry.collar.count = blockSizes block.val}
    (cap : PreparedCap row.geometry common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin row.geometry.collar.count) (fan : Fin (cap.interior + 1))
    {meshes : fineIdentified.Meshes} (assembly : Incidence meshes) : Type :=
    {face : Fin cap.triangles.length // face = cap.annularIndex index fan.castSucc} ×
      {native : SourceEdge assembly.count //
        native = @outerFanHostSource
          sheets DegreeShape curve neighborhoods higher original domains faces frames edges
          cells refined exteriors neighbors hole sewing vertices identified boundary common fine fineExteriors
          fineSewing fineVertices start requested square fineIdentified blockCount blockSizes blockTotal blockTotal_eq
          block row blockSize_eq cap index fan meshes assembly}

set_option cleanup.letToHave false in
/-- Read the original bounded cap face and directed host once on the retained outer fan. -/
def prepareOuterSourcePositions
    (row : CollarPreparation boundary identified start requested square)
    {blockSize_eq : row.geometry.collar.count = blockSizes block.val}
    (cap : PreparedCap row.geometry common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin row.geometry.collar.count) (fan : Fin (cap.interior + 1))
    {meshes : fineIdentified.Meshes} (assembly : Incidence meshes) :
    @OuterSourcePositions sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells
      refined exteriors neighbors hole sewing vertices identified boundary common fine fineExteriors fineSewing
      fineVertices
      start requested square fineIdentified blockCount blockSizes blockTotal blockTotal_eq block row blockSize_eq
      cap index fan meshes assembly :=
  let G := row.geometry
  let polygon := G.polygon
  let collar := G.collar
  let outer := cap.subdivisionTail
  let entry := BoundaryCurve.OuterSubdivision.fanEntry polygon collar cap.stages.interior outer.indexed index fan
  let face : Fin cap.triangles.length := cap.annularIndex index fan.castSucc
  let native : SourceEdge assembly.count := entry.hostSource outer.spatial outer.words assembly
  let nativeReadback := @outerFanHostSource_eq
    sheets DegreeShape curve neighborhoods higher original domains faces frames edges
    cells refined exteriors neighbors hole sewing vertices identified boundary common fine fineExteriors
    fineSewing fineVertices start requested square fineIdentified blockCount blockSizes blockTotal blockTotal_eq
    block row blockSize_eq cap index fan meshes assembly
  ⟨⟨face, rfl⟩, ⟨native, nativeReadback⟩⟩

end CollarPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
