module

public import Purelib.Data.Fin.Family

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.Host
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularReadings
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.HostImages
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Data.Fin.Product.Code
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples

/-! # Compare the original cap and ordinary queries of one directed outer fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin.Product
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Exteriors.Sewing.Vertices.Meshes (Incidence)

set_option cleanup.letToHave false in
/-- The actual two-query comparison at a native outer fan and its complementary ordinary clock. -/
@[expose] public def OuterFanComparison : Type 3 :=
  ∀
    {sheets : Nat}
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
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
    {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

    {meshes : fineIdentified.Meshes}
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1)
    (capQuery : @OuterFanPoint sheets DegreeShape curve neighborhoods higher original domains faces frames
      edges cells refined
      exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine fineExteriors
      fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes blockTotal
      blockTotal_eq block G blockSize_eq cap index fan time unit zero)
    (_retains : CellMeshes.Refinement.Retains refined fine)
    (retained : CellMeshes.Refinement.Coordinates fine) (assembly : Incidence meshes)
    (capImages ordinaryImages : CoherentNamed × CoherentNamed)
    (_ordinary : {point : @OuterFanHostPoint sheets DegreeShape curve neighborhoods higher original domains faces frames
      edges cells refined
      exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine fineExteriors
      fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes blockTotal
      blockTotal_eq block G blockSize_eq cap meshes index fan retained assembly (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit) //
      ordinaryImages =
        (CoherentNamed.ofApproximation point.get.input.toApproximation,
          CoherentNamed.ofApproximation point.get.geometric.toApproximation)})
    (_fineSamples : @PreparedCap.FanSamples sheets DegreeShape curve neighborhoods higher original domains faces frames
      edges cells refined
      exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine fineExteriors
      fineSewing fineVertices cycle start requested square overlaps fineIdentified blockCount blockSizes blockTotal
      blockTotal_eq block G blockSize_eq cap index fan (1 - time) (EdgeBank.Entry.orientedTime_inside true unit))
    (_capImageRead : capImages = capQuery.2.2.image),
    NamedEquivalent capImages.1.name ordinaryImages.1.name ×
      NamedEquivalent capImages.2.name ordinaryImages.2.name

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
