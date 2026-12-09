module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.PaidBase.Payment
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates

/-! # Pay the actual native outer fan base against its complementary host clock -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Fin.Product
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve

variable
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

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open BoundaryCurve.Preparation.StripCoordinate (ExactBasePayment)

set_option cleanup.letToHave false in
/-- Pay the original branch base at the held native fan clock against its exact directed host. -/
public def prepareOuterFanBasePayment
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1)
    (capQuery : OuterFanPoint G cap index fan time unit zero)
    (inputStart hostStart : Nat) (target : Rational) (positive : 0 < target) :
    let polygon := G.polygon
    let collar := G.collar
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    let spatial := outer.spatial
    let words := outer.words
    let host := entry.hostPoint fine spatial words (1 - time)
    NamedEquivalent capQuery.2.2.image.1.name (Named.exact host) →
      ExactBasePayment capQuery.2.2 host inputStart hostStart target := by
  intro polygon collar outer entry spatial words host matched
  exact capQuery.2.2.prepareExactBasePayment matched inputStart hostStart target positive

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
