module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.OuterFan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.FineImages
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples

/-! # Original outer fan corner names in the signed fine host samples -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank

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

open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

/-- Compare both saved start corner names to the original fine host at the reflected clock.

The corner bank supplies the actual annular query, and both comparisons
consume the same retained fine coordinates and sample.
-/
public def compareOuterFanStart
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (samples : PreparedCap.FanSamples G cap index fan (1 - 0)
      (EdgeBank.Entry.orientedTime_inside true unit)) :=
  @AnnularQuery.compareOuterFanFineImages sheets DegreeShape curve neighborhoods higher original
    domains faces frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
    continuations lifted base common fine fineExteriors fineSewing fineVertices cycle start requested square
    overlaps fineIdentified blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap
    index fan 0 unit zero _ (outerFanStart G cap bank index fan unit zero)
    (outerFanStart_image G cap bank index fan unit zero) retains samples.1 samples.2

/-- Compare both saved finish corner names to the original fine host at the reflected clock.

The corner bank supplies the actual annular query, and both comparisons
consume the same retained fine coordinates and sample.
-/
public def compareOuterFanFinish
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (samples : PreparedCap.FanSamples G cap index fan (1 - 1)
      (EdgeBank.Entry.orientedTime_inside true unit)) :=
  @AnnularQuery.compareOuterFanFineImages sheets DegreeShape curve neighborhoods higher original
    domains faces frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
    continuations lifted base common fine fineExteriors fineSewing fineVertices cycle start requested square
    overlaps fineIdentified blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap
    index fan 1 unit zero _ (outerFanFinish G cap bank index fan unit zero)
    (outerFanFinish_image G cap bank index fan unit zero) retains samples.1 samples.2

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
