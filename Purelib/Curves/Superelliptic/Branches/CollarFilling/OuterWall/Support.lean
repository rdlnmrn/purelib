module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Parameters.Fibre
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support
import Purelib.Geometry.Rational.Box.Refinement

/-! # The physical outer fan lies in the retained fixed-slope model support -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Purelib.Polynomial.Dense.Gaussian

/-- Closed statement that every outer fan observation lies in the fixed model support and away from zero. -/
@[expose] public def FanOuterFixedSlopeReadingInsideStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (query : AnnularQuery G cap ⟨index, fan.castSucc⟩ time 0 unit zeroUnit)
    {modelSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : modelSource.FixedSlopeSupport higher)
    (_radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius) (stage : Nat),
    support.cap.box.Contains (query.2.2.input.sample stage) ∧
      query.2.2.input.sample stage ≠ 0

set_option cleanup.letToHave false in
/-- Every actual outer fan observation remains in the same fixed model support and away from zero.

The original physical radius pays the model support inclusion. The
outer fibre clock supplies both membership and apartness of the same
held strip input at the supplied stage.
-/
public theorem fan_outer_fixedSlope_reading_inside : FanOuterFixedSlopeReadingInsideStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zeroUnit
    query modelSource support radiusBound stage
  have clock := fan_outer_fibre G cap index fan time unit zeroUnit query
  have physical := query.2.2.outer_inside clock stage
  have gap := overlaps.cap.strict_support_of_twice_radius_le support.cap radiusBound
  exact ⟨(Geometry.Rational.Box.Refinement.StrictInterior.refines gap.1).contains physical,
    query.2.2.outer_nonzero clock stage⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
