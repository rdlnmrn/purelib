module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.PaidBase.Payment
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.Observation
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Image
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.BasePayment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.FineImages

/-! # Single-point cap root-match and base payment independent of leaf models and rows -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces (CellMeshes)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.Polygon.BoundaryCurve.Preparation (StripCoordinate)
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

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

variable {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
  {square : Box} {overlaps : BranchOverlaps cycle start square}
  {fineIdentified : fineSewing.Vertices fineVertices}

variable {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  (G : SeparatedBalancedPreparation cycle overlaps requested)
  {blockSize_eq : G.collar.count = blockSizes block.val}
  (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

set_option cleanup.letToHave false in
/-- Prepare the root agreement and exact base reading payment at one outer-fan point. -/
public def prepareOuterFanCapPoint
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1)
    (capQuery : AnnularQuery.OuterFanPoint G cap index fan time unit zero)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineSamples : PreparedCap.FanSamples G cap index fan (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit))
    (baseTarget : Rational) (basePos : 0 < baseTarget) :
    let entry := AnnularQuery.fanEntry G cap index fan
    let outer := cap.subdivisionTail
    let reverseUnit := EdgeBank.Entry.orientedTime_inside true unit
    NamedEquivalent capQuery.2.2.input.toApproximation.toNamed
      (entry.fineValue fine outer.spatial outer.words fineSamples.1 (1 - time) reverseUnit fineSamples.2).name ×
    StripCoordinate.ExactBasePayment capQuery.2.2
      (entry.hostPoint fine outer.spatial outer.words (1 - time)) 0 0 baseTarget :=
  let names := @AnnularQuery.compareOuterFanFineImages sheets DegreeShape curve neighborhoods higher original
    domains faces frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
    continuations lifted base common fine fineExteriors fineSewing fineVertices cycle start requested square
    overlaps fineIdentified blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan
    time unit zero capQuery.2.2.image capQuery rfl retains fineSamples.1 fineSamples.2
  let basePayment := AnnularQuery.prepareOuterFanBasePayment G cap index fan time unit zero capQuery
    0 0 baseTarget basePos names.1
  ⟨names.2.transport capQuery.2.2.parameter_name rfl, basePayment⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
