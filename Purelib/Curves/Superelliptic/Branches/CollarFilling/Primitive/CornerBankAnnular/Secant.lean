module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterSecant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanEndpoints
import Purelib.Data.Gaussian.Norm.Basic

/-! # The short side of the actual signed annular fan corner bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

set_option cleanup.letToHave false in
/-- Statement that the original annular corner bank reads the paid short side in its saved triangle order. -/
@[expose] public def fan_corner_secant_normSqStatement : Prop :=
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
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    (request : AnnularQuery.FanSecantRequest G cap index fan) (sampleStage : Nat),
    request.stage ≤ sampleStage →
    let entry := AnnularQuery.fanEntry G cap index fan
    let position := Fin.cast G.collar.count_eq index
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
    let native := cap.annularIndex index fan.castSucc
    let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
    normSq (point 1 - point 0) ≤ (short * (entry.right - entry.left)) ^ 2

set_option cleanup.letToHave false in
/-- The original annular corner bank reads the paid short side in its saved triangle order. -/
public theorem fan_corner_secant_normSq : fan_corner_secant_normSqStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap bank index fan request
    sampleStage later _entry position _short native point
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := by decide
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := by decide
  let first := prepareAnnular G cap ⟨index, fan.castSucc⟩ 0 0 zero zero
  let second := prepareAnnular G cap ⟨index, fan.castSucc⟩ 1 0 one zero
  have firstRead : point 0 = first.2.2.input.sample sampleStage :=
    chartParameter_annular G cap bank index fan.castSucc 0 sampleStage
  have secondRead : point 1 = second.2.2.input.sample sampleStage :=
    chartParameter_annular G cap bank index fan.castSucc 1 sampleStage
  have clocks := AnnularQuery.fan_outer_corner_parameters G cap index fan zero one
  have span := AnnularQuery.AtParameters.outer_secant_normSq G position second first
    clocks.2 clocks.1 request later later
  exact (congrArg₂ (fun second first => normSq (second - first)) secondRead firstRead).trans_le span

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
