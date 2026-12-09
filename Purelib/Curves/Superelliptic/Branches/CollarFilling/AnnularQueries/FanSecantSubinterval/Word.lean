module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant.Subinterval
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Data.Vector.Dependent
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Bounds
import Purelib.Tactic.Ring

/-! # One secant request for the retained outer fan word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces
open Purelib.Approximation.Rational

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Riemann.Branches.ClearSheetContinuation

/-- Changing only a secant request's equal target preserves its selected stage. -/
private def same_target_request {current : Nat} {shared target : Fraction.Rational}
    (read : shared = target) (request : Geometric.Search.Selection 1 current shared) :
    {retained : Geometric.Search.Selection 1 current target // retained.stage = request.stage} := by
  cases read
  exact ⟨request, rfl⟩

/-- Squared dyadic endpoint span at a subdivision depth. -/
@[expose] public def fanWordSquare (left right : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  quarterRadius ((right - left) ^ 2) depth

/-- Quartic half-allowance scalar used by outer fan word secant requests. -/
@[expose] public def fanWordAllowance (length square : Fraction.Rational) : Fraction.Rational :=
  ((length ^ 2 * square) ^ 2) / 2

/-- Squared outer secant bound for one normalized fan word step. -/
@[expose] public def fanWordSecantBound (short left right step : Fraction.Rational) : Fraction.Rational :=
  ((short * (right - left)) * step) ^ 2

/-- Express the polynomial secant request in the common squared width of its word. -/
private theorem secant_allowance_eq (length step square : Fraction.Rational) (read : step ^ 2 = square) :
    fanWordAllowance length square = secantStepCost (length * step) := by
  unfold fanWordAllowance secantStepCost
  apply congrArg (fun width : Fraction.Rational => width ^ 2 / 2)
  rw [← read]
  ring1

/-- Reassociate the squared outer secant bound for a normalized fan word step. -/
private theorem secant_bound_eq (short left right step : Fraction.Rational) :
    (short * ((right - left) * step)) ^ 2 = fanWordSecantBound short left right step :=
  congrArg (· ^ 2) (Fraction.Field.mul_assoc short (right - left) step).symm

set_option cleanup.letToHave false in
/-- Closed statement that one retained secant selection pays every actual adjacent cap sample of the fan word. -/
@[expose] public def FanOuterWordSecantNormSqStatement : Prop :=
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
    {depth : Nat} {left right : Subdivision.Endpoint} (word : Subdivision.EndpointWord depth left right)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (queries : DependentVector (fun position : Fin word.val.length =>
      AnnularQuery G cap ⟨index, fan.castSucc⟩ (word.get position).parameter 0 (word.get position).inside zeroUnit))
    (stage : Fin word.val.length → Nat),
    let entry := fanEntry G cap index fan
    let row := Fin.cast G.collar.count_eq index
    let chord := BoundaryCurve.chord G.polygon row
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G row
    let length := chord.parameter entry.right - chord.parameter entry.left
    let square := fanWordSquare left.parameter right.parameter depth
    let allowance := fanWordAllowance length square
    ∀ (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage allowance),
      (∀ position, request.stage ≤ stage position) →
      ∀ edge : Fin (Subdivision.dyadicEdges depth left right).length,
        let before := word.leftIndex edge
        let after := word.rightIndex edge
        let step := (word.get after).parameter - (word.get before).parameter
        normSq ((queries.get after).2.2.input.sample (stage after) -
          (queries.get before).2.2.input.sample (stage before)) ≤
          fanWordSecantBound short entry.left entry.right step

set_option cleanup.letToHave false in
/-- One retained secant selection pays every actual adjacent cap sample of the original fan word.

Each query remains at its original bounded position on the same fan.
Its independent sample stage only needs to follow the same shared
selection. Every edge reads both adjacent values from that existing bank.
-/
public theorem fan_outer_word_secant_normSq : FanOuterWordSecantNormSqStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested _square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan depth left right
    word zeroUnit queries stage entry row chord short length square allowance request paid edge before after step
  have leftRead := congrArg Subdivision.Endpoint.parameter (word.get_leftIndex edge)
  have rightRead := congrArg Subdivision.Endpoint.parameter (word.get_rightIndex edge)
  let occurrence := (Subdivision.dyadicEdges depth left right).get edge
  have childWidth := Subdivision.dyadicEdges_parameterSquare depth left right occurrence
    (List.getElem_mem edge.isLt)
  have stepWidth : step ^ 2 = square :=
    (congrArg (· ^ 2) (congrArg₂ (· - ·) rightRead leftRead)).trans childWidth
  let retained := same_target_request (current := G.retainedPath.sampling.stage)
    (secant_allowance_eq length step square stepWidth) request
  have beforePaid := retained.property.trans_le (paid before)
  have afterPaid := retained.property.trans_le (paid after)
  have measured := fan_outer_fixed_step_secant_normSq G cap index fan
    (word.get before).inside (word.get after).inside zeroUnit (queries.get before) (queries.get after)
    (step := step) rfl (stage before) (stage after) retained.val beforePaid afterPaid
  exact measured.trans_eq (secant_bound_eq short entry.left entry.right step)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
