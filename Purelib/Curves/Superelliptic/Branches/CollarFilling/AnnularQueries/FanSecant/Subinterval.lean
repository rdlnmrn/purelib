module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanEndpoints
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterSecant
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Tactic.Ring

/-! # The paid span of the original annular fan at a fixed normalized step -/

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

/-- Retarget the same selected secant allowance and retain its exact stage. -/
private def selection_at_target {scale first last : Fraction.Rational} {current : Nat}
    (read : first = last) (retained : Geometric.Search.Selection scale current first) :
    {selection : Geometric.Search.Selection scale current last // selection.stage = retained.stage} := by
  cases read
  exact ⟨retained, rfl⟩

/-- Quartic half-allowance scalar used by fixed-step outer fan secant requests. -/
@[expose] public def secantStepCost (gap : Fraction.Rational) : Fraction.Rational :=
  ((gap ^ 2) ^ 2) / 2

set_option cleanup.letToHave false in
/-- Closed statement reusing a paid fixed-step secant request on the original outer fan at two normalized clocks. -/
@[expose] public def FanOuterFixedStepSecantNormSqStatement : Prop :=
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
    {firstTime lastTime step : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (first : AnnularQuery G cap ⟨index, fan.castSucc⟩ firstTime 0 firstUnit zeroUnit)
    (last : AnnularQuery G cap ⟨index, fan.castSucc⟩ lastTime 0 lastUnit zeroUnit)
    (_sameStep : lastTime - firstTime = step) (firstStage lastStage : Nat),
    let entry := fanEntry G cap index fan
    let row := Fin.cast G.collar.count_eq index
    let chord := BoundaryCurve.chord G.polygon row
    let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G row
    let cost (gap : Fraction.Rational) := secantStepCost gap
    let allowance := cost ((chord.parameter entry.right - chord.parameter entry.left) * step)
    ∀ (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage allowance),
      request.stage ≤ firstStage → request.stage ≤ lastStage →
      normSq (last.2.2.input.sample lastStage - first.2.2.input.sample firstStage) ≤
        (short * ((entry.right - entry.left) * step)) ^ 2

set_option cleanup.letToHave false in
/-- Reuse a paid fixed-step secant request on the original outer fan at two normalized clocks.

The signed step is the normalized last clock minus the first. The query
pair and both independently later input observations remain the original
ones. The retagged request keeps the same selected stage.
-/
public theorem fan_outer_fixed_step_secant_normSq : FanOuterFixedStepSecantNormSqStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan
    firstTime lastTime step firstUnit lastUnit zeroUnit first last sameStep firstStage lastStage
    entry row chord short cost allowance request firstLater lastLater
  let firstClock := entry.right + (entry.left - entry.right) * firstTime
  let lastClock := entry.right + (entry.left - entry.right) * lastTime
  have firstRead := fan_outer_clock_parameters G cap index fan firstTime firstUnit zeroUnit
  have lastRead := fan_outer_clock_parameters G cap index fan lastTime lastUnit zeroUnit
  have clockGap : firstClock - lastClock = (entry.right - entry.left) * step := by
    rw [← sameStep]
    unfold firstClock lastClock
    ring1
  have chordGap : chord.parameter firstClock - chord.parameter lastClock =
      (chord.parameter entry.right - chord.parameter entry.left) * step := by
    rw [← sameStep]
    unfold firstClock lastClock ParameterChord.parameter
    ring1
  have targetRead : allowance = cost (chord.parameter firstClock - chord.parameter lastClock) :=
    congrArg cost chordGap.symm
  let paid := selection_at_target (scale := 1) (current := G.retainedPath.sampling.stage)
    (first := allowance) (last := cost (chord.parameter firstClock - chord.parameter lastClock))
    targetRead request
  have firstPaid : paid.val.stage ≤ firstStage := paid.property.trans_le firstLater
  have lastPaid : paid.val.stage ≤ lastStage := paid.property.trans_le lastLater
  have bound := AtParameters.outer_secant_normSq G row last first
    (left := lastClock) (right := firstClock) lastRead firstRead paid.val lastPaid firstPaid
  exact bound.trans_eq (congrArg (fun gap => (short * gap) ^ 2) clockGap)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
