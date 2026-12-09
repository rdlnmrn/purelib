module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction

/-! The same exact first corner through its original clocks on a retained annular fan. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Polygon.Collar
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

/-- Outer triangle clock zero selects the right endpoint independently of its other clock. -/
private theorem outer_clock_zero (left right inner : Fraction.Rational) :
    outerTriangleParameters left right 0 inner = (right, 1) := by
  unfold outerTriangleParameters
  exact Prod.ext (by ring1) (by ring1)

/-- Closed statement that both canonical zero-outer queries read the same original annular fan corner sample. -/
@[expose] public def FanZeroOuterSampleStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (first last : Fraction.Rational)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (stage : Nat),
    (prepareAnnular G cap ⟨index, fan.castSucc⟩ 0 first zeroUnit firstUnit).2.2.input.sample stage =
      (prepareAnnular G cap ⟨index, fan.castSucc⟩ 0 last zeroUnit lastUnit).2.2.input.sample stage

set_option cleanup.letToHave false in
/-- Both canonical zero-outer queries read the same original annular fan corner sample.

A radial route may reach the first corner with inner clock one.
The stationary first corner uses inner clock zero, and both paths
use the identical parent packet query at the chosen stage.
-/
public theorem fan_zero_outer_sample : FanZeroOuterSampleStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan first last
    zeroUnit firstUnit lastUnit stage
  have left := annularParameters_fan G cap index fan 0 first zeroUnit firstUnit
  have right := annularParameters_fan G cap index fan 0 last zeroUnit lastUnit
  have same := left.trans ((outer_clock_zero _ _ first).trans ((outer_clock_zero _ _ last).symm.trans right.symm))
  exact prepareAnnular_input_sample_eq G cap index fan.castSucc fan.castSucc
    (firstOuter := 0) (firstInner := first) (lastOuter := 0) (lastInner := last)
    (firstOuterUnit := zeroUnit) (firstInnerUnit := firstUnit)
    (lastOuterUnit := zeroUnit) (lastInnerUnit := lastUnit) same stage

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
