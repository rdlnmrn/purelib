module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error
public import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanEndpoints
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterSecant
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
import Purelib.Geometry.Rational.Box.Bounds

/-! # Width-dependent branch density at the retained outer fan endpoints -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Fraction.Order

set_option cleanup.letToHave false in
/-- Closed statement that the original directed outer fan side pays the branch density error from its anchor. -/
@[expose] public def fan_outer_reading_error_from_startStatement : Prop :=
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
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (first : AnnularQuery G cap ⟨index, fan.castSucc⟩ 0 0 zeroUnit zeroUnit)
    (last : AnnularQuery G cap ⟨index, fan.castSucc⟩ 1 0 oneUnit zeroUnit)
    (request : FanSecantRequest G cap index fan)
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {centerStage : Nat}
    (model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage)
    {firstStage lastStage : Nat},
    request.stage ≤ firstStage → request.stage ≤ lastStage →
    ∀ (firstPointStage lastPointStage : Nat),
      let entry := fanEntry G cap index fan
      let row := Fin.cast G.collar.count_eq index
      let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G row
      let region := overlaps.cap.box
      let anchor := first.2.2.coordinateAt firstStage
      let coordinate := last.2.2.coordinateAt lastStage
      let point := last.2.2.input.sample lastStage
      let baseReading := anchor.paidReading firstPointStage
      normSq (model.readingAt coordinate lastPointStage -
        (sheets : Canonical) * ((curve.clearedPolynomial coefficients rows baseReading).eval point /
          model.derivative.eval baseReading)) ≤
        Curve.RowPolynomials.BranchPolynomial.errorGain rows overlaps.cap.neighborhoods
          (faces.holes[hole.val]'hole.isLt).index region *
          (powerSlope region.normSqBound sheets * (short * (entry.right - entry.left)) ^ 2 +
            quarterRadius 1 lastPointStage + quarterRadius 1 firstPointStage)

set_option cleanup.letToHave false in
/-- The original directed outer fan side pays the branch density error from its initial anchor.

Both endpoints use their saved strip coordinates and the original annular secant request.
The base coordinate is frozen at the initial paid endpoint, while the terminal parameter
keeps its own observation stage and both inverse evaluations keep their separate residual stages.
-/
public theorem fan_outer_reading_error_from_start : fan_outer_reading_error_from_startStatement := by
  intro sheets _DegreeShape _curve _neighborhoods _higher _original _domains faces _frames _edges _cells _refined
    _exteriors _neighbors hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan zeroUnit oneUnit first last request
    _coefficients rows _centerStage model firstStage lastStage firstLater lastLater firstPointStage lastPointStage
    _entry row _short region anchor coordinate point _baseReading
  have clocks := fan_outer_corner_parameters G cap index fan zeroUnit oneUnit
  have span := AtParameters.outer_secant_normSq G row last first clocks.2 clocks.1 request lastLater firstLater
  have firstOuter : first.1.val.val.2 = 1 :=
    (congrArg (fun parameters => parameters.val.2) first.1.property).trans (congrArg Prod.snd clocks.1)
  have lastOuter : last.1.val.val.2 = 1 :=
    (congrArg (fun parameters => parameters.val.2) last.1.property).trans (congrArg Prod.snd clocks.2)
  have anchorInside : region.Contains (first.2.2.input.sample firstStage) :=
    first.2.2.outer_inside firstOuter firstStage
  have pointInside : region.Contains point := last.2.2.outer_inside lastOuter lastStage
  have powers := normSq_pow_sub_pow_le region.normSqBound_nonneg sheets
    (region.normSq_le_normSqBound pointInside) (region.normSq_le_normSqBound anchorInside)
  have motion := powers.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct span
    (powerSlope_nonnegative region.normSqBound_nonneg sheets))
  have paid := model.readingAt_error_from_anchor region coordinate anchor pointInside lastPointStage firstPointStage
  have gain := Curve.RowPolynomials.BranchPolynomial.errorGain_positive rows overlaps.cap.neighborhoods
    (faces.holes[hole.val]'hole.isLt).index region
  exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct motion (Basic.le_refl _)) (Basic.le_refl _))
    gain.le)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
