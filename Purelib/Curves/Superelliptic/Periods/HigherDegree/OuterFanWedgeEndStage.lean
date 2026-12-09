module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.OuterFan
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanTargets
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Single-cap outer-fan endpoint observation stages -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces (CellMeshes)
open BranchGrid.PuncturedFaces.CellMeshes
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
  (BranchOverlaps)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery PreparedCap PreparedCapAt)

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.interior
  PreparedCapAt.annularIndex
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter

/-- Zero-binder unit-interval proof for `Subdivision.Endpoint.first`. -/
private theorem first_endpoint_inside_stage :
    0 ≤ Subdivision.Endpoint.first.parameter ∧ Subdivision.Endpoint.first.parameter ≤ 1 :=
  Subdivision.Endpoint.first.inside

/-- Zero-binder unit-interval proof for `Subdivision.Endpoint.last`. -/
private theorem last_endpoint_inside_stage :
    0 ≤ Subdivision.Endpoint.last.parameter ∧ Subdivision.Endpoint.last.parameter ≤ 1 :=
  Subdivision.Endpoint.last.inside

/-- Zero-binder positivity of `2 * outerFanWedgeLinTarget`, avoiding `by decide` in large theorem types. -/
public theorem outerFanWedge_two_mul_lin_pos (stepScale target : Rational) (targetPos : 0 < target) :
    0 < 2 * (outerFanWedgeLinTarget stepScale target targetPos).val :=
  Arithmetic.mul_pos_direct (by decide) (outerFanWedgeLinTarget stepScale target targetPos).property

/-- Zero-binder endpoint observation stage for two geometric approximation streams. -/
private def endStageOfStreams (sStart sFin : GeometricApproximation)
    (M diag target : Rational) (targetPos : 0 < target) : Nat :=
  let endT := outerFanEndGapTarget M diag target targetPos
  max (Selection.build sStart.errorScale sStart.errorScale_nonneg 0 endT.val endT.property).stage
    (Selection.build sFin.errorScale sFin.errorScale_nonneg 0 endT.val endT.property).stage

/-- Both stream quarter-radii satisfy the endpoint gap bound at any stage at or above `endStageOfStreams`. -/
private theorem endStageOfStreams_gaps (sStart sFin : GeometricApproximation)
    (M diag target : Rational) (targetPos : 0 < target) {sampleStage : Nat}
    (hEnd : endStageOfStreams sStart sFin M diag target targetPos ≤ sampleStage) :
    quarterRadius sStart.errorScale sampleStage ≤ (outerFanEndGapTarget M diag target targetPos).val ∧
    quarterRadius sFin.errorScale sampleStage ≤ (outerFanEndGapTarget M diag target targetPos).val :=
  let endT := outerFanEndGapTarget M diag target targetPos
  let selS := Selection.build sStart.errorScale sStart.errorScale_nonneg 0 endT.val endT.property
  let selF := Selection.build sFin.errorScale sFin.errorScale_nonneg 0 endT.val endT.property
  ⟨(quarterRadius_antitone sStart.errorScale_nonneg
      ((Nat.Order.le_max_left selS.stage selF.stage).trans hEnd)).trans
      (selS.allowance_eq.symm.trans_le selS.accurate.le),
    (quarterRadius_antitone sFin.errorScale_nonneg
      ((Nat.Order.le_max_right selS.stage selF.stage).trans hEnd)).trans
      (selF.allowance_eq.symm.trans_le selF.accurate.le)⟩

attribute [local irreducible] endStageOfStreams

section OuterFanWedgeEndStageDefs

variable {sheets : Nat}
  {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : VertexBank fine}
  {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
  {square : Box} {overlaps : BranchOverlaps cycle start square}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  (G : SeparatedBalancedPreparation cycle overlaps requested)
  {blockSize_eq : G.collar.count = blockSizes block.val}
  (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

include cap

set_option cleanup.letToHave false in
/-- Stage-independent endpoint observation stage for one outer-fan edge on a plain `PreparedCap`. -/
public def preparedCap_outerFanEdge_endStage
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (M diag target : Rational) (targetPos : 0 < target) : Nat :=
  let sStart := (FaceQuery.CornerBank.outerFanStart G cap bank index fan
    first_endpoint_inside_stage zero_unit).2.2.input
  let sFin := (FaceQuery.CornerBank.outerFanFinish G cap bank index fan
    last_endpoint_inside_stage zero_unit).2.2.input
  endStageOfStreams sStart sFin M diag target targetPos

set_option cleanup.letToHave false in
/-- Both outer-fan endpoint stream quarter-radii satisfy the endpoint gap bound at or above
`preparedCap_outerFanEdge_endStage`. -/
public theorem preparedCap_outerFanEdge_endStage_gaps
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (uStart : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (uFin : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (M diag target : Rational) (targetPos : 0 < target) {sampleStage : Nat}
    (hEnd : preparedCap_outerFanEdge_endStage G cap bank index fan M diag target targetPos ≤ sampleStage) :
    quarterRadius (FaceQuery.CornerBank.outerFanStart G cap bank index fan uStart zero_unit).2.2.input.errorScale
      sampleStage ≤ (outerFanEndGapTarget M diag target targetPos).val ∧
    quarterRadius (FaceQuery.CornerBank.outerFanFinish G cap bank index fan uFin zero_unit).2.2.input.errorScale
      sampleStage ≤ (outerFanEndGapTarget M diag target targetPos).val :=
  endStageOfStreams_gaps
    (FaceQuery.CornerBank.outerFanStart G cap bank index fan uStart zero_unit).2.2.input
    (FaceQuery.CornerBank.outerFanFinish G cap bank index fan uFin zero_unit).2.2.input
    M diag target targetPos hEnd

attribute [local irreducible] preparedCap_outerFanEdge_endStage

set_option cleanup.letToHave false in
/-- Stage-independent endpoint observation stage covering all outer-fan edges of one plain `PreparedCap`. -/
public def preparedCap_outerFanEndStage
    (bank : FaceQuery.CornerBank G cap) (M diag target : Rational) (targetPos : 0 < target) : Nat :=
  finMaxNat 0 fun index : Fin G.collar.count =>
    finMaxNat 0 fun fan : Fin (cap.interior + 1) =>
      preparedCap_outerFanEdge_endStage G cap bank index fan M diag target targetPos

set_option cleanup.letToHave false in
/-- Every outer-fan edge's endpoint stage is at most `preparedCap_outerFanEndStage`. -/
public theorem preparedCap_outerFanEdge_endStage_le
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (M diag target : Rational) (targetPos : 0 < target) :
    preparedCap_outerFanEdge_endStage G cap bank index fan M diag target targetPos ≤
      preparedCap_outerFanEndStage G cap bank M diag target targetPos :=
  (le_finMaxNat 0 (fun f => preparedCap_outerFanEdge_endStage G cap bank index f M diag target targetPos)
      fan).trans
    (le_finMaxNat 0 (fun idx => finMaxNat 0 fun f =>
      preparedCap_outerFanEdge_endStage G cap bank idx f M diag target targetPos) index)

end OuterFanWedgeEndStageDefs

end Purelib.Curves.Superelliptic.Periods.HigherDegree
