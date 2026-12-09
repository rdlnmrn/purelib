module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapData
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapPoint
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankOuterFan.Word
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecantSubintervalWord.Payment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecantSubinterval.Word
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Support
import Purelib.Curves.Superelliptic.Charts.Branch.Inverse

/-! # Certification of cap-side outer-fan word data via `EntryCapWordCert` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation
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

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.annularIndex
  PreparedCapAt.subdivisionTail
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter

/-- Transport box membership along an equality of box owners in a zero-binder context. -/
private theorem box_contains_transport.{u} {α : Type u} {x y : α} {z : Canonical}
    (h : x = y) (boxOf : α → Box) (hx : (boxOf x).Contains z) : (boxOf y).Contains z := by
  cases h
  exact hx

/-- Transfer a `normSq (a - c) ≤ bound` inequality from `a = b` and `normSq (b - c) < bound`. -/
private theorem normSq_sub_le_of_eq_lt {a b c : Canonical} {bound : Rational}
    (hEq : a = b) (hLt : normSq (b - c) < bound) : normSq (a - c) ≤ bound :=
  (congrArg (fun x : Canonical => normSq (x - c)) hEq).trans_le hLt.le

set_option cleanup.letToHave false in
/-- Closed statement certifying `prepareOuterFanCapData` via `EntryCapWordCert`. -/
@[expose] public def prepareOuterFanCapData_validStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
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
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher),
    overlaps.cap.radius * 2 ≤ support.cap.radius →
    ∀ {wordDepth : Nat}
      (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (retains : CellMeshes.Refinement.Retains refined fine)
      (samples : DependentVector (fun i : Fin word.val.length =>
        let entry := AnnularQuery.fanEntry G cap index fan
        let outer := cap.subdivisionTail
        (inverse : entry.FineCoordinates outer.spatial outer.words) ×
          entry.FineSamples outer.spatial outer.words inverse (1 - (word.get i).parameter)
            (endpointWord_orientedTime_inside word i)))
      (baseTarget : Rational) (basePos : 0 < baseTarget),
      let entry := AnnularQuery.fanEntry G cap index fan
      let outer := cap.subdivisionTail
      let row := Fin.cast G.collar.count_eq index
      let widthScale : Rational := StripCoordinate.outerSecantScale G row * (entry.right - entry.left)
      let data := prepareOuterFanCapData G cap bank index fan word retains samples baseTarget basePos
      EntryCapWordCert entry outer.spatial outer.words support widthScale word samples baseTarget
        data (outerFanCapEval G cap bank index fan)

set_option cleanup.letToHave false in
/-- `prepareOuterFanCapData` satisfies `EntryCapWordValid` and the corner-increment readback identity. -/
public theorem prepareOuterFanCapData_valid : prepareOuterFanCapData_validStatement :=
  fun {sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells
      refined exteriors neighbors hole sewing vertices identified boundary continuations lifted
      base common fine fineExteriors fineSewing fineVertices cycle start requested square overlaps
      fineIdentified blockCount blockSizes blockTotal blockTotal_eq block} G {blockSize_eq} cap
      bank index fan {_} support radiusBound {_} word retains samples baseTarget basePos =>
    let queries := FaceQuery.CornerBank.prepareOuterFanWord G cap word bank index fan zero_unit
    let secant := AnnularQuery.prepareFanWordSecant G cap index fan word unit_endpoint_lt
    let point (i : Fin word.val.length) :=
      @prepareOuterFanCapPoint sheets DegreeShape curve neighborhoods higher original domains faces
        frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
        continuations lifted base common fine fineExteriors fineSewing fineVertices cycle start
        requested square overlaps fineIdentified blockCount blockSizes blockTotal blockTotal_eq
        block G blockSize_eq cap index fan (word.get i).parameter (endpointWord_inside word i)
        zero_unit (queries.get i) retains (samples.get i) baseTarget basePos
    let coordAt (sampleStage : Nat) (i : Fin word.val.length) :=
      (queries.get i).2.2.coordinateAt sampleStage
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let same := overlaps.cap.neighborhoods_eq.trans support.cap.neighborhoods_eq.symm
    ⟨⟨fun sampleStage i =>
        box_contains_transport same (fun m : Neighborhoods curve => m.box branch)
          ((queries.get i).2.2.inside sampleStage),
      fun sampleStage i => (coordAt sampleStage i).castNeighborhoods same,
      ⟨fun sampleStage i =>
          AnnularQuery.fan_outer_fixedSlope_reading_inside G cap index fan (word.get i).parameter
            (endpointWord_inside word i) zero_unit (queries.get i) support radiusBound sampleStage,
        fun sampleStage ge i =>
          normSq_sub_le_of_eq_lt
            ((coordAt sampleStage i).castNeighborhoods_paidReading same sampleStage)
            ((queries.get i).2.2.exactBasePayment_reading_lt (point i).2
              ((le_finMaxNat secant.stage (fun k => (point k).2.2.stage) i).trans ge)),
        fun sampleStage ge =>
          AnnularQuery.fan_outer_word_secant_normSq G cap index fan word zero_unit queries
            (fun _ => sampleStage) secant
            (fun _ => (floor_le_finMaxNat secant.stage (fun k => (point k).2.2.stage)).trans ge)⟩,
      fun sampleStage f =>
        (@outerFanCapEval_eq sheets DegreeShape curve neighborhoods higher original domains faces
          frames edges cells refined exteriors neighbors hole sewing vertices identified boundary
          continuations lifted base common fine fineExteriors fineSewing fineVertices cycle start
          requested square overlaps fineIdentified blockCount blockSizes blockTotal blockTotal_eq
          block G blockSize_eq cap bank index fan sampleStage f).trans
          (FaceQuery.CornerBank.prepareOuterFanWord_evaluated_increment G cap word bank index fan
            zero_unit f sampleStage)⟩⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
