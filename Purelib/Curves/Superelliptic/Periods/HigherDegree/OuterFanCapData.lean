module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanBound
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapPoint
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankOuterFan.Word
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecantSubintervalWord.Payment

/-! # Cap-side outer-fan word data independent of leaf models, differentials, and branch supports -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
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

/-- Zero-binder projection of an endpoint word's unit-interval proof to avoid `_proof_` capture in large `def`s. -/
public theorem endpointWord_inside {d : Nat} {a b : Subdivision.Endpoint}
    (word : Subdivision.EndpointWord d a b) (i : Fin word.val.length) :
    0 ≤ (word.get i).parameter ∧ (word.get i).parameter ≤ 1 :=
  (word.get i).inside

/-- Zero-binder reversed unit-interval proof for an endpoint word vertex to avoid `_proof_` capture. -/
public theorem endpointWord_orientedTime_inside {d : Nat} {a b : Subdivision.Endpoint}
    (word : Subdivision.EndpointWord d a b) (i : Fin word.val.length) :
    0 ≤ 1 - (word.get i).parameter ∧ 1 - (word.get i).parameter ≤ 1 :=
  EdgeBank.Entry.orientedTime_inside true (word.get i).inside

section OuterFanCapDefs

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

include cap

set_option cleanup.letToHave false in
/-- Evaluate an arbitrary scalar function on the two outer-fan corner queries of a prepared cap face. -/
public def outerFanCapEval
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    (sampleStage : Nat) (f : Canonical → Canonical) : Canonical :=
  let face := cap.annularIndex index fan.castSucc
  f (FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage) -
    f (FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage)

set_option cleanup.letToHave false in
/-- Materialize `EntryCapWordData` purely from cap geometry without leaf models, rows, or `Prop` fields. -/
@[expose] public def prepareOuterFanCapData
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (samples : DependentVector (fun i : Fin word.val.length =>
      let entry := AnnularQuery.fanEntry G cap index fan
      let outer := cap.subdivisionTail
      (inverse : entry.FineCoordinates outer.spatial outer.words) ×
        entry.FineSamples outer.spatial outer.words inverse (1 - (word.get i).parameter)
          (endpointWord_orientedTime_inside word i)))
    (baseTarget : Rational) (basePos : 0 < baseTarget) :
    EntryCapWordData (AnnularQuery.fanEntry G cap index fan) cap.subdivisionTail.spatial
      cap.subdivisionTail.words word samples :=
  let queries := FaceQuery.CornerBank.prepareOuterFanWord G cap word bank index fan zero_unit
  let point (i : Fin word.val.length) :=
    prepareOuterFanCapPoint G cap index fan (word.get i).parameter (endpointWord_inside word i) zero_unit
      (queries.get i) retains (samples.get i) baseTarget basePos
  EntryCapWordData.mk
    (fun i => (queries.get i).2.2.input)
    (fun i => (point i).1)
    (finMaxNat (AnnularQuery.prepareFanWordSecant G cap index fan word unit_endpoint_lt).stage
      (fun i => (point i).2.2.stage))

end OuterFanCapDefs

set_option cleanup.letToHave false in
/-- Closed statement for the definitional readback of `outerFanCapEval`. -/
@[expose] public def outerFanCapEval_eqStatement : Prop :=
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
    (sampleStage : Nat) (f : Canonical → Canonical),
    outerFanCapEval G cap bank index fan sampleStage f =
      let face := cap.annularIndex index fan.castSucc
      f (FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage) -
        f (FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage)

set_option cleanup.letToHave false in
/-- Definitional readback of `outerFanCapEval`. -/
public theorem outerFanCapEval_eq : outerFanCapEval_eqStatement :=
  fun {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ _}
    _ {_} _ _ _ _ _ _ => rfl

attribute [local irreducible] outerFanCapEval

set_option cleanup.letToHave false in
/-- Closed statement for endpoint agreement of `prepareOuterFanCapData`. -/
@[expose] public def prepareOuterFanCapData_endpointsStatement : Prop :=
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
    {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (samples : DependentVector (fun i : Fin word.val.length =>
      let entry := AnnularQuery.fanEntry G cap index fan
      let outer := cap.subdivisionTail
      (inverse : entry.FineCoordinates outer.spatial outer.words) ×
        entry.FineSamples outer.spatial outer.words inverse (1 - (word.get i).parameter)
          (endpointWord_orientedTime_inside word i)))
    (baseTarget : Rational) (basePos : 0 < baseTarget) (st : Nat),
    let data := prepareOuterFanCapData G cap bank index fan word retains samples baseTarget basePos
    let face := cap.annularIndex index fan.castSucc
    (data.capInput word.first).sample st =
      FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 0) st ∧
    (data.capInput word.last).sample st =
      FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 1) st

set_option cleanup.letToHave false in
/-- The first and last cap streams of `prepareOuterFanCapData` agree at every stage with
`outerFanStart` and `outerFanFinish` (and with the saved cap corner parameters). -/
public theorem prepareOuterFanCapData_endpoints : prepareOuterFanCapData_endpointsStatement :=
  fun {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ _}
    G {_} cap bank index fan {_} word _ _ _ _ st =>
    FaceQuery.CornerBank.prepareOuterFanWord_endpoints G cap word bank index fan zero_unit st

end Purelib.Curves.Superelliptic.Periods.HigherDegree
