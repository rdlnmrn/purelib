module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings.Apart
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Host
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Primitive
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord.Interpolation
import Purelib.RootIsolation.Power.MeshCoords.Value
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Tactic.Ring

/-! # Per-edge coefficient discrepancy floor for one infinity-rim clock word -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint EndpointWord)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt (prepareUniformPayment)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements LeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (boundaryTangentBound boundaryTangent_eq)
open BoundaryGrid.SourceComponentSampling (BranchPayments)
open BoundaryGrid.SourceVertexPayments
open BoundaryGrid.SourceVertexPayments.ClockWord

/-- The two affine interpolation forms agree on a subinterval. -/
private theorem rim_interpolateClock_eq (left right clock : Rational) :
    (1 - clock) * left + clock * right = left + clock * (right - left) := by ring1

/-- Closed statement: there exists an explicit sampling floor paying every word edge's coefficient gap. -/
@[expose] public def RimEdgeCoeffExists : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {fineDepth : Nat} (fine : Refinement saved.meshes.cells fineDepth)
    (fineExteriors : Exteriors fine) {sewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
    {meshes : identified.Meshes} (ordinaryCoordinates : Coordinates fine) (_assembly : Incidence meshes)
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources saved.meshes.cells
      ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (_positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (_ordered : sources.depth ≤ fineDepth) (_retains : Retains saved.meshes.refined fine)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source))
    (sheet : Fin sheets) {initial requested : Nat}
    {branch : BranchPayments (prepareReciprocals charts refRows 3) saved.radius}
    {bank : Fibres.ParameterBank saved requested}
    (vertexPayments : SourceVertexPayments.{0} saved branch source coordinates sheet initial requested bank)
    {relativeDepth : Nat} (intervals : List Subdivision.ParameterEdge)
    (subdiv : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin subdiv.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (subdiv.edges.get nativeIndex))
    (chart : Fin prepared.components.components.length)
    (_chartEq : vertexPayments.values.endpoints.val.1.component = chart)
    {diskModelStage : Nat}
    (diskMixed : (prepareReciprocals charts rows 3).Mixed chart diskModelStage)
    {wordDepth : Nat}
    (endpoints : EndpointWord wordDepth
      (intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)).left
      (intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)).right)
    (word : ClockWord vertexPayments endpoints.val)
    (allowance : Rational) (allowancePos : 0 < allowance),
    let req := prepareRimRequirements charts saved models rows allowance allowancePos
    tolerance ≤ req.ordTol →
    req.diskModelFloor ≤ diskModelStage →
    ∃ coeffFloor : Nat, ∀ (stage : Nat), coeffFloor ≤ stage →
      let interval := intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)
      ∀ (idx : Fin (Subdivision.dyadicEdges wordDepth interval.left interval.right).length),
        let lastIdx := endpoints.rightIndex idx
        let q := reciprocalAt vertexPayments word stage lastIdx
        let x := ordinaryAt vertexPayments word lastIdx
        let tan := -(curve.infinityBasePower : Canonical) * (q ^ (curve.infinityBasePower + 1))⁻¹
        let hostPrimObj := LeafPrimitives.atHost (curve := curve)
          (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine)
          (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
          (stage := paid.stage) ordinary (saved.occurrences.get source).face host
        normSq (diskMixed.polynomial.eval q - hostPrimObj.polynomial.eval x * tan) ≤ req.coefficientBound

set_option cleanup.letToHave false in
/-- Every clock word on a canonical rim edge has an explicit sampling floor paying `req.coefficientBound`. -/
public theorem rimEdgeCoeff_exists : RimEdgeCoeffExists := by
  intro sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart saved
    coefficients rows fineDepth fine fineExteriors sewing fineVertices identified meshes
    ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart
    models tolerance paid positiveTolerance ordinary ordered retains source coordinates sheet
    initial requested branch bank vertexPayments relativeDepth intervals subdiv nativeIndex host
    chart chartEq diskModelStage diskMixed wordDepth endpoints word allowance allowancePos req
    ordPaid diskModelPaid
  let retained := prepareReciprocals charts rows 3
  let cell := (saved.occurrences.get source).face
  let hostPrimObj := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
    (stage := paid.stage) ordinary cell host
  let interval := intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)
  let unitWord := EndpointWord.build wordDepth .first .last
  let ordFloor := prepareUniformPayment (saved.meshes.faces.regularAt cell).clearance 0
  let unitFloor := ValuePreparation.ofCoordinates (charts.coordinates chart)
  let anchorEp := if (subdiv.selected nativeIndex).2 then interval.right else interval.left
  let anchor : subdiv.EndpointSamples coordinates nativeIndex (subdiv.selected nativeIndex).2 :=
    Occurrence.samples saved.meshes.cells saved.meshes.refined (saved.occurrences.get source)
      coordinates sheet anchorEp.parameter anchorEp.inside
  let fineBudget := (saved.meshes.cells.get cell).budget.withDepthFloor
    (saved.meshes.cells.get cell).comparison.floor |>.withDepthFloor fineDepth
  let fineCoords : EdgeBank.Entry.Coordinates (fine.mesh cell) (subdiv.selected nativeIndex).1 :=
    EdgeBank.Entry.Coordinates.ofEntry fineBudget (fine.mesh cell) (subdiv.selected nativeIndex).1
      (fine.mesh cell).atLeastTwo
  let dyadic := Subdivision.dyadicEdges wordDepth interval.left interval.right
  let coeffComp (idx : Fin dyadic.length) :
      {floor : Nat // ∀ stage, floor ≤ stage →
        let lastIdx := endpoints.rightIndex idx
        let entry := pointAt vertexPayments word lastIdx
        normSq (diskMixed.polynomial.eval (entry.boundaryParameter.sample stage) -
          hostPrimObj.polynomial.eval entry.point.val * entry.boundaryTangent stage) ≤
          2 * (LeafPrimitives.hostReciprocalVariation (curve := curve)
              (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine)
              (coordinates := ordinaryCoordinates) rows models cell host *
              (2 * (tolerance + req.ordTol)) * boundaryTangentBound saved +
            2 * (req.readingTarget + (quarterRadius (retained.modelScale chart) diskModelStage +
              quarterRadius (retained.readingScale chart) stage)))} := by
    let lastIdx := endpoints.rightIndex idx
    let entry := pointAt vertexPayments word lastIdx
    let clock := EndpointWord.localClock unitWord endpoints lastIdx
    have interpolated := EndpointWord.localClock_interpolate unitWord endpoints lastIdx
    have atClock : (endpoints.val.get lastIdx).parameter = subdiv.localParameter nativeIndex clock.parameter :=
      (congrArg Endpoint.parameter interpolated).symm.trans
        ((interval.interpolate_parameter clock.parameter clock.inside).trans (rim_interpolateClock_eq _ _ _))
    have pointRead := entry.hostPoint_eq subdiv nativeIndex clock.parameter atClock host
    let query := Coordinates.prepareSource fine ordinaryCoordinates assembly
      (Coordinates.sourceOfHost fine assembly cell host) clock.parameter clock.inside
    let fineReadings := EdgeBank.Entry.signedSamples fineBudget (fine.mesh cell) (fine.moves cell)
      (subdiv.selected nativeIndex).1 (subdiv.selected_member nativeIndex) fineCoords
      (subdiv.selected nativeIndex).2 (subdiv.incoming nativeIndex) clock.parameter clock.inside
    let sameSheet := entry.hostSheetEquivalent subdiv retains nativeIndex clock.parameter clock.inside
      atClock anchor host query fineCoords fineReadings
    have entryCompEq : entry.position.val.1 = chart :=
      entry.position_component.trans ((pointAt_component vertexPayments word lastIdx).trans chartEq)
    let unitFloorAt : ValuePreparation (charts.coordinates entry.position.val.1) :=
      Eq.ndrec (motive := fun c => ValuePreparation (charts.coordinates c)) unitFloor entryCompEq.symm
    let diskAt : retained.Mixed entry.position.val.1 diskModelStage :=
      Eq.ndrec (motive := fun c => retained.Mixed c diskModelStage) diskMixed entryCompEq.symm
    let res := prepareHostCoefficientComparisonFor (fine := fine) (ordinaryCoordinates := ordinaryCoordinates)
      (models := models) rows entry unitFloorAt (entry.ordinaryApartTail ordFloor) paid positiveTolerance
      ordinary assembly cell host clock query ordered pointRead sameSheet diskAt
      req.ordTol req.readingTarget req.ordTolPos req.readingTargetPos
    refine ⟨res.val, ?_⟩
    intro stage later
    have raw := res.property stage later
    have castPoly : diskAt.polynomial = diskMixed.polynomial := by
      cases entryCompEq; rfl
    have castModel : retained.modelScale entry.position.val.1 = retained.modelScale chart :=
      congrArg retained.modelScale entryCompEq
    have castRead : retained.readingScale entry.position.val.1 = retained.readingScale chart :=
      congrArg retained.readingScale entryCompEq
    rw [castPoly, castModel, castRead] at raw
    exact raw
  let edgeFloor := finMaxNat 0 fun idx : Fin dyadic.length => (coeffComp idx).val
  let readFloor := Selection.build (retained.readingScale chart) (retained.readingScale_nonnegative chart)
    0 req.modelTarget req.modelTargetPos
  refine ⟨Nat.max edgeFloor readFloor.stage, ?_⟩
  intro stage stageGe interval' idx lastIdx q x tan hostPrim'
  have edgeLe : edgeFloor ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans stageGe
  have readLe : readFloor.stage ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans stageGe
  let entry := pointAt vertexPayments word lastIdx
  have idxLe : (coeffComp idx).val ≤ stage :=
    (le_finMaxNat 0 (fun j : Fin dyadic.length => (coeffComp j).val) idx).trans edgeLe
  have raw := (coeffComp idx).property stage idxLe
  have tanEq : entry.boundaryTangent stage = tan := boundaryTangent_eq entry stage
  have lhsEq :
      diskMixed.polynomial.eval q - hostPrim'.polynomial.eval x * tan =
      diskMixed.polynomial.eval (entry.boundaryParameter.sample stage) -
        hostPrimObj.polynomial.eval entry.point.val * entry.boundaryTangent stage := by
    rw [tanEq]; rfl
  have varLe : LeafPrimitives.hostReciprocalVariation (curve := curve)
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine)
      (coordinates := ordinaryCoordinates) rows models cell host ≤ maxHostVariation rows models :=
    hostReciprocalVariation_le_maxHostVariation rows models cell host
  have modelLe : quarterRadius (retained.modelScale chart) diskModelStage ≤ req.modelTarget :=
    rimRequirements_modelError_le charts saved models rows allowance allowancePos chart diskModelPaid
  have readErrLe : quarterRadius (retained.readingScale chart) stage ≤ req.modelTarget :=
    (readFloor.later_accurate readLe).le
  have tanNonneg : 0 ≤ boundaryTangentBound saved :=
    (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _).trans (entry.boundaryTangent_le stage)
  have reqEq : req = rimRequirementsOfScalars (maxRimSourceScale saved) (maxHostVariation rows models)
      (boundaryTangentBound saved) allowance allowancePos req.diskModelFloor :=
    prepareRimRequirements_eq charts saved models rows allowance allowancePos
  have budget := rim_coefficient_budget_le (sourceScale := maxRimSourceScale saved)
    (varBound := maxHostVariation rows models) (tanBound := boundaryTangentBound saved)
    allowancePos req.diskModelFloor varLe tanNonneg (Basic.le_refl _) positiveTolerance
    (ordPaid.trans_eq (congrArg RimRequirements.ordTol reqEq))
    (modelLe.trans_eq (congrArg RimRequirements.modelTarget reqEq))
    (readErrLe.trans_eq (congrArg RimRequirements.modelTarget reqEq))
  have rhsEq := congrArg (fun r : RimRequirements =>
    2 * (LeafPrimitives.hostReciprocalVariation (curve := curve)
        (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine)
        (coordinates := ordinaryCoordinates) rows models cell host *
        (2 * (tolerance + r.ordTol)) * boundaryTangentBound saved +
      2 * (r.readingTarget + (quarterRadius (retained.modelScale chart) diskModelStage +
        quarterRadius (retained.readingScale chart) stage)))) reqEq
  exact (congrArg normSq lhsEq).trans_le
    (((raw.trans_eq rhsEq).trans budget).trans_eq (congrArg RimRequirements.coefficientBound reqEq).symm)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
