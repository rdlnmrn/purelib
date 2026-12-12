module

import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Host
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimEdgeCoeff
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimEdgeWord
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimSchedule
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Single-edge infinity-rim contact mismatch bound on the canonical `BoundaryGrid` mesh -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (EndpointWord)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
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
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourceComponentSampling (BranchPayments)
open BoundaryGrid.SourceVertexPayments
open BoundaryGrid.SourceVertexPayments.ClockWord

/-- Closed statement: one canonical-mesh infinity-rim edge mismatch is at most `allowance`. -/
@[expose] public def RimEdgePaidStatement : Prop :=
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
    (_intervalsRead : intervals = Subdivision.dyadicEdges relativeDepth .first .last)
    (subdiv : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin subdiv.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (subdiv.edges.get nativeIndex))
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    (disk : Disk diskComp rimWord)
    (chart : Fin prepared.components.components.length)
    (_chartEq : vertexPayments.values.endpoints.val.1.component = chart)
    (rim : Fin rimWord.length → ChartParameter (prepareReciprocals charts rows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (installed : (prepareReciprocals charts rows 3).DiskRimPreparation chart disk rim diskObsStage diskModelStage)
    (position : Fin rimWord.length)
    (allowance : Rational) (allowancePos : 0 < allowance),
    let req := prepareRimRequirements charts saved models rows allowance allowancePos
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let lip := denseLipschitzBound installed.2.2.1.1.val.primitive.value
      ((prepareReciprocals charts rows 3).seed chart).domain
    let interval := intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)
    tolerance ≤ req.ordTol →
    req.diskModelFloor ≤ diskModelStage →
    quarterRadius (rim position).val.errorScale diskObsStage ≤ (rimEndpointTarget lip allowance allowancePos).val →
    quarterRadius (rim next).val.errorScale diskObsStage ≤ (rimEndpointTarget lip allowance allowancePos).val →
    (∀ (depth : Nat) (endpoints : EndpointWord depth interval.left interval.right),
      let firstPt := ScheduledPoint.point vertexPayments
        (atScheduledClock curve prepared charts refRows (prepareReciprocals charts refRows 3)
          vertexPayments (endpoints.get endpoints.first))
      let finishPt := ScheduledPoint.point vertexPayments
        (atScheduledClock curve prepared charts refRows (prepareReciprocals charts refRows 3)
          vertexPayments (endpoints.get endpoints.last))
      Equivalent firstPt.boundaryParameter.toApproximation (rim position).val.toApproximation ×
        Equivalent finishPt.boundaryParameter.toApproximation (rim next).val.toApproximation) →
    let corners := installed.2.2.2.val (Fin.cast disk.word_length.symm position)
    let hostPrim := (LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
      (stage := paid.stage) ordinary (saved.occurrences.get source).face host).primitive.value
    let point := (fine.mesh (saved.occurrences.get source).face).vertices.coordinate
    normSq ((corners 2 - corners 1) +
      (hostPrim.eval (point host.edge.finish) - hostPrim.eval (point host.edge.start))) ≤ allowance

set_option cleanup.letToHave false in
/-- Every canonical-mesh infinity-rim edge mismatch is bounded by `allowance`. -/
public theorem rimEdgePaid : RimEdgePaidStatement := by
  intro sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart saved
    coefficients rows fineDepth fine fineExteriors sewing fineVertices identified meshes
    ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart
    models tolerance paid positiveTolerance ordinary ordered retains source coordinates sheet
    initial requested branch bank vertexPayments relativeDepth intervals intervalsRead subdiv
    nativeIndex host original count diskComp rimWord disk chart chartEq rim diskObsStage diskModelStage
    installed position allowance allowancePos req next lip interval ordPaid diskModelPaid
    firstObsPaid finishObsPaid endpointsEquiv corners hostPrim point
  let cell := (saved.occurrences.get source).face
  let pos := Coordinates.hostPosition (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    (refined := fine) ordinaryCoordinates cell host
  let xBox := (((models.get cell).get pos.1).get pos.2.1).2.val.aligned.domain.2.val
  let hostPrimObj := LeafPrimitives.atHost (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    (refined := fine) (coordinates := ordinaryCoordinates) (rows := rows) (models := models)
    (stage := paid.stage) ordinary cell host
  let hostOrd : Fin intervals.length := Fin.cast subdiv.intervals_length nativeIndex
  have reqEq : req = rimRequirementsOfScalars (maxRimSourceScale saved) (maxHostVariation rows models)
      (ComponentPoint.boundaryTangentBound saved) allowance allowancePos req.diskModelFloor :=
    prepareRimRequirements_eq charts saved models rows allowance allowancePos
  have coeffEq : req.coefficientBound =
      (rimRequirementsOfScalars (maxRimSourceScale saved) (maxHostVariation rows models)
        (ComponentPoint.boundaryTangentBound saved) allowance allowancePos req.diskModelFloor).coefficientBound :=
    congrArg RimRequirements.coefficientBound reqEq
  have wordFacts :
      ∀ (depth : Nat)
        (endpoints : EndpointWord depth (intervals.get hostOrd).left (intervals.get hostOrd).right)
        (word : ClockWord vertexPayments endpoints.val),
        (∀ v : Fin endpoints.val.length, xBox.Contains (ordinaryAt vertexPayments word v)) ∧
        (hostPrimObj.primitive.value.eval (ordinaryAt vertexPayments word endpoints.last) -
          hostPrimObj.primitive.value.eval (ordinaryAt vertexPayments word endpoints.first) =
          hostPrimObj.primitive.value.eval (point host.edge.finish) -
            hostPrimObj.primitive.value.eval (point host.edge.start)) ∧
        (∃ coeffFloor : Nat, ∀ (stage : Nat), coeffFloor ≤ stage →
          ∀ (idx : Fin (Subdivision.dyadicEdges depth
              (intervals.get hostOrd).left (intervals.get hostOrd).right).length),
            let lastIdx := endpoints.rightIndex idx
            let q := reciprocalAt vertexPayments word stage lastIdx
            let x := ordinaryAt vertexPayments word lastIdx
            let tan := -(curve.infinityBasePower : Canonical) * (q ^ (curve.infinityBasePower + 1))⁻¹
            normSq (installed.2.2.1.1.val.polynomial.eval q - hostPrimObj.polynomial.eval x * tan) ≤
              (rimRequirementsOfScalars (maxRimSourceScale saved) (maxHostVariation rows models)
                (ComponentPoint.boundaryTangentBound saved) allowance allowancePos
                req.diskModelFloor).coefficientBound) := by
    intro depth endpoints word
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact host_ordinary_inside vertexPayments models subdiv nativeIndex host ordered endpoints
        (EndpointWord.build depth .first .last) word v
    · exact host_ordinary_increment_eq vertexPayments subdiv nativeIndex host
        hostPrimObj.primitive.value endpoints word
    · rcases @rimEdgeCoeff_exists sheets curve prepared charts refCoeffs refRows neighborhoods
        higher movementStart saved coefficients rows fineDepth fine fineExteriors sewing fineVertices
        identified meshes ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources
        current modelStart models tolerance paid positiveTolerance ordinary ordered retains source
        coordinates sheet initial requested branch bank vertexPayments relativeDepth intervals subdiv
        nativeIndex host chart chartEq diskModelStage installed.2.2.1.1.val depth endpoints word
        allowance allowancePos ordPaid diskModelPaid with ⟨fl, hfl⟩
      exact ⟨fl, fun stage stageGe idx => (hfl stage stageGe idx).trans_eq coeffEq⟩
  exact @rimEdgeFromCoeff sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart
    saved coefficients rows source coordinates sheet initial requested branch bank vertexPayments
    relativeDepth intervals intervalsRead hostOrd hostPrimObj.polynomial xBox hostPrimObj.primitive
    original count diskComp rimWord disk chart chartEq rim diskObsStage diskModelStage installed position
    allowance allowancePos (maxHostVariation rows models) req.diskModelFloor
    (point host.edge.start) (point host.edge.finish) firstObsPaid finishObsPaid wordFacts endpointsEquiv

end Purelib.Curves.Superelliptic.Periods.HigherDegree
