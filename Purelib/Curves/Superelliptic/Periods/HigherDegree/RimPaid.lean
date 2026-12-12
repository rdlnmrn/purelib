module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimBridge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimEdgePaid
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimSchedule
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Cross-coefficient infinity-rim contact mismatch bound from a geometric `RimEdgeMatch` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains VertexBank Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements LeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

/-- Transport a host entry across face and oriented-edge equalities. -/
private def transportHostEntry {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {c1 c2 : Fin faces.regulars.length} (faceEq : c1 = c2)
    {e1 : OrientedEdge (fine.mesh c1).vertices.count}
    {e2 : OrientedEdge (fine.mesh c2).vertices.count}
    (edgeEq : Eq.ndrec (motive := fun f => OrientedEdge (fine.mesh f).vertices.count) e1 faceEq = e2)
    (h1 : LiftedWord.HostEntry (fine.mesh c1) e1) :
    LiftedWord.HostEntry (fine.mesh c2) e2 := by
  cases faceEq
  cases edgeEq
  exact h1

/-- Transport a host entry inequality across face and oriented-edge equalities. -/
private theorem rim_edge_host_transport {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart}
    {stage : Nat}
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models stage)
    {c1 c2 : Fin faces.regulars.length} (faceEq : c1 = c2)
    {e1 : OrientedEdge (fine.mesh c1).vertices.count}
    {e2 : OrientedEdge (fine.mesh c2).vertices.count}
    (edgeEq : Eq.ndrec (motive := fun f => OrientedEdge (fine.mesh f).vertices.count) e1 faceEq = e2)
    (h1 : LiftedWord.HostEntry (fine.mesh c1) e1)
    (corners : Purelib.Topology.Surface.Sewing.PrimitiveSewing.PrimitiveValues 3)
    (allowance : Rational) :
    let h2 := transportHostEntry faceEq edgeEq h1
    let p1 := (ordinary.atHost c1 h1).primitive.value
    let p2 := (ordinary.atHost c2 h2).primitive.value
    let pt1 := (fine.mesh c1).vertices.coordinate
    let pt2 := (fine.mesh c2).vertices.coordinate
    normSq ((corners 2 - corners 1) + (p2.eval (pt2 h2.edge.finish) - p2.eval (pt2 h2.edge.start))) ≤ allowance →
    normSq ((corners 2 - corners 1) + (p1.eval (pt1 h1.edge.finish) - p1.eval (pt1 h1.edge.start))) ≤ allowance := by
  cases faceEq
  cases edgeEq
  exact id

set_option cleanup.letToHave false in
/-- Closed statement: a matched perimeter host edge has infinity-rim contact mismatch at most `allowance`. -/
private def RimEdgeMatchPaid : Prop :=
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
    {extra : Nat} (intervals : List Subdivision.ParameterEdge)
    (_intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last)
    {initial requested : Nat} (payments : SourcePayments.{0} saved initial requested)
    (occurrence : fineExteriors.Occurrence) (sheet : Fin sheets)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet))
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    (disk : Disk diskComp rimWord)
    (chart : Fin prepared.components.components.length)
    (rim : Fin rimWord.length → ChartParameter (prepareReciprocals charts rows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (installed : (prepareReciprocals charts rows 3).DiskRimPreparation chart disk rim diskObsStage diskModelStage)
    (position : Fin rimWord.length)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (_matched : RimEdgeMatch charts (prepareReciprocals charts refRows 3) saved fine fineExteriors
      extra intervals payments occurrence sheet chart (rim position).val
      (rim (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).val),
    let req := prepareRimRequirements charts saved models rows allowance allowancePos
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let lip := denseLipschitzBound installed.2.2.1.1.val.primitive.value
      ((prepareReciprocals charts rows 3).seed chart).domain
    tolerance ≤ req.ordTol →
    req.diskModelFloor ≤ diskModelStage →
    quarterRadius (rim position).val.errorScale diskObsStage ≤ (rimEndpointTarget lip allowance allowancePos).val →
    quarterRadius (rim next).val.errorScale diskObsStage ≤ (rimEndpointTarget lip allowance allowancePos).val →
    let corners := installed.2.2.2.val (Fin.cast disk.word_length.symm position)
    let polynomial := (ordinary.atHost occurrence.face host).primitive.value
    let point := (fine.mesh occurrence.face).vertices.coordinate
    normSq ((corners 2 - corners 1) +
      (polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start))) ≤ allowance

set_option cleanup.letToHave false in
/-- Every matched perimeter host edge has infinity-rim contact mismatch at most `allowance`. -/
private theorem rim_edge_match_paid : RimEdgeMatchPaid := by
  intro sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart saved
    coefficients rows fineDepth fine fineExteriors sewing fineVertices identified meshes
    ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart
    models tolerance paid positiveTolerance ordinary ordered retains extra intervals intervalsRead
    initial requested payments occurrence sheet host original count diskComp rimWord disk chart rim
    diskObsStage diskModelStage installed position allowance allowancePos matched req next lip
    ordPaid diskModelPaid firstObsPaid finishObsPaid corners polynomial point
  rcases matched with ⟨coarseSource, coarseSheet, subdiv, nativeIndex, faceEq, edgeEq,
    vertexPayments, chartEq, endpointsEquiv⟩
  let subdivHost := transportHostEntry faceEq edgeEq host
  have edgeBound := @rimEdgePaid sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart
    saved coefficients rows fineDepth fine fineExteriors sewing fineVertices identified meshes
    ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart
    models tolerance paid positiveTolerance ordinary ordered retains coarseSource
    (SourcePayments.get payments coarseSource).1 coarseSheet initial requested
    payments.branch payments.bank vertexPayments extra intervals intervalsRead subdiv
    nativeIndex subdivHost original count diskComp rimWord disk chart chartEq
    rim diskObsStage diskModelStage installed position allowance allowancePos ordPaid diskModelPaid
    firstObsPaid finishObsPaid endpointsEquiv
  exact rim_edge_host_transport ordinary faceEq edgeEq host corners allowance edgeBound

set_option cleanup.letToHave false in
/-- Transport `rim_edge_match_paid` across `sameMesh` over bare mesh variables (no `ChartDomains`). -/
public theorem rim_edge_match_paid_at {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {original : BranchGrid neighborhoods higher} {framed : BoundaryGrid.Framing original}
    {preparedMeshes : BranchGrid.LiftedMeshes framed.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨original, framed⟩, preparedMeshes⟩)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {fineDepth : Nat} (fine : Refinement preparedMeshes.cells fineDepth)
    (fineExteriors : Exteriors fine) {sewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
    {meshes : identified.Meshes} (ordinaryCoordinates : Coordinates fine) (assembly : Incidence meshes)
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources preparedMeshes.cells
      ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (ordered : sources.depth ≤ fineDepth) (retains : Retains preparedMeshes.refined fine)
    {extra : Nat} (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last)
    {initial requested : Nat} (payments : SourcePayments.{0} saved initial requested)
    (occurrence : fineExteriors.Occurrence) (sheet : Fin sheets)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet))
    {origVert count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge origVert)}
    (disk : Disk diskComp rimWord)
    (chart : Fin prepared.components.components.length)
    (rim : Fin rimWord.length → ChartParameter (prepareReciprocals charts rows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (installed : (prepareReciprocals charts rows 3).DiskRimPreparation chart disk rim diskObsStage diskModelStage)
    (position : Fin rimWord.length)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (matched : RimEdgeMatchAt charts (prepareReciprocals charts refRows 3) saved sameMesh fine fineExteriors
      extra intervals payments occurrence sheet chart (rim position).val
      (rim (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).val)
    (ordPaid : tolerance ≤ (prepareRimRequirements charts saved models rows allowance allowancePos).ordTol)
    (diskModelPaid : (prepareRimRequirements charts saved models rows allowance allowancePos).diskModelFloor ≤
      diskModelStage)
    (firstObsPaid : quarterRadius (rim position).val.errorScale diskObsStage ≤
      (rimEndpointTarget (denseLipschitzBound installed.2.2.1.1.val.primitive.value
        ((prepareReciprocals charts rows 3).seed chart).domain) allowance allowancePos).val)
    (finishObsPaid :
      quarterRadius (rim (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).val.errorScale
          diskObsStage ≤
        (rimEndpointTarget (denseLipschitzBound installed.2.2.1.1.val.primitive.value
          ((prepareReciprocals charts rows 3).seed chart).domain) allowance allowancePos).val) :
    let corners := installed.2.2.2.val (Fin.cast disk.word_length.symm position)
    let polynomial := (ordinary.atHost occurrence.face host).primitive.value
    let point := (fine.mesh occurrence.face).vertices.coordinate
    normSq ((corners 2 - corners 1) +
      (polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start))) ≤ allowance := by
  cases sameMesh
  exact rim_edge_match_paid charts saved rows fine fineExteriors ordinaryCoordinates assembly models paid
    positiveTolerance ordinary ordered retains intervals intervalsRead payments occurrence sheet host disk chart rim
    diskObsStage diskModelStage installed position allowance allowancePos matched ordPaid diskModelPaid
    firstObsPaid finishObsPaid

end Purelib.Curves.Superelliptic.Periods.HigherDegree
