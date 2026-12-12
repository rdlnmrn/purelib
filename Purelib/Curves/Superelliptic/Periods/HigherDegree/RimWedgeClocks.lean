module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedgeSchedule
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanTargets
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimBridge
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Derivative
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedgeEdge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Stage-independent pre-stage schedule and single-edge dyadic wedge defect bound for infinity rims -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicEdgeWedge)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors Retains VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive)

/-- Transport a host entry across face and oriented-edge equalities. -/
private def rimWedgeTransportHost {sheets : Nat} {curve : Curve sheets}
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
  cases faceEq; cases edgeEq; exact h1

/-- Transport a dyadic cross-chart wedge bound across face and oriented-edge equalities. -/
private theorem rimWedge_host_transport {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine} {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoeffs} {lastRows : curve.RowPolynomials lastCoeffs}
    {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart}
    {ordStage : Nat}
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    {c1 c2 : Fin faces.regulars.length} (faceEq : c1 = c2)
    {e1 : OrientedEdge (fine.mesh c1).vertices.count}
    {e2 : OrientedEdge (fine.mesh c2).vertices.count}
    (edgeEq : Eq.ndrec (motive := fun f => OrientedEdge (fine.mesh f).vertices.count) e1 faceEq = e2)
    (h1 : LiftedWord.HostEntry (fine.mesh c1) e1)
    (diskDefect : Nat → Canonical) (target : Rational) :
    let h2 := rimWedgeTransportHost faceEq edgeEq h1
    let oStart1 := (fine.mesh c1).vertices.coordinate h1.edge.start
    let oEnd1 := (fine.mesh c1).vertices.coordinate h1.edge.finish
    let oStart2 := (fine.mesh c2).vertices.coordinate h2.edge.start
    let oEnd2 := (fine.mesh c2).vertices.coordinate h2.edge.finish
    let pairO1 (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.atHost c1 h1).primitive.value.eval z, (lastOrd.atHost c1 h1).primitive.value.eval z⟩
    let pairO2 (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.atHost c2 h2).primitive.value.eval z, (lastOrd.atHost c2 h2).primitive.value.eval z⟩
    (∃ d0 : Nat, ∀ d, d0 ≤ d →
      normSq (diskDefect d + dyadicEdgeWedge (fun z => (pairO2 z).sub (pairO2 oStart2)) oStart2 oEnd2 d) ≤ target) →
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      normSq (diskDefect d + dyadicEdgeWedge (fun z => (pairO1 z).sub (pairO1 oStart1)) oStart1 oEnd1 d) ≤ target := by
  cases faceEq; cases edgeEq; exact id

set_option cleanup.letToHave false in
/-- Opaque proposition expressing the dyadic wedge defect bound on one infinity-rim edge, preventing
`whnf` expansion of disk/ordinary primitives inside higher-level quantifiers. -/
public def RimEdgeWedgeDefect {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} (fine : Refinement cells fineDepth) (fineExteriors : Exteriors fine)
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoeffs} {lastRows : curve.RowPolynomials lastCoeffs}
    {ordStage : Nat}
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    (occurrence : fineExteriors.Occurrence) (sheet : Fin sheets)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet))
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    (disk : Disk diskComp rimWord)
    {chart : Fin prepared.components.components.length}
    {firstRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts firstRows 3) chart}
    {lastRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts lastRows 3) chart}
    {diskObsStage diskModelStage : Nat}
    (leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim diskObsStage
      diskModelStage)
    (rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim diskObsStage
      diskModelStage)
    (position : Fin rimWord.length) (d : Nat) (target : Rational) : Prop :=
  let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  let face := Fin.cast disk.word_length.symm position
  let nextFace := Fin.cast disk.word_length.symm next
  let tStart := (leftDisk.2.1.val nextFace).val
  let tEnd := (leftDisk.2.1.val face).val
  let oStart := (fine.mesh occurrence.face).vertices.coordinate host.edge.start
  let oEnd := (fine.mesh occurrence.face).vertices.coordinate host.edge.finish
  let pairS (z : Canonical) : PrimitivePoint :=
    ⟨leftDisk.2.2.1.1.val.primitive.value.eval z, rightDisk.2.2.1.1.val.primitive.value.eval z⟩
  let pairO (z : Canonical) : PrimitivePoint :=
    ⟨(firstOrd.atHost occurrence.face host).primitive.value.eval z,
     (lastOrd.atHost occurrence.face host).primitive.value.eval z⟩
  normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
    dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target

/-- Unpack an opaque `RimEdgeWedgeDefect` witness into its explicit dyadic edge wedge inequality. -/
public theorem RimEdgeWedgeDefect.unpack {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth} {fineExteriors : Exteriors fine}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoeffs} {lastRows : curve.RowPolynomials lastCoeffs}
    {ordStage : Nat}
    {firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage}
    {lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage}
    {occurrence : fineExteriors.Occurrence} {sheet : Fin sheets}
    {host : LiftedWord.HostEntry (fine.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet)}
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    {disk : Disk diskComp rimWord}
    {chart : Fin prepared.components.components.length}
    {firstRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts firstRows 3) chart}
    {lastRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts lastRows 3) chart}
    {diskObsStage diskModelStage : Nat}
    {leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim diskObsStage
      diskModelStage}
    {rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim diskObsStage
      diskModelStage}
    {position : Fin rimWord.length} {d : Nat} {target : Rational}
    (h : RimEdgeWedgeDefect charts fine fineExteriors firstOrd lastOrd occurrence sheet host disk
      leftDisk rightDisk position d target) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let face := Fin.cast disk.word_length.symm position
    let nextFace := Fin.cast disk.word_length.symm next
    let tStart := (leftDisk.2.1.val nextFace).val
    let tEnd := (leftDisk.2.1.val face).val
    let oStart := (fine.mesh occurrence.face).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh occurrence.face).vertices.coordinate host.edge.finish
    let pairS (z : Canonical) : PrimitivePoint :=
      ⟨leftDisk.2.2.1.1.val.primitive.value.eval z, rightDisk.2.2.1.1.val.primitive.value.eval z⟩
    let pairO (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.atHost occurrence.face host).primitive.value.eval z,
       (lastOrd.atHost occurrence.face host).primitive.value.eval z⟩
    normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target :=
  h

set_option cleanup.letToHave false in
/-- Single matched perimeter host edge cross-chart dyadic wedge defect bound on the canonical mesh. -/
public theorem rimEdgeMatch_exists_depth
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (boundedFirst : ∀ basis, normSq (firstCoeffs basis) ≤ 2)
    (boundedLast : ∀ basis, normSq (lastCoeffs basis) ≤ 2)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {fineDepth : Nat} (fine : Refinement saved.meshes.cells fineDepth)
    (fineExteriors : Exteriors fine) {sewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
    {meshes : identified.Meshes} (ordinaryCoordinates : Coordinates fine) (assembly : Incidence meshes)
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources saved.meshes.cells
      ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models paid.stage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models paid.stage)
    (ordered : sources.depth ≤ fineDepth) (retains : Retains saved.meshes.refined fine)
    {extra : Nat} (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last)
    {initial requested : Nat} (payments : SourcePayments.{0} saved initial requested)
    (occurrence : fineExteriors.Occurrence) (sheet : Fin sheets)
    (host : LiftedWord.HostEntry (fine.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet))
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    (disk : Disk diskComp rimWord)
    (chart : Fin prepared.components.components.length)
    (firstRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts firstRows 3) chart)
    (lastRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts lastRows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim diskObsStage
      diskModelStage)
    (rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim diskObsStage
      diskModelStage)
    (position : Fin rimWord.length)
    (stepScale target : Rational) (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target)
    (hDiskStep : uniformDiskSlope charts * (maxRimSourceScale saved + 1) ≤ stepScale)
    (hOrdStep : ∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale)
    (hOrdL :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      tolerance ≤ (prepareRimRequirements charts saved models firstRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).ordTol)
    (hOrdR :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      tolerance ≤ (prepareRimRequirements charts saved models lastRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).ordTol)
    (hDiskModelL :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      (prepareRimRequirements charts saved models firstRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).diskModelFloor ≤ diskModelStage)
    (hDiskModelR :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      (prepareRimRequirements charts saved models lastRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).diskModelFloor ≤ diskModelStage)
    (hFirstObs :
      let boxS := ((prepareReciprocals charts firstRows 3).seed chart).domain
      quarterRadius (firstRim position).val.errorScale diskObsStage ≤
        (outerFanEndGapTarget (uniformDiskSlope charts) boxS.diagonalSq target targetPos).val / 4)
    (hNextObs :
      let boxS := ((prepareReciprocals charts firstRows 3).seed chart).domain
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      quarterRadius (firstRim next).val.errorScale diskObsStage ≤
        (outerFanEndGapTarget (uniformDiskSlope charts) boxS.diagonalSq target targetPos).val / 4)
    (matched : RimEdgeMatch charts (prepareReciprocals charts refRows 3) saved fine fineExteriors
      extra intervals payments occurrence sheet chart (firstRim position).val
      (firstRim (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).val) :
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      RimEdgeWedgeDefect charts fine fineExteriors firstOrd lastOrd occurrence sheet host disk
        leftDisk rightDisk position d target := by
  let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  let face := Fin.cast disk.word_length.symm position
  let nextFace := Fin.cast disk.word_length.symm next
  let tStart := (leftDisk.2.1.val nextFace).val
  let tEnd := (leftDisk.2.1.val face).val
  let pairS (z : Canonical) : PrimitivePoint :=
    ⟨leftDisk.2.2.1.1.val.primitive.value.eval z, rightDisk.2.2.1.1.val.primitive.value.eval z⟩
  rcases matched with ⟨coarseSource, coarseSheet, subdiv, nativeIndex, faceEq, edgeEq,
    vertexPayments, chartEq, endpointsEquiv⟩
  have hDomRL : ((prepareReciprocals charts firstRows 3).seed chart).domain =
      ((prepareReciprocals charts lastRows 3).seed chart).domain :=
    (prepareReciprocals_model_geometry_eq firstRows lastRows charts 3 0 chart).1
  have lipL : ∀ {a b}, ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains a →
      ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains b →
      normSq (leftDisk.2.2.1.1.val.primitive.value.eval b - leftDisk.2.2.1.1.val.primitive.value.eval a) ≤
        uniformDiskSlope charts * normSq (b - a) := fun ha hb =>
    (congrArg (fun m : (prepareReciprocals charts firstRows 3).Mixed chart diskModelStage =>
      normSq (m.primitive.value.eval _ - m.primitive.value.eval _)) leftDisk.2.2.1.1.property).trans_le
      (disk_increment_le_uniformDiskSlope charts boundedFirst firstRows chart diskModelStage ha hb)
  have lipR : ∀ {a b}, ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains a →
      ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains b →
      normSq (rightDisk.2.2.1.1.val.primitive.value.eval b - rightDisk.2.2.1.1.val.primitive.value.eval a) ≤
        uniformDiskSlope charts * normSq (b - a) := fun ha hb =>
    (congrArg (fun m : (prepareReciprocals charts lastRows 3).Mixed chart diskModelStage =>
      normSq (m.primitive.value.eval _ - m.primitive.value.eval _)) rightDisk.2.2.1.1.property).trans_le
      (disk_increment_le_uniformDiskSlope charts boundedLast lastRows chart diskModelStage
        (hDomRL ▸ ha) (hDomRL ▸ hb))
  let subdivHost := rimWedgeTransportHost faceEq edgeEq host
  have hSub := @rimEdgeWedge_exists_depth sheets curve prepared charts refCoeffs refRows neighborhoods higher
    movementStart saved firstCoeffs lastCoeffs firstRows lastRows fineDepth fine fineExteriors sewing fineVertices
    identified meshes ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart
    models tolerance paid positiveTolerance firstOrd lastOrd ordered retains coarseSource
    (SourcePayments.get payments coarseSource).1 coarseSheet initial requested payments.branch payments.bank
    vertexPayments extra intervals intervalsRead subdiv nativeIndex subdivHost original count diskComp rimWord
    disk chart chartEq firstRim lastRim diskObsStage diskModelStage leftDisk rightDisk position
    (uniformDiskSlope charts) stepScale target (uniformDiskSlope_nonnegative charts) stepScaleNonneg targetPos
    hDiskStep hOrdStep lipL lipR hOrdL hOrdR hDiskModelL hDiskModelR hFirstObs hNextObs endpointsEquiv
  exact rimWedge_host_transport firstOrd lastOrd faceEq edgeEq host
    (fun d => dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d) target hSub

set_option cleanup.letToHave false in
/-- Transport `rimEdgeMatch_exists_depth` across `sameMesh` over bare mesh variables (no `ChartDomains`/`Collars`). -/
public theorem rimEdgeMatch_exists_depth_at
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {original : BranchGrid neighborhoods higher} {framed : BoundaryGrid.Framing original}
    {preparedMeshes : LiftedMeshes framed.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨original, framed⟩, preparedMeshes⟩)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (boundedFirst : ∀ basis, normSq (firstCoeffs basis) ≤ 2)
    (boundedLast : ∀ basis, normSq (lastCoeffs basis) ≤ 2)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {fineDepth : Nat} (fine : Refinement preparedMeshes.cells fineDepth)
    (fineExteriors : Exteriors fine) {sewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
    {meshes : identified.Meshes} (ordinaryCoordinates : Coordinates fine) (assembly : Incidence meshes)
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources preparedMeshes.cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models paid.stage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models paid.stage)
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
    (firstRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts firstRows 3) chart)
    (lastRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts lastRows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim diskObsStage
      diskModelStage)
    (rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim diskObsStage
      diskModelStage)
    (position : Fin rimWord.length)
    (stepScale target : Rational) (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target)
    (hDiskStep : uniformDiskSlope charts * (maxRimSourceScale saved + 1) ≤ stepScale)
    (hOrdStep : ∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale)
    (hOrdL :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      tolerance ≤ (prepareRimRequirements charts saved models firstRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).ordTol)
    (hOrdR :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      tolerance ≤ (prepareRimRequirements charts saved models lastRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).ordTol)
    (hDiskModelL :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      (prepareRimRequirements charts saved models firstRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).diskModelFloor ≤ diskModelStage)
    (hDiskModelR :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      (prepareRimRequirements charts saved models lastRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).diskModelFloor ≤ diskModelStage)
    (hFirstObs :
      let boxS := ((prepareReciprocals charts firstRows 3).seed chart).domain
      quarterRadius (firstRim position).val.errorScale diskObsStage ≤
        (outerFanEndGapTarget (uniformDiskSlope charts) boxS.diagonalSq target targetPos).val / 4)
    (hNextObs :
      let boxS := ((prepareReciprocals charts firstRows 3).seed chart).domain
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      quarterRadius (firstRim next).val.errorScale diskObsStage ≤
        (outerFanEndGapTarget (uniformDiskSlope charts) boxS.diagonalSq target targetPos).val / 4)
    (matched : RimEdgeMatchAt charts (prepareReciprocals charts refRows 3) saved sameMesh fine fineExteriors
      extra intervals payments occurrence sheet chart (firstRim position).val
      (firstRim (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).val) :
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      RimEdgeWedgeDefect charts fine fineExteriors firstOrd lastOrd occurrence sheet host disk
        leftDisk rightDisk position d target := by
  cases sameMesh
  exact rimEdgeMatch_exists_depth charts saved boundedFirst boundedLast firstRows lastRows fine fineExteriors
    ordinaryCoordinates assembly models paid positiveTolerance firstOrd lastOrd ordered retains intervals
    intervalsRead payments occurrence sheet host disk chart firstRim lastRim diskObsStage diskModelStage
    leftDisk rightDisk position stepScale target stepScaleNonneg targetPos hDiskStep hOrdStep hOrdL hOrdR
    hDiskModelL hDiskModelR hFirstObs hNextObs matched

end Purelib.Curves.Superelliptic.Periods.HigherDegree
