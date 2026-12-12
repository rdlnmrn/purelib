module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedgeClocks
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Common existential dyadic depth for all closed-perimeter infinity-rim cross-chart wedges -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter (componentOrdinaryHost)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Common existential dyadic depth covering every closed-perimeter infinity-rim edge once `ordTol`,
`diskModelStage`, and `diskObsStage` satisfy `prepareRimWedgeSchedule`. -/
public theorem rimWedge_exists_depth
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
    {sourceFloor frameRequest : Nat}
    {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
    {preparedMeshes : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max sourceFloor fine.1) frameRequest)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, preparedMeshes⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    {ordinaryCoordinates : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources preparedMeshes.cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    (assembly : Incidence fineRealized.meshes)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models
      paid.stage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models
      paid.stage)
    (ordered : sources.depth ≤ preparedMeshes.cells.depth + fine.1)
    (retains : Retains preparedMeshes.refined fine.2.val)
    (diskObsStage diskModelStage : Nat)
    (chart : Fin perimeter.decomposition.components.length → Fin prepared.components.components.length)
    (firstRim : (c : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt c).length →
      ChartParameter (prepareReciprocals charts firstRows 3) (chart c))
    (lastRim : (c : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt c).length →
      ChartParameter (prepareReciprocals charts lastRows 3) (chart c))
    (leftDisks : (c : Fin perimeter.decomposition.components.length) →
      (prepareReciprocals charts firstRows 3).DiskRimPreparation (chart c)
        (closed.1.get c) (firstRim c) diskObsStage diskModelStage)
    (rightDisks : (c : Fin perimeter.decomposition.components.length) →
      (prepareReciprocals charts lastRows 3).DiskRimPreparation (chart c)
        (closed.1.get c) (lastRim c) diskObsStage diskModelStage)
    (matched : ∀ (c : Fin perimeter.decomposition.components.length)
      (p : Fin (perimeter.componentWordAt c).length),
      let packet := perimeter.decomposition.components.get c
      let address := perimeter.componentSourceAt packet p
      let occurrence := attached.2.2.get address.val.2
      let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
      let next := cyclicSuccessor ((Nat.zero_le p.val).trans_lt p.isLt) p
      RimEdgeMatchAt charts (prepareReciprocals charts refRows 3) saved sameMesh fine.2.val
        fineRealized.sewn.1 fine.1 intervals payments occurrence sheet (chart c)
        (firstRim c p).val (firstRim c next).val)
    (target : Rational) (targetPos : 0 < target) :
    let sch := prepareRimWedgeSchedule charts saved models firstRows lastRows
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chart (fun comp pos => (firstRim comp pos).val) target targetPos
    tolerance ≤ sch.ordTol →
    sch.diskModelFloor ≤ diskModelStage →
    sch.diskObsStage ≤ diskObsStage →
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      ∀ (c : Fin perimeter.decomposition.components.length) (p : Fin (perimeter.componentWordAt c).length),
        let packet := perimeter.decomposition.components.get c
        let address := perimeter.componentSourceAt packet p
        let occurrence := attached.2.2.get address.val.2
        let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
        let host := componentOrdinaryHost (attached := attached) perimeter c p
        RimEdgeWedgeDefect charts fine.2.val fineRealized.sewn.1 firstOrd lastOrd occurrence sheet host
          (closed.1.get c) (leftDisks c) (rightDisks c) p d target := by
  intro sch hOrdTol hModel hObs
  have hSpec := prepareRimWedgeSchedule_spec charts saved models firstRows lastRows
    perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
    chart (fun comp pos => (firstRim comp pos).val) target targetPos
  refine exists_common_depth_fin fun c => exists_common_depth_fin fun p => ?_
  let next := cyclicSuccessor ((Nat.zero_le p.val).trans_lt p.isLt) p
  let packet := perimeter.decomposition.components.get c
  let address := perimeter.componentSourceAt packet p
  let occurrence := attached.2.2.get address.val.2
  let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
  let host := componentOrdinaryHost (attached := attached) perimeter c p
  exact @rimEdgeMatch_exists_depth_at sheets curve prepared charts refCoeffs refRows neighborhoods higher
    movementStart saved source domains.val preparedMeshes sameMesh firstCoeffs lastCoeffs boundedFirst boundedLast
    firstRows lastRows (preparedMeshes.cells.depth + fine.1) fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
    fineRealized.vertices fineRealized.identified fineRealized.meshes ordinaryCoordinates assembly ordinaryPolynomial
    constants ceiling sources current modelStart models tolerance paid positiveTolerance firstOrd lastOrd ordered
    retains fine.1 intervals intervalsRead (Nat.max sourceFloor fine.1) frameRequest payments occurrence sheet host
    (fineRealized.vertices.count + caps.counts.total) perimeter.decomposition.components.length c
    (perimeter.componentWordAt c) (closed.1.get c) (chart c) (firstRim c) (lastRim c)
    diskObsStage diskModelStage (leftDisks c) (rightDisks c) p sch.stepScale target sch.stepScaleNonneg targetPos
    hSpec.1 hSpec.2.1 (hOrdTol.trans hSpec.2.2.1.1) (hOrdTol.trans hSpec.2.2.1.2)
    (hSpec.2.2.2.1.1.trans hModel) (hSpec.2.2.2.1.2.trans hModel)
    (hSpec.2.2.2.2 c p diskObsStage hObs) (hSpec.2.2.2.2 c next diskObsStage hObs) (matched c p)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
