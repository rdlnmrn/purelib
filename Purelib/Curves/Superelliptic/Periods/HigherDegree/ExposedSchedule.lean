module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Payment

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.ExposedContacts.FixedSlope
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRimPayment.Assembly
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ContactClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ContactSchedule
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanPaid
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Nat.Order
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # Exposed cut-pair contact-mismatch payment for the higher-degree basis clocks -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeSupportRadii FixedSlopeTables FrameAttachment OuterFanBudget)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements OrdinaryCutPayment prepareLeafPrimitives prepareOrdinarySeamRequest)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

section Exposed

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Every basis differential `j` pays every exposed cut pair up to `perContactAllowance (quarterRadius 1 s)`. -/
public theorem basisValuesAt_exposed_le
    (radiusBound : FixedSlopeSupportRadii frame collars)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {coordinates : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates sources current modelStart)
    (banks : caps.CornerBanks)
    (ordered : sources.depth ≤ prepared.cells.depth + fine.1)
    (internal : coordinates.InternalContacts)
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    (exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SinglePolygon finiteForest)
    (bank : ContactBank (perimeter.prepareClosedCut closed coordinates finite).2.patch.assembly)
    {pairing : ProjectedEdgePairing (perimeter.prepareClosedCut closed coordinates finite).2.patch.cut.vertexLabels
      (perimeter.prepareClosedCut closed coordinates finite).2.patch.cut.boundary}
    (contacts : BoundaryContactBank (perimeter.prepareClosedCut closed coordinates finite).2.patch.cut pairing)
    (originalContacts : contacts =
      BoundaryContactBank.build (perimeter.prepareClosedCut closed coordinates finite).2.patch.cut pairing)
    (annularStage : Nat)
    (tol : Nat → Rational) (tolPos : ∀ k, 0 < tol k)
    (paid : ∀ k, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (tol k))
    (capDepth : Nat → Nat)
    (s : Nat) (j : Fin curve.differentialDimension)
    (ordLeSeam : tol s ≤ (prepareOrdinarySeamRequest (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve j) models internal exterior (bank.perContactAllowance (quarterRadius 1 s))
      (bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos s))).val)
    (ordLeFan : tol s ≤ (prepareOuterFanRequirements frame collars models (basisRows curve j)
      (bank.perContactAllowance (quarterRadius 1 s))
      (bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos s))).ordTol)
    (capDepthGe : (prepareOuterFanRequirements frame collars models (basisRows curve j)
      (bank.perContactAllowance (quarterRadius 1 s))
      (bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos s))).capDepthFloor ≤ capDepth s)
    (rimVec : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (diskVals : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (diskRead : ∀ row face, diskVals row face = Disk.cornerValues (closed.1.get row) (rimVec row) face)
    (rimPaid : ∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      let packet := perimeter.decomposition.components.get component
      let address := perimeter.componentSourceAt packet position
      let occurrence := attached.2.2.get address.val.2
      let host := componentOrdinaryHost (attached := attached) perimeter component position
      let corners := diskVals component (Fin.cast (closed.1.get component).word_length.symm position)
      let ordPrim := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (basisRows curve j) models (paid s).stage
      let polynomial := (ordPrim.atHost occurrence.face host).primitive.value
      let point := (fine.2.val.mesh occurrence.face).vertices.coordinate
      normSq ((corners 2 - corners 1) +
        (polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start))) ≤
        bank.perContactAllowance (quarterRadius 1 s)) :
    let al : Nat → Rational := fun k => bank.perContactAllowance (quarterRadius 1 k)
    let alPos : ∀ k, 0 < al k := fun k => bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos k)
    let capSample := basisCapSampleClock radiusBound attached models ordered banks al alPos tol tolPos paid
      capDepth annularStage
    let rows := basisRows curve j
    let ordVals := (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models (paid s).stage).cornerValues attached.1.val.assembly
    let capVals := fun r f => (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound
      rows (capSample s) (capDepth s)).primitiveTables.get r f
    let values := closed.2.val.cornerValues (attached.1.val.family.cornerValues ordVals capVals) diskVals
    ∀ index, (contacts.entries.get index).contact.mismatch values ≤ bank.perContactAllowance (quarterRadius 1 s) := by
  intro al alPos capSample rows ordVals capVals values
  let ordPrim := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models (paid s).stage
  let ordReq := (prepareOrdinarySeamRequest (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    rows models internal exterior (al s) (alPos s)).of_le _ (tolPos s) ordLeSeam
  let ordCut : OrdinaryCutPayment (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models internal exterior (al s) := ⟨ordReq, paid s, ordPrim⟩
  let capEntries := prepareFixedSlopeRowsOnBanks frame caps banks radiusBound rows (capSample s) (capDepth s)
  let capTbl : FixedSlopeTables frame caps rows (capSample s) (capDepth s) := ⟨banks, capEntries⟩
  have hCapSampleRaw := raw_le_makeMonotone (fun k =>
    max annularStage (max (capDepth k) (finMaxNat k fun i : Fin curve.differentialDimension =>
      let r := basisRows curve i
      let p := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) r models (paid k).stage
      let fanStage := prepareOuterFanSampleStage radiusBound attached.1.val ordered r banks (al k) (alPos k)
        (paid k) (tolPos k) p (capDepth k)
      let rowStage := finMaxNat 0 fun hole : Fin prepared.faces.holes.length =>
        FaceQuery.CornerBank.FixedSlopeOuterPayments.stage (collars.2.2.get hole).geometry (caps.get hole)
          (capHoleOuterPayments banks r (capDepth k) (al k) (alPos k) hole) 0
      max fanStage rowStage))) s
  have hCapDepthLeSample : capDepth s ≤ capSample s :=
    ((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)).trans hCapSampleRaw
  have hBasisCapLe :
      max (prepareOuterFanSampleStage radiusBound attached.1.val ordered rows banks (al s) (alPos s)
            (paid s) (tolPos s) ordPrim (capDepth s))
          (finMaxNat 0 fun hole : Fin prepared.faces.holes.length =>
            FaceQuery.CornerBank.FixedSlopeOuterPayments.stage (collars.2.2.get hole).geometry (caps.get hole)
              (capHoleOuterPayments banks rows (capDepth s) (al s) (alPos s) hole) 0) ≤ capSample s :=
    ((le_finMaxNat s _ j).trans ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))).trans hCapSampleRaw
  have hOuterPaid : ∀ hole : Fin prepared.faces.holes.length, capTbl.OuterRowsPaid hole (al s) := by
    intro hole index
    let outerPay := capHoleOuterPayments banks rows (capDepth s) (al s) (alPos s) hole
    have hHoleGe :
        FaceQuery.CornerBank.FixedSlopeOuterPayments.stage (collars.2.2.get hole).geometry (caps.get hole)
          outerPay 0 ≤ capSample s :=
      ((le_finMaxNat 0 _ hole).trans (Nat.Order.le_max_right _ _)).trans hBasisCapLe
    have hSample := FaceQuery.CornerBank.FixedSlopeOuterPayments.samples_lt
      (collars.2.2.get hole).geometry (caps.get hole) outerPay 0 (capSample s) hHoleGe index
    have hPrimEq := prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound rows
      (capSample s) (capDepth s) hole
    have hValEq : (capTbl.get hole).2.primitive.value = outerPay.1.1.value :=
      congrArg (·.value) hPrimEq
    have hGoalEq :
        al s / denseLipschitzBound (capTbl.get hole).2.primitive.value
            (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap.box =
          al s / denseLipschitzBound outerPay.1.1.value
            (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap.box :=
      congrArg (fun poly : CoefficientPolynomial => al s / denseLipschitzBound poly
        (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap.box) hValEq
    exact hSample.trans_eq hGoalEq.symm
  have hMixedCap :
      ∀ (row : Fin caps.counts.count)
        (index : let hole := Fin.cast caps.counts.count_eq row
          Fin (collars.2.2.get hole).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
        OuterFanBudget attached.1.val (ordCut.cornerValues attached.1.val.assembly)
          (fun r f => capTbl.primitiveTables.get r f) row index fan (al s) := by
    intro row index fan
    exact outerFanSampleStage_paid radiusBound attached.1.val ordered rows banks (al s) (alPos s) (paid s) (tolPos s)
      ordLeFan ordPrim (capDepth s) capDepthGe (capSample s)
      ((Nat.Order.le_max_left _ _).trans hBasisCapLe)
      hCapDepthLeSample capEntries
      (prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound rows (capSample s) (capDepth s))
      row index fan
  exact perimeter.fixedSlope_exposed_contact_mismatches_le closed coordinates
    (perimeter.prepareClosedCut closed coordinates finite).2.patch.cut pairing contacts originalContacts
    rimVec diskVals diskRead capTbl (alPos s) ordCut ordered hOuterPaid hMixedCap fun index mixed =>
      perimeter.mixed_rim_mismatch_le_of_cyclic closed coordinates (inverse := sources) (models := models)
        ordCut (fun r f => capTbl.primitiveTables.get r f) diskVals rimPaid
        (contacts.entries.get index).contact
        (originalContacts.symm ▸ BoundaryContactBank.build_cyclic
          (perimeter.prepareClosedCut closed coordinates finite).2.patch.cut pairing index) mixed

end Exposed

end Purelib.Curves.Superelliptic.Periods.HigherDegree
