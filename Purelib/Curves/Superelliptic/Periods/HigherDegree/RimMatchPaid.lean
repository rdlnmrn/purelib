module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.BasisRimPaid
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseFrame
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimPaid
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimBridge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimSchedule
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paid rim-edge mismatch theorem on the closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (componentOrdinaryHost)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Paid rim-edge mismatch at an opaque paid stage (zero `FixedSlopeFrame`/`EnergyCollars` binders). -/
public theorem freeCut_rimPaid {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, prepared⟩)
    {j : Fin curve.differentialDimension}
    {ordTol : Rational} (ordTolPos : 0 < ordTol)
    (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (diskObs diskModel : Nat)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (chartAt : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (hChart : ∀ c, chartAt c = (attachedComponentBijection payments sameMesh perimeter).val.forward c)
    (rimAt : (c : Fin perimeter.decomposition.components.length) → Fin (perimeter.componentWordAt c).length →
      ChartParameter (prepareReciprocals charts (basisRows curve j) 3) (chartAt c))
    (hRimEq : ∀ c p, (rimAt c p).val =
      (cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
        perimeter c p (Subdivision.dyadicEdges fine.1 .first .last) rfl).2.2.2.1.val)
    (dBank : DependentVector fun c =>
      (prepareReciprocals charts (basisRows curve j) 3).DiskRimPreparation (chartAt c) (closed.1.get c)
        (rimAt c) diskObs diskModel)
    (hOrdLeRim : ordTol ≤ (prepareRimRequirements charts saved models (basisRows curve j)
      allowance allowancePos).ordTol)
    (hModelLe : (prepareRimRequirements charts saved models (basisRows curve j)
      allowance allowancePos).diskModelFloor ≤ diskModel)
    (hObsGeEnd : prepareRimObservationStage (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter (Subdivision.dyadicEdges fine.1 .first .last) rfl (basisRows curve j)
      diskModel allowance allowancePos ≤ diskObs)
    (comp : Fin perimeter.decomposition.components.length)
    (pos : Fin (perimeter.componentWordAt comp).length) :
    let packet := perimeter.decomposition.components.get comp
    let addr := perimeter.componentSourceAt packet pos
    let occ := attached.2.2.get addr.val.2
    let host := componentOrdinaryHost (attached := attached) perimeter comp pos
    let corners := (dBank.get comp).2.2.2.val (Fin.cast (closed.1.get comp).word_length.symm pos)
    let ordPrim := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve j) models ordPaid.stage
    let polynomial := (ordPrim.atHost occ.face host).primitive.value
    let point := (fine.2.val.mesh occ.face).vertices.coordinate
    normSq ((corners 2 - corners 1) +
      (polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start))) ≤ allowance := by
  intro packet addr occ host corners ordPrim polynomial point
  let sheet := (perimeter.incoming.values addr.val.2).forward (packet.2.get addr.val.1)
  have hEnd := basis_rimEnd_paid charts saved perimeter closed payments sameOrdinary sameMesh
    (basisRows curve j) diskObs diskModel allowance allowancePos hObsGeEnd chartAt hChart rimAt hRimEq dBank comp
  have hMatch := @rim_edge_match_of_sameProg sheets curve products charts (referenceCoefficients curve)
    refRows neighborhoods higher 7 saved 7 11 saved.source domains
    prepared realized 3 1 squareAt collars fine fineRealized caps attached perimeter
    payments sameOrdinary sameMesh (Subdivision.dyadicEdges fine.1 .first .last) rfl chartAt hChart
    (fun c p => (rimAt c p).val) hRimEq comp pos
  exact rim_edge_match_paid_at charts saved sameMesh (basisRows curve j) fine.2.val fineRealized.sewn.1
    fineCoords attached.1.val.assembly models ordPaid ordTolPos ordPrim fineOrdered fine.2.property.1
    (Subdivision.dyadicEdges fine.1 .first .last) rfl payments occ sheet host (closed.1.get comp)
    (chartAt comp) (rimAt comp) diskObs diskModel (dBank.get comp) pos allowance allowancePos
    hMatch hOrdLeRim hModelLe (hEnd pos) (hEnd (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
