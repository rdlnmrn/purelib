module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.CutRelative.Reserve
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Span.Family
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Requests
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFixedSlopeReserve.Finite
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFixedSlope.Reserve
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Span
public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Rows

/-! # Signed handle energy on the selected cap table and the saved installed disks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeContactSelection FixedSlopeSupportRadii FrameAttachment rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BoundaryGrid.ComponentPoint (ChartParameter)

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}

variable {source : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame source}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The real selected fixed-slope caps and installed disk reserves leave half the ordinary energy floor.

The cap span and original branch losses come from the same observed cap
table used by the closed contacts. The disk loss is the quadrance loss
of each supplied native installed row. Both prescribed contact payments
use the resulting literal closed corner table and its cached word sample.
-/
@[expose] public def SelectedFixedSlopeQuadranceHandleBound : Prop :=
  ∀ (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (programs : (disk : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt disk).length → ChartParameter retained (chart disk))
    (observationStage modelStage : Nat)
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0))
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    {capDepth capFloor : Nat} {contactAllowance : Rational}
    (selected : FixedSlopeContactSelection (frame := frame) caps rows capDepth contactAllowance)
    (annular : caps.AnnularSecantBanks capFloor) (_later : annular.stage ≤ selected.1)
    (ordinaryValues : Fin attached.1.val.assembly.count → PrimitiveValues 3)
    (ordinarySpan : Rational)
    (_ordinarySpanPaid : ∀ face first last,
      coordinateLength (ordinaryValues face last - ordinaryValues face first) ≤ ordinarySpan)
    (ordinaryFloor : Rational) (positive : 0 < ordinaryFloor)
    (_ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (envelope : Fin prepared.faces.holes.length → Box)
    (_radius : FixedSlopeSupportRadii frame collars)
    (_refines : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (frame.get branch).support.cap.box.Refines (envelope hole))
    (_capsCovered : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      selected.2.val.boundaryLoss hole (envelope hole) ≤
        branchEnergyReserve ordinaryFloor curve.polynomial.natDegree branch)
    (_diskPaid : ∀ row, -(saved.get row).quadranceEnergyLoss ≤ (saved.get row).signedEnergy)
    (_disksCovered : sumFin (fun row => (saved.get row).quadranceEnergyLoss) ≤ closedEnergyReserve ordinaryFloor),
    let finite := attached.1.val.family
    let tables := selected.2.val
    let capValues := fun row face => tables.primitiveTables.get row face
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues (finite.cornerValues ordinaryValues capValues) diskValues
    let sample := CachedSample.build polygon.patch values
    let capSpan := frame.primitiveSpanCeiling rows
    let span := max ordinarySpan (max capSpan (retained.diskFamilySpanCeiling chart initial))
    let reserve := closedEnergyReserve ordinaryFloor
    let reservePositive := closedEnergyReserve_positive positive
    let requests := polygon.patch.prepareRelativeHandleRequests span reserve reserve reservePositive reservePositive
    ∀ {word : BoundaryWord.ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : word.Normalization)
      (area : WordArea.CutBoundaryWord.AreaSample word.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (contacts : BoundaryContactBank polygon.patch.cut word.pairing) (bank : ContactBank polygon.patch.assembly),
      bank.totalMismatch values ≤ min requests.1.sewing.tolerance requests.2.tolerance →
      (∀ index, (contacts.entries.get index).contact.mismatch values ≤ requests.2.tolerance) →
      ordinaryFloor / 2 < (2 * evaluated.area).im / 4

set_option cleanup.letToHave false in
/-- Transfer the ordinary floor and the original cap and disk reserves to the selected handle reading. -/
public theorem selectedFixedSlope_savedDisk_handles_half_of_quadrance :
    SelectedFixedSlopeQuadranceHandleBound (frame := frame) (retained := retained) (attached := attached) := by
  intro perimeter closed forest polygon chart programs observationStage modelStage initial saved
    capDepth capFloor contactAllowance selected annular later ordinaryValues ordinarySpan ordinarySpanPaid ordinaryFloor
    positive ordinaryPaid envelope radius refines capsCovered diskPaid disksCovered
    finite tables capValues diskValues values sample capSpan span reserve reservePositive requests
    word normal area evaluated contacts bank paid matched
  have capRows := tables.branch_reserves_paid annular later ordinaryFloor positive envelope radius refines capsCovered
  have capSpanPaid (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length)
      (first last : Fin 3) :
      coordinateLength (capValues row face last - capValues row face first) ≤ capSpan :=
    tables.primitiveTables_span_le row face first last
  exact closedDiskEnergy_handles_half_of_row_reserves retained finite closed polygon initial saved
    ordinaryValues capValues ordinarySpanPaid capSpanPaid ordinaryFloor _ ordinaryPaid capRows.1
    (fun row => (saved.get row).quadranceEnergyLoss) diskPaid positive capRows.2.le disksCovered
    (word := word) normal area evaluated contacts bank paid matched

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
