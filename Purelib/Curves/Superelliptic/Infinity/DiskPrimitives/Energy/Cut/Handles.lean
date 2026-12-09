module

import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison.Complete.Energy

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Accuracy
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
public import Purelib.Topology.Surface.Boundary.BoundaryContactErrors
public import Purelib.Topology.Surface.Cut.WordAreaBounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Retain a strict signed lower bound on the original closed-cut handle area -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct pow_pos_direct sub_lt_sub_right_direct)
open Purelib.Data.Gaussian.Norm.Coordinates (im_sub_sq_le_basic_normSq)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison (FaceAreaRequest quarter_lower_of_sub_sq)
open Purelib.Topology.Surface.Boundary.BoundaryContactErrors (BoundaryContactRequest)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {start : Nat}
  {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

/-- The measured native losses and paid word correction bound the original handle energy.

The signed area and normal-form evaluation use the same retained cut
and primitive sample. Two requests pay sewing and the exposed source
pairs. The original cap and disk losses remain in the energy estimate.
-/
public theorem closedDiskEnergy_handles_lower {actual : ComponentCoordinates products}
    {retained : ReciprocalPreparation actual rows start}
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    {chart : Fin diskCount → Fin products.components.components.length}
    {programs : (disk : Fin diskCount) → Fin (words disk).length → ChartParameter retained (chart disk)}
    {observationStage modelStage : Nat}
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face))) :
    let finiteValues := finite.cornerValues ordinaryValues capValues
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues finiteValues diskValues
    let diskLoss := fun row => (saved.get row).signedEnergyLoss
    ∀ (sample : CachedSample polygon.patch values)
      {retained : BoundaryWord.ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : retained.Normalization)
      (area : WordArea.CutBoundaryWord.AreaSample retained.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (contacts : BoundaryContactBank polygon.patch.cut retained.pairing)
      (bank : ContactBank polygon.patch.assembly)
      {magnitude sewingAllowance wordMagnitude wordAllowance : Rational}
      (request : FaceAreaRequest polygon.patch.assembly magnitude ((4 * sewingAllowance) ^ 2))
      (wordRequest : BoundaryContactRequest polygon.patch.assembly
        (Aggregate.perTerm (Weighted.allowance ((4 * wordAllowance) ^ 2)
          (WordAreaBounds.CutWordArea.areaWeight wordMagnitude polygon.patch.cut.boundary.length))
          polygon.patch.cut.boundary.length)),
      (∀ source index, normSq (values source index - values source 0) ≤ magnitude) →
      bank.totalMismatch values ≤ request.sewing.tolerance → 0 < sewingAllowance →
      (∀ vertex, normSq (sample.sewn.values vertex) ≤ wordMagnitude) →
      bank.totalMismatch values ≤ wordRequest.tolerance →
      (∀ index, (contacts.entries.get index).contact.mismatch values ≤ wordRequest.tolerance) →
      0 ≤ wordMagnitude → 0 < wordAllowance →
      ordinaryFloor - sumFin capLoss - sumFin diskLoss - sewingAllowance - wordAllowance <
        (2 * evaluated.area).im / 4 := by
  intro finiteValues diskValues values diskLoss sample retainedWord normal area evaluated contacts bank
    magnitude sewingAllowance wordMagnitude wordAllowance request wordRequest bounded paid positive
    boundaryBound wordPaid matched wordNonnegative wordPositive
  have measured := closedDiskEnergy_cutBoundary_lower finite closed polygon saved ordinaryValues capValues
    ordinaryFloor capLoss ordinaryPaid capPaid sample bank request bounded paid positive
  have scalePositive := mul_pos_direct (by decide : (0 : Rational) < 4) wordPositive
  have squarePositive : 0 < (4 * wordAllowance) ^ 2 := pow_pos_direct scalePositive 2
  have close := sample.boundary_handles_accurate normal area evaluated contacts bank squarePositive
    wordNonnegative wordRequest wordPaid matched boundaryBound
  have square := (im_sub_sq_le_basic_normSq sample.boundaryArea (2 * evaluated.area)).trans_lt close
  exact (sub_lt_sub_right_direct measured wordAllowance).trans (quarter_lower_of_sub_sq wordPositive square)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
