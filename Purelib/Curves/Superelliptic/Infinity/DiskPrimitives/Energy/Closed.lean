module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Data.Vector.Dependent

/-! # Signed energy across the original closed infinity attachment -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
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

/-- The signed energy of the original closed frame after its finite and disk row losses.

The signed disk estimates apply to the exact values read by the appended faces.
-/
public theorem closedDiskEnergy_lower_of_row_losses
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (diskValues : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face)))
    (diskLoss : Fin diskCount → Rational)
    (diskPaid : ∀ row, -diskLoss row ≤ sumFin (fun face => cornerEnergy (diskValues row face))) :
    let finiteValues := finite.cornerValues ordinaryValues capValues
    ordinaryFloor - sumFin capLoss - sumFin diskLoss ≤
      sumFin (fun face => cornerEnergy (closed.2.val.cornerValues finiteValues diskValues face)) := by
  intro finiteValues
  have finitePaid : ordinaryFloor - sumFin capLoss ≤ sumFin (fun face => cornerEnergy (finiteValues face)) :=
    finite.cornerEnergy_lower_of_row_losses ordinaryValues capValues ordinaryFloor capLoss
      ordinaryPaid capPaid
  exact closed.2.val.cornerEnergy_lower_of_row_losses finiteValues diskValues (ordinaryFloor - sumFin capLoss)
    diskLoss finitePaid diskPaid

/-- The signed energy of the original closed frame retains the ordinary floor after both chart losses.

The finite prefix reads the original ordinary and branch cap tables. Each
appended infinity face reads its original ordered corners from the same
centered primitive bank used for the retained disk contacts.
-/
public theorem closedDiskEnergy_lower {actual : ComponentCoordinates products}
    {retained : ReciprocalPreparation actual rows start}
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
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
    let diskLoss := fun row => (saved.get row).signedEnergyLoss
    ordinaryFloor - sumFin capLoss - sumFin diskLoss ≤
      sumFin (fun face => cornerEnergy (closed.2.val.cornerValues finiteValues diskValues face)) :=
  closedDiskEnergy_lower_of_row_losses finite closed (fun row face => (saved.get row).2.2.2.val face)
    ordinaryValues capValues ordinaryFloor capLoss ordinaryPaid capPaid
    (fun row => (saved.get row).signedEnergyLoss) (fun row => (saved.get row).signedEnergy_lower)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
