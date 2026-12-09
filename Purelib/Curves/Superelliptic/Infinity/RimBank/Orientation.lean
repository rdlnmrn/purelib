module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation.Signs
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularFloor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularCapacity
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.AngularBudget
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation.Bank
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Curves.Superelliptic.Infinity.RimBank
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Angular orientation of the actual installed infinity disk bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

universe u

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle (angularBudgetCoefficient)
open Purelib.Data.Vector (DependentVector)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The original installed disk bank is oriented at a paid common angular depth and stage.

The bank retains the actual original program for every position and its
own primitive and model cache. The relative chord and endpoint bounds
pay the same original cyclic successor used by the saved face decoder.
-/
@[expose] public def InstalledDiskBankOrientation : Prop :=
  ∀ (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (programs : RimObservationPrograms perimeter)
    (_reads : InstalledRimReads (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter intervals intervalsRead programs)
    (stage modelStage : Nat),
    let rate : Rational := 2 * (1024 + 1)
    let capacity := grid.prepareAngularCapacity
    let angular := grid.prepareAngularFloor
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    let allowance := rimTailAllowance (attached := attached)
    let scale := nativeRimEndpointErrorScale (sourceFloor := sourceFloor) payments sameOrdinary
      perimeter intervals intervalsRead
    angularBudgetCoefficient capacity.val rate * quarterRadius 1 fine.1 < (angular.val / 4) ^ 2 →
    (∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      quarterRadius (scale component position) stage ≤ (quarterRadius 1 fine.1) ^ 2) →
    CappedRimMovementAt perimeter programs spatial allowance stage →
    let chart := fun row => (attachedComponentBijection payments sameMesh perimeter).val.forward row
    let rim := fun row position => (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter row position intervals intervalsRead).2.2.2.1
    ∀ (bank : DependentVector (fun row => retained.DiskRimPreparation (chart row) (closed.1.get row)
      (rim row) stage modelStage))
      (row : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get row).1.length),
      0 ≤ coordinateTriangleArea ((bank.get row).cornerPoint face 0)
        ((bank.get row).cornerPoint face 1) ((bank.get row).cornerPoint face 2)

set_option cleanup.letToHave false in
/-- The common angular budget supplies every face sign of the same original installed disk bank. -/
public theorem installedDiskBank_orientation :
    InstalledDiskBankOrientation.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) := by
  intro payments sameOrdinary sameMesh perimeter closed intervals intervalsRead programs reads stage modelStage
    rate capacity angular spatial allowance scale cutoff stagePaid motion chart rim bank
  have signed := installedRim_orientation (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
    payments sameOrdinary sameMesh perimeter intervals intervalsRead programs reads stage cutoff stagePaid motion
  exact DiskRimPreparation.bank_cornerArea_nonnegative_of_program_orientation (word := perimeter.componentWordAt)
    (disk := fun row => closed.1.get row) (chart := chart) (rim := rim) bank
    (fun row position => (programs row position).1) (fun row position => (reads row position).1) signed

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
