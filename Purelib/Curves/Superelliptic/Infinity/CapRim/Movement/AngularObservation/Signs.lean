module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation.Errors
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialWidth.Relative
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.Signed
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularFloor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularCapacity
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.AngularBudget
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.ClockWidth
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Totals
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Signed orientation of the original installed native rim cycles -/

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
open Purelib.Integration.Energy.AffineTriangle (crossEnergy angularBudgetCoefficient)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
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
/-- The uniform angular depth and endpoint stage pay the sign at every original installed rim position.

The same original program word and cyclic join supply both observations.
The retained depth pays the relative chord and angular margin, and the
original common observation stage pays the two endpoint errors.
-/
@[expose] public def InstalledRimOrientation : Prop :=
  ∀ (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (programs : RimObservationPrograms perimeter)
    (_reads : InstalledRimReads (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter intervals intervalsRead programs)
    (stage : Nat),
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
    ∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      let next := nextRimPosition perimeter component position
      0 < crossEnergy ((programs component next).1.sample stage) ((programs component position).1.sample stage)

set_option cleanup.letToHave false in
/-- The signed area is positive at the actual original native cyclic pair. -/
public theorem installedRim_orientation :
    InstalledRimOrientation.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) := by
  intro payments sameOrdinary sameMesh perimeter intervals intervalsRead programs reads stage rate capacity angular
    spatial allowance scale cutoff stagePaid motion component position next
  let chart := (attachedComponentBijection payments sameMesh perimeter).val.forward component
  let packet := perimeter.decomposition.components.get component
  let address := perimeter.componentSourceAt packet position
  let child := rimChildSource grid sameOrdinary (attached := attached) address.val.2
  let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
  let ordinal := Fin.cast width.symm child.2
  let edge := intervals.get ordinal
  let delta := edge.right.parameter - edge.left.parameter
  have member : edge ∈ Subdivision.dyadicEdges fine.1 .first .last :=
    Eq.mp (congrArg (fun word => edge ∈ word) intervalsRead) (List.getElem_mem ordinal.isLt)
  have widths := originalChild_clockWidth fine.1 edge member
  have relative := cappedRimMovementAt_chord_le_relative (grid := grid) (attached := attached) sameOrdinary
    intervals intervalsRead perimeter programs stage delta widths.1 widths.2.1 widths.2.2 motion
  have here := installedRim_base_observations (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
    payments sameOrdinary sameMesh perimeter intervals intervalsRead programs reads stage component position
  have following := installedRim_base_observations (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
    payments sameOrdinary sameMesh perimeter intervals intervalsRead programs reads stage component next
  let installedAt (index : Fin (perimeter.componentWordAt component).length) :
      CappedRimParameters retained perimeter component index chart :=
    cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh perimeter component index
      intervals intervalsRead
  let domain (program : GeometricApproximation) := (retained.seed chart).domain.Contains (program.sample stage)
  let support (original : ChartParameter retained chart) (program : GeometricApproximation)
      (read : program = original.val) : domain program :=
    Eq.mp (congrArg domain read.symm) (original.property stage)
  have firstInside := support (installedAt position).2.2.2.1 (programs component position).1
    (reads component position).1
  have terminalInside := support (installedAt position).2.2.2.2 (programs component position).2
    (reads component position).2
  have successorInside := support (installedAt next).2.2.2.1 (programs component next).1 (reads component next).1
  let first : Canonical := (programs component position).1.sample stage
  let terminal : Canonical := (programs component position).2.sample stage
  let successor : Canonical := (programs component next).1.sample stage
  let error := quarterRadius (scale component position) stage
  exact sourceChild_reverseCrossEnergy_pos_of_budgets grid child.1 fine.1 intervals intervalsRead ordinal chart
    first terminal successor allowance error error firstInside terminalInside successorInside
    here.2.1 here.2.2.1 following.2.1
    (motion.2 component position) relative.1 (relative.2.1.trans_eq widths.2.2)
    here.2.2.2.1 here.2.2.2.2 (stagePaid component position)
    (stagePaid component position) (relative.2.2 component position) cutoff

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
