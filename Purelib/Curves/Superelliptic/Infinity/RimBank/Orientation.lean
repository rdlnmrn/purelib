module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialWidth.Chord
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.ClockWidth
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial.Width
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Totals
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Tactic.Ring
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation.Errors
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.Signed
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularFloor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularCapacity
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.AngularBudget
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation.Bank
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Curves.Superelliptic.Infinity.RimBank
import Purelib.Data.Vector.Dependent

/-! # Angular orientation of the actual installed infinity disk bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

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
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Purelib.Approximation.Rational.Budget.Aggregate (perTerm_positive)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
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
/-- The original cyclic motion pays the width-relative chord at every installed position.

The width is the actual unit child width at the held common depth.
The existing half-budget theorem uses the same native source motion
and terminal-to-successor comparison at the original stage.
-/
@[expose] public def CappedRimRelativeChordBound : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (programs : RimObservationPrograms perimeter) (stage : Nat)
    (width : Rational) (_positive : 0 < width) (_widthLe : width ≤ 1)
    (_squared : width ^ 2 = quarterRadius 1 fine.1),
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    let allowance := rimTailAllowance (attached := attached)
    CappedRimMovementAt perimeter programs spatial allowance stage →
    0 ≤ allowance ∧ allowance ≤ width ^ 2 ∧
      ∀ (component : Fin perimeter.decomposition.components.length)
        (position : Fin (perimeter.componentWordAt component).length),
        let next := nextRimPosition perimeter component position
        coordinateLength ((programs component position).1.sample stage - (programs component next).1.sample stage) ≤
          (2 * ((1024 : Rational) + 1)) * width

set_option cleanup.letToHave false in
/-- Bound the actual original joined rim chords and joins at their relative dyadic rates. -/
public theorem cappedRimMovementAt_chord_le_relative :
    CappedRimRelativeChordBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter programs stage width positive widthLe squared
    spatial allowance motion
  let maximum := (2 * ((1024 : Rational) + 1)) * width
  have budgets := relativeChord_halfBudgets positive widthLe squared
  have allowanceNonnegative : 0 ≤ allowance :=
    (perTerm_positive (by decide : (0 : Rational) < 1 / 2) _).le
  have doubled : allowance ≤ 2 * allowance :=
    (show allowance = allowance + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl allowance) allowanceNonnegative).trans_eq (by ring1))
  have tail : allowance ≤ width ^ 2 := doubled.trans
    ((rimTailAllowance_twice_le (grid := grid) (attached := attached) sameOrdinary fine.1 (Nat.le_refl _)).trans_eq
      squared.symm)
  have chords := cappedRimMovementAt_chord_le (grid := grid) (attached := attached) sameOrdinary
    intervals intervalsRead perimeter programs stage fine.1 (Nat.le_refl _) maximum budgets.1 budgets.2.1
    budgets.2.2 motion
  exact ⟨allowanceNonnegative, tail, chords⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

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
