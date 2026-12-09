module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Preparation
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings

/-! # Common observation of the original rim motion and angular error -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

universe u

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)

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
/-- Select an observation stage paying the original angular error and rim movement together.

At this stage and every later one, the same signed source programs pay
the exact child motion and cyclic join. The original per-position endpoint
errors are bounded on the same retained fine refinement.
-/
@[expose] public def CappedRimAngularMovementPreparation : Type _ :=
  ∀ (held : SourcePayments.WithChords.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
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
    (_reads : InstalledRimReads held.1 sameOrdinary sameMesh perimeter intervals intervalsRead programs)
    (observationFloor : Nat),
    let scale := nativeRimEndpointErrorScale (sourceFloor := sourceFloor) held.1 sameOrdinary
      perimeter intervals intervalsRead
    let allowance := rimTailAllowance (attached := attached)
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    {floor : Nat // observationFloor ≤ floor ∧
      ∀ stage, floor ≤ stage →
        CappedRimMovementAt perimeter programs spatial allowance stage ∧
        ∀ (component : Fin perimeter.decomposition.components.length)
          (position : Fin (perimeter.componentWordAt component).length),
          quarterRadius (scale component position) stage ≤ (quarterRadius 1 fine.1) ^ 2}

set_option cleanup.letToHave false in
/-- Pay the angular observation floor and both original movement banks at one common stage. -/
public def prepareCappedRimAngularMovement :
    CappedRimAngularMovementPreparation.{u} (grid := grid) (attached := attached)
      (sourceFloor := sourceFloor) (frameRequest := frameRequest) :=
  fun held sameOrdinary sameMesh perimeter intervals intervalsRead programs reads observationFloor => by
    let angular := prepareNativeRimAngularObservation (sourceFloor := sourceFloor) held.1 sameOrdinary
      perimeter intervals intervalsRead observationFloor
    let movement := prepareCappedRimMovement (sourceFloor := sourceFloor) held sameOrdinary sameMesh perimeter
      intervals intervalsRead programs reads angular.val
    refine ⟨movement.val, angular.property.1.trans movement.property.1, ?_⟩
    intro stage later
    exact ⟨movement.property.2 stage later, fun component position =>
      (angular.property.2 component position stage (movement.property.1.trans later)).le⟩


set_option cleanup.letToHave false in
/-- Prepare the original rim's common angular observation and movement floor.

The exact installed addressing selects each position's two parameter programs
from the retained signed source payments. The common floor pays the native
chords, cyclic joins and angular observation errors of those same programs.
-/
@[expose] public def OriginalCappedRimAngularMovementPreparation : Type _ :=
  ∀ (held : SourcePayments.WithChords.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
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
    (observationFloor : Nat),
    let rim := fun disk position =>
      cappedRimParameters (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
        perimeter disk position intervals intervalsRead
    let programs : RimObservationPrograms perimeter := fun disk position =>
      ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
    let scale := nativeRimEndpointErrorScale (sourceFloor := sourceFloor) held.1 sameOrdinary
      perimeter intervals intervalsRead
    let allowance := rimTailAllowance (attached := attached)
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    {floor : Nat // observationFloor ≤ floor ∧
      ∀ stage, floor ≤ stage →
        CappedRimMovementAt perimeter programs spatial allowance stage ∧
        ∀ (component : Fin perimeter.decomposition.components.length)
          (position : Fin (perimeter.componentWordAt component).length),
          quarterRadius (scale component position) stage ≤ (quarterRadius 1 fine.1) ^ 2}


set_option cleanup.letToHave false in
/-- Select one stage covering the original installed rim and the requested floor. -/
public def prepareOriginalCappedRimAngularMovement :
    OriginalCappedRimAngularMovementPreparation.{u} (grid := grid) (attached := attached)
      (sourceFloor := sourceFloor) (frameRequest := frameRequest) := by
  intro held sameOrdinary sameMesh perimeter intervals intervalsRead observationFloor rim programs
    scale allowance spatial
  have reads : InstalledRimReads (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
      perimeter intervals intervalsRead programs := fun _ _ => ⟨rfl, rfl⟩
  exact prepareCappedRimAngularMovement (sourceFloor := sourceFloor) held sameOrdinary sameMesh
    perimeter intervals intervalsRead programs reads observationFloor

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
