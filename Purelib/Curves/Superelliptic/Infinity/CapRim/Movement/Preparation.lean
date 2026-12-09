module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
import Purelib.Data.Nat.Order
import Purelib.Approximation.Rational.Budget.Aggregate

/-! # One common paid observation stage for every original installed rim motion -/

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

/-- Reading the same two geometric programs preserves an observed coordinate-length bound. -/
private theorem movement_le_of_reads {a b c d : GeometricApproximation} {stage : Nat} {bound : Rational}
    (left : a = c) (right : b = d) (paid : coordinateLength (c.sample stage - d.sample stage) ≤ bound) :
    coordinateLength (a.sample stage - b.sample stage) ≤ bound :=
  (congrArg₂ (fun first last : GeometricApproximation =>
    coordinateLength (first.sample stage - last.sample stage)) left right).trans_le paid

set_option cleanup.letToHave false in
/-- The two saved finite banks pay the installed source and join observations at a common stage. -/
@[expose] public def CappedRimMovementReadback : Prop :=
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
    (_reads : InstalledRimReads payments sameOrdinary sameMesh perimeter intervals intervalsRead programs)
    (allowance : Rational) (_positive : 0 < allowance)
    (native : NativeMovementBank payments allowance)
    (joined : RimJoinBank perimeter
      (nativeRimObservationPrograms (sourceFloor := sourceFloor) payments sameOrdinary perimeter
        intervals intervalsRead) allowance)
    (stage : Nat) (_nativeLater : native.stage ≤ stage) (_joinedLater : joined.stage ≤ stage),
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    CappedRimMovementAt perimeter programs spatial allowance stage

set_option cleanup.letToHave false in
/-- Both installed original motion bounds read the saved source and cyclic join banks. -/
public theorem cappedRimMovementAt_of_banks :
    CappedRimMovementReadback.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) := by
  intro payments sameOrdinary sameMesh perimeter intervals intervalsRead programs reads allowance positive
    native joined stage nativeLater joinedLater spatial
  constructor
  · intro component position
    have paid := cappedRimNativeMovement_lt (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead allowance positive native stage nativeLater
    exact movement_le_of_reads (reads component position).1 (reads component position).2 paid.le
  · intro component position
    let next := nextRimPosition perimeter component position
    have currentRead := cappedRimParameters_programs (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead
    have followingRead := cappedRimParameters_programs (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component next intervals intervalsRead
    have left := (reads component position).2.trans currentRead.2
    have right := (reads component next).1.trans followingRead.1
    let paid := (joined.get component).get position
    exact movement_le_of_reads left right
      (paid.property stage ((joined.position_le_stage component position).trans joinedLater))

set_option cleanup.letToHave false in
/-- The common paid stage for all original native child movements and installed cyclic joins. -/
@[expose] public def CappedRimMovementPreparation : Type _ :=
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
    let allowance := rimTailAllowance (attached := attached)
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    {floor : Nat // observationFloor ≤ floor ∧
      ∀ stage, floor ≤ stage → CappedRimMovementAt perimeter programs spatial allowance stage}

set_option cleanup.letToHave false in
/-- Pay the complete installed rim motions with one finite observation stage.

Every original signed source trace pays its local comparison spine once.
Every cyclic join pays the two actual installed endpoint names once.
The stage is the maximum of those two complete finite banks and the
original requested observation floor.
-/
public def prepareCappedRimMovement :
    CappedRimMovementPreparation.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) :=
  fun held sameOrdinary sameMesh perimeter intervals intervalsRead programs reads observationFloor => by
    let allowance := rimTailAllowance (attached := attached)
    have positive : 0 < allowance := Aggregate.perTerm_positive (by decide : (0 : Rational) < 1 / 2) _
    let native := prepareNativeMovementBank held allowance positive
    let joined := prepareNativeCappedRimJoinBank (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh perimeter
      intervals intervalsRead observationFloor observationFloor allowance positive
    let nativeFloor : Nat := native.stage
    let joinFloor : Nat := joined.stage
    let comparisonFloor : Nat := Nat.max nativeFloor joinFloor
    let floor : Nat := Nat.max observationFloor comparisonFloor
    refine ⟨floor, Purelib.Data.Nat.Order.le_max_left _ _, ?_⟩
    intro stage later
    have compared : comparisonFloor ≤ stage :=
      (Purelib.Data.Nat.Order.le_max_right observationFloor comparisonFloor).trans later
    have nativeLater : nativeFloor ≤ stage :=
      (Purelib.Data.Nat.Order.le_max_left nativeFloor joinFloor).trans compared
    have joinedLater : joinFloor ≤ stage :=
      (Purelib.Data.Nat.Order.le_max_right nativeFloor joinFloor).trans compared
    exact cappedRimMovementAt_of_banks (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh perimeter
      intervals intervalsRead programs reads allowance positive native joined stage nativeLater joinedLater

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
