module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan
import Purelib.Curves.Superelliptic.Infinity.CapRim.AtPrograms
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Child
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord.Length
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order
import Purelib.Data.Vector.Dependent

/-! # The common original observation stage of all installed cyclic rim joins -/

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

open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open ComponentPoint.NativeStep.PaidParameterChord (coordinateLength_le_twice)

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

/-- One coordinate-length request paid at the same common observation stage. -/
@[expose] public def JoinMovement (finish following : GeometricApproximation) (allowance : Rational) : Type :=
  {floor : Nat // ∀ stage, floor ≤ stage →
    coordinateLength (finish.sample stage - following.sample stage) ≤ allowance}

/-- Read the original independently paid comparison at the maximum of its two saved indices. -/
private def prepareJoinMovement {finish following : GeometricApproximation}
    {finishStart followingStart : Nat} {allowance : Rational} (positive : 0 < allowance)
    (paid : Comparison finish.toApproximation following.toApproximation finishStart followingStart
      ((allowance / 2) ^ 2)) : JoinMovement finish following allowance :=
  ⟨Nat.max paid.leftIndex paid.rightIndex, fun stage later => by
    have left := (Purelib.Data.Nat.Order.le_max_left paid.leftIndex paid.rightIndex).trans later
    have right := (Purelib.Data.Nat.Order.le_max_right paid.leftIndex paid.rightIndex).trans later
    have halfPositive := Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
    have length := coordinateLength_le_twice _ halfPositive.le (paid.close left right).le
    have scale : 2 * (allowance / 2) = allowance :=
      (Purelib.Data.Rat.Fraction.Field.mul_comm _ _).trans
        (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    exact length.trans_eq scale⟩

set_option cleanup.letToHave false in
/-- Pay one coordinate movement allowance at the original installed adjacent endpoint programs.

The native join pays the squared half-allowance. Both original clock
indices remain in its retained comparison, and their maximum controls
the two installed original endpoint observations.
-/
public def prepareChildJoinMovement (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (component : perimeter.Component)
    {before after : Fin (perimeter.componentWord component).length}
    (left : perimeter.FaceAddress component before) (right : perimeter.FaceAddress component after)
    (step : cyclicSuccessor (perimeter.componentWord_positive component) before = after)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (finishStart nextStart : Nat) (allowance : Rational) (positive : 0 < allowance) :
    let leftProgram : GeometricApproximation :=
      (cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
        payments sameOrdinary (component.2.get left.val.1) left.val.2 intervals intervalsRead).2.2.val
    let rightProgram : GeometricApproximation :=
      (cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
        payments sameOrdinary (component.2.get right.val.1) right.val.2 intervals intervalsRead).2.1.val
    ∀ (finish following : GeometricApproximation), finish = leftProgram → following = rightProgram →
      JoinMovement finish following allowance := by
  intros leftProgram rightProgram finish following finishRead followingRead
  have halfPositive := Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
  let target := (allowance / 2) ^ 2
  have targetPositive : 0 < target := Arithmetic.pow_pos_direct halfPositive 2
  let paid := prepareChildTailAtPrograms (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
    perimeter component left right step intervals intervalsRead finishStart nextStart
    target targetPositive finish following finishRead followingRead
  exact prepareJoinMovement positive paid


/-- Read both selected native programs at one actual original capped rim occurrence. -/
public abbrev RimObservationPrograms (perimeter : attached.Perimeter) : Type :=
  (component : Fin perimeter.decomposition.components.length) →
    Fin (perimeter.componentWordAt component).length → GeometricApproximation × GeometricApproximation

/-- The actual cyclic successor in the same retained original component word. -/
@[expose] public def nextRimPosition (perimeter : attached.Perimeter)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :
    Fin (perimeter.componentWordAt component).length :=
  cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position

/-- The paid comparisons between each exact terminal program and the next original initial program. -/
@[expose] public def RimJoinBank (perimeter : attached.Perimeter)
    (programs : RimObservationPrograms perimeter) (allowance : Rational) : Type _ :=
  DependentVector (fun component : Fin perimeter.decomposition.components.length =>
    DependentVector (fun position : Fin (perimeter.componentWordAt component).length =>
      JoinMovement (programs component position).2
        (programs component (nextRimPosition perimeter component position)).1 allowance))

/-- Both original observed programs of a given held native child. -/
@[expose] public def ChildRimParameters.observationPrograms
    {chart : Fin products.components.components.length}
    (native : ChildRimParameters retained chart) : GeometricApproximation × GeometricApproximation :=
  (native.2.1.val, native.2.2.val)

/-- Read a native endpoint pair at its original propagated sheet and fine signed source. -/
@[expose] public def RimObservationPrograms.ofAddresses (perimeter : attached.Perimeter)
    (read : Fin sheets → Fin attached.2.1.positions.length → GeometricApproximation × GeometricApproximation) :
    RimObservationPrograms perimeter :=
  fun component position =>
    let packet := perimeter.decomposition.components.get component
    let address := perimeter.componentSourceAt packet position
    read (packet.2.get address.val.1) address.val.2

set_option cleanup.letToHave false in
/-- Read the exact two original native endpoint programs at each installed rim occurrence. -/
@[expose] public def nativeRimObservationPrograms
    (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) :
    RimObservationPrograms perimeter :=
  RimObservationPrograms.ofAddresses perimeter fun seed position =>
    ChildRimParameters.observationPrograms
      (cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
        payments sameOrdinary seed position intervals intervalsRead)

set_option cleanup.letToHave false in
/-- One exact native join at its original component and signed position. -/
private def NativeCappedRimJoinAt : Type _ :=
  ∀ (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (_sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (_finishStart _nextStart : Nat) (allowance : Rational) (_positive : 0 < allowance)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length),
    let programs := nativeRimObservationPrograms (sourceFloor := sourceFloor) payments sameOrdinary perimeter
      intervals intervalsRead
    JoinMovement (programs component position).2
      (programs component (nextRimPosition perimeter component position)).1 allowance

set_option cleanup.letToHave false in
/-- Prepare one original cyclic comparison before materializing the whole component. -/
private def prepareNativeCappedRimJoinAt :
    NativeCappedRimJoinAt.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) :=
  fun payments sameOrdinary sameMesh perimeter intervals intervalsRead finishStart nextStart allowance positive
      component position => by
    let programs := nativeRimObservationPrograms (sourceFloor := sourceFloor) payments sameOrdinary perimeter
      intervals intervalsRead
    let packet := perimeter.decomposition.components.get component
    let after := nextRimPosition perimeter component position
    let left : perimeter.FaceAddress packet position := perimeter.componentSourceAt packet position
    let right : perimeter.FaceAddress packet after := perimeter.componentSourceAt packet after
    have step : cyclicSuccessor (perimeter.componentWord_positive packet) position = after := rfl
    exact prepareChildJoinMovement (sourceFloor := sourceFloor) payments sameOrdinary sameMesh perimeter packet
      left right step intervals intervalsRead finishStart nextStart allowance positive
      (programs component position).2 (programs component after).1 rfl rfl

set_option cleanup.letToHave false in
/-- The materializer of the cyclic joins in the actual retained native program names. -/
@[expose] public def NativeCappedRimJoinPreparation : Type _ :=
  ∀ (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (_sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (_finishStart _nextStart : Nat) (allowance : Rational) (_positive : 0 < allowance),
    RimJoinBank perimeter
      (nativeRimObservationPrograms (sourceFloor := sourceFloor) payments sameOrdinary perimeter
        intervals intervalsRead)
      allowance

set_option cleanup.letToHave false in
/-- Materialize a native comparison for every original installed rim join.

The addressed native programs already determine the comparison. Their
proved identities to the installed programs apply after the common
stage is chosen, without changing either original paid clock.
-/
public def prepareNativeCappedRimJoinBank :
    NativeCappedRimJoinPreparation.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) :=
  fun payments sameOrdinary sameMesh perimeter intervals intervalsRead finishStart nextStart allowance positive =>
    DependentVector.ofFn fun component =>
      DependentVector.ofFn fun position =>
        prepareNativeCappedRimJoinAt (sourceFloor := sourceFloor) payments sameOrdinary sameMesh perimeter
          intervals intervalsRead finishStart nextStart allowance positive component position

namespace RimJoinBank

variable {perimeter : attached.Perimeter} {programs : RimObservationPrograms perimeter} {allowance : Rational}

/-- The maximum of the original two-endpoint join stages in all saved component words. -/
public def stage (bank : RimJoinBank perimeter programs allowance) : Nat :=
  bank.maximum fun _ positions => positions.maximum fun _ entry => entry.val

set_option cleanup.letToHave false in
/-- The common stage is at least the exact requested stage of every original cyclic join. -/
public theorem position_le_stage (bank : RimJoinBank perimeter programs allowance)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :
    ((bank.get component).get position).val ≤ bank.stage :=
  (DependentVector.get_le_maximum (fun _ entry => entry.val) (bank.get component) position).trans
    (DependentVector.get_le_maximum (fun _ positions => positions.maximum fun _ entry => entry.val) bank component)

end RimJoinBank
end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
