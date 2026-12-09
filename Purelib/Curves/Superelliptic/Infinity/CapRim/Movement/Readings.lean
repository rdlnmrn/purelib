module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.Readings
import Purelib.Curves.Superelliptic.Infinity.CapRim.Round
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.CapRim
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.OriginalChild
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Totals
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement.Paid
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement.Native
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Joins
public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Movement
import Purelib.Data.Nat.Order

/-! # One common paid observation stage for every original installed rim motion -/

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
/-- Both installed rim programs read the original native child at the decoded round and source. -/
public theorem cappedRimParameters_programs (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) :
    let result := cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead
    let packet := perimeter.decomposition.components.get component
    let address := perimeter.componentSourceAt packet position
    let native := cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
      payments sameOrdinary (packet.2.get address.val.1) address.val.2 intervals intervalsRead
    CappedRimParameters.ReadsPrograms (retained := retained) (perimeter := perimeter)
      (component := component) (position := position) result native := by
  intros result packet address native
  let seed := packet.2.get address.val.1
  let chartRead := attached_round_component (fine := fine) (attached := attached) payments sameMesh
    perimeter component address.val.1
  exact Eq.mpr (congrArg (fun r => CappedRimParameters.ReadsPrograms (retained := retained)
    (perimeter := perimeter) (component := component) (position := position) r native)
    (cappedRimParameters_eq (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead))
    (CappedRimParameters.ofPrograms_programs perimeter component address (Eq.refl seed) chartRead native)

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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Data.Rat.Fraction.Order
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
/-- The common original signed source stage bounds each retained installed child program gap. -/
@[expose] public def CappedRimNativeMovementBound : Prop :=
  ∀ (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (reserve : Rational) (_positive : 0 < reserve) (bank : NativeMovementBank payments reserve)
    (stage : Nat) (_later : bank.stage ≤ stage),
    let original := cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead
    let spatial := componentRimSpatialCharge sameOrdinary intervals intervalsRead
      perimeter (perimeter.decomposition.components.get component) position
    coordinateLength (original.2.2.2.1.val.sample stage - original.2.2.2.2.val.sample stage) < spatial + reserve

set_option cleanup.letToHave false in
/-- Transport the original child comparison to the two actual installed native programs.

The paid ordinary frame decodes its same original signed source,
original temporal child and selected propagated endpoint programs.
-/
public theorem cappedRimNativeMovement_lt :
    CappedRimNativeMovementBound.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) := by
  intro payments sameOrdinary sameMesh perimeter component position intervals intervalsRead reserve positive bank
    stage later original spatial
  let packet := perimeter.decomposition.components.get component
  let address := perimeter.componentSourceAt packet position
  let seed := packet.2.get address.val.1
  let decoded := rimChildSource grid sameOrdinary (attached := attached) address.val.2
  let size := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
  let ordinal := Fin.cast size.symm decoded.2
  let depth := Purelib.Data.Nat.Order.le_max_right sourceFloor fine.1
  have paid := childRimMovement_lt payments reserve positive bank stage later seed decoded.1 depth
    intervals intervalsRead ordinal
  have readings := cappedRimParameters_programs (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
    perimeter component position intervals intervalsRead
  have observed := congrArg₂ (fun first last : GeometricApproximation =>
    coordinateLength (first.sample stage - last.sample stage)) readings.1 readings.2
  exact observed.trans_lt paid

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
/-- The exact installed programs read the original endpoint programs of the same signed payments. -/
@[expose] public def InstalledRimReads
    (held : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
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
    (programs : RimObservationPrograms perimeter) : Prop :=
  ∀ component position,
    let original := cappedRimParameters (sourceFloor := sourceFloor) held sameOrdinary sameMesh
      perimeter component position intervals intervalsRead
    (programs component position).1 = original.2.2.2.1.val ∧
      (programs component position).2 = original.2.2.2.2.val

/-- The source motion and the cyclic join motion at the same actual observation stage. -/
@[expose] public def CappedRimMovementAt (perimeter : attached.Perimeter)
    (programs : RimObservationPrograms perimeter)
    (spatial : (component : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt component).length → Rational)
    (allowance : Rational) (stage : Nat) : Prop :=
  (∀ component position,
    coordinateLength ((programs component position).1.sample stage - (programs component position).2.sample stage)
      ≤ spatial component position + allowance) ∧
  ∀ component position,
    let next := nextRimPosition perimeter component position
    coordinateLength ((programs component position).2.sample stage - (programs component next).1.sample stage)
      ≤ allowance
end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
