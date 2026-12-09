module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Child.BaseObservation
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial.AngularDepth
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.BaseObservation.Bank
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # One angular observation schedule for the original installed rim -/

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
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_scale_mono)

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
/-- Read the exact scale from the same physical address as the installed original native programs. -/
@[expose] public def nativeRimEndpointErrorScale
    (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) : Rational :=
  let packet := perimeter.decomposition.components.get component
  let address := perimeter.componentSourceAt packet position
  cappedChildEndpointErrorScale (sourceFloor := sourceFloor) (attached := attached)
    payments sameOrdinary (packet.2.get address.val.1) address.val.2 intervals intervalsRead

set_option cleanup.letToHave false in
/-- Choose one common observation for the exact error scales of all original installed rim positions.

The physical component and position words index the original paid endpoint
cache. The selected stage may be used as a floor for both the source and
cyclic join owners, and all already paid later stages retain this bound.
-/
public def prepareNativeRimAngularObservation
    (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (minimum : Nat) :
    let scale := nativeRimEndpointErrorScale (sourceFloor := sourceFloor) payments sameOrdinary
      perimeter intervals intervalsRead
    {stage : Nat // minimum ≤ stage ∧
      ∀ (component : Fin perimeter.decomposition.components.length)
        (position : Fin (perimeter.componentWordAt component).length)
        (later : Nat), stage ≤ later → quarterRadius (scale component position) later < (quarterRadius 1 fine.1) ^ 2}
    := by
  intro scale
  let size (component : Fin perimeter.decomposition.components.length) :=
    (perimeter.componentWordAt component).length
  let captured := prepareRimEndpointScale size scale
  let selected := prepareRimAngularObservation captured.val captured.property.1 fine.1 minimum
  refine ⟨selected.val, selected.property.1, fun component position later after => ?_⟩
  exact (quarterRadius_scale_mono (captured.property.2 component position) later).trans_lt
    (selected.property.2 later after)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
