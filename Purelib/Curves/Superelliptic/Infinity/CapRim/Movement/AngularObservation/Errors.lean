module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.BaseObservationScale.Programs
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Preparation
import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.OriginalChild
import Purelib.Data.Nat.Order
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Base observations of the original installed native rim endpoints -/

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
/-- Exact base observation errors at one original installed cyclic rim position.

The installed program reads identify the original native endpoint programs.
The scalar extraction retains the actual physical source and sampled child
clocks through the propagated sheet decode.
-/
@[expose] public def InstalledRimBaseObservations : Prop :=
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
    (stage : Nat) (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length),
    let packet := perimeter.decomposition.components.get component
    let address := perimeter.componentSourceAt packet position
    let child := rimChildSource grid sameOrdinary (attached := attached) address.val.2
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
    let ordinal := Fin.cast width.symm child.2
    let occurrence := grid.occurrences.get child.1
    let edge := intervals.get ordinal
    let lower := min 1 (grid.framed.bank.ambient.normSqBound⁻¹ / 4)
    let error := quarterRadius (nativeRimEndpointErrorScale (sourceFloor := sourceFloor) payments sameOrdinary
      perimeter intervals intervalsRead component position) stage
    RimPairBaseError curve.infinityBasePower ((programs component position).1.sample stage)
      ((programs component position).2.sample stage)
      (occurrence.point edge.left.parameter) (occurrence.point edge.right.parameter) lower error

set_option cleanup.letToHave false in
/-- Apply the original native endpoint estimates to the exact installed observation programs. -/
public theorem installedRim_base_observations :
    InstalledRimBaseObservations.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) := by
  intro payments sameOrdinary sameMesh perimeter intervals intervalsRead programs reads stage component position
    packet address child width ordinal occurrence edge lower error
  have direct := cappedRimParameters_childPrograms (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
    perimeter component position intervals intervalsRead
  have installed := reads component position
  let seed := packet.2.get address.val.1
  let bounded : fine.1 ≤ Nat.max sourceFloor fine.1 := Purelib.Data.Nat.Order.le_max_right sourceFloor fine.1
  exact childRimParameters_base_error_of_programs payments seed child.1 bounded intervals intervalsRead
    ordinal (programs component position).1 (programs component position).2 stage
    (installed.1.trans direct.1) (installed.2.trans direct.2)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
