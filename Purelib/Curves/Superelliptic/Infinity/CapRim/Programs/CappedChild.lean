module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.Readings
import Purelib.Curves.Superelliptic.Infinity.CapRim.Round
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

-- The endpoint readback reduces the original opaque cappedRimParameters producer.
import Purelib.Curves.Superelliptic.Infinity.CapRim

/-! # Endpoint readback at an installed capped native child -/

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
