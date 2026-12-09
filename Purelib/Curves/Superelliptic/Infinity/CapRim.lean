module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Parameters
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Round
public import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Retag
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Source
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
public import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Original named parameter readings at the rim of an attached infinity disk -/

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

/-- A named reflexive seed witness over the scalar label.

Keeping this theorem independent of the decoded address avoids adding a
generated proof specialized to the whole retained perimeter.
-/
public theorem same_rim_seed (seed : Fin sheets) : seed = seed := Eq.refl seed

/-- Read both exact endpoint programs of a retained original rim position.

The original return decoder selects the round and fine signed source.
The original ordinary-owner equality and frame refinement recover its
paid coarse row and dyadic child. Chart membership uses precisely the
same installed component correspondence as the physical disk.
-/
public def cappedRimParameters (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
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
    CappedRimParameters retained perimeter component position
      ((attachedComponentBijection payments sameMesh perimeter).val.forward component) :=
  let programs (address : perimeter.FaceAddress (perimeter.decomposition.components.get component) position) :
      CappedRimParameters retained perimeter component position
        ((attachedComponentBijection payments sameMesh perimeter).val.forward component) :=
    let child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) :=
      rimChildSource grid sameOrdinary (attached := attached) address.val.2
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
    let ordinal : Fin intervals.length := Fin.cast width.symm child.2
    let seed := (perimeter.decomposition.components.get component).2.get address.val.1
    let paid := childRimParameters payments seed child.1
      (Purelib.Data.Nat.Order.le_max_right sourceFloor fine.1) intervals intervalsRead ordinal
    CappedRimParameters.ofPrograms perimeter component address
      (same_rim_seed ((perimeter.decomposition.components.get component).2.get address.val.1))
      (attached_round_component (fine := fine) (attached := attached) payments sameMesh
        perimeter component address.val.1) paid
  programs (perimeter.componentSourceAt (perimeter.decomposition.components.get component) position)

set_option cleanup.letToHave false in
/-- Definitional readback of `cappedRimParameters` in terms of `CappedRimParameters.ofPrograms`
while keeping `cappedRimParameters` non-exposed to prevent kernel unfolding in downstream clients. -/
public theorem cappedRimParameters_eq (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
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
    cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead =
      let packet := perimeter.decomposition.components.get component
      let address := perimeter.componentSourceAt packet position
      let child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) :=
        rimChildSource grid sameOrdinary (attached := attached) address.val.2
      let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
      let ordinal : Fin intervals.length := Fin.cast width.symm child.2
      let seed := packet.2.get address.val.1
      let paid := childRimParameters payments seed child.1
        (Purelib.Data.Nat.Order.le_max_right sourceFloor fine.1) intervals intervalsRead ordinal
      CappedRimParameters.ofPrograms perimeter component address
        (same_rim_seed seed)
        (attached_round_component (fine := fine) (attached := attached) payments sameMesh
          perimeter component address.val.1) paid := by
  unfold cappedRimParameters
  rfl

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
