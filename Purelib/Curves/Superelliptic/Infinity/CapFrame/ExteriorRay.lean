module

public import Purelib.Curves.Superelliptic.Infinity.CapFrame
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection.ExteriorRay
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Actual exterior-ray locations on each retained infinity disk and chart -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {collars : Collars (domains := domains) realized collarStart collarRequest}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Every original paid infinity chart has the selected disk at each exterior query.

The supplied bijection is the retained correspondence of this attachment.
Its inverse selects the original disk packet and its base seed. The
physical ray, sheet, and round use that same seed on the original perimeter.
-/
public theorem locateExteriorChart_index (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (positions : perimeter.decomposition.Positions)
    (matching : Bijection perimeter.decomposition.components.length products.components.components.length)
    (matchingRead : matching = (attachedComponentBijection payments same perimeter).val)
    (component : Fin products.components.components.length) (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query) :
    let packetIndex := matching.backward component
    let packet := perimeter.decomposition.components[packetIndex.val]'packetIndex.isLt
    let hit := perimeter.locateExteriorSeed positions packet.1 query outside
    hit.2.2.val.val.1 = packetIndex := by
  let index := matching.backward component
  let packet := perimeter.decomposition.components[index.val]'index.isLt
  let seed := packet.1
  let hit := perimeter.locateExteriorSeed positions seed query outside
  let located := hit.2.2.val
  let actual := attachedComponentBijection payments same perimeter
  have member : seed ∈ packet.2.labels :=
    Eq.mp (congrArg (fun label => label ∈ packet.2.labels) packet.2.first)
      (List.getElem_mem packet.2.labels_positive)
  have anchor := ((actual.property index).2.1 seed).mp member
  have correct := congrArg (fun map : Bijection perimeter.decomposition.components.length
    products.components.components.length => map.forward index) matchingRead.symm
  have target := (anchor.trans correct).trans (matching.forward_backward component)
  have installed := attached_seed_component payments same perimeter located seed hit.2.2.property.2
  have read := congrArg (fun map : Bijection perimeter.decomposition.components.length
    products.components.components.length => map.forward located.val.1) matchingRead
  have selected : matching.forward located.val.1 = component := (read.trans installed.symm).trans target
  exact matching.forward_injective (selected.trans (matching.forward_backward component).symm)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
