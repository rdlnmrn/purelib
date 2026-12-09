module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Source
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Cyclic source and child positions on the original attached infinity rim -/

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
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Fin.Product
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The nested round/source/child code has the same ordinal as the held fine rim position. -/
private theorem nested_address_ordinal {rounds sources width : Nat}
    (round : Fin rounds) (source : Fin sources) (child : Fin width) (fineWidth fineSource position : Nat)
    (widthRead : fineWidth = width * sources)
    (sourceRead : width * source.val + child.val = fineSource)
    (addressRead : round.val * fineWidth + fineSource = position) :
    (Code.encode (Code.encode round source) child).val = position := by
  change width * (sources * round.val + source.val) + child.val = position
  calc
    width * (sources * round.val + source.val) + child.val =
        width * (sources * round.val) + (width * source.val + child.val) :=
      (congrArg (· + child.val) (Nat.mul_add _ _ _)).trans (Nat.add_assoc _ _ _)
    _ = round.val * fineWidth + fineSource :=
      congrArg₂ Nat.add ((Nat.mul_assoc _ _ _).symm.trans
        ((Nat.mul_comm _ _).trans (congrArg (round.val * ·) widthRead.symm))) sourceRead
    _ = position := addressRead

/-- Two exact original rim addresses advance through their same child blocks, including the full return.

The round changes only on crossing the last original coarse source.
At a source change the following position is the first child of the
actual next source. At a within-source join it retains the same paid source.
-/
public theorem cappedRimAddress_step (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (sameOrdinary :
      let Owner := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        (meshes : BoundaryGrid.Meshes frame.2) × BoundaryGrid.Realized meshes
      (⟨⟨grid.source, grid.framed⟩, ⟨grid.meshes, grid.realized⟩⟩ : Sigma Owner) =
        ⟨⟨source, domains.val⟩, ⟨prepared, realized⟩⟩)
    (perimeter : attached.Perimeter) (component : perimeter.Component)
    {before after : Fin (perimeter.componentWord component).length}
    (left : perimeter.FaceAddress component before) (right : perimeter.FaceAddress component after)
    (step : cyclicSuccessor (perimeter.componentWord_positive component) before = after) :
    let first := rimChildSource grid sameOrdinary (attached := attached) left.val.2
    let last := rimChildSource grid sameOrdinary (attached := attached) right.val.2
    if first.2.val + 1 < 2 ^ fine.1 then
      right.val.1 = left.val.1 ∧ last.1 = first.1 ∧ last.2.val = first.2.val + 1
    else last.2.val = 0 ∧
      (if later : first.1.val + 1 < grid.sources.positions.length then
        right.val.1 = left.val.1 ∧ last.1 = ⟨first.1.val + 1, later⟩
      else right.val.1 = cyclicSuccessor component.2.labels_positive left.val.1 ∧ last.1.val = 0) := by
  let first := rimChildSource grid sameOrdinary (attached := attached) left.val.2
  let last := rimChildSource grid sameOrdinary (attached := attached) right.val.2
  let rounds := component.2.labels.length
  let sources := grid.sources.positions.length
  let width := 2 ^ fine.1
  have slotsPositive : 0 < width := Nat.pow_pos (by decide)
  have sourcesPositive : 0 < sources := grid.sources.keys_positive.trans_eq grid.sources.positions_length.symm
  have encodedPositive := Nat.mul_pos slotsPositive (Nat.mul_pos sourcesPositive component.2.labels_positive)
  let original := rimChildSourceCertificate grid sameOrdinary (attached := attached) left.val.2
  have fineWidth := original.property.1
  have size : (perimeter.componentWord component).length = width * (sources * rounds) :=
    (perimeter.componentWord_length component).trans ((Nat.mul_comm _ _).trans
      ((congrArg (· * rounds) fineWidth).trans (Nat.mul_assoc _ _ _)))
  have scalar (index : Fin (perimeter.componentWord component).length)
      (address : perimeter.FaceAddress component index) :
      let child := rimChildSource grid sameOrdinary (attached := attached) address.val.2
      Code.encode (Code.encode address.val.1 child.1) child.2 = Fin.cast size index := by
    let child := rimChildSource grid sameOrdinary (attached := attached) address.val.2
    let certified := rimChildSourceCertificate grid sameOrdinary (attached := attached) address.val.2
    have sourceRead := certified.property.2
    have addressRead := (perimeter.componentSourcePosition_val component address.val.1 address.val.2).symm.trans
      (congrArg Fin.val address.property)
    exact Fin.ext (nested_address_ordinal address.val.1 child.1 child.2
      attached.2.1.positions.length address.val.2.val index.val fineWidth sourceRead addressRead)
  have encodedStep : cyclicSuccessor encodedPositive (Code.encode (Code.encode left.val.1 first.1) first.2) =
      Code.encode (Code.encode right.val.1 last.1) last.2 :=
    (congrArg (cyclicSuccessor encodedPositive) (scalar before left)).trans
      ((Code.cast_cyclicSuccessor size (perimeter.componentWord_positive component) encodedPositive before).symm.trans
        ((congrArg (Fin.cast size) step).trans (scalar after right).symm))
  exact Code.next_nested_coordinates component.2.labels_positive sourcesPositive slotsPositive
    left.val.1 right.val.1 first.1 last.1 first.2 last.2 encodedStep

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
