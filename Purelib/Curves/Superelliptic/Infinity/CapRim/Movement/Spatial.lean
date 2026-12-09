module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Child
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement.Total
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
import Purelib.Data.Fin.Product.Code
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Tactic.Ring

/-! # The exact spatial charge over the original capped frame subdivision -/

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

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr sumFin_mul_left sumFin_product)
open Purelib.Data.Fin.Product
open ComponentPoint.NativeSteps.Chords (movementRate)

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

/-- The original decoded fine source's spatial charge at its stored clock interval.

The original coarse occurrence determines the movement rate. The retained
ordered fine child gives the two clocks, and the proof only casts its
bounded position onto the same supplied temporal word.
-/
@[expose] public def fineRimSpatialCharge
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (fineSource : Fin attached.2.1.positions.length) : Rational :=
  let child := rimChildSource grid sameOrdinary (attached := attached) fineSource
  let size := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
  let edge := intervals.get (Fin.cast size.symm child.2)
  2 * (movementRate grid child.1 * (edge.right.parameter - edge.left.parameter))

/-- Regroup the original charges by their exact bounded packed coarse and child coordinates. -/
private theorem sum_decoded_charge {coarseCount slotCount totalCount : Nat}
    (positive : 0 < slotCount) (size : coarseCount * slotCount = totalCount)
    (decode : Fin totalCount → Fin coarseCount × Fin slotCount)
    (ordinal : ∀ position, slotCount * (decode position).1.val + (decode position).2.val = position.val)
    (rate : Fin coarseCount → Rational) (width : Fin slotCount → Rational) :
    sumFin (fun index => 2 * (rate (decode index).1 * width (decode index).2)) =
      sumFin (fun source => sumFin (fun child => 2 * (rate source * width child))) := by
  let charge : Fin totalCount → Rational :=
    fun index => 2 * (rate (decode index).1 * width (decode index).2)
  let row (index : Fin (coarseCount * slotCount)) := charge (Fin.cast size index)
  have exactRead (source : Fin coarseCount) (slot : Fin slotCount) :
      row (Fin.mkDivMod source slot) = 2 * (rate source * width slot) := by
    let position := Fin.cast size (Fin.mkDivMod source slot)
    let found := decode position
    have same : Code.encode found.1 found.2 = Code.encode source slot := Fin.ext (ordinal position)
    have left := (Code.first_encode positive found.1 found.2).symm.trans
      ((congrArg (Code.first positive) same).trans (Code.first_encode positive source slot))
    have right := (Code.second_encode positive found.1 found.2).symm.trans
      ((congrArg (Code.second positive) same).trans (Code.second_encode positive source slot))
    exact congrArg₂ (fun source slot => 2 * (rate source * width slot)) left right
  exact (sumFin_cast size charge).symm.trans
    ((sumFin_product coarseCount slotCount row).trans
      (sumFin_congr (fun source => sumFin_congr (exactRead source))))

/-- Combine the independently identified source rates and original spatial widths. -/
private theorem source_charge_sum {sources slots : Nat} (rate : Fin sources → Rational)
    (width : Fin slots → Rational) (whole : sumFin rate = 512) (unit : sumFin width = 1) :
    sumFin (fun source => sumFin (fun child => 2 * (rate source * width child))) = 1024 := by
  have row (source : Fin sources) :
      sumFin (fun child => 2 * (rate source * width child)) = 2 * rate source :=
    (sumFin_mul_left (2 : Rational) (fun child => rate source * width child)).trans
      (congrArg (2 * ·) ((sumFin_mul_left (rate source) width).trans
        ((congrArg (rate source * ·) unit).trans (by ring1))))
  exact (sumFin_congr row).trans
    ((sumFin_mul_left (2 : Rational) rate).trans
      ((congrArg (2 * ·) whole).trans (by decide +kernel)))

set_option cleanup.letToHave false in
/-- One original fine signed round pays the exact same radius-independent spatial movement.

The decoder is read through its certified row-major position. The bounded
sum groups each actual coarse source with all its exact saved dyadic
children; no occurrence is counted twice or omitted.
-/
@[expose] public def FineRimSpatialChargeSum : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last),
    sumFin (fineRimSpatialCharge (attached := attached) sameOrdinary intervals intervalsRead) = 1024

set_option cleanup.letToHave false in
/-- Every point on the original fine frame contributes its same retained spatial charge once. -/
public theorem sum_fineRimSpatialCharge : FineRimSpatialChargeSum (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead
  let width := 2 ^ fine.1
  let count := grid.sources.positions.length
  let extent := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
  have positive : 0 < intervals.length := (Nat.pow_pos (by decide) : 0 < width).trans_eq extent.symm
  let first : Fin attached.2.1.positions.length :=
    ⟨0, attached.2.1.keys_positive.trans_eq attached.2.1.positions_length.symm⟩
  let initial := rimChildSourceCertificate grid sameOrdinary (attached := attached) first
  have dimensions : count * intervals.length = attached.2.1.positions.length :=
    (congrArg (count * ·) extent).trans ((Nat.mul_comm count width).trans initial.property.1.symm)
  let decode (index : Fin attached.2.1.positions.length) :=
    let child := rimChildSource grid sameOrdinary (attached := attached) index
    (child.1, Fin.cast extent.symm child.2)
  have ordinal (index : Fin attached.2.1.positions.length) :
      intervals.length * (decode index).1.val + (decode index).2.val = index.val := by
    let saved := rimChildSourceCertificate grid sameOrdinary (attached := attached) index
    have read : width * (decode index).1.val + (decode index).2.val = index.val := saved.property.2
    exact (congrArg (fun value => value * (decode index).1.val + (decode index).2.val) extent).trans read
  let time (index : Fin intervals.length) :=
    (intervals.get index).right.parameter - (intervals.get index).left.parameter
  let widthSum (body : List Subdivision.ParameterEdge) : Rational :=
    sumFin (fun index : Fin body.length => (body.get index).right.parameter - (body.get index).left.parameter)
  have unit : sumFin time = (1 : Rational) :=
    (congrArg widthSum intervalsRead).trans
      ((Subdivision.dyadicEdges_sum_widths fine.1 .first .last).trans (by decide +kernel))
  let rate : Fin count → Rational := movementRate grid
  let actual : Fin attached.2.1.positions.length → Rational :=
    fineRimSpatialCharge (attached := attached) sameOrdinary intervals intervalsRead
  have exactRead (index : Fin attached.2.1.positions.length) :
      actual index = 2 * (rate (decode index).1 * time (decode index).2) := rfl
  have grouped := sum_decoded_charge positive dimensions decode ordinal rate time
  have total := source_charge_sum rate time (sum_movementRate grid) unit
  exact (sumFin_congr exactRead).trans (grouped.trans total)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
