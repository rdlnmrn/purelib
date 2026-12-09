module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Span

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Preparation
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial.Width
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Totals
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Common-depth chord payment on the original installed rim -/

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
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open ComponentPoint (coordinate_triangle)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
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
/-- A common original frame depth pays every installed observed chord.

The native child and the exact cyclic join are paid separately at the
same observation. The original start sample and its actual successor
are the two ends of the chord used by the disk primitive.
-/
@[expose] public def CappedRimChordDepthBound : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (programs : RimObservationPrograms perimeter)
    (stage depth : Nat) (_enough : depth ≤ fine.1)
    (maximum : Rational) (_nonnegative : 0 ≤ maximum)
    (_width : quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2)
    (_tail : quarterRadius 1 depth ≤ maximum / 2),
    let spatial := fun (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get component) position
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) stage →
    ∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      let next := nextRimPosition perimeter component position
      coordinateLength ((programs component position).1.sample stage - (programs component next).1.sample stage)
        ≤ maximum

set_option cleanup.letToHave false in
/-- The stored native and joining movements give the original squared-chord payment's local bound. -/
public theorem cappedRimMovementAt_chord_le : CappedRimChordDepthBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter programs stage depth enough maximum nonnegative
    width tail spatial held component position next
  let packet := perimeter.decomposition.components.get component
  let address := perimeter.componentSourceAt packet position
  let allowance := rimTailAllowance (attached := attached)
  let first := (programs component position).1.sample stage
  let middle := (programs component position).2.sample stage
  let last := (programs component next).1.sample stage
  have halfNonnegative : 0 ≤ maximum / 2 := Field.div_nonneg_direct nonnegative (by decide)
  have localWidth : spatial component position ≤ maximum / 2 :=
    Arithmetic.nonnegative_le_of_sq_le_sq halfNonnegative
      ((fineRimSpatialCharge_sq_le (grid := grid) (attached := attached) sameOrdinary intervals intervalsRead
        address.val.2 depth enough).trans width)
  have localTail : 2 * allowance ≤ maximum / 2 :=
    (rimTailAllowance_twice_le (grid := grid) (attached := attached) sameOrdinary depth enough).trans tail
  have sourcePaid : coordinateLength (first - middle) ≤ spatial component position + allowance :=
    held.1 component position
  have joinPaid : coordinateLength (middle - last) ≤ allowance := held.2 component position
  have movement := (coordinate_triangle first middle last).trans (Arithmetic.add_le_add_direct sourcePaid joinPaid)
  calc
    _ ≤ spatial component position + allowance + allowance := movement
    _ = spatial component position + 2 * allowance := by ring1
    _ ≤ maximum / 2 + maximum / 2 := Arithmetic.add_le_add_direct localWidth localTail
    _ = (maximum / 2) * 2 := by ring1
    _ = maximum := div_mul_cancel_of_ne _ _ (by decide)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
