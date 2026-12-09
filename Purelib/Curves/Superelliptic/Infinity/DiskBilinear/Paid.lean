module

import Purelib.Curves.Superelliptic.Infinity.DiskBilinear.RimMovement
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Original.Preparation.Coverage
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.PaidPreparation

/-! # Pay the paired wedge of an original installed disk at its selected observation -/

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

variable {lastCoefficients : GaussianVector curve.differentialDimension}
  {lastRows : curve.RowPolynomials lastCoefficients} {lastStart : Nat}

set_option cleanup.letToHave false in
/-- Prepare both held primitives on the same original disk and pay its oriented wedge.

The observed native child and join programs use one original stage.
The upper angular payment bounds movement of the original signed rim.
The right model uses the cached left programs and selects its radial
depth from the two actual original primitive models.
-/
public def prepareCappedDiskPairedAreaAt
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt row).length) →
      CappedRimParameters retained perimeter row position (chart row))
    (row : Fin perimeter.decomposition.components.length)
    (lastRetained : ReciprocalPreparation charts lastRows lastStart)
    (sameDomain : (retained.seed (chart row)).domain = (lastRetained.seed (chart row)).domain)
    (stage firstModelStage lastModelStage radialFloor : Nat)
    (target : Rational) (targetPositive : 0 < target)
    (maximum : {value : Rational // 0 < value ∧
      2 * max (retained.stagePrimitiveCeiling firstModelStage) (lastRetained.stagePrimitiveCeiling lastModelStage) *
        value * ((sheets : Rational) * 1024 + 1) < min 1 (target / 4)})
    (spatialPaid : OriginalDiskRimDepthPaid grid maximum.val fine.1) :
    let programs : RimObservationPrograms perimeter := fun disk position =>
      ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
    let spatial := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get disk) position
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) stage →
    (left : retained.DiskRimPreparation (chart row) (closed.1.get row)
      (fun position => (rim row position).2.2.2.1) stage firstModelStage) ×
    DiskRimPreparation.PairedAreaPreparation (lastRetained := lastRetained)
      left sameDomain lastModelStage radialFloor target := by
  intro programs spatial motion
  let left := prepareCappedDiskPrimitives charts retained perimeter closed row (chart row) (rim row)
    stage firstModelStage
  have wordPositive : 0 < (perimeter.componentWordAt row).length :=
    perimeter.componentWord_positive (perimeter.decomposition.components.get row)
  have rimPaid := prepareCappedDiskPrimitiveBank_row_rim_paid (grid := grid) (attached := attached)
    sameOrdinary intervals intervalsRead perimeter closed chart rim stage firstModelStage
    maximum.val spatialPaid motion row
  exact ⟨left, DiskRimPreparation.preparePairedArea charts lastRetained left sameDomain lastModelStage radialFloor
    targetPositive wordPositive spatialPaid.1 rimPaid.1 rimPaid.2 maximum.property.2⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
