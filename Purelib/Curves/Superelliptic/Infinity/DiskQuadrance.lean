module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialWidth.Chord
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance.Reserve

/-! # Fixed-radius reserve for the installed disk corner bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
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
/-- A paid native chord maximum bounds the total quadratic loss on the original installed disk table.

The original charts, physical rim and observed start values determine the
actual prepared disk rows. The cyclic joining and local source payments
refer to the same signed programs as the resulting native corner table.
-/
@[expose] public def CappedDiskQuadranceEnergyBound : Prop :=
  ∀ (sameOrdinary :
    (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
      ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (observationStage modelStage depth : Nat) (_enough : depth ≤ fine.1)
    (maximum reserve : Rational) (_nonnegative : 0 ≤ maximum)
    (_width : quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2)
    (_tail : quarterRadius 1 depth ≤ maximum / 2)
    (_strict : 2 * retained.stagePrimitiveCeiling modelStage * maximum * ((sheets : Rational) * 1024 + 1) < reserve),
    let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim
      observationStage modelStage).val
    let programs : RimObservationPrograms perimeter := fun disk position =>
      ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
    let spatial := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get disk) position
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) observationStage →
      sumFin (fun disk => (saved.get disk).quadranceEnergyLoss) < reserve

set_option cleanup.letToHave false in
/-- The original installed sample uses strictly less than the supplied quadratic energy reserve. -/
public theorem prepareCappedDiskPrimitiveBank_quadranceEnergyLoss_lt :
    CappedDiskQuadranceEnergyBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter closed chart rim observationStage modelStage depth enough
    maximum reserve nonnegative width tail strict saved programs spatial paid
  have length := prepareCappedDiskPrimitiveBank_rimLength_lt (grid := grid) (attached := attached)
    sameOrdinary intervals intervalsRead perimeter closed chart rim observationStage modelStage paid.1 paid.2
  have each := cappedRimMovementAt_chord_le (grid := grid) (attached := attached)
    sameOrdinary intervals intervalsRead perimeter programs observationStage depth enough maximum nonnegative width
    tail paid
  exact (quadranceEnergyLoss_sum_le (word := perimeter.componentWordAt) (disk := closed.1.get)
    (rim := fun row position => (rim row position).2.2.2.1) saved nonnegative each length.le).trans_lt strict

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
