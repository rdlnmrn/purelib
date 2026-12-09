module

public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialAngularDepth.Original

/-! # Quadratic payments of the original installed disk bank at a given stage -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

universe u

open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (rowTriangles)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

open Purelib.Integration.Energy.AffineTriangle (angularBudgetCoefficient)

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
/-- The original installed disk rows pay the signed quadrance reserve at this observation stage.

Both bounds use the actual cached primitive bank at the specified model
stage and its original component chart and rim programs.
-/
@[expose] public def InstalledDiskQuadrancePaidAt
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (observationStage modelStage : Nat) (reserve : Rational) : Prop :=
  let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim
    observationStage modelStage).val
  (∀ disk, -(saved.get disk).quadranceEnergyLoss ≤ (saved.get disk).signedEnergy) ∧
    sumFin (fun disk => (saved.get disk).quadranceEnergyLoss) < reserve

set_option cleanup.letToHave false in
/-- The original prepared disk bank pays its signed row bounds and quadratic reserve at the angular stage.

The original spatial refinement covers the paid chord depth.
At the given stage the same retained programs pay both endpoint errors
and the native movement, which yields every saved disk face orientation.
-/
@[expose] public def OriginalCappedDiskQuadrancePayment : Prop :=
  ∀ (held : SourcePayments.WithChords.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
    (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
      ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (stage modelStage depth : Nat) (_enough : depth ≤ fine.1)
    (maximum : Rational) (_maximumNonnegative : 0 ≤ maximum)
    (_width : quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2)
    (_tail : quarterRadius 1 depth ≤ maximum / 2)
    (reserve : Rational)
    (_strict : 2 * retained.stagePrimitiveCeiling modelStage * maximum * ((sheets : Rational) * 1024 + 1) < reserve),
    let chart := (attachedComponentBijection held.1 sameMesh perimeter).val.forward
    let rim := fun disk position =>
      cappedRimParameters (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
        perimeter disk position intervals intervalsRead
    let programs : RimObservationPrograms perimeter := fun disk position =>
      ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
    let spatial := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get disk) position
    let scale := nativeRimEndpointErrorScale (sourceFloor := sourceFloor) held.1 sameOrdinary
      perimeter intervals intervalsRead
    let capacity := grid.prepareAngularCapacity
    let angular := grid.prepareAngularFloor
    let rate : Rational := 2 * (1024 + 1)
    angularBudgetCoefficient capacity.val rate * quarterRadius 1 fine.1 < (angular.val / 4) ^ 2 →
    (∀ (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length),
      quarterRadius (scale disk position) stage ≤ (quarterRadius 1 fine.1) ^ 2) →
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) stage →
    InstalledDiskQuadrancePaidAt perimeter closed chart rim stage modelStage reserve

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
