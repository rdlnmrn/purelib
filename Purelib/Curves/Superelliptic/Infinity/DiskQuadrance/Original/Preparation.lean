module

public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Original.Signature
import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Rows
import Purelib.Curves.Superelliptic.Infinity.RimBank.Orientation
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation.Original
import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Original.Preparation.Coverage

/-! # Select and cache the signed quadrance payment of the original disk bank -/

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
/-- The original prepared disk bank pays its signed row bounds and quadratic reserve at the angular stage.

The original spatial refinement covers the paid chord depth.
At the given stage the same retained programs pay both endpoint errors
and the native movement, which yields every saved disk face orientation.
-/
public theorem prepareOriginalCappedDiskPrimitiveBank_quadrance_paid_at :
    OriginalCappedDiskQuadrancePayment.{u} (grid := grid) (attached := attached)
      (sourceFloor := sourceFloor) (frameRequest := frameRequest) := by
  intro held sameOrdinary sameMesh intervals intervalsRead perimeter closed stage modelStage depth enough
    maximum maximumNonnegative width tail reserve strict
    chart rim programs spatial scale capacity angular rate cutoff angularPaid motion
  let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim stage modelStage).val
  have reads : InstalledRimReads (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
      perimeter intervals intervalsRead programs := fun _ _ => ⟨rfl, rfl⟩
  have oriented := installedDiskBank_orientation (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
    perimeter closed intervals intervalsRead programs reads stage modelStage cutoff angularPaid motion saved
  unfold InstalledDiskQuadrancePaidAt
  constructor
  · intro disk
    exact installedDisk_signedEnergy_lower_of_quadrance (retained := retained) (attached := attached)
      perimeter closed disk (chart disk) (fun position => (rim disk position).2.2.2.1)
      stage modelStage (saved.get disk) (oriented disk)
  · exact prepareCappedDiskPrimitiveBank_quadranceEnergyLoss_lt (grid := grid) (attached := attached)
      sameOrdinary intervals intervalsRead perimeter closed chart rim stage modelStage depth enough
      maximum reserve maximumNonnegative width tail strict motion

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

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
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Rat.Fraction.Order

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
/-- Select a common observation floor paying angular errors and signed movement.

The existing extra-depth request supplies the angular and chord bounds.
The installed rows belong to the original chart correspondence and retain its
rim programs. Their signed energies are bounded by the corresponding quadrance
losses, whose sum fits the given reserve.
-/
@[expose] public def OriginalCappedDiskQuadrancePreparation : Type _ :=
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
    (observationFloor modelStage minimumDepth : Nat) (reserve : Rational) (positive : 0 < reserve),
    let maximum := prepareDiskEnergyChordMaximum retained modelStage reserve positive
    (prepareOriginalRimAngularDepth grid maximum.val maximum.property.1 minimumDepth).val ≤ fine.1 →
    let chart := (attachedComponentBijection held.1 sameMesh perimeter).val.forward
    let rim := fun disk position => cappedRimParameters (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
      perimeter disk position intervals intervalsRead
    {stage : Nat // observationFloor ≤ stage ∧
      ∀ later, stage ≤ later → InstalledDiskQuadrancePaidAt perimeter closed chart rim later modelStage reserve}

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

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
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Rat.Fraction.Order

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
/-- Choose a floor giving the signed quadrance bounds for all later installed banks. -/
public def prepareOriginalCappedDiskQuadrance :
    OriginalCappedDiskQuadrancePreparation.{u} (grid := grid) (attached := attached)
      (sourceFloor := sourceFloor) (frameRequest := frameRequest) := by
  intro held sameOrdinary sameMesh intervals intervalsRead perimeter closed observationFloor modelStage minimumDepth
    reserve positive maximum covered chart rim
  refine withOriginalDiskRimDepthPaid grid maximum.val maximum.property.1 minimumDepth fine.1 covered ?_
  intro spatial
  let selected := prepareOriginalCappedRimAngularMovement (sourceFloor := sourceFloor)
    held sameOrdinary sameMesh perimeter intervals intervalsRead observationFloor
  refine ⟨selected.val, selected.property.1, ?_⟩
  intro stage later
  have observed := selected.property.2 stage later
  exact prepareOriginalCappedDiskPrimitiveBank_quadrance_paid_at (sourceFloor := sourceFloor)
    held sameOrdinary sameMesh intervals intervalsRead perimeter closed stage modelStage fine.1 (Nat.le_refl _)
    maximum.val spatial.1 spatial.2.2.1 spatial.2.2.2 reserve maximum.property.2
    spatial.2.1 observed.2 observed.1

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
