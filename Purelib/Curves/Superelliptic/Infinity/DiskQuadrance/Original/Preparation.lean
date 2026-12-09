module

public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Original.Preparation.Signature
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
