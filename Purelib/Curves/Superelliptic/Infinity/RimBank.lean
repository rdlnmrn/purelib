module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Primitive
public import Purelib.Data.Vector.Dependent

/-! # Materialize the shared primitives on all original installed infinity disks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {start : Nat}
  {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Materialize the exact original dependent rows and retain each producer readback. -/
@[inline] private def materializeRows {size : Nat} {family : Fin size → Type}
    (read : (index : Fin size) → family index) :
    {bank : DependentVector family // ∀ index, bank.get index = read index} :=
  ⟨DependentVector.ofFn read, DependentVector.ofFn_get read⟩

/-- Prepare all original installed disks once, in the retained component order.

The chart index belongs to the original disk row. Each stored entry keeps
the original native endpoint programs, the stage observations, and the
single reciprocal primitive and shared corner table for that row.
-/
public def prepareCappedDiskPrimitiveBank (actual : ComponentCoordinates products)
    (retained : ReciprocalPreparation actual rows start)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (observationStage modelStage : Nat) :
    {bank : DependentVector (fun disk : Fin perimeter.decomposition.components.length =>
        retained.DiskRimPreparation (chart disk) (closed.1.get disk)
          (fun position => (rim disk position).2.2.2.1) observationStage modelStage) //
      ∀ disk, bank.get disk = prepareCappedDiskPrimitives actual retained perimeter closed
        disk (chart disk) (rim disk) observationStage modelStage} :=
  let read (disk : Fin perimeter.decomposition.components.length) :=
    prepareCappedDiskPrimitives actual retained perimeter closed disk (chart disk) (rim disk)
      observationStage modelStage
  materializeRows read

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
