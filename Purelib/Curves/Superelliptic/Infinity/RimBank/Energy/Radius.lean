module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Radius
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Control the actual installed disk loss by the paid radius and native rim movement -/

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

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)

set_option cleanup.letToHave false in
/-- The exact upper charge on the installed disk bank at one shared paid reciprocal radius. -/
@[expose] public def CappedDiskEnergyPaidRadius : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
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
    (actual : ComponentCoordinates products)
    (retained : ReciprocalPreparation actual rows start)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (observationStage modelStage : Nat)
    {widths : Option (List Rational)} (payment : OuterRadius retained widths),
    let saved :=
      (prepareCappedDiskPrimitiveBank actual retained perimeter closed chart rim observationStage modelStage).val
    let loss := fun disk => (saved.get disk).signedEnergyLoss
    let movement := fun disk => (saved.get disk).primitiveLipschitzBound * (saved.get disk).rimLength
    (∀ disk position, payment.box.Contains ((rim disk position).2.2.2.1.val.sample observationStage)) →
      sumFin loss ≤ sumFin movement * (2 * payment.inner.val)

set_option cleanup.letToHave false in
/-- The total disk charge uses the original shared radius and all actual observed rim lengths.

The successive chords use the native cyclic order in each installed
disk. Every Lipschitz factor comes from that disk's stored mixed
primitive and its original reciprocal Model box.
-/
public theorem prepareCappedDiskPrimitiveBank_signedEnergyLoss_le_at_paid_radius : CappedDiskEnergyPaidRadius := by
  intro sheets curve neighborhoods higher products coefficients rows start source domains prepared realized collarStart
    collarRequest squareAt collars fine fineRealized caps attached actual retained perimeter closed
    chart rim observationStage
    modelStage widths payment saved loss movement paid
  have paidLoss := sumFin_mono loss (fun disk => movement disk * (2 * payment.inner.val))
    (fun disk => (saved.get disk).signedEnergyLoss_le_at_paid_radius payment (paid disk))
  exact paidLoss.trans_eq (sumFin_mul_right movement (2 * payment.inner.val))

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
