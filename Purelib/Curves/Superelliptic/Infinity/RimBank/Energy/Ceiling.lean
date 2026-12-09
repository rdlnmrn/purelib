module

import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Radius
public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Factor the fixed reciprocal primitive ceiling outside the original installed rim lengths -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)

set_option cleanup.letToHave false in
/-- The fixed model stage bounds every installed disk loss by the same primitive ceiling. -/
@[expose] public def CappedDiskEnergyPaidRimCeiling : Prop :=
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
    let length := fun disk => (saved.get disk).rimLength
    (∀ disk position, payment.box.Contains ((rim disk position).2.2.2.1.val.sample observationStage)) →
      sumFin loss ≤ (stagePrimitiveCeiling retained modelStage * sumFin length) * (2 * payment.inner.val)

set_option cleanup.letToHave false in
/-- Factor the fixed-stage bound outside the actual ordered disk rim sum.

All Lipschitz factors are bounded at the retained common model stage.
The sum reads the exact starts and cyclic successor observations from each
installed disk at the original observation stage and outer radius payment.
-/
public theorem prepareCappedDiskPrimitiveBank_signedEnergyLoss_le_at_stageCeiling :
    CappedDiskEnergyPaidRimCeiling := by
  intro sheets curve neighborhoods higher products coefficients rows start source domains prepared realized collarStart
    collarRequest squareAt collars fine fineRealized caps attached actual retained perimeter closed
    chart rim observationStage
    modelStage widths payment saved loss length paid
  let ceiling := stagePrimitiveCeiling retained modelStage
  let movement := fun disk => (saved.get disk).primitiveLipschitzBound * length disk
  have summed : sumFin movement ≤ ceiling * sumFin length :=
    (sumFin_mono movement (fun disk => ceiling * length disk) fun disk =>
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        ((saved.get disk).primitiveLipschitzBound_le_stageCeiling) ((saved.get disk).rimLength_nonnegative)).trans_eq
      (sumFin_mul_left ceiling length)
  have radiusNonnegative : 0 ≤ 2 * payment.inner.val :=
    Arithmetic.mul_nonneg_direct (by decide) payment.inner.property.2.le
  exact (prepareCappedDiskPrimitiveBank_signedEnergyLoss_le_at_paid_radius actual retained perimeter closed chart
    rim observationStage modelStage payment paid).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct summed radiusNonnegative)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
