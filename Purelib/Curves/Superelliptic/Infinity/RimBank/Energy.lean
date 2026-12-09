module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Signed loss on the original installed disk bank -/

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

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)

set_option cleanup.letToHave false in
/-- The sum of the physical losses bounds the complete original disk suffix. -/
@[expose] public def CappedDiskEnergyLower : Prop :=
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
    (observationStage modelStage : Nat),
    let saved :=
      (prepareCappedDiskPrimitiveBank actual retained perimeter closed chart rim observationStage modelStage).val
    let loss := fun disk => (saved.get disk).signedEnergyLoss
    let energy := fun disk => (saved.get disk).signedEnergy
    show Prop from -sumFin loss ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The stored native disk bank pays its entire original signed energy loss at its saved stages. -/
public theorem prepareCappedDiskPrimitiveBank_signedEnergy_lower : CappedDiskEnergyLower := by
  intro sheets curve neighborhoods higher products coefficients rows start source domains prepared realized collarStart
    collarRequest squareAt collars fine fineRealized caps attached actual retained perimeter closed
    chart rim observationStage
    modelStage saved loss energy
  exact (sumFin_neg loss).symm.le.trans
    (sumFin_mono (fun disk => -loss disk) energy fun disk => (saved.get disk).signedEnergy_lower)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
