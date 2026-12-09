module

public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Movement
import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Ceiling
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Pay the original installed mixed disk loss with the strict retained radius reserve -/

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

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Data.Rat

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
/-- The paid square, original native movements and strict physical radius pay the same installed disk loss. -/
@[expose] public def CappedDiskEnergyReserveBound : Prop :=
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
    (observationStage modelStage : Nat) (reserve : Rational),
    let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim
      observationStage modelStage).val
    let tail := rimTailAllowance (attached := attached)
    let first := fun disk position => (rim disk position).2.2.2.1.val.sample observationStage
    let last := fun disk position => (rim disk position).2.2.2.2.val.sample observationStage
    let next := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
        cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let spatial := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
        componentRimSpatialCharge sameOrdinary intervals intervalsRead
          perimeter (perimeter.decomposition.components.get disk) position
    (∀ disk position, coordinateLength (first disk position - last disk position) ≤ spatial disk position + tail) →
    (∀ disk position, coordinateLength (last disk position - first disk (next disk position)) ≤ tail) →
    (∀ disk position, grid.radius.payment.box.Contains (first disk position)) →
    stagePrimitiveCeiling retained modelStage * ((sheets : Rational) * 1024 + 1) *
      (2 * grid.radius.payment.inner.val) < reserve →
    sumFin (fun disk => (saved.get disk).signedEnergyLoss) < reserve

set_option cleanup.letToHave false in
/-- The strict reserve bounds the signed energy loss of the same complete installed mixed disk bank.

The positive allowance is selected before framing. At the common
observation stage, the actual source and successor comparisons spend
the prescribed endpoint tails. The fixed model stage bounds every
original component primitive independently of the physical rim width.
-/
public theorem prepareCappedDiskPrimitiveBank_signedEnergyLoss_lt_reserve :
    CappedDiskEnergyReserveBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter closed chart rim observationStage modelStage reserve
    saved tail first last next spatial native joined paidSquare paidRadius
  let lengths := sumFin (fun disk => (saved.get disk).rimLength)
  let ceiling := stagePrimitiveCeiling retained modelStage
  let inner := 2 * grid.radius.payment.inner.val
  have movement := prepareCappedDiskPrimitiveBank_rimLength_lt sameOrdinary intervals intervalsRead
    perimeter closed chart rim observationStage modelStage native joined
  have ceilingNonnegative := stagePrimitiveCeiling_nonnegative retained modelStage
  have innerNonnegative : 0 ≤ inner :=
    Arithmetic.mul_nonneg_direct (by decide) grid.radius.payment.inner.property.2.le
  have bounded : (ceiling * lengths) * inner ≤ (ceiling * ((sheets : Rational) * 1024 + 1)) * inner :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct movement.le ceilingNonnegative) innerNonnegative
  have paid := prepareCappedDiskPrimitiveBank_signedEnergyLoss_le_at_stageCeiling charts retained perimeter
    closed chart rim observationStage modelStage grid.radius.payment paidSquare
  exact (paid.trans bounded).trans_lt paidRadius

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
