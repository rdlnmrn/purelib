module

public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.ReservePreparation.Signature
import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Reserve
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Preparation

/-! # Select the strict loss stage of the same installed mixed disk bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

universe u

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
/-- Choose the common original observation stage and certify the installed signed disk loss.

The saved signed source movements and all original cyclic joins pay the
stage. The same radius paid before framing supplies both the common
box and the strict width bound at the original mixed model stage.
-/
public def prepareCappedDiskEnergyReserve :
    CappedDiskEnergyReservePreparation.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) :=
  fun held sameOrdinary sameMesh perimeter closed chart rim intervals intervalsRead => by
    intro programs reads observationFloor modelStage reserve paidRadius
    let paid := prepareCappedRimMovement (sourceFloor := sourceFloor) held sameOrdinary sameMesh
      perimeter intervals intervalsRead programs reads observationFloor
    refine ⟨paid.val, paid.property.1, ?_⟩
    intro stage later
    have movement := paid.property.2 stage later
    exact prepareCappedDiskPrimitiveBank_signedEnergyLoss_lt_reserve sameOrdinary intervals intervalsRead
      perimeter closed chart rim stage modelStage reserve movement.1 movement.2
      (reads.first_commonBox stage) paidRadius

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
