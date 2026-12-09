module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Original.Preparation.Coverage
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialWidth.Chord
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Read each installed row's chord and length payments from the same original observation -/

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
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The original installed motion pays the original chord maximum and rim length at one observation.

The two readings are taken from the same native rising and terminal
programs. The length belongs to the actual cached primitive row.
-/
public theorem prepareCappedDiskPrimitiveBank_row_rim_paid
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt row).length) →
      CappedRimParameters retained perimeter row position (chart row))
    (stage modelStage : Nat) (maximum : Rational)
    (spatialPaid : OriginalDiskRimDepthPaid grid maximum fine.1) :
    let programs : RimObservationPrograms perimeter := fun row position =>
      ((rim row position).2.2.2.1.val, (rim row position).2.2.2.2.val)
    let spatial := fun (row : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt row).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get row) position
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) stage →
    ∀ row : Fin perimeter.decomposition.components.length,
      (∀ position : Fin (perimeter.componentWordAt row).length,
        let next := nextRimPosition perimeter row position
        coordinateLength ((programs row position).1.sample stage - (programs row next).1.sample stage) ≤ maximum) ∧
      let saved := prepareCappedDiskPrimitives charts retained perimeter closed row (chart row)
        (rim row) stage modelStage
      saved.rimLength ≤ (sheets : Rational) * 1024 + 1 := by
  intro programs spatial motion row
  let bank := prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim stage modelStage
  have length := prepareCappedDiskPrimitiveBank_rimLength_lt (grid := grid) (attached := attached)
    sameOrdinary intervals intervalsRead perimeter closed chart rim stage modelStage motion.1 motion.2
  have entry : (bank.val.get row).rimLength ≤ (sheets : Rational) * 1024 + 1 :=
    ((entry_le_sumFin (fun disk => (bank.val.get disk).rimLength)
      (fun disk => (bank.val.get disk).rimLength_nonnegative) row).trans_lt length).le
  refine ⟨?_, (congrArg (fun saved => saved.rimLength) (bank.property row)).symm.trans_le entry⟩
  exact cappedRimMovementAt_chord_le (grid := grid) (attached := attached)
    sameOrdinary intervals intervalsRead perimeter programs stage fine.1 (Nat.le_refl _)
    maximum spatialPaid.1 spatialPaid.2.2.1 spatialPaid.2.2.2 motion row

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
