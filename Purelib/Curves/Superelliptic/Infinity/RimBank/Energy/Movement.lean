module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Totals
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport.Movement
public import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Span
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! # Budget the complete movement of the original installed disk rim starts -/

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

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open ComponentPoint (coordinate_triangle)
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

/-- Split one native disk movement allowance across every original signed rim position. -/
@[expose] public def rimTailAllowance : Rational :=
  Aggregate.perTerm (1 / 2) (sheets * attached.2.1.positions.length)

set_option cleanup.letToHave false in
/-- The complete installed rim length bound from its native child and physical join payments. -/
@[expose] public def CappedDiskRimLengthBound : Prop :=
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
    (observationStage modelStage : Nat),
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
    sumFin (fun disk => (saved.get disk).rimLength) < (sheets : Rational) * 1024 + 1

set_option cleanup.letToHave false in
/-- The exact native motions and adjoining clock payments bound the installed rim length.

The sum is over the original prepared disk table. Each chord between two
successive stored starts passes through its own terminal program once.
The spatial parts total 1024 per original sheet and the two tails
share one strict finite reserve across the actual signed positions.
-/
public theorem prepareCappedDiskPrimitiveBank_rimLength_lt :
    CappedDiskRimLengthBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter closed chart rim observationStage modelStage
    saved tail first last next spatial native joined
  let width := attached.2.1.positions.length
  let count := sheets * width
  let size (disk : Fin perimeter.decomposition.components.length) : Nat :=
    (perimeter.componentWordAt disk).length
  let allowance : Rational := 2 * tail
  let length (disk : Fin perimeter.decomposition.components.length) := (saved.get disk).rimLength
  let charges (disk : Fin perimeter.decomposition.components.length) (position : Fin (size disk)) :=
    spatial disk position + allowance
  have observed (disk : Fin perimeter.decomposition.components.length) :
      length disk ≤ sumFin (charges disk) := by
    let increment (position : Fin (size disk)) :=
      coordinateLength (first disk position - first disk (next disk position))
    have paid (position : Fin (size disk)) : increment position ≤ charges disk position :=
      (coordinate_triangle (first disk position) (last disk position) (first disk (next disk position))).trans
        ((Arithmetic.add_le_add_direct (native disk position) (joined disk position)).trans_eq
          (show spatial disk position + tail + tail = spatial disk position + allowance by
            dsimp only [allowance]
            ring1))
    exact ((saved.get disk).rimLength_eq_samples).trans_le (sumFin_mono increment (charges disk) paid)
  have row (disk : Fin perimeter.decomposition.components.length) :
      sumFin (charges disk) =
        sumFin (spatial disk) + ((size disk : Nat) : Rational) * allowance :=
    (sumFin_add (spatial disk) (fun _ => allowance)).trans
      (congrArg (sumFin (spatial disk) + ·)
        (Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant (size disk) allowance))
  let spatialTotal := (sheets : Rational) * 1024
  have original := sum_allRimSpatialCharge sameOrdinary intervals intervalsRead perimeter
  have countRead : sumFin (fun disk => (size disk : Rational)) = (count : Rational) :=
    (sum_allRimPositionCount perimeter).trans (Fraction.Cast.natCast_mul_direct sheets width).symm
  have grouped : sumFin (fun disk => sumFin (charges disk)) = spatialTotal + (count : Rational) * allowance :=
    (sumFin_congr row).trans
      ((sumFin_add (fun disk => sumFin (spatial disk)) (fun disk => (size disk : Rational) * allowance)).trans
        (congrArg₂ (· + ·) original
          ((sumFin_mul_right (fun disk => (size disk : Rational)) allowance).trans
            (congrArg (· * allowance) countRead))))
  have remainder := ComponentPoint.NativeTransport.WithChords.countError_lt (1 : Rational)
    (by decide : (0 : Rational) < 1) count
  have order : (count : Rational) * allowance < (1 : Rational) :=
    (show (count : Rational) * allowance = 2 * ((count : Rational) * tail) by
      dsimp only [allowance]
      ring1).trans_lt remainder
  exact ((sumFin_mono length (fun disk => sumFin (charges disk)) observed).trans_eq grouped).trans_lt
    (Arithmetic.add_lt_add_left_direct order spatialTotal)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
