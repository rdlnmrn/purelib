module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Radius
public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Reserve

/-! # The signed loss and observation-stage contract of the installed disk bank -/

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
/-- The strict signed loss of the saved disk family at a common selected stage. -/
@[expose] public def InstalledDiskLossAt
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (observationStage modelStage : Nat) (reserve : Rational) : Prop :=
  let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim
    observationStage modelStage).val
  sumFin (fun disk => (saved.get disk).signedEnergyLoss) < reserve

set_option cleanup.letToHave false in
/-- Select one observation stage for the exact installed mixed disk primitive bank and its strict loss. -/
@[expose] public def CappedDiskEnergyReservePreparation : Type _ :=
  ∀ (held : SourcePayments.WithChords.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last),
    let programs : RimObservationPrograms perimeter :=
      fun disk position => ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
    InstalledRimReads held.1 sameOrdinary sameMesh perimeter intervals intervalsRead programs →
    ∀ (observationFloor modelStage : Nat) (reserve : Rational),
      stagePrimitiveCeiling retained modelStage * ((sheets : Rational) * 1024 + 1) *
        (2 * grid.radius.payment.inner.val) < reserve →
      {stage : Nat // observationFloor ≤ stage ∧
        ∀ later, stage ≤ later → InstalledDiskLossAt perimeter closed chart rim later modelStage reserve}

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
