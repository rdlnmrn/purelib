module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Joins
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Children
public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Movement
import Purelib.Data.Nat.Order

/-! # One common paid observation stage for every original installed rim motion -/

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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)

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
/-- The exact installed programs read the original endpoint programs of the same signed payments. -/
@[expose] public def InstalledRimReads
    (held : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (programs : RimObservationPrograms perimeter) : Prop :=
  ∀ component position,
    let original := cappedRimParameters (sourceFloor := sourceFloor) held sameOrdinary sameMesh
      perimeter component position intervals intervalsRead
    (programs component position).1 = original.2.2.2.1.val ∧
      (programs component position).2 = original.2.2.2.2.val

/-- The source motion and the cyclic join motion at the same actual observation stage. -/
@[expose] public def CappedRimMovementAt (perimeter : attached.Perimeter)
    (programs : RimObservationPrograms perimeter)
    (spatial : (component : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt component).length → Rational)
    (allowance : Rational) (stage : Nat) : Prop :=
  (∀ component position,
    coordinateLength ((programs component position).1.sample stage - (programs component position).2.sample stage)
      ≤ spatial component position + allowance) ∧
  ∀ component position,
    let next := nextRimPosition perimeter component position
    coordinateLength ((programs component position).2.sample stage - (programs component next).1.sample stage)
      ≤ allowance
end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
