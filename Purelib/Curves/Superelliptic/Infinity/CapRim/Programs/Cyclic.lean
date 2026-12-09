module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.ChildJoin

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Joins
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Infinity.CapRim.NativeTail

/-! # Original cyclic parameter comparison at a native rim position -/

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

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)

set_option cleanup.letToHave false in
/-- Compare a native rim finish to the next original start at arbitrary independent stage floors. -/
public def nativeRimSuccessorEquivalent
    (payments : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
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
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :
    let native := nativeRimObservationPrograms (sourceFloor := sourceFloor) payments sameOrdinary perimeter
      intervals intervalsRead
    let next := nextRimPosition perimeter component position
    Equivalent (native component position).2.toApproximation (native component next).1.toApproximation := by
  intro native next
  let packet := perimeter.decomposition.components.get component
  let left := perimeter.componentSourceAt packet position
  let right := perimeter.componentSourceAt packet next
  let step : cyclicSuccessor (perimeter.componentWord_positive packet) position = next := rfl
  exact ⟨fun leftStart rightStart target positive =>
    prepareNativeChildTail (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter packet left right step intervals intervalsRead leftStart rightStart target positive⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
