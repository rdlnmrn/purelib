module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.Cyclic
import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.Start

/-! # The original installed rim readings at the scheduled current and next endpoints -/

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
/-- Use the original cyclic join to compare scheduled endpoints with their installed disk programs.

The current start reads the same retained native program. The finish
passes through the corresponding native finish and the original cyclic
join to the next installed start. Both comparisons retain independent
caller stages and positive requested tolerances.
-/
public def installedClockEndpointParameters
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
    (position : Fin (perimeter.componentWordAt component).length)
    (first finish : GeometricApproximation) :
    let native := nativeRimObservationPrograms (sourceFloor := sourceFloor) payments sameOrdinary perimeter
      intervals intervalsRead
    let next := nextRimPosition perimeter component position
    (firstRead : Equivalent first.toApproximation (native component position).1.toApproximation) →
    (finishRead : Equivalent finish.toApproximation (native component position).2.toApproximation) →
    let rimStart (index : Fin (perimeter.componentWordAt component).length) :=
      (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
        perimeter component index intervals intervalsRead).2.2.2.1.val
    Equivalent first.toApproximation (rimStart position).toApproximation ×
      Equivalent finish.toApproximation (rimStart next).toApproximation := by
  intro native next firstRead finishRead rimStart
  let firstSame : rimStart position = (native component position).1 :=
    cappedRimStartProgram_eq_native (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter intervals intervalsRead component position
  let nextSame : rimStart next = (native component next).1 :=
    cappedRimStartProgram_eq_native (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter intervals intervalsRead component next
  let tail := nativeRimSuccessorEquivalent (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
    perimeter intervals intervalsRead component position
  let firstInstalled := firstRead.withSamples first.toApproximation (rimStart position).toApproximation
    (fun _ => rfl) (fun stage => congrArg (fun program : GeometricApproximation => program.sample stage) firstSame)
  let finishInstalled := (finishRead.trans tail).withSamples finish.toApproximation
    (rimStart next).toApproximation (fun _ => rfl)
    (fun stage => congrArg (fun program : GeometricApproximation => program.sample stage) nextSame)
  exact ⟨firstInstalled, finishInstalled⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
