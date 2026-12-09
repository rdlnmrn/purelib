module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Preparation
import Purelib.Curves.Superelliptic.Infinity.CapRim.Radius

/-! # The paid square of the original installed rim program readbacks -/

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

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction.Order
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
/-- The named paid-square property of the original installed program readbacks. -/
@[expose] public def InstalledRimReads.FirstCommonBox : Prop :=
  ∀ {held : SourcePayments.{u} grid (Nat.max sourceFloor fine.1) frameRequest}
    {sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩}
    {sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩}
    {perimeter : attached.Perimeter} {intervals : List Subdivision.ParameterEdge}
    {intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last}
    {programs : RimObservationPrograms perimeter}
    (_read : InstalledRimReads held sameOrdinary sameMesh perimeter intervals intervalsRead programs)
    (stage : Nat) (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length),
    grid.radius.payment.box.Contains ((programs component position).1.sample stage)

set_option cleanup.letToHave false in
/-- The original installed program readbacks preserve paid-square membership at every observation stage. -/
public theorem InstalledRimReads.first_commonBox :
    InstalledRimReads.FirstCommonBox.{u} (grid := grid) (attached := attached) (sourceFloor := sourceFloor)
      (frameRequest := frameRequest) := by
  intro held sameOrdinary sameMesh perimeter intervals intervalsRead programs read stage component position
  have saved := cappedRimParameters_commonBox (sourceFloor := sourceFloor) held sameOrdinary sameMesh
    perimeter component position intervals intervalsRead stage
  exact Eq.mp (congrArg (fun program : GeometricApproximation =>
    grid.radius.payment.box.Contains (program.sample stage)) (read component position).1.symm) saved.1

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
