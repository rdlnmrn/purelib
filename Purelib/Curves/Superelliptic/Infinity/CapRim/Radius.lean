module

public import Purelib.Curves.Superelliptic.Infinity.CapRim
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Transport
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Radius
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The original installed rim observations in their native paid square -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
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
/-- The two original installed rim programs stay in the paid reciprocal square at their native clock. -/
public theorem cappedRimParameters_commonBox (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) (stage : Nat) :
    let result := @cappedRimParameters sheets curve neighborhoods higher products charts coefficients rows start
      retained movementStart grid sourceFloor frameRequest source domains prepared realized collarStart collarRequest
      squareAt collars fine fineRealized caps attached payments sameOrdinary sameMesh
      perimeter component position intervals
      intervalsRead
    ChildRimParameters.ProgramsSatisfy result.2.2
      (fun program => grid.radius.payment.box.Contains (program.sample stage)) := by
  intro result
  refine Eq.mpr (congrArg (fun r => ChildRimParameters.ProgramsSatisfy r.2.2
    (fun program => grid.radius.payment.box.Contains (program.sample stage)))
    (cappedRimParameters_eq (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead)) ?_
  refine ChildRimParameters.programsSatisfy_after_cast _ _ _ ?_
  exact childRimParameters_commonBox payments _ _ _ _ _ _ stage

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
