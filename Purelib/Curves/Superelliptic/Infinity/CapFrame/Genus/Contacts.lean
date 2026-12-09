module

import Purelib.Curves.Superelliptic.Infinity.CapFrame.Genus
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word.Cycles
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Vertices
import Purelib.Curves.Superelliptic.Branches.Attachment.Vertices
import Purelib.Curves.Superelliptic.Branches.Closure.Vertices

/-! # Geometric genus from the ordinary contacts of the same selected cut -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

variable {perimeter : attached.Perimeter}

/-- The saved closed cut has exactly the curve's indexed differential dimension in handles.

The same internal and exterior contact banks that build the finite cut
certify every ordinary vertex star. The actual branch caps and infinity
disks extend those walks on the retained closure. The stored cycle
normalization and pivots are read directly.
-/
public theorem closedCutCycles_handles_eq_differentialDimension (closed : perimeter.Closure)
    (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (coordinates : Refinement.Coordinates fine.2.val) (internal : coordinates.InternalContacts)
    {locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    (contacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates locations)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingForest.SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor) :
    cycles.2.1.2.pivots.length = curve.differentialDimension := by
  have ordinary := attached.1.val.assembly.vertex_connection internal contacts
  have capped := Caps.attached_vertex_connection attached.1.val ordinary
  obtain ⟨connected⟩ := perimeter.closed_vertex_connection closed capped
  exact closedCut_handles_eq_differentialDimension closed payments same coordinates connected polygon cycles.1
    cycles.2.1

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
