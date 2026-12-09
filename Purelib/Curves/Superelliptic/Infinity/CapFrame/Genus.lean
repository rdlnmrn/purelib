module

import Purelib.Curves.Superelliptic.Infinity.CapFrame
import Purelib.Curves.Superelliptic.Branches.Closure.Genus
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Genus
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
import Purelib.Topology.Surface.Triangulation.Euler.Cells
import Purelib.Tactic.QuotientFreeOmega

/-! # Geometric handle count of the original paid capped closure -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Mesh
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

/-- The same closed triangle incidence and the two Euler identities identify the handle count. -/
private theorem handles_from_euler (vertices faces sides handles dimension : Nat) (euler : Int)
    (handlesRead : 2 * vertices + 4 * handles = faces + 4)
    (incidenceRead : 2 * euler = 2 * (vertices : Int) - (sides : Int) - (faces : Int))
    (closed : sides = 0) (curveRead : euler = 2 - 2 * (dimension : Int)) : handles = dimension := by
  omega0

/-- The same paid closed chart attachment has one geometric handle per indexed curve differential.

The stored normalized word is the cut of the original closure's complete
face bank. The vertex-preserving walks identify the actual cut fibres at
each original active label, including the selected branch caps and
infinity disks. Its handle count and the original paid Euler identity
therefore read the same compact incidence.
-/
public theorem closedCut_handles_eq_differentialDimension (closed : perimeter.Closure)
    (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (coordinates : Refinement.Coordinates fine.2.val)
    (connected : CornerWalks.VertexConnection closed.2.val.attachment.indexed.triangulation.faces)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingForest.SinglePolygon forest)
    (cutWord : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (normalized : cutWord.Normalization) :
    normalized.2.pivots.length = curve.differentialDimension := by
  let originalMesh := closed.2.val.attachment.indexed.triangulation
  let active := originalMesh.enumerateActiveVertices
  let compact := compactClosure closed
  have unique := perimeter.closed_edgeOccurrences_nodup closed coordinates
  have handles := cutWord.handle_count_balance (polygon := polygon) normalized active (closure_boundary closed)
    unique connected
  have incidence := compact.twice_eulerCharacteristic
  have empty := congrArg List.length (compactClosure_boundary closed)
  have count := attached_components_length payments same perimeter
  have euler := FrameAttachment.Perimeter.compactClosure_eulerCharacteristic_eq_differentialDimension closed count
  exact handles_from_euler active.labels.length closed.2.val.attachment.triangles.length compact.boundary.length
    normalized.2.pivots.length curve.differentialDimension compact.eulerCharacteristic handles incidence empty euler

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
