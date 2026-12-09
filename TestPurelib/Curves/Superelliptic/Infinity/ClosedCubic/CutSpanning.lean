module

import Purelib.Curves.Superelliptic.Infinity.CapFrame.Genus.Contacts
import Purelib.Curves.Superelliptic.Topology.Profile
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Vertices
import Purelib.Curves.Superelliptic.Branches.Attachment.Cut
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word.Spanning
import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # Signed walk spanning on the original paid three-sheet cubic cut -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars
open Caps.FrameAttachment.Perimeter
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Polygon.Stokes (OrientedEdge triangleEdgeOccurrences)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)

/-- The original fine coordinate banks of this retained cubic. -/
private def fineCoordinates := refined.2.1.2.val.prepareCoordinates

/-- The original internal contact banks shared by the finite cut and the vertex-star proof. -/
private def fineInternal :=
  PuncturedFaces.CellMeshes.Refinement.Coordinates.prepareInternalContacts ordinary.1.cells
    refined.2.1.2.val fineCoordinates

/-- The same original fine signed occurrence locations of the retained cubic. -/
private def fineLocations := Exteriors.Sewing.prepareCoordinates ordinary.1.cells refined.2.1.2.val
  refined.2.2.sewn.1 refined.2.2.sewn.2 fineCoordinates

/-- The existing paid exterior contacts at those exact retained locations. -/
private def fineContacts := refined.2.2.sewn.2.prepareContacts fineCoordinates fineLocations

/-- The original finite branch-capped cubic cut with both saved contact banks. -/
private def finiteCut := Caps.prepareCut capped.1.val fineCoordinates fineInternal fineLocations fineContacts

/-- The actual closed cubic cut extending that same finite polygon through the three retained infinity disks. -/
private def closedCut :
    let faces := closed.2.val.attachment.indexed.triangulation.faces
    (forest : SewingForest faces) × SewingConnected.SewingForest.SinglePolygon forest :=
  perimeter.prepareClosedCut closed fineCoordinates finiteCut.2

/-- The signed handle cycle rows of the same selected closed cubic cut. -/
private def selectedCycles :
    let cut := closedCut.2.patch.cut
    ClosedCutWord.CyclePreparation cut.vertexLabels cut.boundary cut.anchor :=
  perimeter.prepareCutCycles closed fineCoordinates closedCut.2

/-- Every supported closed walk in the original cubic has the spanning readback of its selected cut.

The ordinary vertex-star proof uses the same internal and exterior contact
banks as the saved finite cut. The recorded cycle rows use the polygon
that results from adjoining the original infinity disks to that cut.
-/
private theorem closed_cubic_walk_spanning
    (edges : List (OrientedEdge
      (refined.2.2.vertices.count + caps.counts.total + perimeter.decomposition.components.length)))
    {anchor : Fin (refined.2.2.vertices.count + caps.counts.total + perimeter.decomposition.components.length)}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported
      (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces) edges) :
    ClosedCutWord.CyclePreparation.ClosedWalkSpanning closedCut.2 selectedCycles edges :=
  perimeter.closed_cut_walk_spanning closed fineCoordinates closedCut.2 selectedCycles
    (capped.1.val.1.vertex_connection fineInternal fineContacts) edges path supported

/-- The original non-coprime cubic has one indexed differential. -/
private theorem cubicDimension : cubicInput.differentialDimension = 1 := by
  have divisor : cubicInput.ramificationDivisor = 3 := by
    change (Purelib.Data.Nat.GCD.Extended.compute 3 cubicInput.polynomial.natDegree).gcd = 3
    rewrite [cubicDegree]
    decide
  rewrite [cubicInput.differentialDimension_eq_genus, cubicInput.genusCertificate_genus, cubicDegree, divisor]
  decide

/-- The same original cubic cut used for spanning retains one geometric handle. -/
private theorem closed_cubic_genus_one : selectedCycles.2.1.2.pivots.length = 1 :=
  (BoundaryGrid.SourcePayments.closedCutCycles_handles_eq_differentialDimension closed payments sameOwner
    fineCoordinates fineInternal fineContacts closedCut.2 selectedCycles).trans cubicDimension

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
