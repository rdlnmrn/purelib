module

public import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word.Cycles
public import Purelib.Topology.Surface.Cut.ClosedCycles.Spanning.Routes
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Closure.Vertices
import Purelib.Curves.Superelliptic.Branches.Attachment.Vertices
import Purelib.Topology.Surface.Cut.BoundaryPairs.Closed
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction

/-! # Exact span coordinates of a selected paid closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (OrientedEdge triangleEdgeOccurrences)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Prepare span coordinates for a walk on the same selected cut and original faces.

The ordinary fine vertex connection crosses the retained branch rims and
infinity disks. The closure's original incidence supplies directed edge
uniqueness and the absence of loop sides.
-/
public def prepareClosedCutWalkSpan (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingConnected.SewingForest.SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (ordinary : Nonempty (CornerWalks.VertexConnection attached.1.val.assembly.triangulation.faces))
    (edges : List
      (OrientedEdge (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length)))
    {anchor : Fin (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length)}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported
      (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces) edges) :
    ClosedCutWord.CyclePreparation.WalkSpan polygon cycles edges := by
  let mesh := closed.2.val.attachment.indexed.triangulation
  have unique := perimeter.closed_edgeOccurrences_nodup closed coordinates
  have nonloop := BoundaryPairs.SewingForest.SinglePolygon.occurrence_nonloop mesh closed.2.property unique
  have connected := perimeter.closed_vertex_connection closed (attached_vertex_connection attached.1.val ordinary)
  exact ClosedCutWord.CyclePreparation.prepareWalkSpan polygon cycles unique nonloop connected edges path supported

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
