module

public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
import Purelib.Curves.Superelliptic.Branches.Closure.Cut.WordSpanning.Contacts
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Topology.Surface.Cut.ClosedCycles.Spanning
import Purelib.Curves.Superelliptic.Branches.Closure.Compact.Sources
import Purelib.Topology.Surface.Sewing.SewingProjection

/-! # Signed closed-cut spans of walks on the same compact incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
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
/-- A compact closed walk has the signed span of the same original paid cut.

The active enumeration expands compact endpoints in order. The same
closed faces supply the support, and the original fine contact banks
certify the vertex connections used by the signed span and face terms.
-/
public theorem compact_closed_cut_walk_spanning (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (internal : coordinates.InternalContacts)
    {locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    (contacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates locations)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingConnected.SewingForest.SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (edges : List (OrientedEdge closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length))
    {anchor : Fin closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported
      (triangleEdgeOccurrences (compactClosure (perimeter := perimeter) closed).faces) edges) :
    let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
    ClosedCutWord.CyclePreparation.ClosedWalkSpanning polygon cycles
      (edges.map (OrientedEdge.map active.original)) := by
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  let original := edges.map (OrientedEdge.map active.original)
  have inOriginal : CutPath.Supported
      (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces) original :=
    Eq.mp (congrArg (fun ambient => CutPath.Supported ambient original)
      (compactClosure_edgeOccurrences (perimeter := perimeter) closed))
      (CutPath.supported_map active.original supported)
  let span := perimeter.prepareClosedCutWalkSpanFromContacts closed coordinates internal contacts
    polygon cycles original (SewingProjection.pathEndpoints_map active.original path) inOriginal
  exact span.closedWalkSpanning

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
