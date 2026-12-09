module

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.WordSpanning.Routes
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.Cut.ClosedCycles.Spanning.Routes
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Vertices
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction

/-! # Closed-cut walk spans from the original paid contact banks -/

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

/-- Prepare the same closed walk span using the retained ordinary contact banks.

The original internal and exterior contacts yield the ordinary vertex
connection. The supplied polygon and its saved cycle normalization feed
the executable span unchanged.
-/
public def prepareClosedCutWalkSpanFromContacts (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (internal : coordinates.InternalContacts)
    {locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    (contacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates locations)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingConnected.SewingForest.SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (edges : List
      (OrientedEdge (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length)))
    {anchor : Fin (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length)}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported
      (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces) edges) :
    ClosedCutWord.CyclePreparation.WalkSpan polygon cycles edges :=
  perimeter.prepareClosedCutWalkSpan closed coordinates polygon cycles
    (attached.1.val.assembly.vertex_connection internal contacts) edges path supported

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
