module

public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.List.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Polygon.Stokes.Occurrences

/-! # Original signed paths in the compact closed incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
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
  {perimeter : attached.Perimeter}

/-- The compact face-side word expands to all the same original signed occurrences in order. -/
public theorem compactClosure_edgeOccurrences (closed : perimeter.Closure) :
    (triangleEdgeOccurrences (compactClosure closed).faces).map
      (OrientedEdge.map closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original) =
    triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces :=
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  (triangleEdgeOccurrences_map active.original (compactClosure closed).faces).symm.trans
    (triangleEdgeOccurrences_congr (compactClosure_face closed))

/-- The same compact face and original ordered corners read the original ambient directed edge. -/
public theorem compactClosure_sourceEdge_project (closed : perimeter.Closure)
    (edge : SourceEdge closed.2.val.attachment.triangles.length) :
    (edge.project (compactClosure closed).faces).map
      closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
    edge.project closed.2.val.attachment.indexed.triangulation.faces := by
  let triangle := (compactClosure closed).faces edge.source
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  have read (corner : Fin 3) :=
    (SewnPrimitiveFaces.corner_map active.original triangle corner).symm.trans
      (congrArg (fun t => SewnPrimitiveFaces.corner t corner) (compactClosure_face closed edge.source))
  exact congrArg₂ OrientedEdge.mk (read edge.first) (read edge.last)

/-- Read the same ordered source faces and signed corner pairs in the compact closure.

The retained active census and existing compact triangulation determine
the two compact endpoint labels of each original signed occurrence.
-/
public def compactClosure_sourceWord (closed : perimeter.Closure)
    (sources : List (SourceEdge closed.2.val.attachment.triangles.length)) :
    List (OrientedEdge closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length) :=
  let faces := (compactClosure closed).faces
  sources.map (fun edge => edge.project faces)

/-- Expanding the compact endpoints recovers every original source edge in order. -/
public theorem compactClosure_sourceWord_project (closed : perimeter.Closure)
    (sources : List (SourceEdge closed.2.val.attachment.triangles.length)) :
    (compactClosure_sourceWord closed sources).map
      (OrientedEdge.map closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original) =
    sources.map (fun source => source.project closed.2.val.attachment.indexed.triangulation.faces) := by
  unfold compactClosure_sourceWord
  rewrite [Map.map_map]
  exact Map.map_congr_left (fun edge _ => compactClosure_sourceEdge_project closed edge)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
