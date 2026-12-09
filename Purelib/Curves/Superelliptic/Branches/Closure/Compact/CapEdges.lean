module

public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.DiskClosure.Dual
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Signed branch-cap cofaces in the compact closure -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open SewnPrimitiveContacts (SourceEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- Include the actual local cap occurrence in the branch-capped frame. -/
private def cappedCapFace (attached : FrameAttachment fineRealized caps) (family : Fin caps.counts.count)
    (index : Fin (rowTriangles fineRealized caps family).length) :
    Fin attached.1.val.family.attachment.triangles.length :=
  let capFamily := attached.1.val.family
  let position := Fin.cast (capFamily.size_eq family).symm index
  FamilyPreparation.capIndex attached.1.val.assembly.count caps.counts.count capFamily family position

/-- The original local occurrence reads the same ordered cap triangle after attachment. -/
private theorem cappedCapFace_read (attached : FrameAttachment fineRealized caps) (family : Fin caps.counts.count)
    (index : Fin (rowTriangles fineRealized caps family).length) :
    attached.1.val.family.attachment.indexed.triangulation.faces (cappedCapFace attached family index) =
      (rowTriangles fineRealized caps family)[index.val]'index.isLt := by
  let capFamily := attached.1.val.family
  let sourceCount := attached.1.val.assembly.count
  let capCount := caps.counts.count
  let position := Fin.cast (capFamily.size_eq family).symm index
  let row := rowIndexed fineRealized caps family
  have restored : Fin.cast (capFamily.size_eq family) position = index := Fin.ext rfl
  have bound := Nat.lt_of_lt_of_eq index.isLt (congrArg List.length row.faces_eq).symm
  have entry := (OfFn.Basic.getElem_ofFn row.faces index bound).symm.trans
    (getElem_congr row.faces_eq rfl bound)
  exact (capFamily.attachment.indexed.triangulation_faces (cappedCapFace attached family index)).trans
    ((FamilyPreparation.cap_face sourceCount capCount capFamily (rowIndexed fineRealized caps) family position).trans
      ((congrArg row.faces restored).trans entry))

/-- Include an actual directed branch-cap coface in the compact closed incidence.

The original cap position enters the existing branch attachment and
then the infinity closure. Its two ordered corners remain the original
corners of that same occurrence.
-/
public def compactClosure_capEdge (closed : perimeter.Closure) (family : Fin caps.counts.count)
    {edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total)}
    (owner : TriangleEdgeOwner (rowTriangles fineRealized caps family) edge) :
    SourceEdge closed.2.val.attachment.triangles.length :=
  ⟨DiskClosure.sourceIndex closed (cappedCapFace attached family owner.position), owner.first, owner.last⟩

/-- A triangle's successive relabelings preserve the indicated directed edge. -/
private theorem cornerProjection {localCount compactCount ambientCount : Nat}
    (localTriangle : OrientedTriangle localCount) (compactTriangle : OrientedTriangle compactCount)
    (original : Fin compactCount → Fin ambientCount) (embed : Fin localCount → Fin ambientCount)
    (same : compactTriangle.map original = localTriangle.map embed) (first last : Fin 3) :
    (⟨original (SewnPrimitiveFaces.corner compactTriangle first),
      original (SewnPrimitiveFaces.corner compactTriangle last)⟩ : OrientedEdge ambientCount) =
    ⟨embed (SewnPrimitiveFaces.corner localTriangle first), embed (SewnPrimitiveFaces.corner localTriangle last)⟩ := by
  have read (corner : Fin 3) := (SewnPrimitiveFaces.corner_map original compactTriangle corner).symm.trans
    ((congrArg (fun triangle => SewnPrimitiveFaces.corner triangle corner) same).trans
      (SewnPrimitiveFaces.corner_map embed localTriangle corner))
  exact congrArg₂ OrientedEdge.mk (read first) (read last)

/-- Project the included coface to its original signed edge with the exact infinity-closure labels.

Compaction's active-label readback recovers the same cap edge through
the original two family positions, preserving both corner endpoints.
-/
public theorem compactClosure_capEdge_project (closed : perimeter.Closure) (family : Fin caps.counts.count)
    {edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total)}
    (owner : TriangleEdgeOwner (rowTriangles fineRealized caps family) edge) :
    ((compactClosure_capEdge closed family owner).project (compactClosure closed).faces).map
      closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
        edge.map (Fin.castAdd perimeter.decomposition.components.length) := by
  let capped := cappedCapFace attached family owner.position
  let index := DiskClosure.sourceIndex closed capped
  let localTriangles := rowTriangles fineRealized caps family
  let localTriangle := localTriangles[owner.position.val]'owner.position.isLt
  let compactTriangle := (compactClosure closed).faces index
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  let count := perimeter.decomposition.components.length
  let embed := Fin.castAdd (n := fineRealized.vertices.count + caps.counts.total) count
  have faces : compactTriangle.map active.original = localTriangle.map embed :=
    (compactClosure_face closed index).trans ((DiskClosure.source_face closed capped).trans
      (congrArg (VertexSewing.OrientedTriangle.map embed) (cappedCapFace_read attached family owner.position)))
  exact (cornerProjection localTriangle compactTriangle active.original embed faces owner.first owner.last).trans
    (congrArg₂ OrientedEdge.mk (congrArg embed owner.start_eq) (congrArg embed owner.finish_eq))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
