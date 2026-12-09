module

public import Purelib.Curves.Superelliptic.Branches.Closure
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks.Child
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.DisksChild.Position
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.ChildEdge
public import Purelib.Topology.Surface.DiskClosure.Rim
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The original signed coarse child in the retained closed perimeter -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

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
  {oldSides : realized.SidePreparation} {oldAssembly : Incidence realized.meshes}
  {oldBoundary : oldAssembly.BoundaryPreparation oldSides.sides}
  {oldSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}

/-- The same closed disk face reads the opposite of the mapped original signed child.

The disk is the one from the original retained component. Its native side
one is the opposite rim in the final closed triangulation.
-/
public theorem childRimFace_side (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets)
    (located : perimeter.ChildSourcePosition oldOccurrences source child sheet) :
    let index := perimeter.childRimPosition oldOccurrences source child sheet located
    (closed.2.val.attachment.indexed.triangulation.faces (closed.rimFace located.val.1 index)).edge 1 =
      (VertexSewing.OrientedEdge.map (Fin.castAdd perimeter.decomposition.components.length)
        (attached.childEdge oldOccurrences source child sheet)).reverse := by
  let index := perimeter.childRimPosition oldOccurrences source child sheet located
  let image (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :=
    (VertexSewing.OrientedEdge.map (Fin.castAdd perimeter.decomposition.components.length) edge).reverse
  exact (closed.rimFace_side located.val.1 index).trans
    (congrArg image (perimeter.childRimPosition_edge oldOccurrences source child sheet located))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
