module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.DiskClosure.Dual
import Purelib.Data.Rat.Fraction

/-! # Ordered ordinary face projections in the compact closure -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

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

/-- Expand a compact ordinary face to its original ordered triangle under the two actual label inclusions. -/
public theorem compactOrdinaryFace_project (closed : perimeter.Closure) (index : Fin attached.1.val.assembly.count) :
    ((compactClosure closed).faces (compactOrdinaryFace closed index)).map
        closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
      (((attached.1.val.assembly.triangulation.faces index).map (Fin.castAdd caps.counts.total)).map
        (Fin.castAdd perimeter.decomposition.components.length)) := by
  let family := attached.1.val.family
  let count := perimeter.decomposition.components.length
  let installed := FamilyPreparation.sourceIndex attached.1.val.assembly.count caps.counts.count family index
  have source := FamilyPreparation.source_face attached.1.val.assembly.count caps.counts.count
    family (rowIndexed fineRealized caps) index
  have native := (family.attachment.indexed.triangulation_faces installed).trans source
  exact (compactClosure_face closed (compactOrdinaryFace closed index)).trans
    ((closed.source_face installed).trans (congrArg (OrientedTriangle.map (Fin.castAdd count)) native))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
