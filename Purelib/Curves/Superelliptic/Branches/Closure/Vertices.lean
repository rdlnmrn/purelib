module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Surface.DiskClosure.Vertices
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices.Rim
import Purelib.Data.Rat.Fraction

/-! # Corner walks from the branch-capped source through the original infinity disks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Boundary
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

/-- The original branch-capped vertex walks extend through the retained infinity closure.

Each appended center uses radial seams of its own saved disk. For an
original rim label, the added route crosses the same original signed
rim edge to the exact branch-capped face before using the source walk.
-/
public theorem closed_vertex_connection (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (source : Nonempty
      (CornerWalks.VertexConnection attached.1.val.family.attachment.indexed.triangulation.faces)) :
    Nonempty (CornerWalks.VertexConnection closed.2.val.attachment.indexed.triangulation.faces) :=
  closed.vertex_connection perimeter.componentWordAt_reordering perimeter.componentWordAt_cyclic source

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
