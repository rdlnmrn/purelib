module

public import Purelib.Curves.Superelliptic.Branches.Closure.Compact.InfinityVertices
public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Topology.Surface.DiskClosure.Dual
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Surface.DiskClosure.Vertices
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Disk incidence at the original compact infinity vertices -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Boundary.BoundaryCaps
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

/-- Different retained returns have different vertices in the same compact triangulation. -/
public theorem compactInfinityVertex_injective (closed : perimeter.Closure) :
    Function.Injective (compactInfinityVertex closed) := by
  intro first last same
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  have centers := (compactInfinityVertex_original closed first).symm.trans
    ((congrArg active.original same).trans (compactInfinityVertex_original closed last))
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val centers))

/-- A compact face contains the infinity vertex exactly when it lies in that original disk.

The converse recovers the signed disk's original indexed face, so no
other disk or original source face can be incident to this vertex.
-/
public theorem compactInfinityVertex_faces (closed : perimeter.Closure)
    (component : Fin perimeter.decomposition.components.length)
    (face : Fin closed.2.val.attachment.triangles.length) :
    CornerWalks.OrientedTriangle.ContainsVertex ((compactClosure closed).faces face)
        (compactInfinityVertex closed component) ↔
      ∃ localFace : Fin (closed.1.get component).1.length, closed.diskIndex component localFace = face :=
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  DiskClosure.compactCenter_faces closed (compactClosure closed).faces active.original active.original_injective
    (compactClosure_face closed) component (compactInfinityVertex closed component)
    (compactInfinityVertex_original closed component) face

/-- The actual disk has one ordered face for each local round and original signed source position. -/
public theorem infinityDisk_faces_length (closed : perimeter.Closure)
    (component : Fin perimeter.decomposition.components.length) :
    (closed.1.get component).1.length =
      (perimeter.decomposition.components.get component).2.labels.length * attached.2.1.positions.length :=
  (closed.1.get component).word_length.trans
    (perimeter.componentWord_length (perimeter.decomposition.components.get component))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
