module

public import Purelib.Curves.Superelliptic.Branches.Closure
import Purelib.Topology.Surface.DiskClosure.Primitive
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices.Rim
import Purelib.Data.Rat.Fraction

/-! # Exact primitive cancellation on one installed infinity disk -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts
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

/-- Two oppositely oriented sides on the same installed disk row cancel in its shared corner table.

The original rim certifies that shared vertex labels read the same
positions on the supplied original disk row. Every center uses that
row's same zero reading of its centered primitive.
-/
public theorem appendedContact_mismatch_zero
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (left : attached.1.val.family.attachment.triangles.length ≤ contact.left.source.val)
    (right : attached.1.val.family.attachment.triangles.length ≤ contact.right.source.val)
    (same : (closed.2.val.readAppendedSource contact.left left).val.1 =
      (closed.2.val.readAppendedSource contact.right right).val.1) :
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) = 0 :=
  closed.appendedContact_mismatch_zero perimeter.componentWordAt_cyclic perimeter.componentWordAt_start_injective
    rim finiteValues diskValues read contact left right same

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
