module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts.Disks
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
import Purelib.Curves.Superelliptic.Branches.Closure.Primitive
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
import Purelib.Data.Rat.Fraction

/-! # Exact primitive cancellation on the actual appended infinity disk contacts -/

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

set_option cleanup.letToHave false in
/-- Both appended sides in the actual closed cut have zero mismatch for the shared native disk table.

The closed cut determines the original disk row, and the original rim
path certifies that shared vertex labels read the same positions.
Every center uses the same zero reading of its centered primitive.
-/
public theorem prepareClosedCut_appendedContact_mismatch_zero
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts (perimeter.prepareClosedCut closed coordinates finite).2.patch.assembly)
    (left : attached.1.val.family.attachment.triangles.length ≤ contact.left.source.val)
    (right : attached.1.val.family.attachment.triangles.length ≤ contact.right.source.val) :
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) = 0 :=
  perimeter.appendedContact_mismatch_zero closed rim finiteValues diskValues read contact left right
    (perimeter.prepareClosedCut_appendedContact_same_disk closed coordinates finite contact member left right)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
