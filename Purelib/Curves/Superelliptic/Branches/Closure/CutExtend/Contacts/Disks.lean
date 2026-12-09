module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Complete
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.DirectedBoundary
import Purelib.Topology.Surface.DiskClosure.DirectedSides
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order
import Purelib.Data.Rat.Fraction

/-! # Original disk rows of retained closed-cut contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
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

/-- Both appended sources of an original closed-cut contact lie in the same retained disk.

The actual closed assembly supplies the two positive native corners.
The original finite frame excludes opposite rims, while the same
retained disk center identifies both radial sides.
-/
public theorem prepareClosedCut_appendedContact_same_disk
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts (perimeter.prepareClosedCut closed coordinates finite).2.patch.assembly)
    (leftAppended : attached.1.val.family.attachment.triangles.length ≤ contact.left.source.val)
    (rightAppended : attached.1.val.family.attachment.triangles.length ≤ contact.right.source.val) :
    (closed.2.val.readAppendedSource contact.left leftAppended).val.1 =
      (closed.2.val.readAppendedSource contact.right rightAppended).val.1 := by
  have unique := Caps.edgeOccurrences_nodup attached.1.val coordinates
  exact closed.appendedContact_same_disk perimeter.componentWordAt_reordering
    (attached.frame_reverse_absent unique) contact leftAppended rightAppended
    (sourceContacts_cyclic _ contact member)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
