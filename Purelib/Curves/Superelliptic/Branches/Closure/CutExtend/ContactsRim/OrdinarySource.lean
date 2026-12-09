module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts.Rim
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Host
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order

/-! # The original ordinary host of each mixed closed-cut rim contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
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
/-- A mixed closed-cut contact reads the original host triangle at its paid frame occurrence and sheet.

The disk decoder fixes the original rim slot. It selects the signed
frame occurrence and incoming sheet of the original ordinary face. The
same positive corners survive both attachments.
-/
public theorem prepareClosedCut_mixed_rim_host
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts (perimeter.prepareClosedCut closed coordinates finite).2.patch.assembly)
    (finiteSide diskSide : SourceEdge closed.2.val.attachment.triangles.length)
    (orientation :
      (finiteSide = contact.left ∧ diskSide = contact.right) ∨ (finiteSide = contact.right ∧ diskSide = contact.left))
    (inFinite : finiteSide.source.val < attached.1.val.family.attachment.triangles.length)
    (inDisk : attached.1.val.family.attachment.triangles.length ≤ diskSide.source.val) :
    let appended := (closed.2.val.readAppendedSource diskSide inDisk).val
    let position := Fin.cast (closed.1.get appended.1).word_length appended.2.source
    let packet := perimeter.decomposition.components.get appended.1
    let address := perimeter.componentSourceAt packet position
    let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
    let occurrence := attached.2.2.get address.val.2
    ∀ host : LiftedWord.HostEntry (fine.2.val.mesh occurrence.face)
        (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet),
      let ordinary := Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occurrence.face host
      finiteSide = closed.2.val.attachSource (attached.1.val.family.attachSource ordinary) :=
  perimeter.mixed_rim_host_of_cyclic closed coordinates contact
    (sourceContacts_cyclic _ contact member) finiteSide diskSide orientation inFinite inDisk

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
