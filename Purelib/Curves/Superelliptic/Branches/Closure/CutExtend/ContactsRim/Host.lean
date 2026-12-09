module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Cyclic
import Purelib.Curves.Superelliptic.Branches.Closure.Rim.OrdinarySource
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges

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

/-- Read the cyclic corner law in the chosen finite position of either ordered contact. -/
private theorem finite_cyclic {count : Nat} (finite disk left right : SourceEdge count)
    (orientation : (finite = left ∧ disk = right) ∨ (finite = right ∧ disk = left))
    (leftCyclic : left.last = cyclicSuccessor (by decide) left.first)
    (rightCyclic : right.last = cyclicSuccessor (by decide) right.first) :
    finite.last = cyclicSuccessor (by decide) finite.first :=
  orientation.elim (fun selected => selected.1.symm ▸ leftCyclic)
    (fun selected => selected.1.symm ▸ rightCyclic)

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
/-- A cyclic mixed contact reads the original host triangle at its paid frame occurrence and sheet.

The disk decoder fixes the original rim slot. It selects the signed
frame occurrence and incoming sheet of the original ordinary face. The
same positive corners survive both attachments.
-/
public theorem mixed_rim_host_of_cyclic
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (ordered : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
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
      finiteSide = closed.2.val.attachSource (attached.1.val.family.attachSource ordinary) := by
  intros appended position packet address sheet occurrence host ordinary
  let native := (closed.2.val.ordinaryPreimage finiteSide inFinite).val
  have nativeCyclic : native.last = cyclicSuccessor (by decide) native.first :=
    finite_cyclic finiteSide diskSide contact.left contact.right orientation ordered.1 ordered.2
  have read := perimeter.mixed_rim_sources_of_cyclic closed contact ordered
    finiteSide diskSide orientation inFinite inDisk
  have hostSource := perimeter.rimHost_of_project appended.1 position coordinates native nativeCyclic read.2.1 host
  exact read.1.symm.trans (congrArg closed.2.val.attachSource hostSource)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
