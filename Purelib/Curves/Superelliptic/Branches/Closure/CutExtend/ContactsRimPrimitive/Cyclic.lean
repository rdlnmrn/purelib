module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Host
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
import Purelib.Curves.Superelliptic.Branches.Closure.Primitive.Ordinary
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Cyclic
import Purelib.Topology.Surface.DiskClosure.Rim.Mismatch

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The original primitive increments at a finite to infinity cut contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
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
/-- Read the mismatch on a cyclic mixed contact from its saved disk face and ordinary host.

The same decoded position and sheet select both retained sources. The
disk table and ordinary primitive bank remain at their own stages;
either order of the cut uses those same original oriented increments.
-/
public theorem mixed_rim_mismatch_of_cyclic
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : fine.2.val.Coordinates)
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    {models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    {target : Rational} (payment : Coordinates.OrdinaryCutPayment (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models internal exterior target)
    (branches : (row : Fin caps.counts.count) →
      Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (disks : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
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
      let assembly := attached.1.val.assembly
      let finiteValues := attached.1.val.family.cornerValues (payment.cornerValues assembly) branches
      let corners := disks appended.1 (Fin.cast (closed.1.get appended.1).word_length.symm position)
      let polynomial := (payment.2.2.atHost occurrence.face host).primitive.value
      let coordinate := (fine.2.val.mesh occurrence.face).vertices.coordinate
      contact.mismatch (closed.2.val.cornerValues finiteValues disks) =
        normSq ((corners 2 - corners 1) +
          (polynomial.eval (coordinate host.edge.finish) - polynomial.eval (coordinate host.edge.start))) := by
  intros appended position packet address sheet occurrence host assembly finiteValues corners polynomial coordinate
  let values := closed.2.val.cornerValues finiteValues disks
  have diskRead : diskSide = closed.rimSource appended.1 position :=
    (mixed_rim_sources_of_cyclic perimeter closed contact ordered
      finiteSide diskSide orientation inFinite inDisk).2.2
  have order :
      (contact.left = finiteSide ∧ contact.right = closed.rimSource appended.1 position) ∨
      (contact.right = finiteSide ∧ contact.left = closed.rimSource appended.1 position) :=
    orientation.elim
      (fun law => Or.inl ⟨law.1.symm, law.2.symm.trans diskRead⟩)
      (fun law => Or.inr ⟨law.1.symm, law.2.symm.trans diskRead⟩)
  have increment : finiteSide.increment values =
      polynomial.eval (coordinate host.edge.finish) - polynomial.eval (coordinate host.edge.start) :=
    (congrArg (fun edge : SourceEdge closed.2.val.attachment.triangles.length => edge.increment values)
      (mixed_rim_host_of_cyclic perimeter closed coordinates contact ordered
        finiteSide diskSide orientation inFinite inDisk host)).trans
      (closedOrdinaryHost_increment perimeter closed payment occurrence.face host branches disks)
  exact (closed.rimContact_mismatch finiteValues disks contact finiteSide appended.1 position order).trans
    (congrArg (fun joined : Canonical => normSq ((corners 2 - corners 1) + joined)) increment)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
