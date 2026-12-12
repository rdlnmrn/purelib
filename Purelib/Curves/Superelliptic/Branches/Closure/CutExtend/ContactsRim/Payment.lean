module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRimPrimitive.Cyclic
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Transfer the original rim payments to the closed contact bank -/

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
open SewnPrimitiveContacts (SourceContact SourceEdge)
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
/-- Pay a cyclic mixed contact from the original component rim bounds.

The disk face determines the original rim position and ordinary host.
The same estimate bounds both orders of the signed contact without
choosing a new sheet or changing either table of primitive values.
-/
public theorem mixed_rim_mismatch_le_of_cyclic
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
    (paid : ∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      let packet := perimeter.decomposition.components.get component
      let address := perimeter.componentSourceAt packet position
      let occurrence := attached.2.2.get address.val.2
      let host := componentOrdinaryHost (attached := attached) perimeter component position
      let corners := disks component (Fin.cast (closed.1.get component).word_length.symm position)
      let polynomial := (payment.2.2.atHost occurrence.face host).primitive.value
      let point := (fine.2.val.mesh occurrence.face).vertices.coordinate
      normSq ((corners 2 - corners 1) + (polynomial.eval (point host.edge.finish) -
        polynomial.eval (point host.edge.start))) ≤ target)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (ordered : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    let count := attached.1.val.family.attachment.triangles.length
    let values := attached.1.val.family.cornerValues (payment.cornerValues attached.1.val.assembly) branches
    (contact.left.source.val < count ∧ count ≤ contact.right.source.val ∨
      contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
    contact.mismatch (closed.2.val.cornerValues values disks) ≤ target := by
  intro count values order
  have pay (finiteSide diskSide : SourceEdge closed.2.val.attachment.triangles.length)
      (orientation : (finiteSide = contact.left ∧ diskSide = contact.right) ∨
        (finiteSide = contact.right ∧ diskSide = contact.left))
      (inFinite : finiteSide.source.val < count) (inDisk : count ≤ diskSide.source.val) :
      contact.mismatch (closed.2.val.cornerValues values disks) ≤ target := by
    let appended := (closed.2.val.readAppendedSource diskSide inDisk).val
    let position := Fin.cast (closed.1.get appended.1).word_length appended.2.source
    let host := componentOrdinaryHost (attached := attached) perimeter appended.1 position
    have mismatch := mixed_rim_mismatch_of_cyclic perimeter closed coordinates
      (inverse := inverse) (models := models) payment branches disks contact ordered
      finiteSide diskSide orientation inFinite inDisk host
    exact mismatch.trans_le (paid appended.1 position)
  exact order.elim
    (fun left => pay contact.left contact.right (Or.inl ⟨rfl, rfl⟩) left.1 left.2)
    (fun right => pay contact.right contact.left (Or.inr ⟨rfl, rfl⟩) right.1 right.2)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
