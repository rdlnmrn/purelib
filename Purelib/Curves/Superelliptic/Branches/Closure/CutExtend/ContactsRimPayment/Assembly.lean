module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Original rim payments in the same closed assembly contact bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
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
open SewnPrimitiveContacts (ContactBank SourceContact sourceContacts_cyclic)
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
/-- Original per-position rim bounds pay every mixed contact of the prepared closed cut.

Membership in the held contact bank supplies the directed corner order.
Each mixed contact reads the original two increments on the ordinary
and disk values that the same closed assembly uses.
-/
public theorem prepareClosedCut_mixed_rim_paid
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : fine.2.val.Coordinates)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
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
    :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    let count := attached.1.val.family.attachment.triangles.length
    let values := attached.1.val.family.cornerValues (payment.cornerValues attached.1.val.assembly) branches
    ∀ (bank : ContactBank whole.2.patch.assembly)
      (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces),
      contact ∈ bank.entries →
      (contact.left.source.val < count ∧ count ≤ contact.right.source.val ∨
        contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
      contact.mismatch (closed.2.val.cornerValues values disks) ≤ target := by
  intro whole count values bank contact member mixed
  have order := sourceContacts_cyclic whole.2.patch.assembly contact (bank.entries_eq ▸ member)
  exact perimeter.mixed_rim_mismatch_le_of_cyclic closed coordinates payment branches disks
    paid contact order mixed

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
