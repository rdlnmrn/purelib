module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

/-! # Ordered contact totals on the actual closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact sourceContacts ContactBank)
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
/-- Sum the available finite and mixed allowances on the exact saved closed contact word.

The finite contacts pull back to the original finite polygon and read
its unchanged values. Both remaining classes read the same retained
closed corner table, in their actual original source order.
-/
public theorem prepareClosedCut_contactTotal_le
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (component : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get component).1.length → PrimitiveValues 3)
    (finiteAllowance : Rational)
    (mixedAllowance : SourceContact closed.2.val.attachment.indexed.triangulation.faces → Rational)
    (finitePaid : ∀ contact ∈ sourceContacts finite.patch.assembly,
      contact.mismatch finiteValues ≤ finiteAllowance) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    let values := closed.2.val.cornerValues finiteValues diskValues
    let count := attached.1.val.family.attachment.triangles.length
    ∀ bank : ContactBank whole.2.patch.assembly,
      (∀ contact ∈ bank.entries, count ≤ contact.left.source.val →
        count ≤ contact.right.source.val → contact.mismatch values = 0) →
      (∀ contact ∈ bank.entries,
        (contact.left.source.val < count ∧ count ≤ contact.right.source.val) ∨
          (contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
        contact.mismatch values ≤ mixedAllowance contact) →
      bank.totalMismatch values ≤
        (bank.entries.map fun contact => contact.prefixAllowance count finiteAllowance mixedAllowance).sum := by
  intro whole values count bank appendedZero mixedPaid
  refine bank.totalMismatch_le_by_prefix values count finiteAllowance mixedAllowance ?_ appendedZero mixedPaid
  intro contact member left right
  have actual : contact ∈ sourceContacts whole.2.patch.assembly := bank.entries_eq ▸ member
  obtain ⟨native, nativeMember, embed⟩ :=
    (perimeter.prepareClosedCut_finiteContact_iff closed coordinates finite contact actual).mp ⟨left, right⟩
  have mismatch := congrArg (fun entry => entry.mismatch values) embed
  exact (mismatch.symm.trans (closed.embedContact_cornerValues_mismatch native finiteValues diskValues)).trans_le
    (finitePaid native nativeMember)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
