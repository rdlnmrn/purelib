module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts.Totals
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts.Primitive

/-! # Uniform contact request for the original complete closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open BoundaryCaps (Disk)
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
/-- The exact original finite and rim contact bounds pay a strict closed-bank target.

The actual closed word fixes one allowance for each occurrence. Finite
contacts read the original finite polygon, appended contacts cancel
through the saved disk corner readback, and either mixed orientation
uses its original retained contact.
-/
public theorem prepareClosedCut_contactTotal_lt
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    let values := closed.2.val.cornerValues finiteValues diskValues
    let count := attached.1.val.family.attachment.triangles.length
    ∀ (bank : ContactBank whole.2.patch.assembly) {target : Rational}, 0 < target →
      (∀ contact ∈ sourceContacts finite.patch.assembly,
        contact.mismatch finiteValues ≤ bank.perContactAllowance target) →
      (∀ contact ∈ bank.entries,
        (contact.left.source.val < count ∧ count ≤ contact.right.source.val) ∨
          (contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
        contact.mismatch values ≤ bank.perContactAllowance target) →
      bank.totalMismatch values < target := by
  intro whole values count bank target positive finitePaid mixedPaid
  let allowance := bank.perContactAllowance target
  have suffixZero (contact) (member : contact ∈ bank.entries)
      (left : count ≤ contact.left.source.val) (right : count ≤ contact.right.source.val) :
      contact.mismatch values = 0 :=
    perimeter.prepareClosedCut_appendedContact_mismatch_zero closed coordinates finite rim
      finiteValues diskValues read contact (bank.entries_eq ▸ member) left right
  have total := perimeter.prepareClosedCut_contactTotal_le closed coordinates finite finiteValues
    diskValues allowance (fun _ => allowance) finitePaid bank suffixZero mixedPaid
  exact total.trans_lt (bank.allowanceSum_lt positive _ (fun contact _ =>
    contact.prefixAllowance_le count allowance (fun _ => allowance)
      (bank.perContactAllowance_positive positive).le (le_refl _) (le_refl _)))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
