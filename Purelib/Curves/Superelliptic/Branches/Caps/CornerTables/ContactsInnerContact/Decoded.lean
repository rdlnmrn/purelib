module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContactPreimage
public import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows.Contacts
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInnerContact.Decoded

/-! # Exact cancellation of decoded filling contacts on the attached surface -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- An attached contact decoded inside one original filling has zero primitive mismatch.

The attached source decoder recovers the original cap row and its exact
ordered sides. The filling decoder uses both original faces and reads the
same prepared cap table at the supplied common stage.
-/
public theorem attached_innerContact_mismatch_zero_of_decode (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3) (sampleStage : Nat) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    ∀ (actual : SourceContact family.attachment.indexed.faces)
      (leftAppended : attached.assembly.count ≤ actual.left.source.val)
      (rightAppended : attached.assembly.count ≤ actual.right.source.val),
    let sameRow := capRows_eq_of_contact attached actual leftAppended rightAppended
    let row := (family.readAppendedSource actual.left leftAppended).val.1
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let original := (family.capContactPreimage (rowIndexed fineRealized caps)
      actual leftAppended rightAppended sameRow).val
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    ∀ (first last : Fin (geometry.collar.count - 3 + 1)),
      cap.decodeFace original.left.source = Sum.inr first →
      cap.decodeFace original.right.source = Sum.inr last →
      actual.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) = 0 := by
  intro family actual leftAppended rightAppended sameRow row hole geometry cap original values
    first last firstRead lastRead
  let entry := primitives.get hole
  let bank := cornerBanks.get hole
  have attachedRead := family.capContactPreimage_mismatch (rowIndexed fineRealized caps)
    actual leftAppended rightAppended sameRow ordinaryValues (fun row face => values.get row face)
  have capRead := prepare_contact_mismatch_at caps primitives cornerBanks sampleStage row original
  have cancel := FaceQuery.CornerBank.innerContact_mismatch_zero_of_decode geometry cap (model := entry.model)
    bank entry.primitive (caps.boundaries.get hole) original first last firstRead lastRead sampleStage
  exact attachedRead.trans (capRead.trans cancel)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
