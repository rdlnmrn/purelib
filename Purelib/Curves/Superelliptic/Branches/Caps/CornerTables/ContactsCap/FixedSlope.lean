module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Native
public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContactPreimage
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows.Contacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback

/-! # Fixed-slope cap contact bounds on the original attached surface -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps


variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- An attached cap–cap contact reads the paid fixed-slope values at their one saved stage.

The existing attached decoder identifies the original cap row and the
two signed cyclic sides. Both packed faces read their exact native
values before the native mismatch estimate is applied.
-/
public theorem FixedSlopeTables.attached_cap_contact_mismatch_le {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (attached : AttachmentPreparation fineRealized caps)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    {target : Fraction.Rational} (positive : 0 < target)
    (outer : ∀ hole : Fin prepared.faces.holes.length, tables.OuterRowsPaid hole target) :
    let family := attached.family
    ∀ (contact : SourceContact family.attachment.indexed.triangulation.faces)
      (_ : attached.assembly.count ≤ contact.left.source.val) (_ : attached.assembly.count ≤ contact.right.source.val),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      contact.mismatch (family.cornerValues ordinaryValues fun row face => tables.primitiveTables.get row face) ≤
        target := by
  intro family contact leftAppended rightAppended order
  let actual := contact.onFaces family.attachment.indexed.triangulation_faces
  let sameRow := capRows_eq_of_contact attached actual leftAppended rightAppended
  let row := (family.readAppendedSource actual.left leftAppended).val.1
  let hole := Fin.cast caps.counts.count_eq row
  let original := (family.capContactPreimage (rowIndexed fineRealized caps)
    actual leftAppended rightAppended sameRow).val
  let packed := tables.primitiveTables
  let native := (tables.get hole).2.values
  have originalOrder := family.capContactPreimage_cyclic (rowIndexed fineRealized caps)
    actual leftAppended rightAppended sameRow order
  have attachedRead := family.capContactPreimage_mismatch (rowIndexed fineRealized caps)
    actual leftAppended rightAppended sameRow ordinaryValues (fun row face => packed.get row face)
  have increment (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
      edge.increment (packed.get row) = edge.increment (fun face => native.get face) :=
    congrArg (fun values : PrimitiveValues 3 => values edge.last - values edge.first)
      (tables.primitiveTables_get row edge.source)
  have nativeRead : original.mismatch (packed.get row) = original.mismatch (fun face => native.get face) :=
    congrArg normSq (congrArg₂ (fun a b : Canonical => a + b) (increment original.left) (increment original.right))
  have paid := tables.native_contact_mismatch_lt hole positive (outer hole) original originalOrder.1 originalOrder.2
  exact ((attachedRead.trans nativeRead).trans_lt paid).le

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
