module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContactPreimage
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows.Contacts
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments.Tables
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments.Native
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Contacts
import Purelib.Data.Fin.Cyclic.Successor

/-! # Uniform cap contact bounds on the actual attached surface -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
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

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Every actual attached contact with two cap sides meets their retained row target.

The exact attached decoder selects a single cap and preserves both
original ordered corners. The uniform native bound consumes the original
branch primitive, and all increments use one common paid observation stage.
-/
public theorem attached_cap_contact_mismatch_lt
    (attached : AttachmentPreparation fineRealized caps) {target : Fraction.Rational}
    {primitives : caps.BranchPrimitives rows stage} {corners : caps.CornerBanks}
    (payments : PrimitiveRowPayments primitives corners target)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3) (floor : Nat) (targetPositive : 0 < target) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let values := payments.prepareCornerTables floor
    ∀ (actual : SourceContact family.attachment.indexed.faces)
      (_ : attached.assembly.count ≤ actual.left.source.val)
      (_ : attached.assembly.count ≤ actual.right.source.val),
      actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
        actual.right.last = cyclicSuccessor (by decide) actual.right.first →
      actual.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) < target := by
  intro family values actual leftAppended rightAppended ordered
  let sameRow := capRows_eq_of_contact attached actual leftAppended rightAppended
  let row := (family.readAppendedSource actual.left leftAppended).val.1
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let original := (family.capContactPreimage (rowIndexed fineRealized caps)
    actual leftAppended rightAppended sameRow).val
  let entry := primitives.get hole
  let bank := corners.get hole
  let sample := payments.sampleStage floor
  have originalOrder := family.capContactPreimage_cyclic (rowIndexed fineRealized caps) actual
    leftAppended rightAppended sameRow ordered
  have attachedRead := family.capContactPreimage_mismatch (rowIndexed fineRealized caps)
    actual leftAppended rightAppended sameRow ordinaryValues (fun row face => values.get row face)
  have tableRead := congrArg (fun table : caps.PrimitiveCornerTables =>
    original.mismatch (fun face => table.get row face)) (payments.prepareCornerTables_eq floor)
  have capRead := prepare_contact_mismatch_at caps primitives corners sample row original
  have paid := FaceQuery.CornerBank.contact_mismatch_lt geometry cap (model := entry.model)
    bank entry.primitive (caps.boundaries.get hole) original originalOrder.1 originalOrder.2 sample
    target targetPositive (payments.native_mismatch_lt floor hole)
  exact ((attachedRead.trans tableRead).trans capRead).trans_lt paid

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
