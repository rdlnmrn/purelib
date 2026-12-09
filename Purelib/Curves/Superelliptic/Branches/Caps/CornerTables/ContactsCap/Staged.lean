module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts.Cap
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments.Tables
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback

/-! # Pay an attached cap contact at its materialized staged corner table -/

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
/-- Two original cap sides read their paid bound from the given exact stored table.

The table is the actual retained result of the original per-cap row
payments. Its scalar contact readback preserves the original face and
both consecutive corners.
-/
public theorem attached_cap_contact_mismatch_le_at
    (attached : AttachmentPreparation fineRealized caps) {target : Fraction.Rational}
    {primitives : caps.BranchPrimitives rows stage} {corners : caps.CornerBanks}
    (payments : PrimitiveRowPayments primitives corners target)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (floor : Nat) (targetPositive : 0 < target) (tables : caps.PrimitiveCornerTables)
    (read : tables = payments.prepareCornerTables floor) :
    let family := attached.family
    ∀ (contact : SourceContact family.attachment.indexed.triangulation.faces)
      (_ : attached.assembly.count ≤ contact.left.source.val) (_ : attached.assembly.count ≤ contact.right.source.val),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      contact.mismatch (family.cornerValues ordinaryValues fun row face => tables.get row face) ≤ target := by
  intro family contact first last order
  let actual := contact.onFaces family.attachment.indexed.triangulation_faces
  let mismatch (stored : caps.PrimitiveCornerTables) : Fraction.Rational :=
    contact.mismatch (family.cornerValues ordinaryValues fun row face => stored.get row face)
  have bounded : mismatch (payments.prepareCornerTables floor) < target :=
    attached_cap_contact_mismatch_lt attached payments ordinaryValues floor targetPositive actual first last order
  exact (congrArg mismatch read).trans_le bounded.le

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
