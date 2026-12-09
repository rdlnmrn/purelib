module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InsideRow
public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InsideRow
import Purelib.Data.Gaussian.Norm.Basic

/-! # Exact signed cancellation of the attached fan and diagonal seams -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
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

open Collar.SeparatedBalancedPreparation (FaceQuery PreparedCapAt)

variable {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Both original fan sources cancel in the attached primitive bank at the supplied observation stage. -/
public theorem attached_fan_mismatch_zero (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3) (sampleStage : Nat)
    (row : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry.collar.count)
    (fan : Fin (caps.get (Fin.cast caps.counts.count_eq row)).interior) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let contact := PreparedCapAt.fanContact geometry cap index fan
    let included := family.embedCapContact (rowIndexed fineRealized caps) row contact
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    included.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) = 0 := by
  intro family hole geometry cap contact included values
  let entry := primitives.get hole
  let bank := cornerBanks.get hole
  have read := attached_contact_mismatch_at attached primitives cornerBanks ordinaryValues sampleStage row contact
  have cancel := FaceQuery.CornerBank.fanContact_cancel geometry cap (model := entry.model)
    bank entry.primitive index fan sampleStage
  exact read.trans ((congrArg normSq cancel).trans normSq_zero)

set_option cleanup.letToHave false in
/-- The two original diagonal sources cancel in the attached primitive bank at the supplied observation stage. -/
public theorem attached_diagonal_mismatch_zero (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3) (sampleStage : Nat)
    (row : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry.collar.count) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let contact := PreparedCapAt.diagonalContact geometry cap index
    let included := family.embedCapContact (rowIndexed fineRealized caps) row contact
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    included.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) = 0 := by
  intro family hole geometry cap contact included values
  let entry := primitives.get hole
  let bank := cornerBanks.get hole
  have read := attached_contact_mismatch_at attached primitives cornerBanks ordinaryValues sampleStage row contact
  have cancel := FaceQuery.CornerBank.diagonalContact_cancel geometry cap (model := entry.model)
    bank entry.primitive index sampleStage
  exact read.trans ((congrArg normSq cancel).trans normSq_zero)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
