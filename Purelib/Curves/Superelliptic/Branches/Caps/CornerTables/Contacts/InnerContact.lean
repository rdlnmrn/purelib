module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerContact
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InnerContact
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerContact.Entries
import Purelib.Data.Gaussian.Norm.Basic

/-! # Exact signed cancellation within the retained inner filling of the attached cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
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
/-- Both directions of a retained internal filling edge cancel in the attached cap.

The selected index uses the same prepared table of original filling
occurrences, and both increments read the same stored branch primitive.
-/
public theorem attached_innerContact_mismatch_zero (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3) (sampleStage : Nat)
    (row : Fin caps.counts.count)
    (index : Fin ((caps.get
      (Fin.cast caps.counts.count_eq row)).subdivisionTail.fillingTail.inner.2.val.1.val.internalEdges.length)) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let native := (DependentVector.get (PreparedCapAt.prepareInnerContacts geometry cap) index).val
    let contact := PreparedCapAt.embedInnerContact geometry cap native
    let included := family.embedCapContact (rowIndexed fineRealized caps) row contact
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    included.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) = 0 := by
  intro family hole geometry cap native contact included values
  let entry := primitives.get hole
  let bank := cornerBanks.get hole
  have read := attached_contact_mismatch_at attached primitives cornerBanks ordinaryValues sampleStage row contact
  have cancel := FaceQuery.CornerBank.innerContact_cancel geometry cap (model := entry.model)
    bank entry.primitive native sampleStage
  exact read.trans ((congrArg normSq cancel).trans normSq_zero)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
