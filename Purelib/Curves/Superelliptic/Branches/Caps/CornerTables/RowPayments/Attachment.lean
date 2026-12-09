module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments.Tables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts

/-! # Paid cap row contacts in the original attached corner table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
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

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveRowPayments

variable {caps : Caps saved fine fineRealized}
    {primitives : caps.BranchPrimitives rows stage} {corners : caps.CornerBanks}
    {target : Fraction.Rational}

set_option cleanup.letToHave false in
/-- An original row contact satisfies the paid mismatch bound on the attached surface.

The contact includes both of its original oriented cap sources. The
attachment's actual corner table reads the already prepared cap bank
and the supplied ordinary bank.
-/
public theorem attached_row_mismatch_lt (attached : AttachmentPreparation fineRealized caps)
    (payments : PrimitiveRowPayments primitives corners target)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (floor : Nat) (row : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry.collar.count) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let contact := PreparedCapAt.rowContact geometry cap index
    let values := payments.prepareCornerTables floor
    let included := family.embedCapContact (rowIndexed fineRealized caps) row contact
    included.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) < target := by
  intro family hole geometry cap contact values included
  let capValues := fun row face => values.get row face
  have read := family.embedCapContact_mismatch (rowIndexed fineRealized caps) row
    ordinaryValues capValues contact
  exact read.trans_lt (payments.prepare_row_mismatch_lt floor row index)

end PrimitiveRowPayments
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
