module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments.Native
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Increment
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
import Purelib.Data.Gaussian.Norm.Basic

/-! # Prepared cap corner tables with a guarantee on their original row contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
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

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveRowPayments

variable {caps : Caps saved fine fineRealized}
    {primitives : caps.BranchPrimitives rows stage} {corners : caps.CornerBanks}
    {target : Fraction.Rational}

/-- Evaluate every original cap corner at the common stage paid by its saved row comparisons. -/
public def prepareCornerTables (payments : PrimitiveRowPayments primitives corners target)
    (floor : Nat) : caps.PrimitiveCornerTables :=
  preparePrimitiveCornerTablesAt caps primitives corners (payments.sampleStage floor)

/-- The prepared table is the original cap corner table at the shared paid stage. -/
public theorem prepareCornerTables_eq (payments : PrimitiveRowPayments primitives corners target)
    (floor : Nat) : payments.prepareCornerTables floor =
      preparePrimitiveCornerTablesAt caps primitives corners (payments.sampleStage floor) := (rfl)

set_option cleanup.letToHave false in
/-- The paid row mismatch bound holds on the original ordered increments of the prepared corner table. -/
public theorem prepare_row_mismatch_lt (payments : PrimitiveRowPayments primitives corners target)
    (floor : Nat) (row : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry.collar.count) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let contact := PreparedCapAt.rowContact geometry cap index
    contact.mismatch (fun face => (payments.prepareCornerTables floor).get row face) < target := by
  intro hole geometry cap contact
  let sample := payments.sampleStage floor
  have left := PrimitiveCornerTables.prepare_increment_at caps primitives corners sample row contact.left
  have right := PrimitiveCornerTables.prepare_increment_at caps primitives corners sample row contact.right
  have sum := congrArg₂ (fun left right : Canonical => left + right) left right
  have paid := payments.native_mismatch_lt floor hole index
  exact (congrArg normSq sum).trans_lt paid

end PrimitiveRowPayments
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
