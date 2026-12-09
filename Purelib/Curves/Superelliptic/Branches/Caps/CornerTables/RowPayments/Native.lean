module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.PaidIncrement

/-! # Native cap row primitive estimates at the common observation stage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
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

set_option cleanup.letToHave false in
/-- The original signed row increments of every cap meet the common mismatch target.

The comparison comes from the same stored row payment. Its two selected
indices are below the common observation stage of the entire cap family.
-/
public theorem native_mismatch_lt (payments : PrimitiveRowPayments primitives corners target)
    (floor : Nat) (hole : Fin prepared.faces.holes.length)
    (index : Fin (saved.2.2.get hole).geometry.collar.count) :
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := (corners.get hole).queries geometry cap
    let contact := PreparedCapAt.rowContact geometry cap index
    contact.mismatch (FaceQuery.cornerValuesAt geometry cap (model := entry.model)
      entry.primitive queries (payments.sampleStage floor)) < target := by
  intro geometry cap entry queries contact
  let payment := payments.get hole
  let comparison := DependentVector.get payment.2 index
  have paid := payment.2.stage_pays floor index
  have later := payments.rowStage_le_sampleStage floor hole
  exact FaceQuery.row_increment_paid geometry cap (model := entry.model) entry.primitive queries index
    payment.1.val payment.1.property comparison (payments.sampleStage floor)
    (paid.1.trans later) (paid.2.trans later)

end PrimitiveRowPayments
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
