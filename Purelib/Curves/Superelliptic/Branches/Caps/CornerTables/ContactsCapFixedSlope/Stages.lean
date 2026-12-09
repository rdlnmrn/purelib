module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Native
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.Payments
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.OuterBudget

/-! # Observing the original fixed-slope cap row comparisons at one paid stage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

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
/-- One later observation stage pays both signed outer samples of every retained cap row.

The row-comparison bank uses the actual fixed-slope table's polynomial
slope and original query bank. The common stage covers each stored left
and right comparison index.
-/
public theorem FixedSlopeTables.outer_rows_paid_of_stage {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length)
    (firstStart lastStart floor : Nat) (target : Fraction.Rational) :
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let bank := tables.1.get hole
    let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap
    let slope := denseLipschitzBound (tables.get hole).2.primitive.value support.box
    let queries := FaceQuery.CornerBank.queries geometry cap bank
    ∀ payments : FaceQuery.RowOuterPayments geometry cap queries firstStart lastStart (target / slope),
    payments.stage floor ≤ sampleStage → tables.OuterRowsPaid hole target := by
  intro geometry cap bank support slope queries payments later index
  let comparison := DependentVector.get payments index
  have paid := payments.stage_pays floor index
  exact FaceQuery.row_outer_samples_paid geometry cap queries index comparison
    (paid.1.trans later) (paid.2.trans later)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
