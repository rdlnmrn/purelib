module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Signed row contact payment with a saved fixed-slope primitive -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseLipschitzBound denseLipschitzBound_pos normSq_eval_sub_eval_le_denseLipschitzBound)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Collar.SeparatedBalancedPreparation (FaceQuery PreparedCapAt)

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

/-- The common center cancels from a signed row whose two inner values agree. -/
private theorem centeredRowIncrement_eq (inner outerFirst outerLast center : Canonical) :
    ((outerFirst - center) - (inner - center)) + ((inner - center) - (outerLast - center)) =
      outerFirst - outerLast := by
  ring1

set_option cleanup.letToHave false in
/-- The original outer comparison pays its fixed-slope row at the same observation stage.

The two inner parameters coincide. The original outer readings use the
same saved polynomial, and their membership in its actual modeling box
pays the increment with the box's own Lipschitz bound.
-/
public theorem FixedSlopeTables.row_contact_mismatch_lt_of_outer_bound {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length)
    (index : Fin (saved.2.2.get hole).geometry.collar.count)
    (target : Fraction.Rational) :
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let contact := PreparedCapAt.rowContact geometry cap index
    let entry := tables.get hole
    let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap
    let first := entry.1.val.val.get contact.left.source contact.left.last
    let last := entry.1.val.val.get contact.right.source contact.right.first
    normSq (first - last) < target / denseLipschitzBound entry.2.primitive.value support.box →
    contact.mismatch (fun face => entry.2.values.get face) < target := by
  intro geometry cap contact entry support first last close
  let bank := tables.1.get hole
  let queries := FaceQuery.CornerBank.queries geometry cap bank
  let polynomial : CoefficientPolynomial := entry.2.primitive.value
  let slope := denseLipschitzBound polynomial support.box
  let center : Canonical := entry.2.zeroValue.val
  let value (face : Fin cap.triangles.length) (corner : Fin 3) := entry.2.values.get face corner
  let param (face : Fin cap.triangles.length) (corner : Fin 3) : Canonical :=
    entry.1.val.val.get face corner
  have parameter (face : Fin cap.triangles.length) (corner : Fin 3) :
      param face corner = FaceQuery.chartParameter geometry cap (queries face corner) sampleStage :=
    entry.1.val.property face corner
  have read (face : Fin cap.triangles.length) (corner : Fin 3) :
      value face corner = polynomial.eval (param face corner) - center := entry.2.value_eq face corner
  let inner := param contact.left.source contact.left.first
  have sameInner : param contact.right.source contact.right.last = inner :=
    (parameter contact.right.source contact.right.last).trans
      ((FaceQuery.row_inner_corners geometry cap queries index sampleStage).symm.trans
        (parameter contact.left.source contact.left.first).symm)
  have bound : normSq (polynomial.eval first - polynomial.eval last) ≤ slope * normSq (first - last) :=
    normSq_eval_sub_eval_le_denseLipschitzBound polynomial
      (entry.1.property contact.left.source contact.left.last)
      (entry.1.property contact.right.source contact.right.first)
  have strict : slope * normSq (first - last) < target :=
    (Fraction.Field.mul_comm slope _).trans_lt
      ((Fraction.Order.Field.lt_div_iff_pos (denseLipschitzBound_pos polynomial support.box)).mp close)
  have increment : contact.left.increment (fun face => entry.2.values.get face) +
      contact.right.increment (fun face => entry.2.values.get face) =
        polynomial.eval first - polynomial.eval last := by
    change (value contact.left.source contact.left.last - value contact.left.source contact.left.first) +
      (value contact.right.source contact.right.last - value contact.right.source contact.right.first) = _
    rw [read contact.left.source contact.left.last, read contact.left.source contact.left.first,
      read contact.right.source contact.right.last, read contact.right.source contact.right.first, sameInner]
    exact centeredRowIncrement_eq (polynomial.eval inner) (polynomial.eval first) (polynomial.eval last) center
  exact (congrArg normSq increment).trans_lt (bound.trans_lt strict)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
