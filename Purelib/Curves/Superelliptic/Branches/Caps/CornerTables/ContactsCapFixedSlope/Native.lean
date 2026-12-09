module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Rows
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Contacts
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Reversal
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InsideRow
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInnerContact.Decoded

/-! # Native cap contact bounds for the fixed-slope corner table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Collar.SeparatedBalancedPreparation (FaceQuery PreparedCapAt)

attribute [local irreducible]
  Collar.SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.rowContact
  PreparedCapAt.innerBoundaryContact
  PreparedCapAt.fanContact
  PreparedCapAt.diagonalContact
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  Caps.get
  FixedSlopeFrame.get
  FixedSlopeTables.get
  denseLipschitzBound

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
/-- The original two outer chart samples of each row pay the held primitive's tolerance.

The exact sample stage and the stationary corner owners are those of the
supplied fixed-slope table. The allowance uses its saved polynomial on
its own modeling box.
-/
@[expose] public def FixedSlopeTables.OuterRowsPaid {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length) (target : Fraction.Rational) : Prop :=
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let bank := tables.1.get hole
  let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap
  let slope := denseLipschitzBound (tables.get hole).2.primitive.value support.box
  let parameter (face : Fin cap.triangles.length) (corner : Fin 3) :=
    FaceQuery.chartParameter geometry cap (FaceQuery.CornerBank.queries geometry cap bank face corner) sampleStage
  ∀ index : Fin geometry.collar.count,
    let contact := PreparedCapAt.rowContact geometry cap index
    normSq (parameter contact.left.source contact.left.last -
      parameter contact.right.source contact.right.first) < target / slope

set_option cleanup.letToHave false in
/-- Every actual native cap contact meets the saved fixed-slope table's common-stage target.

The original annular decoder reads the paid row or its cancelling
counterpart. Two filling sides use their original reversed parameters.
All cases read the same saved primitive and ordered corner values.
-/
public theorem FixedSlopeTables.native_contact_mismatch_lt {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length) {target : Fraction.Rational} (positive : 0 < target)
    (outer : tables.OuterRowsPaid hole target)
    (actual : SourceContact (caps.get hole).indexed.faces)
    (leftOrder : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first)
    (rightOrder : actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first) :
    actual.mismatch (fun face => (tables.get hole).2.values.get face) < target := by
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let bank := tables.1.get hole
  let entry := tables.get hole
  let values (face : Fin cap.triangles.length) : PrimitiveValues 3 := entry.2.values.get face
  let boundary := caps.boundaries.get hole
  exact FaceQuery.CornerBank.contact_mismatch_lt_of_values geometry cap values boundary
    actual leftOrder rightOrder target positive
    (fun index =>
      let contact := PreparedCapAt.rowContact geometry cap index
      tables.row_contact_mismatch_lt_of_outer_bound hole index target
        ((congrArg₂ (fun a b : Canonical => normSq (a - b))
          (entry.1.val.property contact.left.source contact.left.last)
          (entry.1.val.property contact.right.source contact.right.first)).trans_lt (outer index)))
    ⟨by
        intro _index ordinal owner
        have reverse := FaceQuery.CornerBank.innerBoundary_samples_reverse geometry cap bank ordinal owner sampleStage
        exact tables.contact_mismatch_zero_of_reversed_parameters hole
          (PreparedCapAt.innerBoundaryContact geometry cap ordinal owner) reverse.1 reverse.2,
      fun index fan =>
        have reverse := FaceQuery.CornerBank.fanContact_samples_reverse geometry cap bank index fan sampleStage
        tables.contact_mismatch_zero_of_reversed_parameters hole
          (PreparedCapAt.fanContact geometry cap index fan) reverse.1 reverse.2,
      fun index =>
        have reverse := FaceQuery.CornerBank.diagonalContact_samples_reverse geometry cap bank index sampleStage
        tables.contact_mismatch_zero_of_reversed_parameters hole
          (PreparedCapAt.diagonalContact geometry cap index) reverse.1 reverse.2⟩
    (fun leftFace rightFace first last =>
      have reverse := FaceQuery.CornerBank.innerContact_samples_reverse_of_decode geometry cap bank boundary actual
        leftFace rightFace first last sampleStage
      tables.contact_mismatch_zero_of_reversed_parameters hole actual reverse.1 reverse.2)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
