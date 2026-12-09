module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
import Purelib.Tactic.Ring

/-! # Exact cancellation of reversed fixed-slope cap contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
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

/-- Reversing the two endpoint values cancels the signed increments. -/
private theorem reversedIncrements_zero (first last : Canonical) :
    (last - first) + (first - last) = 0 := by
  ring1

set_option cleanup.letToHave false in
/-- A contact with exact reversed parameters has zero mismatch in the stored fixed-slope row.

All four values read the same held primitive and common center, at the
actual original stationary corners and their one observation stage.
-/
public theorem FixedSlopeTables.contact_mismatch_zero_of_reversed_parameters {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length)
    (contact : SourceContact (caps.get hole).indexed.faces) :
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let bank := tables.1.get hole
    let entry := tables.get hole
    let parameter := fun face corner =>
      FaceQuery.chartParameter geometry cap (FaceQuery.CornerBank.queries geometry cap bank face corner) sampleStage
    parameter contact.right.source contact.right.first = parameter contact.left.source contact.left.last →
    parameter contact.right.source contact.right.last = parameter contact.left.source contact.left.first →
    contact.mismatch (fun face => entry.2.values.get face) = 0 := by
  intro geometry cap bank entry parameter start finish
  let value (face : Fin cap.triangles.length) (corner : Fin 3) : Canonical := entry.2.values.get face corner
  let polynomial : CoefficientPolynomial := entry.2.primitive.value
  let center : Canonical := entry.2.zeroValue.val
  have read (face : Fin cap.triangles.length) (corner : Fin 3) :
      value face corner = polynomial.eval (parameter face corner) - center :=
    (entry.2.value_eq face corner).trans
      (congrArg (fun point => polynomial.eval point - center) (entry.1.val.property face corner))
  have firstRead : value contact.right.source contact.right.first = value contact.left.source contact.left.last :=
    (read contact.right.source contact.right.first).trans
      ((congrArg (fun point => polynomial.eval point - center) start).trans
        (read contact.left.source contact.left.last).symm)
  have lastRead : value contact.right.source contact.right.last = value contact.left.source contact.left.first :=
    (read contact.right.source contact.right.last).trans
      ((congrArg (fun point => polynomial.eval point - center) finish).trans
        (read contact.left.source contact.left.first).symm)
  have cancel :
      (value contact.left.source contact.left.last - value contact.left.source contact.left.first) +
      (value contact.right.source contact.right.last - value contact.right.source contact.right.first) = 0 := by
    rw [firstRead, lastRead]
    exact reversedIncrements_zero (value contact.left.source contact.left.first)
      (value contact.left.source contact.left.last)
  exact (congrArg normSq cancel).trans normSq_zero

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
