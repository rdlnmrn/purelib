module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFixedSlope.Boundary
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Boundary
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReservePaid.Rows
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Fin

/-! # Signed reserves for the original fixed-slope cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (neg_le_neg_direct)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Geometry.Rational (Box)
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
/-- The boundary-controlled loss of one original fixed-slope cap row.

The saved geometry, original support and the shared primitive polynomial
determine the charge on the supplied containing envelope.
-/
@[expose] public def FixedSlopeTables.boundaryLoss {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length) (envelope : Box) : Fraction.Rational :=
  let row := saved.2.2.get hole
  let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap
  let entry := tables.get hole
  FaceQuery.CornerBank.capBoundaryLoss row.geometry entry.2.primitive.value support.box envelope

set_option cleanup.letToHave false in
/-- The packed fixed-slope cap table pays every supplied original hole reserve.

The actual support and shared stage pay the boundary-controlled loss before
the packed row is read. The native face order and each signed summand are
preserved by the table's exact original face readback.
-/
public theorem FixedSlopeTables.rows_paid_of_boundary_loss {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth floor : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (annular : caps.AnnularSecantBanks floor) (later : annular.stage ≤ sampleStage)
    (envelope : Fin prepared.faces.holes.length → Box)
    (reserve : Fin prepared.faces.holes.length → Fraction.Rational)
    (radius : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius)
    (refines : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (frame.get branch).support.cap.box.Refines (envelope hole))
    (covered : ∀ hole, tables.boundaryLoss hole (envelope hole) ≤ reserve hole) :
    let loss (row : Fin caps.counts.count) := reserve (Fin.cast caps.counts.count_eq row)
    tables.primitiveTables.RowsPaid loss := by
  intro loss row
  let hole := Fin.cast caps.counts.count_eq row
  let native := (tables.get hole).2.values
  have capPaid := tables.cap_boundary_energy_lower annular later hole (envelope hole) (radius hole) (refines hole)
  have reserved : -loss row ≤ -tables.boundaryLoss hole (envelope hole) := neg_le_neg_direct (covered hole)
  have lower : -loss row ≤ sumFin (fun face => cornerEnergy (native.get face)) :=
    reserved.trans capPaid
  have read (face : Fin (rowTriangles fineRealized caps row).length) :
      cornerEnergy (tables.primitiveTables.get row face) = cornerEnergy (native.get face) :=
    congrArg cornerEnergy (tables.primitiveTables_get row face)
  exact lower.trans_eq (sumFin_congr read).symm

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
