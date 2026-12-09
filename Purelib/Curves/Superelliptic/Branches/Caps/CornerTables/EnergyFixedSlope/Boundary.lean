module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFixedSlope.Readback
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Observation
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Boundary
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support
import Purelib.Algebra.FiniteSum.Fin

/-! # Boundary-controlled signed energy of the original fixed-slope cap corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Integration.Energy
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
/-- The actual fixed-slope cap row loses at most its original boundary charge.

The annular secant requests pay the original stationary queries at the
retained observation stage. Every face uses the shared original polynomial
at its prepared depth, with the one stored common value subtracted.
-/
public theorem FixedSlopeTables.cap_boundary_energy_lower {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth floor : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (annular : caps.AnnularSecantBanks floor) (later : annular.stage ≤ sampleStage)
    (hole : Fin prepared.faces.holes.length) (envelope : Box) :
    let row := saved.2.2.get hole
    let cap := caps.get hole
    let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap
    let entry := tables.get hole
    row.overlaps.cap.radius * 2 ≤ support.radius →
    support.box.Refines envelope →
    -FaceQuery.CornerBank.capBoundaryLoss row.geometry entry.2.primitive.value support.box envelope ≤
      sumFin (fun face : Fin cap.triangles.length =>
        let corners := entry.2.values.get face
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
          (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))) := by
  intro row cap support entry radiusBound refines
  let bank := tables.1.get hole
  let localAnnular := annular.1.get hole
  let geometry := row.geometry
  let polynomial := entry.2.primitive.value
  have contains := row.overlaps.cap.strict_support_of_twice_radius_le support radiusBound
  have paidStage := (annular.cap_stage_le hole).trans later
  have paid := FaceQuery.CornerBank.cap_polynomial_energy_lower_of_boundary_edges
    geometry cap bank polynomial contains.1 contains.2 refines
    (fun row fan => (localAnnular.1.get row).1.get fan) sampleStage
    (fun row fan => (localAnnular.2.property.2 row fan).trans paidStage)
  exact paid.trans_eq (sumFin_congr (tables.corner_energy_eq_polynomial hole)).symm

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
