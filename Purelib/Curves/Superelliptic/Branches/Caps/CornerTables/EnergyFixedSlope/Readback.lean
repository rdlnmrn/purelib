module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial

/-! # Signed energy readback of the original fixed-slope cap corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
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
/-- The signed energy of one retained fixed-slope face reads its one shared primitive.

The stationary corner coordinates, cached polynomial and common zero
value all come from the same original hole of the supplied table.
-/
public theorem FixedSlopeTables.corner_energy_eq_polynomial {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length) (face : Fin (caps.get hole).triangles.length) :
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := tables.get hole
    let corners := entry.2.values.get face
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
      (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2)) =
        FaceQuery.CornerBank.polynomialCornerEnergy geometry cap (tables.1.get hole)
          entry.2.primitive.value sampleStage face := by
  intro geometry cap entry corners
  let polynomial := entry.2.primitive.value
  let center := entry.2.zeroValue.val
  exact FaceQuery.CornerBank.centeredCornerEnergy_eq geometry cap (tables.1.get hole) polynomial sampleStage
    face corners center fun corner =>
      (entry.2.value_eq face corner).trans (congrArg (fun parameter => polynomial.eval parameter - center)
        (entry.1.val.property face corner))

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
