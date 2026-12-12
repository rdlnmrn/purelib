module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Remainder
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Leaves.Readback
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Read the original cached primitive at a native cell, leaf and physical sheet -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
  {coordinates : PuncturedFaces.CellMeshes.Refinement.Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

set_option cleanup.letToHave false in
/-- The constructed original cell table reads the prepared primitive of the same retained leaf Model. -/
public theorem prepareLeafPrimitives_get (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (index : Nat)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    ((((prepareLeafPrimitives rows models index).get cell).get row).get sheet) =
      rows.prepareBoundaryPrimitive (((models.get cell).get row).get sheet).2.val index := by
  rw [prepareLeafPrimitives_eq]
  erw [DependentVector.mapValues_get]
  exact rows.prepareLeafPrimitives_get (models.get cell) index row sheet

set_option cleanup.letToHave false in
/-- The same stored original coarse primitive satisfies the uniform local Horner ceiling. -/
public theorem prepareLeafPrimitives_remainderBound_le (rows : curve.RowPolynomials coefficients)
    (normalized : ∀ coordinate, normSq (coefficients coordinate) ≤ 2)
    (models : LeafModels coordinates sources current start) (index : Nat)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count) (sheet : Fin degree.value)
    (box : Box) :
    let mixed := (((prepareLeafPrimitives rows models index).get cell).get row).get sheet
    ((mixed.primitive.onBox box).remainderBound) ≤
      Curve.RowPolynomials.boundaryPrimitiveRemainderBound (((models.get cell).get row).get sheet).2.val index box := by
  let read (entry : rows.BoundaryPrimitive (((models.get cell).get row).get sheet).2.val index) :=
    (entry.primitive.onBox box).remainderBound
  have original := prepareLeafPrimitives_get rows models index cell row sheet
  exact (congrArg read original).trans_le
    (rows.prepareBoundaryPrimitive_remainderBound_le normalized (((models.get cell).get row).get sheet).2.val index box)

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
