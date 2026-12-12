module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Payment.Request
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Preparation of a cell’s uniform loss request -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

variable {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}

open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Curve.RowPolynomials (BoundaryPrimitive)

namespace CellEnergyPayment

/-- Each entry is bounded by the nested maximum over the original finite rectangle. -/
private theorem le_maximum_nested {n m : Nat} (reading : Fin n → Fin m → Rational)
    (leaf : Fin n) (sheet : Fin m) :
    reading leaf sheet ≤ maximum (fun index => maximum (reading index)) :=
  (le_maximum (reading leaf) sheet).trans (le_maximum (fun index => maximum (reading index)) leaf)

set_option cleanup.letToHave false in
/-- Pay a cell's original loss request using the maximum of its same original model bounds. -/
public def build (rows : curve.RowPolynomials coefficients) (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) (requested : Rational) (positive : 0 < requested) (depthFloor : Nat) :
    CellEnergyPayment rows models cell requested depthFloor := by
  let bounds : CellDerivativeBounds models cell := DependentVector.ofFn fun leaf =>
    DependentVector.ofFn fun sheet =>
      BoundaryPrimitive.prepareDerivativeBounds (((models.get cell).get leaf).get sheet).2.val
  let value (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    CellDerivativeBounds.valueCeiling rows models cell bounds leaf sheet
  let slope (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :=
    CellDerivativeBounds.slopeCeiling rows models cell bounds leaf sheet
  let valueUpper := maximum fun leaf => maximum (value leaf)
  let slopeUpper := maximum fun leaf => maximum (slope leaf)
  have valueNonnegative : 0 ≤ valueUpper := maximum_nonnegative _
  have slopeNonnegative : 0 ≤ slopeUpper := maximum_nonnegative _
  let request := Mesh.EnergyLossRequest.build (faces.regularAt cell).cell.box degree valueUpper slopeUpper
    requested depthFloor valueNonnegative slopeNonnegative positive
  exact ⟨bounds, ⟨(valueUpper, slopeUpper), valueNonnegative, slopeNonnegative, fun leaf sheet =>
    ⟨le_maximum_nested value leaf sheet,
      le_maximum_nested slope leaf sheet⟩⟩, request⟩

end CellEnergyPayment
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
