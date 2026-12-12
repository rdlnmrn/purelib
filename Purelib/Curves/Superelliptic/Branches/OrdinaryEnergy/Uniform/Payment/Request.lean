module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # One paid uniform loss request on an original ordinary source cell -/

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
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Rat.Fraction.Order
open Purelib.Integration.Energy
open InverseModelDerivativeBounds (DerivativeBounds)
open Curve.RowPolynomials (BoundaryPrimitive)

set_option cleanup.letToHave false in
/-- The finite derivative bank of the unchanged initial models in one original ordinary cell. -/
@[expose] public def CellDerivativeBounds (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) : Type _ :=
  DependentVector fun leaf : Fin (coordinates.get cell).count =>
    DependentVector fun sheet : Fin degree.value =>
      let model := (((models.get cell).get leaf).get sheet).2.val
      DerivativeBounds (BoundaryPrimitive.alignedClearance model) model.aligned.model

namespace CellDerivativeBounds

set_option cleanup.letToHave false in
/-- Read the original coefficient ceiling of this leaf and sheet. -/
@[expose] public def valueCeiling
    (rows : curve.RowPolynomials coefficients) (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) (bounds : CellDerivativeBounds models cell)
    (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) : Rational :=
  let model := (((models.get cell).get leaf).get sheet).2.val
  BoundaryPrimitive.valueCeiling rows model.aligned.domain.2.val ((bounds.get leaf).get sheet).inverseUpper

set_option cleanup.letToHave false in
/-- Read the original derivative ceiling of this leaf and sheet. -/
@[expose] public def slopeCeiling
    (rows : curve.RowPolynomials coefficients) (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) (bounds : CellDerivativeBounds models cell)
    (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) : Rational :=
  let model := (((models.get cell).get leaf).get sheet).2.val
  let inverse := (bounds.get leaf).get sheet
  PowerSum.derivativeBound rows.val model.aligned.domain.2.val inverse.inverseUpper inverse.bound

end CellDerivativeBounds

set_option cleanup.letToHave false in
/-- The two nonnegative ceilings for every retained initial model in one ordinary cell. -/
@[expose] public def CellEnergyCeilings (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (cell : Fin faces.regulars.length)
    (bounds : CellDerivativeBounds models cell) : Type :=
  {limits : Rational × Rational // 0 ≤ limits.1 ∧ 0 ≤ limits.2 ∧ ∀ leaf sheet,
    CellDerivativeBounds.valueCeiling rows models cell bounds leaf sheet ≤ limits.1 ∧
      CellDerivativeBounds.slopeCeiling rows models cell bounds leaf sheet ≤ limits.2}

set_option cleanup.letToHave false in
/-- Keep the exact initial derivative data, its two complete mixed ceilings, and the original loss request. -/
@[expose] public def CellEnergyPayment (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (cell : Fin faces.regulars.length)
    (requested : Rational) (depthFloor : Nat) : Type _ :=
  (bounds : CellDerivativeBounds models cell) ×
  (ceiling : CellEnergyCeilings rows models cell bounds) ×
    Mesh.EnergyLossRequest (faces.regularAt cell).cell.box degree ceiling.val.1 ceiling.val.2 requested depthFloor

namespace CellEnergyPayment

variable {requested : Rational} {depthFloor : Nat} {cell : Fin faces.regulars.length}

set_option cleanup.letToHave false in
/-- Read the required spatial depth of the exact original cell request. -/
@[expose] public def depth (paid : CellEnergyPayment rows models cell requested depthFloor) : Nat :=
  paid.2.2.2.stage

end CellEnergyPayment
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
