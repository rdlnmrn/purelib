module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Roots.Power.MeshCoords.InverseModel.Payment
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! A common ordinary primitive stage paid by the original budget of every saved Model. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Power.Frame.Preparation.Region.Budget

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

/-- One actual reciprocal payment per original cell, leaf and sheet, with their common stage.

Every entry is the original refinement budget for the same saved Model.
The stage is the maximum of their refinement indices. The individual
observation floors remain in the retained entries.
-/
@[expose] def LeafRefinements (models : LeafModels coordinates sources current start)
    (tolerance : Fraction.Rational) : Type 3 :=
  (entries : DependentVector fun cell : Fin faces.regulars.length =>
    DependentVector fun row : Fin (coordinates.get cell).count =>
      DependentVector fun sheet : Fin degree.value =>
        Mesh.Coordinates.QueryAt.BoundaryPreparation.RefinementBudget
          (((models.get cell).get row).get sheet).2.val tolerance) ×
    {stage : Nat // stage = entries.maximum (fun _cell saved =>
      saved.maximum fun _row leaves => leaves.maximum fun _sheet paid => paid.refinement.stage)}

/-- Pay the original uniform reciprocal requests once per saved Model and retain their common maximum.

The structural maps use the actual stored cells, leaves and sheets. The
maximum reads the resulting indices. No Model, point query or primitive
is rebuilt by the payment fold.
-/
def prepareLeafRefinements (models : LeafModels coordinates sources current start)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) : LeafRefinements models tolerance :=
  let entries := models.mapValues
    (fun _cell saved => saved.mapValues fun _row leaves => leaves.mapValues fun _sheet entry =>
      Mesh.Coordinates.QueryAt.BoundaryPreparation.prepareRefinementBudget entry.2.val tolerance positive)
  let stage := entries.maximum fun _cell saved =>
    saved.maximum fun _row leaves => leaves.maximum fun _sheet paid => paid.refinement.stage
  ⟨entries, stage, rfl⟩

namespace LeafRefinements

variable {models : LeafModels coordinates sources current start} {tolerance : Fraction.Rational}

/-- Read the saved maximum of all original Model-refinement requirements. -/
@[expose] def stage (paid : LeafRefinements models tolerance) : Nat := paid.2.val

/-- Read the original saved payment at the leaf and sheet of this bounded face position. -/
@[expose] def get (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :
    Mesh.Coordinates.QueryAt.BoundaryPreparation.RefinementBudget
      (((models.get cell).get position.1).get position.2.1).2.val tolerance :=
  ((paid.1.get cell).get position.1).get position.2.1

/-- The common stage pays the original saved refinement requirement at this leaf and sheet. -/
theorem get_le_stage (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :
    (paid.get cell position).refinement.stage ≤ paid.stage :=
  (DependentVector.get_le_maximum (fun _sheet receipt => receipt.refinement.stage)
    ((paid.1.get cell).get position.1) position.2.1).trans
    ((DependentVector.get_le_maximum (fun _row leaves =>
      leaves.maximum fun _sheet receipt => receipt.refinement.stage) (paid.1.get cell) position.1).trans
      ((DependentVector.get_le_maximum (fun _cell saved =>
        saved.maximum fun _row leaves => leaves.maximum fun _sheet receipt => receipt.refinement.stage)
        paid.1 cell).trans_eq paid.2.property.symm))

/-- The saved primitive's Model at the common stage meets the same original reciprocal tolerance.

The query is on the actual retained leaf and sheet and may use either
triangle half. Its own observation uses the saved independent clock floor.
The primitive's refinement equality transports the original paid estimate.
-/
theorem inverse_error_le (paid : LeafRefinements models tolerance) {rows : curve.RowPolynomials coefficients}
    (primitives : LeafPrimitives rows models paid.stage) (cell : Fin faces.regulars.length)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Mesh.Coordinates.QueryAt _ _ (coordinates.get cell) position outer inner outerUnit innerUnit)
    (inside : (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val.Contains
      (query.input.sample 0)) (clock : Nat) (later : (paid.get cell position).clock.stage ≤ clock) :
    normSq ((((primitives.get cell).get position.1).get position.2.1).model.value.eval (query.input.sample 0) -
      (query.geometric.sample clock)⁻¹) ≤ tolerance :=
  let saved := (((models.get cell).get position.1).get position.2.1).2.val
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  have bound := (paid.get cell position).inverse_error_le_of_ge query inside clock later paid.stage
    (paid.get_le_stage cell position)
  (congrArg (fun value : InverseRootPolynomial.Model curve.polynomial saved.aligned.domain.2.val degree =>
    normSq (value.value.eval (query.input.sample 0) - (query.geometric.sample clock)⁻¹))
    mixed.1.property).trans_le bound

end LeafRefinements

/-- Retain the common ordinary Model payments and materialize one primitive per Model at their saved stage. -/
def preparePaidLeafPrimitives (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (tolerance : Fraction.Rational)
    (positive : 0 < tolerance) : (paid : LeafRefinements models tolerance) × LeafPrimitives rows models paid.stage :=
  let paid := prepareLeafRefinements models tolerance positive
  ⟨paid, prepareLeafPrimitives rows models paid.stage⟩

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
