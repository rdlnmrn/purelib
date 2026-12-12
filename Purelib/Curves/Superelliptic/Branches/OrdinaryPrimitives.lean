module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Leaves
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! The original complete mixed primitives on the saved ordinary Models at a fixed refinement stage. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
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

/-- All ordinary cells' original whole-leaf primitive banks at the same refinement stage.

Each bounded cell retains the existing primitive family of its exact saved
leaf and sheet Models. The storage and indices are the original dependent
vectors over those cells, rows and sheets.
-/
@[expose] def LeafPrimitives (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (stage : Nat) : Type 3 :=
  DependentVector fun cell : Fin faces.regulars.length => rows.LeafPrimitives (models.get cell) stage

/-- Construct each complete reciprocal polynomial and primitive once at the supplied common stage.

Both the existing mixed rows and the completed Model bank are supplied as
values. The original per-cell producer consumes every saved Model at the
same given stage.
-/
def prepareLeafPrimitives (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (stage : Nat) : LeafPrimitives rows models stage :=
  models.mapValues (target := fun _cell saved => rows.LeafPrimitives saved stage) fun _cell saved =>
    rows.prepareLeafPrimitives saved stage

/-- Preparing leaf primitives maps the per-cell primitive builder over the saved model bank. -/
theorem prepareLeafPrimitives_eq (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (stage : Nat) :
    prepareLeafPrimitives rows models stage =
      models.mapValues (target := fun _cell saved => rows.LeafPrimitives saved stage) fun _cell saved =>
        rows.prepareLeafPrimitives saved stage := by
  rfl

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
