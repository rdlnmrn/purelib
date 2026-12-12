module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel
import Purelib.Roots.Power.MeshCoords.InverseModel.Leaf
import Purelib.Geometry.Rational.Box.Gaussian.Corners

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Whole native leaf coverage of the retained ordinary inverse models -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerLeft_inside upperRight upperRight_inside)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

variable {cells : faces.CellMeshes edges} {depth : Nat} {refined : Refinement cells depth}
  {coordinates : Coordinates refined} {sources : InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat}

set_option cleanup.letToHave false in
/-- The retained ordinary model contains every point of its original native leaf.

The retained source radius and mesh-depth readbacks give the full
closed-leaf inclusion for this exact cached row and sheet.
-/
public theorem LeafModels.wholeLeaf_contains (models : LeafModels coordinates sources current start)
    (ordered : sources.depth ≤ depth) (cell : Fin faces.regulars.length)
    (row : Fin (coordinates.get cell).count) (sheet : Fin degree.value) (point : Canonical)
    (inside : ((coordinates.get cell).leaf (refined.mesh cell) row).1.val.Contains point) :
    (((models.get cell).get row).get sheet).2.val.aligned.domain.2.val.Contains point := by
  let saved := sources.get cell
  let original := cells.get cell
  let model := ((models.get cell).get row).get sheet
  let paid := saved.2.2
  let fineBudget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor depth
  have budgetRead : fineBudget = saved.1.val.withDepthFloor depth :=
    congrArg (fun value => value.withDepthFloor depth) saved.1.property.symm
  have later : paid.selection.stage ≤ depth := (sources.selection_le_depth cell).trans ordered
  have radius := model.2.property.trans_eq model.2.val.radius_eq
  exact Mesh.Coordinates.QueryAt.whole_leaf_inside paid model.2.val radius budgetRead later point inside

/-- The original bounded leaf rectangle refines the aligned box of its exact retained model. -/
public theorem LeafModels.wholeLeaf_refines (models : LeafModels coordinates sources current start)
    (ordered : sources.depth ≤ depth) (cell : Fin faces.regulars.length)
    (row : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    ((coordinates.get cell).leaf (refined.mesh cell) row).1.val.Refines
      (((models.get cell).get row).get sheet).2.val.aligned.domain.2.val := by
  let box := ((coordinates.get cell).leaf (refined.mesh cell) row).1.val
  have first := models.wholeLeaf_contains ordered cell row sheet (lowerLeft box) (lowerLeft_inside box)
  have last := models.wholeLeaf_contains ordered cell row sheet (upperRight box) (upperRight_inside box)
  exact ⟨first.1, last.2.1, first.2.2.1, last.2.2.2⟩

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
