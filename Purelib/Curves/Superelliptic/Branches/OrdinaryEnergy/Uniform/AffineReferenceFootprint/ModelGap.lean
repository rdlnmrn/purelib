module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.LeafDescendantPayment.Bounds
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel.Coverage
import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel.SourceComparison
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Query
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Comparison

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Compare both retained ordinary models on the original footprint sheet -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle (DescendantPayment)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetRow targetMove targetPointQuery targetPointQuery_same_sheet)
open Mesh.Coordinates (FaceIndex)

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

/-- The paid coefficient gap at the original fine clipping anchor.

The coarse and fine banks keep their independent saved tolerances. Both
fit the local descendant request at the same original physical sheet.
-/
@[expose] public def PreparedFootprintModelGap : Prop :=
  ∀ {coarseDepth chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
    {fine : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
    {coarseCoordinates : Coordinates coarse} {fineCoordinates : Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {coarseCurrent coarseStart current start coarseStage extra : Nat}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {localBox : Box} {center reading : Canonical} {radius epsilon lower coarseTolerance fineTolerance : Rational}
    (coarseOrdered : sources.depth ≤ coarseDepth) (fineOrdered : sources.depth ≤ chosenDepth)
    (selected : Fin faces.regulars.length)
    (coarseRow : Fin (coarseCoordinates.get selected).count) (sheet : Fin degree.value)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra),
    let oldModels := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates sources
      coarseOrdered coarseCurrent coarseStart
    let newModels := prepareLeafModels degree cells chosenDepth fine fineCoordinates sources fineOrdered current start
    let first := ((oldModels.get selected).get coarseRow).get sheet
    let parent := Fin.cast (coarseCoordinates.get selected).count_eq coarseRow
    let leaf := ((coarseCoordinates.get selected).leaf (coarse.mesh selected) coarseRow).1.val
    ∀ (oldMixed : rows.BoundaryPrimitive first.2.val coarseStage)
      (oldBounds : rows.PrimitivePayment first.2.val.aligned.domain.2.val first.2.val.region.bound)
      (oldPaid : first.2.val.RefinementBudget coarseTolerance)
      (_oldRefined : oldPaid.refinement.stage ≤ coarseStage)
      (saved : LeafTriangle oldMixed.primitive localBox center radius epsilon reading)
      (request : DescendantPayment oldMixed.polynomial first.2.val.aligned.domain.2.val leaf reading epsilon
        oldBounds.2.2.val)
      (_oldAfforded : coarseTolerance ≤ request.2.val)
      (finePaid : LeafRefinements newModels fineTolerance)
      (_fineAfforded : fineTolerance ≤ request.2.val)
      (primitives : LeafPrimitives rows newModels finePaid.stage)
      (footprint : saved.2.DescendantFootprint (coarse.mesh selected) (fine.mesh selected) extra depthRead parent)
      (_epsilonPositive : 0 < epsilon)
      (_readingPositive : 0 < normSq reading) (_readingLower : lower ≤ normSq reading)
      (_energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4)
      (column : Fin footprint.1.val.length),
      let fineBank := fineCoordinates.get selected
      let child := targetRow footprint fineBank column
      let moved := (targetMove (coarseCoordinates.get selected) fineBank coarseRow footprint column).targetIndex sheet
      let point := lowerLeft (fineBank.leaf (fine.mesh selected) child).1.val
      normSq (oldMixed.polynomial.eval point -
        (((primitives.get selected).get child).get moved).polynomial.eval point) ≤ normSq reading / 64

set_option cleanup.letToHave false in
/-- The paid comparison bounds the two prepared models on the same original footprint sheet. -/
public theorem prepared_footprint_model_gap_le : PreparedFootprintModelGap := by
  intro coarseDepth chosenDepth degree DegreeShape curve neighborhoods higher bank faces frames edges cells coarse fine
    coarseCoordinates fineCoordinates savedPolynomial constants ceiling sources coarseCurrent coarseStart current start
    coarseStage extra coefficients rows localBox center reading radius epsilon lower coarseTolerance fineTolerance
    coarseOrdered fineOrdered selected coarseRow sheet depthRead
    oldModels newModels first parent leaf oldMixed oldBounds oldPaid oldRefined saved request
    oldAfforded finePaid fineAfforded primitives footprint epsilonPositive readingPositive readingLower
    energyPaid column
  let coarseBank := coarseCoordinates.get selected
  let fineBank := fineCoordinates.get selected
  let child := targetRow footprint fineBank column
  let move := targetMove coarseBank fineBank coarseRow footprint column
  let moved := move.targetIndex sheet
  let point := lowerLeft (fineBank.leaf (fine.mesh selected) child).1.val
  let last := ((newModels.get selected).get child).get moved
  let finePosition : FaceIndex fineBank := (child, moved, 0)
  let lastPaid := finePaid.get selected finePosition
  let lastMixed := ((primitives.get selected).get child).get moved
  let original := targetPointQuery coarseBank fineBank coarseRow sheet footprint column
  let firstQuery := original.query.val
  let lastQuery := last.1
  have firstRead : firstQuery.input.sample 0 = point := original.query.property
  have lastRead : lastQuery.input.sample 0 = point := lastQuery.input_at_anchor 0
  let equivalent := targetPointQuery_same_sheet footprint column original lastQuery lastRead
  have firstInside := oldModels.wholeLeaf_contains coarseOrdered selected coarseRow sheet
    (firstQuery.input.sample 0) (firstQuery.input_inside 0)
  have lastInside := newModels.wholeLeaf_contains fineOrdered selected child moved
    (lastQuery.input.sample 0) (lastQuery.input_inside 0)
  have sameClearance := (prepareLeafModels_source_agreement coarseCoordinates fineCoordinates sources
    coarseOrdered fineOrdered coarseCurrent coarseStart current start selected coarseRow child sheet moved).2
  let comparison := rows.prepareSeamCoefficientPayment first.2.val.aligned.domain.2.val first.2.val.region.bound
    last.2.val.region.bound oldPaid.lower lastPaid.lower request.2.val first.2.val.region.positive
    oldPaid.1.property.2 lastPaid.1.property.2 request.2.property.2
  have modelReady := request.model_ready oldBounds comparison sameClearance readingPositive epsilonPositive
    readingLower energyPaid
  let oldBudget := (cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
    |>.withDepthFloor coarseDepth
  let fineBudget := (cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
    |>.withDepthFloor chosenDepth
  let oldPosition : FaceIndex coarseBank := (coarseRow, sheet, 0)
  have bound : normSq (oldMixed.polynomial.eval (firstQuery.input.sample 0) -
      lastMixed.polynomial.eval (firstQuery.input.sample 0)) ≤ 12 * comparison.bound * request.2.val :=
    Curve.RowPolynomials.BoundaryPrimitive.coefficient_gap_at (degree := degree) (curve := curve) (rows := rows)
      (baseAmbient := bank.ambient) (cell := (faces.regularAt selected).cell)
      (clearance := (faces.regularAt selected).clearance)
      (firstBudget := oldBudget) (lastBudget := fineBudget)
      (firstMesh := coarse.mesh selected) (lastMesh := fine.mesh selected)
      (firstCoordinates := coarseBank) (lastCoordinates := fineBank)
      (firstPosition := oldPosition) (lastPosition := finePosition)
      (firstAnchor := first.1) (lastAnchor := last.1)
      (firstCurrent := coarseCurrent) (firstStart := coarseStart) (lastCurrent := current) (lastStart := start)
      (first := first.2.val) (last := last.2.val)
      (firstStage := coarseStage) (lastStage := finePaid.stage)
      (firstTolerance := coarseTolerance) (lastTolerance := fineTolerance) (tolerance := request.2.val)
      oldMixed lastMixed oldPaid lastPaid oldRefined (finePaid.get_le_stage selected finePosition)
      oldAfforded fineAfforded request.2.property.2 comparison firstQuery lastQuery
      (firstRead.trans lastRead.symm) equivalent firstInside lastInside
  change normSq (oldMixed.polynomial.eval point - lastMixed.polynomial.eval point) ≤ normSq reading / 64
  let gap (value : Canonical) : Rational :=
    normSq (oldMixed.polynomial.eval value - lastMixed.polynomial.eval value)
  let ceiling : Rational := normSq reading / 64
  let cost : Rational := 12 * comparison.bound * request.2.val
  have atRead : gap (firstQuery.input.sample 0) ≤ ceiling :=
    Basic.le_trans (gap (firstQuery.input.sample 0)) cost ceiling bound modelReady
  have final : gap point ≤ ceiling := Eq.mp (congrArg (fun x => gap x ≤ ceiling) firstRead) atRead
  exact final

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
