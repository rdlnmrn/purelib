module

import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel.Coverage
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.AffineDensity
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Support
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.SupportMargin

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Spatial coefficient payment for a retained ordinary footprint -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerLeft_inside)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_mul)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle (DescendantPayment)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetBox targetBox_refines targetBox_diagonalSq positive_support)

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

/-- The original selected mesh's pointwise spatial margin over the stored clipping index. -/
@[expose] public def LeafModels.FootprintSpatialReady : Prop :=
  ∀ {coarseDepth chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
    {fine : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
    {coarseCoordinates : Coordinates coarse}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {coarseCurrent coarseStart coarseStage extra : Nat}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {localBox : Box} {center reading : Canonical} {radius epsilon lower bound : Rational}
    (oldModels : LeafModels coarseCoordinates sources coarseCurrent coarseStart)
    (_coarseOrdered : sources.depth ≤ coarseDepth) (selected : Fin faces.regulars.length)
    (coarseRow : Fin (coarseCoordinates.get selected).count) (sheet : Fin degree.value)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra),
    let first := ((oldModels.get selected).get coarseRow).get sheet
    let parent := Fin.cast (coarseCoordinates.get selected).count_eq coarseRow
    let leaf := ((coarse.mesh selected).leaves[parent.val]'parent.isLt).1.val
    ∀ (oldMixed : rows.BoundaryPrimitive first.2.val coarseStage)
      (saved : LeafTriangle oldMixed.primitive localBox center radius epsilon reading)
      (request : DescendantPayment oldMixed.polynomial first.2.val.aligned.domain.2.val leaf reading epsilon bound)
      (_spaceReady : request.depth ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth ≤ ((cells.get selected).budget.withDepthFloor
        (cells.get selected).comparison.floor |>.withDepthFloor chosenDepth).depth)
      (footprint : saved.2.DescendantFootprint (coarse.mesh selected) (fine.mesh selected) extra depthRead parent)
      (column : Fin footprint.1.val.length) (_clipPositive : 0 < footprint.weight column)
      (radiusPositive : 0 < radius) (_epsilonPositive : 0 < epsilon)
      (_boxRead : localBox = Box.Square.Centered.Affine.centeredSquare center radius radiusPositive.le)
      (_readingPositive : 0 < normSq reading) (_readingLower : lower ≤ normSq reading)
      (_energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4),
      normSq (oldMixed.polynomial.eval center -
        oldMixed.polynomial.eval (lowerLeft (targetBox footprint column))) ≤ normSq reading / 64

set_option cleanup.letToHave false in
/-- The original coarse coefficient reaches each positive clip with its pre-mesh spatial margin. -/
public theorem LeafModels.footprint_spatial_ready : LeafModels.FootprintSpatialReady := by
  intro coarseDepth chosenDepth degree DegreeShape curve neighborhoods higher bank faces frames edges cells coarse fine
    coarseCoordinates savedPolynomial constants ceiling sources coarseCurrent coarseStart coarseStage extra
    coefficients rows localBox center reading radius epsilon lower bound oldModels coarseOrdered selected coarseRow
    sheet depthRead
    first parent leaf oldMixed saved request spaceReady footprint column clipPositive
    radiusPositive epsilonPositive boxRead readingPositive readingLower energyPaid
  let whole := first.2.val.aligned.domain.2.val
  have ownerRead : ((coarseCoordinates.get selected).leaf (coarse.mesh selected) coarseRow).1.val = leaf := rfl
  have wholeLeaf : leaf.Refines whole :=
    (congrArg (fun domain : Box => domain.Refines whole) ownerRead).mp
      (oldModels.wholeLeaf_refines coarseOrdered selected coarseRow sheet)
  have ready : request.1.stage ≤ extra := request.ready depthRead spaceReady
  let target := targetBox footprint column
  let anchor := lowerLeft target
  let slope := denseLipschitzBound oldMixed.polynomial whole
  obtain ⟨support, supportInside, distance⟩ := positive_support footprint column clipPositive
  have targetFits : target.Refines whole := (targetBox_refines footprint column).trans wholeLeaf
  have targetDistance : normSq (support - anchor) ≤ target.diagonalSq :=
    Box.normSq_sub_le_diagonalSq supportInside (lowerLeft_inside target)
  have diagonalRead : target.diagonalSq = quarterRadius leaf.diagonalSq extra :=
    targetBox_diagonalSq footprint column
  have chargeRead : slope * target.diagonalSq = quarterRadius (slope * leaf.diagonalSq) extra :=
    (congrArg (fun value => slope * value) diagonalRead).trans
      ((Rat.Fraction.Field.mul_comm _ _).trans
        ((quarterRadius_mul leaf.diagonalSq slope extra).trans
          (congrArg (fun scale => quarterRadius scale extra) (Rat.Fraction.Field.mul_comm _ _))))
  have charge : slope * normSq (support - anchor) ≤ normSq reading / 384 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct targetDistance (denseLipschitzBound_pos _ _).le).trans
      (chargeRead.trans_le (request.1.later_accurate ready).le)
  let localPrimitive : Dense.Gaussian.Primitive.Certificate.DensePrimitive oldMixed.polynomial localBox :=
    saved.1.val
  let triangle : Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle
      localPrimitive center radius epsilon reading := saved.2
  have charged : normSq (oldMixed.polynomial.eval center - oldMixed.polynomial.eval anchor) ≤ normSq reading / 64 :=
    Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.coefficient_gap_of_support
      (polynomial := oldMixed.polynomial) (box := localBox) (whole := whole) (primitive := localPrimitive)
      (center := center) (support := support) (anchor := anchor) (reading := reading)
      (radius := radius) (epsilon := epsilon) (lower := lower)
      triangle radiusPositive epsilonPositive boxRead (targetFits.contains supportInside)
      (targetFits.contains (lowerLeft_inside target)) distance readingPositive readingLower energyPaid charge
  exact charged

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
