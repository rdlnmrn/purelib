module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Support
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.SupportMargin
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order

/-! # Source spatial refinement for an unchanged paid primitive triangle -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_mul)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerLeft_inside)
open Purelib.Polynomial
open Dense.Gaussian.Bounds.Box (denseLipschitzBound normSq_eval_sub_eval_le_denseLipschitzBound)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget (Mesh)

variable {polynomial : CoefficientPolynomial} {box whole : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree} {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {saved : PreparedTriangle primitive center radius epsilon reading} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra} {parent : Fin coarse.leaves.length}

/-- The minimum additional depth paid before the fine mesh is built.

The exact original coarse coefficient supplies its whole-domain spatial
bound. The searched allowance concerns only the original coarse native
box's dyadically shrinking diagonal.
-/
public def prepareSpatialPayment (polynomial : CoefficientPolynomial) (whole parent : Box)
    (reading : Canonical) (positive : 0 < normSq reading) :
    Selection (denseLipschitzBound polynomial whole * parent.diagonalSq) 0 (normSq reading / 384) :=
  Selection.build _ (Arithmetic.mul_nonneg_direct
    (Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos polynomial whole).le parent.diagonalSq_nonneg)
    0 _ (Field.div_pos_direct positive (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (384 : Nat))))

/-- Every positive stored clip pays the original coarse polynomial's spatial variation at the fine anchor.

The original positive triangle already pays the coefficient variation
to its clipped support via its stored Taylor remainders. Only the
support-to-anchor displacement depends on the prepared refinement depth.
-/
public theorem spatial_coefficient_gap_le (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) (positive : 0 < footprint.weight index)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (boxRead : box = Box.Square.Centered.Affine.centeredSquare center radius radiusPositive.le)
    (parentFits : (coarse.leaves[parent.val]'parent.isLt).1.val.Refines whole)
    (readingPositive : 0 < normSq reading) {lower : Rational} (readingLower : lower ≤ normSq reading)
    (ordinary : epsilon * (2 * normSq reading + 3) < lower / 4)
    (request : Selection
      (denseLipschitzBound polynomial whole * (coarse.leaves[parent.val]'parent.isLt).1.val.diagonalSq)
      0 (normSq reading / 384))
    (ready : request.stage ≤ extra) :
    normSq (polynomial.eval center - polynomial.eval (lowerLeft (targetBox footprint index))) ≤
      normSq reading / 64 := by
  let target := targetBox footprint index
  let anchor := lowerLeft target
  let slope := denseLipschitzBound polynomial whole
  let diagonal := (coarse.leaves[parent.val]'parent.isLt).1.val.diagonalSq
  obtain ⟨support, supportInside, distance⟩ := positive_support footprint index positive
  have targetFits := (targetBox_refines footprint index).trans parentFits
  have targetDistance := Box.normSq_sub_le_diagonalSq supportInside (lowerLeft_inside target)
  have slopeNonnegative := (Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos polynomial whole).le
  have targetCharge : slope * target.diagonalSq = quarterRadius (slope * diagonal) extra :=
    (congrArg (fun value => slope * value) (targetBox_diagonalSq footprint index)).trans
      ((Fraction.Field.mul_comm _ _).trans
        ((quarterRadius_mul diagonal slope extra).trans
          (congrArg (fun scale => quarterRadius scale extra) (Fraction.Field.mul_comm _ _))))
  have charge := (Arithmetic.mul_le_mul_of_nonneg_left_direct targetDistance slopeNonnegative).trans
    (targetCharge.trans_le (request.later_accurate ready).le)
  exact saved.coefficient_gap_of_support radiusPositive epsilonPositive boxRead (targetFits.contains supportInside)
    (targetFits.contains (lowerLeft_inside target)) distance readingPositive readingLower ordinary charge

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
