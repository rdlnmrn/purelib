module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives

public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveIncrementArea
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Curves.Hyperelliptic.Integration.PreparedPairedModelAccuracy
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Integration.PreparedModelAccuracy
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Integration.Readings

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Fraction.Order

public section

/-! Models are selected before one shared numerical and root-safe mesh. -/
namespace Purelib.Curves.Hyperelliptic.Readings.PreparedPairedPrimitiveRequests

open Purelib
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Integration.Readings.PreparedPrimitiveRequests (movement)
open Purelib.Curves.Hyperelliptic.Integration.PreparedModelAccuracy (Coordinate)
open Purelib.Curves.Hyperelliptic.Integration.PreparedPairedModelAccuracy (PairedRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives.Request (PrimitiveComparison)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow)

open Purelib.Approximation.Rational in
/-- A scalar weight moves into the scale of the original quarter-radius sequence. -/
theorem quarter_weight (weight scale : Coordinate) (index : Nat) :
    weight * quarterRadius scale index = quarterRadius (weight * scale) index := by
  simp only [quarterRadius_eq_mul_pow, -eq_self, -iff_self]
  ring1

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- Quarter-radius values preserve the original ordering of their scales. -/
theorem quarter_scale {first second : Coordinate} (order : first ≤ second) (index : Nat) :
    quarterRadius first index ≤ quarterRadius second index := by
  simp only [quarterRadius_eq_mul_pow, -eq_self, -iff_self]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct order
    (Arithmetic.pow_nonneg_direct (by decide) index)

open Purelib.Approximation.Rational in
/-- One retained quarter-radius index paying two original scalar scales.

Both bounds use the same selected index and target, preserving separate first and second scale witnesses. -/
structure IndexBudget (first second target : Coordinate) where
  /-- The selected common index in the original quarter-radius sequences. -/ index : Nat
  /-- The first original scale meets the target at the retained index. -/ firstPaid : quarterRadius
    first index ≤ target
  /-- The second original scale meets the target at the same index. -/ secondPaid : quarterRadius second
    index ≤ target

constructive_injectivity IndexBudget

open Purelib.Approximation.Rational in
/-- Choose a shared index paying both original nonnegative scales.

The constructive search uses their sum from index zero; monotonicity transports its bound to each retained scale. -/
@[expose] def IndexBudget.build (first second target : Coordinate)
    (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) (positive : 0 < target) :
    IndexBudget first second target := by
  let index := firstQuarterBelow (first + second) 0 target
  have paid := (Geometric.Search.firstQuarterBelow_accurate (first + second)
    (add_nonneg firstNonnegative secondNonnegative) 0 target positive).le
  exact ⟨index, (quarter_scale (le_add_of_nonneg_right
    secondNonnegative) index).trans paid,
    (quarter_scale (le_add_of_nonneg_left firstNonnegative)
      index).trans paid⟩

variable {genus count : Nat} {curve : HyperellipticCurve genus} {source :
  Differential genus}

open Purelib.Curves.Hyperelliptic in
/-- A shared paired request with both original primitive error densities paid.

The same model index indexes separate first and recast second comparisons, while the original parent, upper accuracy and
target remain explicit. -/
structure PaidPrimitivePair (parent : CenteredEdge curve source) (other : Differential genus)
    (count : Nat) (upper target : Coordinate) where
  /-- The shared paired request retaining both original differentials and upper accuracy. -/
  shared : PairedRequest parent other upper
  /-- The common polynomial model index shared by both primitive comparisons. -/
  index : Nat
  /-- The primitive comparison for the first differential at the shared index. -/
  first : PrimitiveComparison shared.first count index
  /-- The primitive comparison for the recast second differential at the shared index. -/
  second : PrimitiveComparison shared.second count index
  /-- The first primitive error density meets the target. -/
  firstPaid : first.errorDensity ≤ target
  /-- The second primitive error density meets the target. -/
  secondPaid : second.errorDensity ≤ target

open Purelib.Approximation.Rational in
open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Prepare both original primitive rows with separate polynomial, spatial and numerical payments.

Shared polynomial and spatial indices pay one third of the target each; the positive accuracy cap pays the remaining
factor-40 term. The exact original patch and recast patch retain their selected models and common geometry. -/
@[expose] def PaidPrimitivePair.build (parent : CenteredEdge curve source) (other : Differential
  genus)
    (patch : PreparedPatch parent) (count : Nat)
    (finishInside : (patch.neighborhood count).box.Contains (parent.edge.point 1))
    (proper : parent.edge.left.parameter < parent.edge.request.endpoint.parameter)
    (upper target : Coordinate) (upperPositive : 0 < upper) (positive : 0 < target) :
    PaidPrimitivePair parent other count upper target := by
  let otherPatch := PreparedNewtonPairedPrimitives.NewtonBandBounds.recastPrimitivePatch patch other
  let firstNumerator := Bounds.Box.denseEvalNormBound (differentialNumerator source) (patch.neighborhood count).box
  let secondNumerator := Bounds.Box.denseEvalNormBound (differentialNumerator other) (otherPatch.neighborhood count).box
  have firstNumeratorNonnegative : 0 ≤ firstNumerator :=
    (Bounds.Box.denseHornerNormBounds_nonneg (differentialNumerator source) (patch.neighborhood count).box).1
  have secondNumeratorNonnegative : 0 ≤ secondNumerator :=
    (Bounds.Box.denseHornerNormBounds_nonneg (differentialNumerator other) (otherPatch.neighborhood count).box).1
  have thirdPositive : 0 < target / 3 := Field.div_pos_direct positive (by decide)
  let polynomial := IndexBudget.build
    (4 * firstNumerator * (patch.neighborhood count).inverseErrorScale)
    (4 * secondNumerator * (otherPatch.neighborhood count).inverseErrorScale) (target / 3)
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      firstNumeratorNonnegative) (patch.neighborhood count).inverseErrorScale_positive.le)
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      secondNumeratorNonnegative) (otherPatch.neighborhood count).inverseErrorScale_positive.le)
    thirdPositive
  let firstModel := PrimitiveModel.ofIndex (patch.neighborhood count) polynomial.index (differentialNumerator source)
  let secondModel := PrimitiveModel.ofIndex (otherPatch.neighborhood count) polynomial.index (differentialNumerator
    other)
  have firstTaylorNonnegative : 0 ≤ 2 * firstModel.primitive.remainderBound * movement parent :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      firstModel.primitive.remainderBound_nonnegative)
      (PreparedPrimitiveRequests.movement_nonnegative parent)
  have secondTaylorNonnegative : 0 ≤ 2 * secondModel.primitive.remainderBound * movement parent :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      secondModel.primitive.remainderBound_nonnegative)
      (PreparedPrimitiveRequests.movement_nonnegative parent)
  let spatial := IndexBudget.build (2 * firstModel.primitive.remainderBound * movement parent)
    (2 * secondModel.primitive.remainderBound * movement parent) (target / 3)
    firstTaylorNonnegative secondTaylorNonnegative thirdPositive
  let accuracy := min upper (Budget.Weighted.allowance (target / 3) 40)
  have fortyNonnegative : (0 : Coordinate) ≤ 40 := by decide +kernel
  have accuracyPositive : 0 < accuracy := Basic.lt_min upperPositive
    (Budget.Weighted.allowance_positive thirdPositive fortyNonnegative)
  let shared := PairedRequest.build parent other proper upper accuracy accuracyPositive
    (Basic.min_le_left _ _) spatial.index
  let first := PrimitiveComparison.ofModel shared.first count polynomial.index patch firstModel finishInside
  let second := PrimitiveComparison.ofModel shared.second count polynomial.index otherPatch secondModel finishInside
  have numerical : 40 * shared.accuracy ≤ target / 3 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _)
      fortyNonnegative).trans
      (Budget.Weighted.mul_allowance_le thirdPositive.le fortyNonnegative)
  have firstTaylor : 2 * firstModel.primitive.remainderBound * quarterRadius (movement parent)
    shared.first.block.depth ≤ target / 3 := by
    rw [quarter_weight]
    exact ((quarterRadius_antitone firstTaylorNonnegative shared.first_depth_ge).trans
      spatial.firstPaid)
  have secondTaylor : 2 * secondModel.primitive.remainderBound * quarterRadius (movement parent)
    shared.second.block.depth ≤ target / 3 := by
    rw [quarter_weight]
    exact ((quarterRadius_antitone secondTaylorNonnegative shared.second_depth_ge).trans
      spatial.secondPaid)
  have firstPolynomial : 4 * firstNumerator * quarterRadius (patch.neighborhood count).inverseErrorScale
    polynomial.index ≤ target / 3 := by
    rw [quarter_weight]
    exact polynomial.firstPaid
  have secondPolynomial : 4 * secondNumerator * quarterRadius (otherPatch.neighborhood
    count).inverseErrorScale polynomial.index ≤ target / 3 := by
    rw [quarter_weight]
    exact polynomial.secondPaid
  have thirds : target / 3 + (target / 3 + target / 3) = target := by
    calc
      _ = (target / 3) * 3 := by ring1
      _ = target := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  refine ⟨shared, polynomial.index, first, second, ?_, ?_⟩
  · exact (add_le_add firstTaylor (add_le_add firstPolynomial numerical)).trans_eq thirds
  · exact (add_le_add secondTaylor (add_le_add secondPolynomial numerical)).trans_eq thirds

end Purelib.Curves.Hyperelliptic.Readings.PreparedPairedPrimitiveRequests
