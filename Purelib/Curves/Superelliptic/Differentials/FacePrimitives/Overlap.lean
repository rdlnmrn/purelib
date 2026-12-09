module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.Ring.Normalization
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Same-sheet comparison of complete mixed primitive polynomials

Two independently retained reciprocal models are compared through the same
saved original Y query. Both original row sums remain complete. One
uniform common-segment coefficient bound then controls the two original
primitive increments, independently of their constant terms.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
  {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}
  {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap} {start : Nat}

/-- The original saved-row multiplier and positive root floor bound the same-query mixed error.

The two finite clocks remain independent: the model index controls the
actual retained polynomial, while the stage belongs to the original Y
sample family. Both scalar factors are the supplied original payments.
-/
@[expose] def mixedErrorBound (retained : AlignedInversePreparation neighborhood start)
    (bounds : PrimitivePayment retained) (index stage : Nat) : Fraction.Rational :=
  (bounds.2.2.val / bounds.1.val) *
    (quarterRadius (retained.scalars.allowance / 4) index +
      64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound))

/-- The same original Y reading bounds its retained complete mixed polynomial by the paid scalar error. -/
theorem mixed_reading_error_le (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (index : Nat) (mixed : MixedPrimitive retained index)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0))
    (stage : Nat) (later : payment.2.stage ≤ stage) :
    normSq (mixed.polynomial.eval (query.input.sample 0) -
      sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
        ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      retained.mixedErrorBound bounds index stage := by
  have lower := retained.reading_lower payment bounds query stage later
  have numeratorNonnegative : 0 ≤ quarterRadius (retained.scalars.allowance / 4) index +
      64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound) :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (quarterRadius_nonneg (Field.div_nonneg_direct retained.scalars.allowance_positive.le (by decide)) _)
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct
            (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
            (Gaussian.Norm.Basic.normSq_nonneg _))
          (Field.div_nonneg_direct (quarterRadius_nonneg (by decide) _) clearance.positive.le)))
  have divided := Field.div_le_div_of_nonneg_left_direct numeratorNonnegative bounds.1.property.2 lower
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct divided bounds.2.2.property.2
  exact (retained.mixed_reading_error payment bounds index mixed query inside stage later).trans
    (bound.trans_eq (by
      let numerator := quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)
      change bounds.2.2.val * (numerator / bounds.1.val) = (bounds.2.2.val / bounds.1.val) * numerator
      exact (congrArg (fun scalar : Fraction.Rational => bounds.2.2.val * scalar)
        (Fraction.Field.div_eq_mul_inv_direct numerator bounds.1.val)).trans
        ((congrArg (fun scalar : Fraction.Rational => bounds.2.2.val * scalar)
          (Fraction.Field.mul_comm numerator (bounds.1.val)⁻¹)).trans
          ((Fraction.Field.mul_assoc bounds.2.2.val (bounds.1.val)⁻¹ numerator).symm.trans
            (congrArg (fun scalar : Fraction.Rational => scalar * numerator)
              (Fraction.Field.div_eq_mul_inv_direct bounds.2.2.val bounds.1.val).symm)))))

/-- Two independently retained models on the same original physical sheet have the paid full mixed-coefficient gap.

Both sides are compared with the identical original query and its same
actual Y observation. No equality between different sheet programs or
independent sampler observations is assumed. The original row sums and
all mixed polynomial terms remain unchanged.
-/
theorem mixed_coefficient_gap_le
    {rightCap : Fraction.Rational}
    {rightNeighborhood : Neighborhood prepared sourcePolynomial sampled value rightCap} {rightStart : Nat}
    (left : AlignedInversePreparation neighborhood start)
    (right : AlignedInversePreparation rightNeighborhood rightStart)
    (leftPayment : RefinementPayment left) (rightPayment : RefinementPayment right)
    (leftBounds : PrimitivePayment left) (rightBounds : PrimitivePayment right)
    (leftIndex rightIndex : Nat) (leftMixed : MixedPrimitive left leftIndex)
    (rightMixed : MixedPrimitive right rightIndex)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (leftInside : left.domain.2.val.Contains (query.input.sample 0))
    (rightInside : right.domain.2.val.Contains (query.input.sample 0))
    (stage : Nat) (leftLater : leftPayment.2.stage ≤ stage) (rightLater : rightPayment.2.stage ≤ stage) :
    normSq (leftMixed.polynomial.eval (query.input.sample 0) -
      rightMixed.polynomial.eval (query.input.sample 0)) ≤
      2 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage) := by
  have first := left.mixed_reading_error_le leftPayment leftBounds leftIndex leftMixed query leftInside stage leftLater
  have second := right.mixed_reading_error_le rightPayment rightBounds rightIndex rightMixed query rightInside stage
    rightLater
  have reversed : normSq ((sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
      ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) - rightMixed.polynomial.eval (query.input.sample 0)) ≤
      right.mixedErrorBound rightBounds rightIndex stage := by
    have identity : (sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
        ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) - rightMixed.polynomial.eval (query.input.sample 0) =
        -(rightMixed.polynomial.eval (query.input.sample 0) -
          sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
            ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) := by ring1
    rw [identity, Gaussian.Norm.Basic.normSq_neg]
    exact second
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first reversed) (by decide))

/-- One same-sheet query family controls the two actual mixed primitive increments on a common segment.

The family consists of original retained point queries, with only their
scalar affine input readback supplied. Both saved domains contain the
same endpoints. Their complete polynomial derivatives are compared using
the same query at each point, so finite segment comparison removes the
Taylor remainder without a square-root sign or termwise energy bound.
-/
theorem mixed_primitive_increment_gap_le
    {rightCap : Fraction.Rational}
    {rightNeighborhood : Neighborhood prepared sourcePolynomial sampled value rightCap} {rightStart : Nat}
    (left : AlignedInversePreparation neighborhood start)
    (right : AlignedInversePreparation rightNeighborhood rightStart)
    (leftPayment : RefinementPayment left) (rightPayment : RefinementPayment right)
    (leftBounds : PrimitivePayment left) (rightBounds : PrimitivePayment right)
    (leftIndex rightIndex : Nat) (leftMixed : MixedPrimitive left leftIndex)
    (rightMixed : MixedPrimitive right rightIndex) (origin finish : Canonical)
    (leftOrigin : left.domain.2.val.Contains origin) (leftFinish : left.domain.2.val.Contains finish)
    (rightOrigin : right.domain.2.val.Contains origin) (rightFinish : right.domain.2.val.Contains finish)
    (clocks : (parameter : Fraction.Rational) → (0 ≤ parameter ∧ parameter ≤ 1) →
      {outer : Fraction.Rational // 0 ≤ outer ∧ outer ≤ 1} ×
        {inner : Fraction.Rational // 0 ≤ inner ∧ inner ≤ 1})
    (queries : (parameter : Fraction.Rational) → (unit : 0 ≤ parameter ∧ parameter ≤ 1) →
      Coordinates.QueryAt budget mesh coordinates
        ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
        (clocks parameter unit).1.val (clocks parameter unit).2.val
        (clocks parameter unit).1.property (clocks parameter unit).2.property)
    (queryRead : ∀ parameter unit,
      (queries parameter unit).input.sample 0 = Affine.line origin (finish - origin) parameter)
    (stage : Nat) (leftLater : leftPayment.2.stage ≤ stage) (rightLater : rightPayment.2.stage ≤ stage)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq ((leftMixed.primitive.value.eval (Affine.line origin (finish - origin) first) -
        leftMixed.primitive.value.eval (Affine.line origin (finish - origin) last)) -
      (rightMixed.primitive.value.eval (Affine.line origin (finish - origin) first) -
        rightMixed.primitive.value.eval (Affine.line origin (finish - origin) last))) ≤
      4 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage) * normSq (finish - origin) * (first - last) ^ 2 := by
  have leftInside (parameter : Fraction.Rational) (unit : 0 ≤ parameter ∧ parameter ≤ 1) :
      left.domain.2.val.Contains (Affine.line origin (finish - origin) parameter) :=
    Box.contains_line leftOrigin leftFinish unit
  have rightInside (parameter : Fraction.Rational) (unit : 0 ≤ parameter ∧ parameter ≤ 1) :
      right.domain.2.val.Contains (Affine.line origin (finish - origin) parameter) :=
    Box.contains_line rightOrigin rightFinish unit
  have coefficientBound (parameter : Fraction.Rational) (unit : 0 ≤ parameter ∧ parameter ≤ 1) :
      normSq (leftMixed.polynomial.eval (Affine.line origin (finish - origin) parameter) -
        rightMixed.polynomial.eval (Affine.line origin (finish - origin) parameter)) ≤
      2 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage) := by
    let selected := queries parameter unit
    have read := queryRead parameter unit
    have firstInside : left.domain.2.val.Contains (selected.input.sample 0) :=
      Eq.mpr (congrArg left.domain.2.val.Contains read) (leftInside parameter unit)
    have lastInside : right.domain.2.val.Contains (selected.input.sample 0) :=
      Eq.mpr (congrArg right.domain.2.val.Contains read) (rightInside parameter unit)
    have original := left.mixed_coefficient_gap_le right leftPayment rightPayment leftBounds rightBounds
      leftIndex rightIndex leftMixed rightMixed selected firstInside lastInside stage leftLater rightLater
    exact (congrArg (fun point : Canonical =>
      normSq (leftMixed.polynomial.eval point - rightMixed.polynomial.eval point)) read).symm.trans_le original
  have bound := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    leftMixed.primitive rightMixed.primitive (1 : Canonical) origin (finish - origin)
    Gaussian.Norm.Basic.normSq_one (⟨0, 1, by decide⟩ : Interval.Bounds)
    leftInside rightInside
    (2 * (left.mixedErrorBound leftBounds leftIndex stage + right.mixedErrorBound rightBounds rightIndex stage))
    (fun parameter unit => by simpa only [_root_.one_mul] using coefficientBound parameter unit) firstUnit lastUnit
  have normalized : normSq ((leftMixed.primitive.value.eval (Affine.line origin (finish - origin) first) -
      leftMixed.primitive.value.eval (Affine.line origin (finish - origin) last)) -
      (rightMixed.primitive.value.eval (Affine.line origin (finish - origin) first) -
        rightMixed.primitive.value.eval (Affine.line origin (finish - origin) last))) ≤
      2 * (2 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage)) * normSq (finish - origin) * (first - last) ^ 2 := by
    simpa only [_root_.one_mul, Gaussian.Norm.Basic.normSq_eq_canonical] using bound
  exact normalized.trans_eq (by ring1)

/-- Evaluate the actual two primitive anchors once and retain their additive difference.

The returned scalar translates the same retained right primitive. No
model, polynomial, inverse coordinate or sample family is constructed.
-/
def prepareMixedOffset
    {rightCap : Fraction.Rational}
    {rightNeighborhood : Neighborhood prepared sourcePolynomial sampled value rightCap} {rightStart : Nat}
    {left : AlignedInversePreparation neighborhood start}
    {right : AlignedInversePreparation rightNeighborhood rightStart}
    {leftIndex rightIndex : Nat} (leftMixed : MixedPrimitive left leftIndex)
    (rightMixed : MixedPrimitive right rightIndex) (origin : Canonical) :
    {offset : Canonical // offset = leftMixed.primitive.value.eval origin - rightMixed.primitive.value.eval origin} :=
  let first := leftMixed.primitive.value.eval origin
  let last := rightMixed.primitive.value.eval origin
  ⟨first - last, rfl⟩

/-- The same retained additive anchor makes two mixed primitives agree exactly at their common origin. -/
theorem mixed_offset_at_origin
    {rightCap : Fraction.Rational}
    {rightNeighborhood : Neighborhood prepared sourcePolynomial sampled value rightCap} {rightStart : Nat}
    {left : AlignedInversePreparation neighborhood start}
    {right : AlignedInversePreparation rightNeighborhood rightStart}
    {leftIndex rightIndex : Nat} (leftMixed : MixedPrimitive left leftIndex)
    (rightMixed : MixedPrimitive right rightIndex) (origin : Canonical)
    (offset : {saved : Canonical // saved =
      leftMixed.primitive.value.eval origin - rightMixed.primitive.value.eval origin}) :
    offset.val + rightMixed.primitive.value.eval origin = leftMixed.primitive.value.eval origin := by
  exact (congrArg (fun scalar : Canonical => scalar + rightMixed.primitive.value.eval origin)
    offset.property).trans (_root_.sub_add_cancel _ _)

/-- The same retained anchor bounds primitive drift along the common original-sheet segment.

The scalar offset is an actual supplied cached value with its original
arithmetic readback. Only that anchor value changes; both complete mixed
polynomials, saved primitives, original Y query family and payments remain
unchanged. Non-tree defects and period boundary offsets are not set to zero.
-/
theorem mixed_primitive_offset_drift_le
    {rightCap : Fraction.Rational}
    {rightNeighborhood : Neighborhood prepared sourcePolynomial sampled value rightCap} {rightStart : Nat}
    (left : AlignedInversePreparation neighborhood start)
    (right : AlignedInversePreparation rightNeighborhood rightStart)
    (leftPayment : RefinementPayment left) (rightPayment : RefinementPayment right)
    (leftBounds : PrimitivePayment left) (rightBounds : PrimitivePayment right)
    (leftIndex rightIndex : Nat) (leftMixed : MixedPrimitive left leftIndex)
    (rightMixed : MixedPrimitive right rightIndex) (origin finish : Canonical)
    (leftOrigin : left.domain.2.val.Contains origin) (leftFinish : left.domain.2.val.Contains finish)
    (rightOrigin : right.domain.2.val.Contains origin) (rightFinish : right.domain.2.val.Contains finish)
    (clocks : (parameter : Fraction.Rational) → (0 ≤ parameter ∧ parameter ≤ 1) →
      {outer : Fraction.Rational // 0 ≤ outer ∧ outer ≤ 1} ×
        {inner : Fraction.Rational // 0 ≤ inner ∧ inner ≤ 1})
    (queries : (parameter : Fraction.Rational) → (unit : 0 ≤ parameter ∧ parameter ≤ 1) →
      Coordinates.QueryAt budget mesh coordinates
        ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
        (clocks parameter unit).1.val (clocks parameter unit).2.val
        (clocks parameter unit).1.property (clocks parameter unit).2.property)
    (queryRead : ∀ parameter unit,
      (queries parameter unit).input.sample 0 = Affine.line origin (finish - origin) parameter)
    (stage : Nat) (leftLater : leftPayment.2.stage ≤ stage) (rightLater : rightPayment.2.stage ≤ stage)
    (offset : {saved : Canonical // saved =
      leftMixed.primitive.value.eval origin - rightMixed.primitive.value.eval origin})
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    normSq (leftMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
      (offset.val + rightMixed.primitive.value.eval (Affine.line origin (finish - origin) time))) ≤
      4 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage) * normSq (finish - origin) * time ^ 2 := by
  have bound := left.mixed_primitive_increment_gap_le right leftPayment rightPayment leftBounds rightBounds
    leftIndex rightIndex leftMixed rightMixed origin finish leftOrigin leftFinish rightOrigin rightFinish
    clocks queries queryRead stage leftLater rightLater (first := time) (last := 0) unit (by decide)
  have normalized : normSq ((leftMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
        leftMixed.primitive.value.eval origin) -
      (rightMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
        rightMixed.primitive.value.eval origin)) ≤
      4 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage) * normSq (finish - origin) * time ^ 2 := by
    have anchorRead := congrArg (fun anchor : Canonical =>
      normSq ((leftMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
          leftMixed.primitive.value.eval anchor) -
        (rightMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
          rightMixed.primitive.value.eval anchor))) (Affine.line_zero origin (finish - origin))
    have clockRead := congrArg (fun parameter : Fraction.Rational =>
      4 * (left.mixedErrorBound leftBounds leftIndex stage +
        right.mixedErrorBound rightBounds rightIndex stage) * normSq (finish - origin) * parameter ^ 2)
      (Algebra.Ring.Normalization.sub_zero time)
    exact anchorRead.symm.trans_le (bound.trans_eq clockRead)
  have identity : leftMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
      (offset.val + rightMixed.primitive.value.eval (Affine.line origin (finish - origin) time)) =
      (leftMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
        leftMixed.primitive.value.eval origin) -
      (rightMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
        rightMixed.primitive.value.eval origin) := by
    have algebra (a b c d : Canonical) : a - ((b - d) + c) = (a - b) - (c - d) := by ring1
    exact (congrArg (fun scalar : Canonical =>
      leftMixed.primitive.value.eval (Affine.line origin (finish - origin) time) -
        (scalar + rightMixed.primitive.value.eval (Affine.line origin (finish - origin) time)))
      offset.property).trans (algebra _ _ _ _)
  exact (congrArg normSq identity).trans_le normalized

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
