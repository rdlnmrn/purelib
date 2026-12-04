module

public import Purelib.Curves.Hyperelliptic.Preparation.Path
public import Purelib.Polynomial.Dense.Bivariate.Resultant.Separation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
public import Purelib.Geometry.Rational.Box.Interior
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Geometry.Rational.Box.Point
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Reverse
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic
import Purelib.RootIsolation.Residual.Global.Bounds
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Uniform root bounds on an original regular affine interval

The endpoint hull bounds the inner parameter. The original lower fibre
coefficients and the uniform leading floor then bound every original
coefficient-computed root square. One larger square admits a shared
derivative-separation budget from the original resultant floor.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Hull (hull hull_contains_left hull_contains_right)
open Purelib.Geometry.Rational.Box.Point (pointBox pointBox_contains)
open Purelib.Geometry.Rational.Box.Interior (strictCoordinateGap)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Polynomial.Dense.Gaussian.Evaluation.Norm.Weighted (weightedNormSum)
open Purelib.RootIsolation.Residual.Global.Bounds

variable {family : Bivariate.Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds}

/-- The actual polynomial of the original family at the displayed affine parameter. -/
public abbrev polynomialAt (_data : Prepared family origin direction interval) (parameter : Rational) :
    CoefficientPolynomial :=
  Bivariate.Specialization.atInner (Affine.line origin direction parameter) family

/-- The coordinate hull of the original affine interval's endpoint evaluations. -/
private def parameterHull (origin direction : Canonical) (interval : Interval.Bounds) :
    Box :=
  hull (pointBox (Affine.line origin direction interval.lower))
    (pointBox (Affine.line origin direction interval.upper))

/-- Every contained scalar evaluates within the hull of its original affine endpoints. -/
private theorem parameterHull_contains {parameter : Rational} (inside : interval.Contains parameter) :
    (parameterHull origin direction interval).Contains (Affine.line origin direction parameter) := by
  let first := interval.lower
  let last := interval.upper
  let start := Affine.line origin direction first
  let finish := Affine.line origin direction last
  have between : min first last ≤ parameter ∧ parameter ≤ max first last :=
    ⟨(Fraction.Order.Basic.min_le_left _ _).trans inside.1,
      inside.2.trans (Fraction.Order.Basic.le_max_right _ _)⟩
  let time := Interval.ConvexCombination.segmentParameter first last parameter
  have timeInside : 0 ≤ time ∧ time ≤ 1 :=
    Interval.ConvexCombination.segmentParameter_bounds first last parameter between
  have interpolation : first + time * (last - first) = parameter :=
    Interval.ConvexCombination.segmentParameter_interpolates first last parameter between
  have retained : (parameterHull origin direction interval).Contains
      (Affine.line start (finish - start) time) :=
    Box.contains_line (hull_contains_left (pointBox_contains start))
      (hull_contains_right (pointBox_contains finish)) timeInside
  change (parameterHull origin direction interval).Contains
    (Affine.line (Affine.line origin direction first)
      (Affine.line origin direction last - Affine.line origin direction first) time) at retained
  rewrite [Affine.line_interpolate, interpolation] at retained
  exact retained

/-- Majorize the original lower coefficient quadrances using the same ascending powers of two. -/
private def weightedBound (parameterBox : Box) :
    List CoefficientPolynomial → Nat → Rational
  | [], _ => 0
  | coefficient :: remaining, exponent =>
      Gaussian.Bounds.Box.denseEvalNormBound coefficient parameterBox * (2 : Rational) ^ exponent +
        weightedBound parameterBox remaining (exponent + 1)

/-- Each original specialized weighted coefficient sum is bounded by its finite parameter-box majorant. -/
private theorem weighted_le {parameterBox : Box} {parameter : Canonical}
    (inside : parameterBox.Contains parameter) (coefficients : List CoefficientPolynomial)
    (exponent : Nat) :
    weightedNormSum (coefficients.map (fun coefficient => coefficient.eval parameter)) exponent ≤
      weightedBound parameterBox coefficients exponent := by
  induction coefficients generalizing exponent with
  | nil => exact le_rfl
  | cons coefficient remaining inductionHypothesis =>
    change Norm.Basic.normSq (coefficient.eval parameter) * (2 : Rational) ^ exponent +
        weightedNormSum (remaining.map (fun tail => tail.eval parameter)) (exponent + 1) ≤
      Gaussian.Bounds.Box.denseEvalNormBound coefficient parameterBox * (2 : Rational) ^ exponent +
        weightedBound parameterBox remaining (exponent + 1)
    exact Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound coefficient inside)
        (Arithmetic.pow_nonneg_direct (by decide +kernel) exponent))
      (inductionHypothesis (exponent + 1))

/-- The retained table length fixes the common majorant for the lower specialized fibre coefficients. -/
private def lowerWeightBound (family : Bivariate.Basic.DenseBivariate Canonical)
    (parameterBox : Box) : Rational :=
  ((family.coeffs.length - 1 : Nat) : Rational) * weightedBound parameterBox family.coeffs.tail.reverse 0

/-- A nonzero specialization head identifies the original normalized coefficient tail in the uniform bound. -/
private theorem lowerWeight_le {family : Bivariate.Basic.DenseBivariate Canonical}
    {parameterBox : Box} {parameter : Canonical}
    (inside : parameterBox.Contains parameter) (nonzero : (family.coeffs.headD 0).eval parameter ≠ 0) :
    denseLowerCoefficientWeight (Bivariate.Specialization.atInner parameter family) ≤
      lowerWeightBound family parameterBox ∧
    (Bivariate.Specialization.atInner parameter family).leadingCoeff = (family.coeffs.headD 0).eval parameter := by
  let fibre := Bivariate.Specialization.atInner parameter family
  have leading := Bivariate.Specialization.atInner_leading_of_head_ne_zero family parameter nonzero
  have lower : Gaussian.Coefficients.Tail.lowerCoefficients fibre =
      family.coeffs.tail.map (fun coefficient => coefficient.eval parameter) := by
    unfold Gaussian.Coefficients.Tail.lowerCoefficients
    rewrite [leading.normalized]
    change (family.coeffs.map (fun coefficient => coefficient.eval parameter)).tail = _
    cases family with
    | mk coefficients => cases coefficients <;> rfl
  refine ⟨?_, leading.coefficient_eq⟩
  change denseLowerCoefficientWeight fibre ≤
    ((family.coeffs.length - 1 : Nat) : Rational) * weightedBound parameterBox family.coeffs.tail.reverse 0
  rewrite [denseLowerCoefficientWeight, leading.degree_eq, lower, ← Purelib.Data.List.Reverse.map_reverse]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (weighted_le inside family.coeffs.tail.reverse 0)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))

/-- Bound the original coefficient-computed fibre square using the original uniform leading floor. -/
private theorem largeSquareRadius_le {family : Bivariate.Basic.DenseBivariate Canonical}
    {parameterBox : Box} {parameter : Canonical} {floor : Rational}
    (inside : parameterBox.Contains parameter) (nonzero : (family.coeffs.headD 0).eval parameter ≠ 0)
    (positive : 0 < floor) (lower : floor ≤ Norm.Basic.normSq ((family.coeffs.headD 0).eval parameter)) :
    denseLargeSquareRadius (Bivariate.Specialization.atInner parameter family) ≤
      max 1 (lowerWeightBound family parameterBox / floor + 1) := by
  let fibre := Bivariate.Specialization.atInner parameter family
  obtain ⟨weight, leading⟩ := lowerWeight_le inside nonzero
  have leadingFloor : floor ≤ Norm.Basic.normSq fibre.leadingCoeff := by
    change _ ≤ Norm.Basic.normSq (Bivariate.Specialization.atInner parameter family).leadingCoeff
    rw [leading]
    exact lower
  have weightPositive : 0 ≤ lowerWeightBound family parameterBox :=
    (denseLowerCoefficientWeight_nonneg fibre).trans weight
  have ratio : denseLowerCoefficientWeight fibre / Norm.Basic.normSq fibre.leadingCoeff ≤
      lowerWeightBound family parameterBox / floor :=
    Fraction.Order.Field.div_le_div_of_cross (positive.trans_le leadingFloor) positive
      (Arithmetic.mul_le_mul_direct weight leadingFloor positive.le weightPositive)
  exact Fraction.Order.Basic.max_le (Fraction.Order.Basic.le_max_left _ _)
    ((Arithmetic.add_le_add_direct ratio (le_rfl : (1 : Rational) ≤ 1)).trans (Fraction.Order.Basic.le_max_right _ _))

set_option genInjectivity false in
/-- Common parameter and padded fibre boxes with one derivative separation budget for an original affine interval.

Every original affine evaluation lies in the parameter hull. Every original
coefficient-computed fibre square lies strictly inside the retained fibre
box. The derivative-separation budget uses these exact boxes and the scalar
floor already stored in the interval preparation.
-/
public structure RootBounds (data : Prepared family origin direction interval) where
  /-- A box containing the entire original affine parameter interval. -/
  parameterBox : Box
  /-- A common larger box containing the original fibre root squares. -/
  fibreBox : Box
  /-- Whole-interval containment of the original affine parameter. -/
  parameterInside : ∀ {parameter : Rational}, interval.Contains parameter →
    parameterBox.Contains (Affine.line origin direction parameter)
  /-- The original coefficient-computed root square is strictly inside the common fibre box. -/
  fibreInside : ∀ {parameter : Rational}, interval.Contains parameter →
    (largeSquareBox (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family)).StrictInterior
      fibreBox
  /-- Every point in an original coefficient-computed root square has a unit gap in the padded box. -/
  fibreGap : ∀ {parameter : Rational} {anchor : Canonical}, interval.Contains parameter →
    (largeSquareBox (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family)).Contains
      anchor →
    1 ≤ strictCoordinateGap fibreBox anchor
  /-- One retained separation budget derived from the original resultant floor on these boxes. -/
  separation : Bivariate.Resultant.SeparationBudget family (family.coeffs.length - 1) parameterBox fibreBox
    data.resultant.lowerBound
  /-- A common positive residual threshold confining small original fibre samples to their root squares. -/
  outsideClearance : Rational
  /-- The shared outside residual threshold is strictly positive. -/
  outsideClearancePositive : 0 < outsideClearance
  /-- An actual specialized sample below the common residual threshold stays in its original root square. -/
  containsOfResidual : ∀ {parameter : Rational} {anchor : Canonical}, interval.Contains parameter →
    Norm.Basic.normSq ((Bivariate.Specialization.atInner (Affine.line origin direction parameter) family).eval
      anchor) < outsideClearance →
    (largeSquareBox (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family)).Contains anchor

constructive_injectivity RootBounds

/-- Read the exact normalized leading term of any original fibre on the regular interval. -/
public theorem Regular.specializationLeading {data : Prepared family origin direction interval}
    (certificate : data.Regular) {parameter : Rational} (inside : interval.Contains parameter) :
    Leading.LeadingTerm (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family)
      (family.coeffs.length - 1) ((family.coeffs.headD 0).eval (Affine.line origin direction parameter)) :=
  Bivariate.Specialization.atInner_leading_of_head_ne_zero family (Affine.line origin direction parameter)
    (data.leading.eval_nonzero certificate.leadingPositive inside)

/-- Compute the shared root enclosure and derivative-separation budget from the original affine floors.

The parameter box is the actual endpoint hull. The fibre square adds one to
the common Cauchy radius so the original coefficient-computed boxes have
strict interior placement. The same computed square is used for separation.
-/
public def Regular.prepareRootBounds {data : Prepared family origin direction interval}
    (certificate : data.Regular) (degreePositive : 0 < family.coeffs.length - 1) : data.RootBounds := by
  let parameterBox := parameterHull origin direction interval
  let radius := max 1 (lowerWeightBound family parameterBox / data.leading.lowerBound + 1)
  have radiusPositive : 0 < radius :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)
  have padded : radius < radius + 1 := by
    have increased := Arithmetic.add_lt_add_left_direct (show (0 : Rational) < 1 by decide +kernel) radius
    rwa [show radius + 0 = radius by ring1] at increased
  have fibrePositive : 0 < radius + 1 := radiusPositive.trans padded
  let fibreBox := Box.symmetric (radius + 1) fibrePositive.le
  have radiusBound {parameter : Rational} (inside : interval.Contains parameter) :
      denseLargeSquareRadius (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family) ≤
        radius :=
    largeSquareRadius_le (parameterHull_contains inside) (data.leading.eval_nonzero certificate.leadingPositive inside)
      certificate.leadingPositive (data.leading.lowerBound_le inside)
  let leadingCeiling := Gaussian.Bounds.Box.denseEvalNormBound (family.coeffs.headD 0) parameterBox
  have ceilingPositive : 0 < leadingCeiling := by
    have startInside : interval.Contains interval.lower := ⟨le_rfl, interval.valid⟩
    exact (certificate.leadingPositive.trans_le (data.leading.lowerBound_le startInside)).trans_le
      (Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound _ (parameterHull_contains startInside))
  let degree := family.coeffs.length - 1
  let clearance := uniformOutsideResidualFloor data.leading.lowerBound leadingCeiling radius degree
  let clearancePositive := uniformOutsideResidualFloor_pos certificate.leadingPositive ceilingPositive radiusPositive
    degree
  refine
    { parameterBox := parameterBox, fibreBox := fibreBox
      parameterInside := fun {_} inside => parameterHull_contains inside
      fibreInside := ?_, fibreGap := ?_, separation := ?_
      outsideClearance := clearance, outsideClearancePositive := clearancePositive
      containsOfResidual := ?_ }
  · intro parameter inside
    have strictlySmaller := (radiusBound inside).trans_lt padded
    have negated := Arithmetic.neg_lt_neg_direct strictlySmaller
    exact ⟨negated, strictlySmaller, negated, strictlySmaller⟩
  · intro parameter anchor inside anchorInside
    let exactRadius := denseLargeSquareRadius
      (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family)
    change -exactRadius ≤ anchor.re ∧ anchor.re ≤ exactRadius ∧
      -exactRadius ≤ anchor.im ∧ anchor.im ≤ exactRadius at anchorInside
    have radiusLe := radiusBound inside
    have lowerSide {coordinate : Rational} (bound : -exactRadius ≤ coordinate) :
        1 ≤ coordinate - -(radius + 1) := by
      have shifted := Arithmetic.sub_le_sub_right_direct
        ((Arithmetic.neg_le_neg_direct radiusLe).trans bound) (-(radius + 1))
      rwa [show -radius - -(radius + 1) = 1 by ring1] at shifted
    have upperSide {coordinate : Rational} (bound : coordinate ≤ exactRadius) :
        1 ≤ radius + 1 - coordinate := by
      have shifted := Arithmetic.sub_le_sub_left_direct (bound.trans radiusLe) (radius + 1)
      rwa [show radius + 1 - radius = 1 by ring1] at shifted
    change 1 ≤ min (anchor.re - -(radius + 1)) (min (radius + 1 - anchor.re)
      (min (anchor.im - -(radius + 1)) (radius + 1 - anchor.im)))
    exact Fraction.Order.Basic.le_min (lowerSide anchorInside.1) (Fraction.Order.Basic.le_min
      (upperSide anchorInside.2.1) (Fraction.Order.Basic.le_min (lowerSide anchorInside.2.2.1)
        (upperSide anchorInside.2.2.2)))
  · have shape : family.coeffs.length ≤ (family.coeffs.length - 1) + 1 := by omega0
    exact Bivariate.Resultant.prepareSeparation family (family.coeffs.length - 1) degreePositive shape
      parameterBox fibreBox data.resultant.lowerBound certificate.resultantPositive
  · intro parameter anchor inside small
    let fibre := Bivariate.Specialization.atInner (Affine.line origin direction parameter) family
    have leading := certificate.specializationLeading inside
    have fibreDegreePositive : 0 < fibre.natDegree := leading.degree_eq ▸ degreePositive
    have leadingFloor : data.leading.lowerBound ≤ Norm.Basic.normSq fibre.leadingCoeff := by
      change _ ≤ Norm.Basic.normSq (Bivariate.Specialization.atInner (Affine.line origin direction parameter)
        family).leadingCoeff
      rw [leading.coefficient_eq]
      exact data.leading.lowerBound_le inside
    have leadingUpper : Norm.Basic.normSq fibre.leadingCoeff ≤ leadingCeiling := by
      change Norm.Basic.normSq (Bivariate.Specialization.atInner (Affine.line origin direction parameter)
        family).leadingCoeff ≤ _
      rw [leading.coefficient_eq]
      exact Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound _ (parameterHull_contains inside)
    have threshold := uniformOutsideResidualFloor_le fibreDegreePositive certificate.leadingPositive
      leadingFloor leadingUpper (radiusBound inside)
    change uniformOutsideResidualFloor data.leading.lowerBound leadingCeiling radius
      (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family).natDegree ≤ _ at threshold
    rw [leading.degree_eq] at threshold
    by_cases contained : (largeSquareBox fibre).Contains anchor
    · exact contained
    · exact (not_lt_of_ge (threshold.trans
        (outsideResidualThreshold_le_of_degree_pos fibreDegreePositive anchor contained)) small).elim

/-- Read the original specialized derivative certificate using the stored shared separation budget. -/
public def RootBounds.atParameter {data : Prepared family origin direction interval}
    (bounds : data.RootBounds) {parameter : Rational} (inside : interval.Contains parameter) :
    Gaussian.Derivative.Separation.Basic.Certificate
      (Bivariate.Specialization.atInner (Affine.line origin direction parameter) family) bounds.fibreBox :=
  bounds.separation.atParameter (bounds.parameterInside inside) (data.resultant.lowerBound_le inside)

/-- Every readout of the retained derivative certificate uses the same cached margin. -/
public theorem RootBounds.atParameter_margin {data : Prepared family origin direction interval}
    (bounds : data.RootBounds) {parameter : Rational} (inside : interval.Contains parameter) :
    (bounds.atParameter inside).margin = bounds.separation.threshold :=
  (bounds.separation.atParameter_scales (bounds.parameterInside inside) (data.resultant.lowerBound_le inside)).2

/-- A small actual fibre residual pays every doubled coordinate margin for a radius with twice its value below one. -/
public theorem RootBounds.restartMargins {data : Prepared family origin direction interval}
    (bounds : data.RootBounds) {parameter radius : Rational} {anchor : Canonical}
    (inside : interval.Contains parameter)
    (small : Norm.Basic.normSq ((Bivariate.Specialization.atInner (Affine.line origin direction parameter) family).eval
      anchor) < bounds.outsideClearance) (radiusSmall : 2 * radius < 1) :
    bounds.fibreBox.xLower + 2 * radius < anchor.re ∧ anchor.re + 2 * radius < bounds.fibreBox.xUpper ∧
    bounds.fibreBox.yLower + 2 * radius < anchor.im ∧ anchor.im + 2 * radius < bounds.fibreBox.yUpper := by
  have gap := radiusSmall.trans_le (bounds.fibreGap inside (bounds.containsOfResidual inside small))
  let box := bounds.fibreBox
  change 2 * radius < min (anchor.re - box.xLower) (min (box.xUpper - anchor.re)
    (min (anchor.im - box.yLower) (box.yUpper - anchor.im))) at gap
  have left := gap.trans_le (Fraction.Order.Basic.min_le_left _ _)
  have remaining := gap.trans_le (Fraction.Order.Basic.min_le_right _ _)
  have right := remaining.trans_le (Fraction.Order.Basic.min_le_left _ _)
  have vertical := remaining.trans_le (Fraction.Order.Basic.min_le_right _ _)
  have bottom := vertical.trans_le (Fraction.Order.Basic.min_le_left _ _)
  have top := vertical.trans_le (Fraction.Order.Basic.min_le_right _ _)
  have addLeft {side coordinate : Rational} (paid : 2 * radius < coordinate - side) :
      side + 2 * radius < coordinate := by
    have shifted := Arithmetic.add_lt_add_left_direct paid side
    rwa [show side + (coordinate - side) = coordinate by ring1] at shifted
  have addRight {side coordinate : Rational} (paid : 2 * radius < side - coordinate) :
      coordinate + 2 * radius < side := by
    have shifted := Arithmetic.add_lt_add_left_direct paid coordinate
    rwa [show coordinate + (side - coordinate) = side by ring1] at shifted
  exact ⟨addLeft left, addRight right, addLeft bottom, addRight top⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
