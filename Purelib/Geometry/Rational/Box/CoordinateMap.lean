module

public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Multivariate.Rational.Integral.Subdivision
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original boxes under separated coordinate maps

Increasing first coordinates and either increasing or decreasing second
coordinates map actual rational endpoints to actual rational endpoints. Exact endpoint readbacks retain the
source child order, even though the mapped vertical order is reversed.
Their original contents and polynomial moments telescope on the mapped box.
-/

public section

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Construct the exact coordinate-image box from the same supplied source endpoints.

The first coordinate is increasing and the second decreasing at the retained
endpoints. This constructor makes no interior monotonicity, coverage or
Jacobian claim; those conditions are proved separately for the actual map.
The endpoint constructor is exposed so original cut-domain types reduce to
these same supplied endpoint values in public signatures and clients.
-/
@[expose] def mapCoordinates (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (horizontalOrder : horizontal box.xLower ≤ horizontal box.xUpper)
    (verticalOrder : vertical box.yUpper ≤ vertical box.yLower) : Box :=
  ⟨horizontal box.xLower, horizontal box.xUpper, vertical box.yUpper, vertical box.yLower,
    horizontalOrder, verticalOrder⟩

/-- Construct the exact coordinate-image box for two increasing endpoint maps.

The endpoint values belong to the supplied source box and coordinate functions;
no interior monotonicity or Jacobian claim is assumed by this constructor.
-/
@[expose] def mapCoordinatesIncreasing (box : Box)
    (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (horizontalOrder : horizontal box.xLower ≤ horizontal box.xUpper)
    (verticalOrder : vertical box.yLower ≤ vertical box.yUpper) : Box :=
  ⟨horizontal box.xLower, horizontal box.xUpper, vertical box.yLower, vertical box.yUpper,
    horizontalOrder, verticalOrder⟩

/-- Every mapped endpoint is the actual supplied coordinate function evaluated at its original endpoint. -/
theorem mapCoordinates_original (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (horizontalOrder : horizontal box.xLower ≤ horizontal box.xUpper)
    (verticalOrder : vertical box.yUpper ≤ vertical box.yLower) :
    let image := box.mapCoordinates horizontal vertical horizontalOrder verticalOrder
    image.xLower = horizontal box.xLower ∧ image.xUpper = horizontal box.xUpper ∧
      image.yLower = vertical box.yUpper ∧ image.yUpper = vertical box.yLower := ⟨rfl, rfl, rfl, rfl⟩

/-- Genuine monotonicity on the original coordinate intervals transports actual point containment. -/
theorem mapCoordinates_contains (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (horizontalMonotone : ∀ first last, box.xLower ≤ first → first ≤ last → last ≤ box.xUpper →
      horizontal first ≤ horizontal last)
    (verticalAntitone : ∀ first last, box.yLower ≤ first → first ≤ last → last ≤ box.yUpper →
      vertical last ≤ vertical first)
    (point : Canonical) (inside : box.Contains point) :
    (box.mapCoordinates horizontal vertical
      (horizontalMonotone _ _ (Basic.le_refl _) box.x_valid (Basic.le_refl _))
      (verticalAntitone _ _ (Basic.le_refl _) box.y_valid (Basic.le_refl _))).Contains
        ⟨horizontal point.re, vertical point.im⟩ :=
  ⟨horizontalMonotone _ _ (Basic.le_refl _) inside.1 inside.2.1,
    horizontalMonotone _ _ inside.1 inside.2.1 (Basic.le_refl _),
    verticalAntitone _ _ inside.2.2.1 inside.2.2.2 (Basic.le_refl _),
    verticalAntitone _ _ (Basic.le_refl _) inside.2.2.1 inside.2.2.2⟩

/-- The mapped left child is the actual left cut of the same retained mapped parent. -/
theorem mapCoordinates_verticalLeft (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (cut : Fraction.Rational) (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper)
    (mappedInside : horizontal box.xLower ≤ horizontal cut ∧ horizontal cut ≤ horizontal box.xUpper)
    (verticalOrder : vertical box.yUpper ≤ vertical box.yLower) :
    (box.verticalLeft cut inside).mapCoordinates horizontal vertical mappedInside.1 verticalOrder =
      (box.mapCoordinates horizontal vertical (mappedInside.1.trans mappedInside.2) verticalOrder).verticalLeft
        (horizontal cut) mappedInside := ext rfl rfl rfl rfl

/-- The mapped right child is the actual right cut of the same retained mapped parent. -/
theorem mapCoordinates_verticalRight (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (cut : Fraction.Rational) (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper)
    (mappedInside : horizontal box.xLower ≤ horizontal cut ∧ horizontal cut ≤ horizontal box.xUpper)
    (verticalOrder : vertical box.yUpper ≤ vertical box.yLower) :
    (box.verticalRight cut inside).mapCoordinates horizontal vertical mappedInside.2 verticalOrder =
      (box.mapCoordinates horizontal vertical (mappedInside.1.trans mappedInside.2) verticalOrder).verticalRight
        (horizontal cut) mappedInside := ext rfl rfl rfl rfl

/-- Reversing the ordinate maps the original lower child to the same actual upper image child. -/
theorem mapCoordinates_horizontalLower (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (cut : Fraction.Rational) (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper)
    (horizontalOrder : horizontal box.xLower ≤ horizontal box.xUpper)
    (mappedInside : vertical box.yUpper ≤ vertical cut ∧ vertical cut ≤ vertical box.yLower) :
    (box.horizontalLower cut inside).mapCoordinates horizontal vertical horizontalOrder mappedInside.2 =
      (box.mapCoordinates horizontal vertical horizontalOrder
        (mappedInside.1.trans mappedInside.2)).horizontalUpper (vertical cut) mappedInside := ext rfl rfl rfl rfl

/-- Reversing the ordinate maps the original upper child to the same actual lower image child. -/
theorem mapCoordinates_horizontalUpper (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (cut : Fraction.Rational) (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper)
    (horizontalOrder : horizontal box.xLower ≤ horizontal box.xUpper)
    (mappedInside : vertical box.yUpper ≤ vertical cut ∧ vertical cut ≤ vertical box.yLower) :
    (box.horizontalUpper cut inside).mapCoordinates horizontal vertical horizontalOrder mappedInside.1 =
      (box.mapCoordinates horizontal vertical horizontalOrder
        (mappedInside.1.trans mappedInside.2)).horizontalLower (vertical cut) mappedInside := ext rfl rfl rfl rfl

/-- The four actual mapped child weights sum to the same retained mapped parent weight in source order.

The source cuts and their two true mapped cuts are retained explicitly.
Ordinate reversal swaps lower and upper image halves; scalar cancellation
preserves the original lower-left, lower-right, upper-left, upper-right word.
-/
theorem mapCoordinates_quarters_content (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (xCut yCut : Fraction.Rational) (xInside : box.xLower ≤ xCut ∧ xCut ≤ box.xUpper)
    (yInside : box.yLower ≤ yCut ∧ yCut ≤ box.yUpper)
    (xMapped : horizontal box.xLower ≤ horizontal xCut ∧ horizontal xCut ≤ horizontal box.xUpper)
    (yMapped : vertical box.yUpper ≤ vertical yCut ∧ vertical yCut ≤ vertical box.yLower) :
    Content.boxContent (box.mapCoordinates horizontal vertical (xMapped.1.trans xMapped.2)
      (yMapped.1.trans yMapped.2)) =
      Content.boxContent (((box.verticalLeft xCut xInside).horizontalLower yCut yInside).mapCoordinates
        horizontal vertical xMapped.1 yMapped.2) +
      Content.boxContent (((box.verticalRight xCut xInside).horizontalLower yCut yInside).mapCoordinates
        horizontal vertical xMapped.2 yMapped.2) +
      Content.boxContent (((box.verticalLeft xCut xInside).horizontalUpper yCut yInside).mapCoordinates
        horizontal vertical xMapped.1 yMapped.1) +
      Content.boxContent (((box.verticalRight xCut xInside).horizontalUpper yCut yInside).mapCoordinates
        horizontal vertical xMapped.2 yMapped.1) := by
  dsimp only [Content.boxContent, widthX, widthY, mapCoordinates, verticalLeft, verticalRight,
    horizontalLower, horizontalUpper]
  ring1

/-- Exact target polynomial moments partition across the same mapped source children and cuts.

This law retains an arbitrary original target polynomial and the actual
source-order image word. It is a finite mapped-partition identity, not a
pointwise Jacobian identity or an integral change-of-variables assumption.
-/
theorem mapCoordinates_quarters_moment (box : Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    (xCut yCut : Fraction.Rational) (xInside : box.xLower ≤ xCut ∧ xCut ≤ box.xUpper)
    (yInside : box.yLower ≤ yCut ∧ yCut ≤ box.yUpper)
    (xMapped : horizontal box.xLower ≤ horizontal xCut ∧ horizontal xCut ≤ horizontal box.xUpper)
    (yMapped : vertical box.yUpper ≤ vertical yCut ∧ vertical yCut ≤ vertical box.yLower)
    (polynomial : Sparse Fraction.Rational 2) :
    Sparse.rectangleIntegral (box.mapCoordinates horizontal vertical (xMapped.1.trans xMapped.2)
      (yMapped.1.trans yMapped.2)) polynomial =
      Sparse.rectangleIntegral (((box.verticalLeft xCut xInside).horizontalLower yCut yInside).mapCoordinates
        horizontal vertical xMapped.1 yMapped.2) polynomial +
      Sparse.rectangleIntegral (((box.verticalRight xCut xInside).horizontalLower yCut yInside).mapCoordinates
        horizontal vertical xMapped.2 yMapped.2) polynomial +
      Sparse.rectangleIntegral (((box.verticalLeft xCut xInside).horizontalUpper yCut yInside).mapCoordinates
        horizontal vertical xMapped.1 yMapped.1) polynomial +
      Sparse.rectangleIntegral (((box.verticalRight xCut xInside).horizontalUpper yCut yInside).mapCoordinates
        horizontal vertical xMapped.2 yMapped.1) polynomial := by
  let image := box.mapCoordinates horizontal vertical (xMapped.1.trans xMapped.2) (yMapped.1.trans yMapped.2)
  have lowerLeft : (((box.verticalLeft xCut xInside).horizontalUpper yCut yInside).mapCoordinates
      horizontal vertical xMapped.1 yMapped.1) =
      ((image.verticalLeft (horizontal xCut) xMapped).horizontalLower (vertical yCut) yMapped) := ext rfl rfl rfl rfl
  have lowerRight : (((box.verticalRight xCut xInside).horizontalUpper yCut yInside).mapCoordinates
      horizontal vertical xMapped.2 yMapped.1) =
      ((image.verticalRight (horizontal xCut) xMapped).horizontalLower (vertical yCut) yMapped) := ext rfl rfl rfl rfl
  have upperLeft : (((box.verticalLeft xCut xInside).horizontalLower yCut yInside).mapCoordinates
      horizontal vertical xMapped.1 yMapped.2) =
      ((image.verticalLeft (horizontal xCut) xMapped).horizontalUpper (vertical yCut) yMapped) := ext rfl rfl rfl rfl
  have upperRight : (((box.verticalRight xCut xInside).horizontalLower yCut yInside).mapCoordinates
      horizontal vertical xMapped.2 yMapped.2) =
      ((image.verticalRight (horizontal xCut) xMapped).horizontalUpper (vertical yCut) yMapped) := ext rfl rfl rfl rfl
  rewrite [lowerLeft, lowerRight, upperLeft, upperRight]
  exact (Sparse.rectangleIntegral_quarters image (horizontal xCut) (vertical yCut) xMapped yMapped polynomial).trans
    (by ring1)

/-- Three genuine positive denominator floors bound the same retained product. -/
private theorem product_floor (floor first second third : Fraction.Rational)
    (positive : 0 < floor) (firstFloor : floor ≤ first) (secondFloor : floor ≤ second)
    (thirdFloor : floor ≤ third) : floor * floor * floor ≤ first * second * third :=
  Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_direct firstFloor secondFloor positive.le (positive.trans_le firstFloor).le)
    thirdFloor positive.le (Arithmetic.mul_pos_direct (positive.trans_le firstFloor)
      (positive.trans_le secondFloor)).le

/-- Ordered original denominator values derive a uniform reciprocal-secant defect from their actual positive floor. -/
private theorem reciprocal_product_bounds (floor first middle last : Fraction.Rational)
    (positive : 0 < floor) (firstFloor : floor ≤ first)
    (firstOrder : first ≤ middle) (lastOrder : middle ≤ last) :
    -((last - first) / (floor * floor * floor)) ≤ 1 / (first * last) - 1 / (middle * middle) ∧
      1 / (first * last) - 1 / (middle * middle) ≤ (last - first) / (floor * floor * floor) := by
  have firstPositive := positive.trans_le firstFloor
  have middleFloor := firstFloor.trans firstOrder
  have middlePositive := positive.trans_le middleFloor
  have lastFloor := middleFloor.trans lastOrder
  have lastPositive := positive.trans_le lastFloor
  have firstProduct := Arithmetic.mul_pos_direct firstPositive lastPositive
  have middleProduct := Arithmetic.mul_pos_direct middlePositive lastPositive
  have squarePositive := Arithmetic.mul_pos_direct middlePositive middlePositive
  have cubePositive := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive positive) positive
  have firstFloorProduct := product_floor floor first middle last positive firstFloor middleFloor lastFloor
  have lastFloorProduct := product_floor floor middle middle last positive middleFloor middleFloor lastFloor
  have firstDenPositive := cubePositive.trans_le firstFloorProduct
  have lastDenPositive := cubePositive.trans_le lastFloorProduct
  have firstDifference : 1 / (first * last) - 1 / (middle * last) =
      (middle - first) / (first * middle * last) := by
    rewrite [Fraction.Field.div_sub_div_direct _ _ _ _ firstProduct.ne' middleProduct.ne']
    apply Fraction.Field.div_eq_div_of_cross _ _ _ _
      (Arithmetic.mul_pos_direct firstProduct middleProduct).ne' firstDenPositive.ne'
    ring1
  have lastDifference : 1 / (middle * middle) - 1 / (middle * last) =
      (last - middle) / (middle * middle * last) := by
    rewrite [Fraction.Field.div_sub_div_direct _ _ _ _ squarePositive.ne' middleProduct.ne']
    apply Fraction.Field.div_eq_div_of_cross _ _ _ _
      (Arithmetic.mul_pos_direct squarePositive middleProduct).ne' lastDenPositive.ne'
    ring1
  have firstNonnegative := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct firstOrder) firstDenPositive.le
  have lastNonnegative := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct lastOrder) lastDenPositive.le
  have widthNonnegative := Arithmetic.sub_nonneg_direct (firstOrder.trans lastOrder)
  have firstBound : (middle - first) / (first * middle * last) ≤
      (last - first) / (floor * floor * floor) :=
    (Field.divide_mono (Arithmetic.sub_le_sub_right_direct lastOrder first) firstDenPositive).trans
      (Field.div_le_div_of_nonneg_left_direct widthNonnegative cubePositive firstFloorProduct)
  have lastBound : (last - middle) / (middle * middle * last) ≤
      (last - first) / (floor * floor * floor) :=
    (Field.divide_mono (Arithmetic.sub_le_sub_left_direct firstOrder last) lastDenPositive).trans
      (Field.div_le_div_of_nonneg_left_direct widthNonnegative cubePositive lastFloorProduct)
  have identity : 1 / (first * last) - 1 / (middle * middle) =
      (middle - first) / (first * middle * last) - (last - middle) / (middle * middle * last) := by
    rewrite [← firstDifference, ← lastDifference]
    ring1
  constructor
  · exact (show -((last - first) / (floor * floor * floor)) =
      0 + -((last - first) / (floor * floor * floor)) by ring1).trans_le
        ((Arithmetic.add_le_add_direct firstNonnegative (Arithmetic.neg_le_neg_direct lastBound)).trans_eq
          identity.symm)
  · exact identity.trans_le ((Arithmetic.add_le_add_direct firstBound
      (Arithmetic.neg_le_neg_direct lastNonnegative)).trans_eq (by ring1))

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- An original affine coefficient table reads its same retained coordinate and scalar coefficients. -/
private theorem linear_value (environment : Fin 2 → Fraction.Rational) (index : Fin 2)
    (slope offset : Fraction.Rational) :
    (Sparse.add (Sparse.mul (Sparse.constant slope) (Sparse.atom index))
      (Sparse.constant offset)).eval environment = slope * environment index + offset := by
  rewrite [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom, Sparse.eval_constant]
  rfl

/-- The actual formal partial of the same affine coefficient table reads its original scalar slope. -/
private theorem linear_partial (environment : Fin 2 → Fraction.Rational) (index direction : Fin 2)
    (slope offset : Fraction.Rational) :
    ((Sparse.add (Sparse.mul (Sparse.constant slope) (Sparse.atom index))
      (Sparse.constant offset)).derivative direction).eval environment =
        slope * (if index = direction then 1 else 0) := by
  have atom := (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom index)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment index direction)
  rewrite [Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_constant,
    Sparse.eval_partial_constant, Sparse.eval_constant, atom]
  ring1

variable {map : RationalMap} (a b c d e verticalScale : Fraction.Rational)
    (horizontalNumerator : map.x.numerator =
      Sparse.add (Sparse.mul (Sparse.constant a) (Sparse.atom 0)) (Sparse.constant b))
    (horizontalDenominator : map.x.denominator =
      Sparse.add (Sparse.mul (Sparse.constant c) (Sparse.atom 0)) (Sparse.constant d))
    (verticalNumerator : map.y.numerator =
      Sparse.add (Sparse.mul (Sparse.constant (-verticalScale)) (Sparse.atom 1)) (Sparse.constant e))
    (verticalDenominator : map.y.denominator = Sparse.constant 1)

include horizontalNumerator horizontalDenominator verticalNumerator verticalDenominator in
/-- Exact original coordinate tables derive both quotient readings of the same supplied map. -/
private theorem fractional_value (point : Point Fraction.Rational) :
    map.eval point = ⟨(a * point.x + b) / (c * point.x + d), e - verticalScale * point.y⟩ := by
  apply Point.ext
  · change map.x.numerator.eval (Point.environment point) / map.x.denominator.eval (Point.environment point) = _
    rewrite [horizontalNumerator, horizontalDenominator, linear_value, linear_value]
    rfl
  · change map.y.numerator.eval (Point.environment point) / map.y.denominator.eval (Point.environment point) = _
    rewrite [verticalNumerator, verticalDenominator, linear_value, Sparse.eval_constant,
      Fraction.Field.div_eq_mul_inv_direct, show (1 : Fraction.Rational)⁻¹ = 1 by decide, mul_one]
    change -verticalScale * point.y + e = _
    ring1

include horizontalNumerator horizontalDenominator in
/-- The same original numerator and denominator tables derive the true quotient-rule horizontal partials. -/
private theorem fractional_horizontal_partials (point : Point Fraction.Rational) :
    (map.x.derivative 0).eval (Point.environment point) =
      (a * d - b * c) / ((c * point.x + d) * (c * point.x + d)) ∧
    (map.x.derivative 1).eval (Point.environment point) = 0 := by
  constructor
  · rewrite [RationalFunction.eval_derivative, horizontalNumerator, horizontalDenominator,
      linear_partial, linear_partial, linear_value, linear_value]
    change (a * 1 * (c * point.x + d) - (a * point.x + b) * (c * 1)) / _ = _
    exact congrArg (fun numerator : Fraction.Rational => numerator /
      ((c * point.x + d) * (c * point.x + d))) (by ring1)
  · rewrite [RationalFunction.eval_derivative, horizontalNumerator, horizontalDenominator,
      linear_partial, linear_partial, linear_value, linear_value]
    change (a * 0 * (c * point.x + d) - (a * point.x + b) * (c * 0)) / _ = 0
    rewrite [show a * 0 * (c * point.x + d) - (a * point.x + b) * (c * 0) = 0 by ring1,
      Fraction.Field.zero_div_direct]
    rfl

include verticalNumerator verticalDenominator in
/-- The original vertical tables derive the genuine stationary abscissa and reversing ordinate partials. -/
private theorem fractional_vertical_partials (point : Point Fraction.Rational) :
    (map.y.derivative 0).eval (Point.environment point) = 0 ∧
    (map.y.derivative 1).eval (Point.environment point) = -verticalScale := by
  constructor
  · rewrite [RationalFunction.eval_derivative, verticalNumerator, verticalDenominator,
      linear_partial, Sparse.eval_partial_constant, linear_value, Sparse.eval_constant]
    change (-verticalScale * 0 * 1 - (-verticalScale * point.y + e) * 0) / (1 * 1) = 0
    rewrite [show -verticalScale * 0 * 1 - (-verticalScale * point.y + e) * 0 = 0 by ring1,
      Fraction.Field.zero_div_direct]
    rfl
  · rewrite [RationalFunction.eval_derivative, verticalNumerator, verticalDenominator,
      linear_partial, Sparse.eval_partial_constant, linear_value, Sparse.eval_constant]
    change (-verticalScale * 1 * 1 - (-verticalScale * point.y + e) * 0) / (1 * 1) = -verticalScale
    rewrite [show (1 : Fraction.Rational) * 1 = 1 by decide, Fraction.Field.div_eq_mul_inv_direct,
      show (1 : Fraction.Rational)⁻¹ = 1 by decide]
    ring1

include horizontalNumerator horizontalDenominator verticalNumerator verticalDenominator in
/-- Exact coordinate-table provenance derives the actual retained signed Jacobian of a separated fractional map.

The supplied expression bank keeps its original map, first partials,
Jacobian and determinant. The denominator domain is genuine; the quotient
and affine partial readbacks are derived from the original finite tables.
No sampled-Jacobian or coordinate-area identification is a premise.
-/
theorem mapCoordinates_fractional_jacobian (expressions : RationalMap.Expressions map)
    (point : Point Fraction.Rational) (denominatorNonzero : c * point.x + d ≠ 0) :
    expressions.determinant.eval (Point.environment point) =
      -(verticalScale * (a * d - b * c)) / ((c * point.x + d) * (c * point.x + d)) := by
  have defined : map.Defined point := by
    constructor
    · change map.x.denominator.eval (Point.environment point) ≠ 0
      rewrite [horizontalDenominator, linear_value]
      exact denominatorNonzero
    · change map.y.denominator.eval (Point.environment point) ≠ 0
      rewrite [verticalDenominator, Sparse.eval_constant]
      decide
  have horizontal := fractional_horizontal_partials a b c d horizontalNumerator horizontalDenominator point
  have vertical := fractional_vertical_partials e verticalScale verticalNumerator verticalDenominator point
  rewrite [expressions.determinant_eval point defined, expressions.jacobian_eq]
  change ((expressions.first.get 0).get 0).eval (Point.environment point) *
      ((expressions.first.get 1).get 1).eval (Point.environment point) -
      ((expressions.first.get 1).get 0).eval (Point.environment point) *
      ((expressions.first.get 0).get 1).eval (Point.environment point) = _
  rewrite [expressions.first_eq 0 0, expressions.first_eq 1 1, expressions.first_eq 1 0,
    expressions.first_eq 0 1, Point.environment_zero, Point.environment_one,
    horizontal.1, horizontal.2, vertical.1, vertical.2]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Genuine fractional endpoint readings give the exact retained secant without dividing the interval width. -/
private theorem fractional_difference (first last : Fraction.Rational)
    (firstNonzero : c * first + d ≠ 0) (lastNonzero : c * last + d ≠ 0) :
    (a * last + b) / (c * last + d) - (a * first + b) / (c * first + d) =
      (a * d - b * c) * (last - first) / ((c * first + d) * (c * last + d)) := by
  rewrite [Fraction.Field.div_sub_div_direct _ _ _ _ lastNonzero firstNonzero]
  apply Fraction.Field.div_eq_div_of_cross _ _ _ _
    (Fraction.Field.mul_ne_zero_direct lastNonzero firstNonzero)
    (Fraction.Field.mul_ne_zero_direct firstNonzero lastNonzero)
  ring1

include horizontalNumerator horizontalDenominator verticalNumerator verticalDenominator in
/-- The supplied original coordinate-image box has its exact fractional-secant content.

Both image and map remain original supplied objects. The image equation is
its actual endpoint constructor equation. Nonzero coordinate denominators
suffice, including stationary source intervals; no sampled Jacobian is
substituted for the exact endpoint weight.
-/
theorem mapCoordinates_fractional_content (box image : Box)
    (horizontalOrder : (map.eval ⟨box.xLower, 0⟩).x ≤ (map.eval ⟨box.xUpper, 0⟩).x)
    (verticalOrder : (map.eval ⟨0, box.yUpper⟩).y ≤ (map.eval ⟨0, box.yLower⟩).y)
    (imageOriginal : image = box.mapCoordinates (fun value => (map.eval ⟨value, 0⟩).x)
      (fun value => (map.eval ⟨0, value⟩).y) horizontalOrder verticalOrder)
    (firstNonzero : c * box.xLower + d ≠ 0) (lastNonzero : c * box.xUpper + d ≠ 0) :
    Content.boxContent image = Content.boxContent box *
      (verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d))) := by
  have value := fractional_value a b c d e verticalScale horizontalNumerator horizontalDenominator
    verticalNumerator verticalDenominator
  have first := congrArg (fun point : Point Fraction.Rational => point.x) (value ⟨box.xLower, 0⟩)
  have last := congrArg (fun point : Point Fraction.Rational => point.x) (value ⟨box.xUpper, 0⟩)
  have lower := congrArg (fun point : Point Fraction.Rational => point.y) (value ⟨0, box.yLower⟩)
  have upper := congrArg (fun point : Point Fraction.Rational => point.y) (value ⟨0, box.yUpper⟩)
  rewrite [imageOriginal]
  change ((map.eval ⟨box.xUpper, 0⟩).x - (map.eval ⟨box.xLower, 0⟩).x) *
      ((map.eval ⟨0, box.yLower⟩).y - (map.eval ⟨0, box.yUpper⟩).y) = _
  rewrite [first, last, lower, upper, fractional_difference a b c d box.xLower box.xUpper
    firstNonzero lastNonzero]
  dsimp only [Content.boxContent, widthX, widthY]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

include horizontalNumerator horizontalDenominator verticalNumerator verticalDenominator in
/-- Actual coefficient tables and a denominator floor derive the retained endpoint-secant versus signed-Jacobian defect.

The original map expression bank supplies its genuine first partials and
Jacobian. Positive determinant numerator and reversed ordinate scale retain
orientation; the abscissa denominator slope is nonnegative. The actual
point lies in the supplied original box, including seams and zero-width
cells. No defect, area approximation or output relation is an input.
-/
theorem mapCoordinates_fractional_secant (expressions : RationalMap.Expressions map)
    (box : Box) (point : Canonical) (inside : box.Contains point)
    (floor : Fraction.Rational) (positive : 0 < floor) (firstFloor : floor ≤ c * box.xLower + d)
    (slopeNonnegative : 0 ≤ c) (determinantPositive : 0 < a * d - b * c)
    (verticalPositive : 0 < verticalScale) :
    -((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) ≤
      verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d)) +
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ∧
    verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d)) +
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ≤
      (2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX := by
  have firstOrder := Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 slopeNonnegative) d
  have lastOrder := Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.1 slopeNonnegative) d
  have original := reciprocal_product_bounds floor (c * box.xLower + d) (c * point.re + d)
    (c * box.xUpper + d) positive firstFloor firstOrder lastOrder
  let budget := ((c * box.xUpper + d) - (c * box.xLower + d)) / (floor * floor * floor)
  have budgetNonnegative : 0 ≤ budget := Field.div_nonneg_direct
    (Arithmetic.sub_nonneg_direct (firstOrder.trans lastOrder))
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive positive) positive).le
  have widened : budget ≤ 2 * budget :=
    (show budget = budget + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl budget) budgetNonnegative).trans_eq (by ring1))
  have lower := (Arithmetic.neg_le_neg_direct widened).trans original.1
  have upper := original.2.trans widened
  have scalePositive := Arithmetic.mul_pos_direct verticalPositive determinantPositive
  have paidLower := Arithmetic.mul_le_mul_of_nonneg_left_direct lower scalePositive.le
  have paidUpper := Arithmetic.mul_le_mul_of_nonneg_left_direct upper scalePositive.le
  have jacobian := mapCoordinates_fractional_jacobian a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalNumerator verticalDenominator expressions ⟨point.re, point.im⟩
      (positive.trans_le (firstFloor.trans firstOrder)).ne'
  rewrite [jacobian]
  have identity : verticalScale * (a * d - b * c) /
      ((c * box.xLower + d) * (c * box.xUpper + d)) +
      -(verticalScale * (a * d - b * c)) / ((c * point.re + d) * (c * point.re + d)) =
      (verticalScale * (a * d - b * c)) *
        (1 / ((c * box.xLower + d) * (c * box.xUpper + d)) -
          1 / ((c * point.re + d) * (c * point.re + d))) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [identity]
  constructor
  · exact (show -((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) =
      (verticalScale * (a * d - b * c)) * -(2 * budget) by
        dsimp only [budget, widthX]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1).trans_le paidLower
  · exact paidUpper.trans_eq (by
      dsimp only [budget, widthX]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1)

include horizontalNumerator horizontalDenominator verticalNumerator verticalDenominator in
/-- The same original image weight and genuine signed Jacobian have a derived quantitative content defect.

The retained coordinate-image box is adopted through its exact original
constructor equation. Actual map tables, supplied first-partial caches and
a positive denominator floor derive both the exact secant weight and the
Jacobian error. Zero-width and zero-height boxes are included without
cancelling or dividing by either physical width.
-/
theorem mapCoordinates_fractional_weight_error (expressions : RationalMap.Expressions map)
    (box image : Box)
    (horizontalOrder : (map.eval ⟨box.xLower, 0⟩).x ≤ (map.eval ⟨box.xUpper, 0⟩).x)
    (verticalOrder : (map.eval ⟨0, box.yUpper⟩).y ≤ (map.eval ⟨0, box.yLower⟩).y)
    (imageOriginal : image = box.mapCoordinates (fun value => (map.eval ⟨value, 0⟩).x)
      (fun value => (map.eval ⟨0, value⟩).y) horizontalOrder verticalOrder)
    (point : Canonical) (inside : box.Contains point)
    (floor : Fraction.Rational) (positive : 0 < floor) (firstFloor : floor ≤ c * box.xLower + d)
    (slopeNonnegative : 0 ≤ c) (determinantPositive : 0 < a * d - b * c)
    (verticalPositive : 0 < verticalScale) :
    -(Content.boxContent box *
      ((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX)) ≤
      Content.boxContent image + Content.boxContent box *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ∧
    Content.boxContent image + Content.boxContent box *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ≤
      Content.boxContent box *
        ((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) := by
  have firstPositive := positive.trans_le firstFloor
  have lastPositive := firstPositive.trans_le (Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct box.x_valid slopeNonnegative) d)
  have weight := mapCoordinates_fractional_content a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalNumerator verticalDenominator box image horizontalOrder verticalOrder
    imageOriginal firstPositive.ne' lastPositive.ne'
  have actual := mapCoordinates_fractional_secant a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalNumerator verticalDenominator expressions box point inside
    floor positive firstFloor slopeNonnegative determinantPositive verticalPositive
  have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct actual.1 (Content.boxContent_nonneg box)
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct actual.2 (Content.boxContent_nonneg box)
  rewrite [weight]
  constructor
  · exact (show -(Content.boxContent box *
      ((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX)) =
      Content.boxContent box *
        -((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) by ring1).trans_le
      (lower.trans_eq (by ring1))
  · exact (show Content.boxContent box *
      (verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d))) +
      Content.boxContent box * expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) =
      Content.boxContent box *
        (verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d)) +
          expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) by ring1).trans_le upper

variable (increasingNumerator : map.y.numerator =
  Sparse.add (Sparse.mul (Sparse.constant verticalScale) (Sparse.atom 1)) (Sparse.constant e))

include horizontalNumerator horizontalDenominator increasingNumerator verticalDenominator in
/-- The supplied original coordinate-image box has its exact fractional-secant content.

Both image and map remain original supplied objects. The image equation is
its actual endpoint constructor equation. Nonzero coordinate denominators
suffice, including stationary source intervals; no sampled Jacobian is
substituted for the exact endpoint weight.
-/
theorem mapCoordinatesIncreasing_fractional_content (box image : Box)
    (horizontalOrder : (map.eval ⟨box.xLower, 0⟩).x ≤ (map.eval ⟨box.xUpper, 0⟩).x)
    (verticalOrder : (map.eval ⟨0, box.yLower⟩).y ≤ (map.eval ⟨0, box.yUpper⟩).y)
    (imageOriginal : image = box.mapCoordinatesIncreasing (fun value => (map.eval ⟨value, 0⟩).x)
      (fun value => (map.eval ⟨0, value⟩).y) horizontalOrder verticalOrder)
    (firstNonzero : c * box.xLower + d ≠ 0) (lastNonzero : c * box.xUpper + d ≠ 0) :
    Content.boxContent image = Content.boxContent box *
      (verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d))) := by
  have reversingNumerator : map.y.numerator =
      Sparse.add (Sparse.mul (Sparse.constant (-(-verticalScale))) (Sparse.atom 1)) (Sparse.constant e) := by
    have negate : -(-verticalScale) = verticalScale := by ring1
    rewrite [negate]
    exact increasingNumerator
  have value := fractional_value a b c d e (-verticalScale) horizontalNumerator horizontalDenominator
    reversingNumerator verticalDenominator
  have first := congrArg (fun point : Point Fraction.Rational => point.x) (value ⟨box.xLower, 0⟩)
  have last := congrArg (fun point : Point Fraction.Rational => point.x) (value ⟨box.xUpper, 0⟩)
  have lower := congrArg (fun point : Point Fraction.Rational => point.y) (value ⟨0, box.yLower⟩)
  have upper := congrArg (fun point : Point Fraction.Rational => point.y) (value ⟨0, box.yUpper⟩)
  rewrite [imageOriginal]
  change ((map.eval ⟨box.xUpper, 0⟩).x - (map.eval ⟨box.xLower, 0⟩).x) *
      ((map.eval ⟨0, box.yUpper⟩).y - (map.eval ⟨0, box.yLower⟩).y) = _
  rewrite [first, last, lower, upper, fractional_difference a b c d box.xLower box.xUpper
    firstNonzero lastNonzero]
  dsimp only [Content.boxContent, widthX, widthY]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

include horizontalNumerator horizontalDenominator increasingNumerator verticalDenominator in
/-- Actual coefficient tables and a denominator floor derive the retained endpoint-secant versus signed-Jacobian defect.

The original map expression bank supplies its genuine first partials and
Jacobian. Positive determinant numerator and positive ordinate scale retain
orientation; the abscissa denominator slope is nonnegative. The actual
point lies in the supplied original box, including seams and zero-width
cells. No defect, area approximation or output relation is an input.
-/
theorem mapCoordinatesIncreasing_fractional_secant (expressions : RationalMap.Expressions map)
    (box : Box) (point : Canonical) (inside : box.Contains point)
    (floor : Fraction.Rational) (positive : 0 < floor) (firstFloor : floor ≤ c * box.xLower + d)
    (slopeNonnegative : 0 ≤ c) (determinantPositive : 0 < a * d - b * c)
    (verticalPositive : 0 < verticalScale) :
    -((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) ≤
      verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d)) -
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ∧
    verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d)) -
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ≤
      (2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX := by
  have reversingNumerator : map.y.numerator =
      Sparse.add (Sparse.mul (Sparse.constant (-(-verticalScale))) (Sparse.atom 1)) (Sparse.constant e) := by
    have negate : -(-verticalScale) = verticalScale := by ring1
    rewrite [negate]
    exact increasingNumerator
  have firstOrder := Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 slopeNonnegative) d
  have lastOrder := Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.1 slopeNonnegative) d
  have original := reciprocal_product_bounds floor (c * box.xLower + d) (c * point.re + d)
    (c * box.xUpper + d) positive firstFloor firstOrder lastOrder
  let budget := ((c * box.xUpper + d) - (c * box.xLower + d)) / (floor * floor * floor)
  have budgetNonnegative : 0 ≤ budget := Field.div_nonneg_direct
    (Arithmetic.sub_nonneg_direct (firstOrder.trans lastOrder))
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive positive) positive).le
  have widened : budget ≤ 2 * budget :=
    (show budget = budget + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl budget) budgetNonnegative).trans_eq (by ring1))
  have lower := (Arithmetic.neg_le_neg_direct widened).trans original.1
  have upper := original.2.trans widened
  have scalePositive := Arithmetic.mul_pos_direct verticalPositive determinantPositive
  have paidLower := Arithmetic.mul_le_mul_of_nonneg_left_direct lower scalePositive.le
  have paidUpper := Arithmetic.mul_le_mul_of_nonneg_left_direct upper scalePositive.le
  have jacobian := mapCoordinates_fractional_jacobian a b c d e (-verticalScale) horizontalNumerator
    horizontalDenominator reversingNumerator verticalDenominator expressions ⟨point.re, point.im⟩
      (positive.trans_le (firstFloor.trans firstOrder)).ne'
  rewrite [jacobian]
  have identity : verticalScale * (a * d - b * c) /
      ((c * box.xLower + d) * (c * box.xUpper + d)) -
      -(-verticalScale * (a * d - b * c)) / ((c * point.re + d) * (c * point.re + d)) =
      (verticalScale * (a * d - b * c)) *
        (1 / ((c * box.xLower + d) * (c * box.xUpper + d)) -
          1 / ((c * point.re + d) * (c * point.re + d))) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [identity]
  constructor
  · exact (show -((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) =
      (verticalScale * (a * d - b * c)) * -(2 * budget) by
        dsimp only [budget, widthX]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1).trans_le paidLower
  · exact paidUpper.trans_eq (by
      dsimp only [budget, widthX]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1)

include horizontalNumerator horizontalDenominator increasingNumerator verticalDenominator in
/-- The same original image weight and genuine signed Jacobian have a derived quantitative content defect.

The retained coordinate-image box is adopted through its exact original
constructor equation. Actual map tables, supplied first-partial caches and
a positive denominator floor derive both the exact secant weight and the
Jacobian error. Zero-width and zero-height boxes are included without
cancelling or dividing by either physical width.
-/
theorem mapCoordinatesIncreasing_fractional_weight_error (expressions : RationalMap.Expressions map)
    (box image : Box)
    (horizontalOrder : (map.eval ⟨box.xLower, 0⟩).x ≤ (map.eval ⟨box.xUpper, 0⟩).x)
    (verticalOrder : (map.eval ⟨0, box.yLower⟩).y ≤ (map.eval ⟨0, box.yUpper⟩).y)
    (imageOriginal : image = box.mapCoordinatesIncreasing (fun value => (map.eval ⟨value, 0⟩).x)
      (fun value => (map.eval ⟨0, value⟩).y) horizontalOrder verticalOrder)
    (point : Canonical) (inside : box.Contains point)
    (floor : Fraction.Rational) (positive : 0 < floor) (firstFloor : floor ≤ c * box.xLower + d)
    (slopeNonnegative : 0 ≤ c) (determinantPositive : 0 < a * d - b * c)
    (verticalPositive : 0 < verticalScale) :
    -(Content.boxContent box *
      ((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX)) ≤
      Content.boxContent image - Content.boxContent box *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ∧
    Content.boxContent image - Content.boxContent box *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) ≤
      Content.boxContent box *
        ((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) := by
  have firstPositive := positive.trans_le firstFloor
  have lastPositive := firstPositive.trans_le (Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct box.x_valid slopeNonnegative) d)
  have weight := mapCoordinatesIncreasing_fractional_content a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalDenominator increasingNumerator box image horizontalOrder verticalOrder
    imageOriginal firstPositive.ne' lastPositive.ne'
  have actual := mapCoordinatesIncreasing_fractional_secant a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalDenominator increasingNumerator expressions box point inside
    floor positive firstFloor slopeNonnegative determinantPositive verticalPositive
  have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct actual.1 (Content.boxContent_nonneg box)
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct actual.2 (Content.boxContent_nonneg box)
  rewrite [weight]
  constructor
  · exact (show -(Content.boxContent box *
      ((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX)) =
      Content.boxContent box *
        -((2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * box.widthX) by ring1).trans_le
      (lower.trans_eq (by ring1))
  · exact (show Content.boxContent box *
      (verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d))) -
      Content.boxContent box * expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) =
      Content.boxContent box *
        (verticalScale * (a * d - b * c) / ((c * box.xLower + d) * (c * box.xUpper + d)) -
          expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) by ring1).trans_le upper

end Purelib.Geometry.Rational.Box
