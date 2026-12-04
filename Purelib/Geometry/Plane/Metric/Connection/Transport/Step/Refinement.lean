module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Bounds
import Purelib.RationalFunctions.Curve.Canonical.Circle.Comparison
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Coarse and two-fine original connection steps

The three supplied step caches keep the original metric and path. Their
physical normalizers telescope at the actual midpoint. The original circle
product identity and the same coefficient secant certificates then pay the
genuine endpoint difference, without asserting an exact parallel solution.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane.Point (RationalMap)
open Conformal

/-- Two original real metric normalizers telescope through the same nonzero midpoint reading. -/
private theorem normalizer_product (initial middle finish : Rational) (middleNonzero : middle ≠ 0) :
    (⟨initial / middle, 0⟩ : Canonical) * ⟨middle / finish, 0⟩ = ⟨initial / finish, 0⟩ := by
  have cancel := Fraction.Field.mul_inv_cancel middle middleNonzero
  apply Gaussian.Basic.ext
  · change (initial / middle) * (middle / finish) - 0 * 0 = initial / finish
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = initial * finish⁻¹ * (middle * middle⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · change (initial / middle) * 0 + 0 * (middle / finish) = 0
    ring1

/-- The same supplied coarse and fine physical steps differ by their original rotation product difference.

The right initial scale is the actual original scale at the shared midpoint.
All three curve caches are adopted inputs; this proof constructs no step,
path, metric, connection or differential.
-/
theorem Values.composition_difference
    {scale : RationalFunction 2} {map : RationalMap} {initial middleInitial frozen middleFrozen start middle : Rational}
    (coarse first : Values scale map initial frozen start)
    (second : Values scale map middleInitial middleFrozen middle) (finish : Rational)
    (middleDomain : Domain scale map middle) (finishDomain : Domain scale map finish)
    (middle_eq : middleInitial = scale.eval (Point.environment (map.eval ⟨middle, 0⟩))) :
    coarse.curve.point finish - first.curve.point middle * second.curve.point finish =
      (⟨initial / scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ : Canonical) *
        ((Step.rotation frozen start).point finish -
          (Step.rotation frozen start).point middle * (Step.rotation middleFrozen middle).point finish) := by
  rewrite [coarse.point finish finishDomain.1 finishDomain.2.1 finishDomain.2.2.ne',
    first.point middle middleDomain.1 middleDomain.2.1 middleDomain.2.2.ne',
    second.point finish finishDomain.1 finishDomain.2.1 finishDomain.2.2.ne', middle_eq]
  have telescope := normalizer_product initial
    (scale.eval (Point.environment (map.eval ⟨middle, 0⟩)))
    (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) middleDomain.2.2.ne'
  calc
    _ = (⟨initial / scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ : Canonical) *
        (Step.rotation frozen start).point finish -
      ((⟨initial / scale.eval (Point.environment (map.eval ⟨middle, 0⟩)), 0⟩ : Canonical) *
        ⟨scale.eval (Point.environment (map.eval ⟨middle, 0⟩)) /
          scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩) *
        ((Step.rotation frozen start).point middle * (Step.rotation middleFrozen middle).point finish) := by ring1
    _ = _ := by rewrite [telescope]; ring1

/-- The actual original endpoint metric measures the coarse/fine difference by that same normalized rotation error. -/
theorem Values.composition_quadrance
    {scale : RationalFunction 2} {map : RationalMap} {initial middleInitial frozen middleFrozen start middle : Rational}
    (coarse first : Values scale map initial frozen start)
    (second : Values scale map middleInitial middleFrozen middle) (finish : Rational)
    (middleDomain : Domain scale map middle) (finishDomain : Domain scale map finish)
    (middle_eq : middleInitial = scale.eval (Point.environment (map.eval ⟨middle, 0⟩))) :
    let difference := coarse.curve.point finish - first.curve.point middle * second.curve.point finish
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨finish, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ =
        initial ^ 2 * ((Step.rotation frozen start).point finish -
          (Step.rotation frozen start).point middle * (Step.rotation middleFrozen middle).point finish).normSq := by
  dsimp only
  rewrite [coarse.composition_difference first second finish middleDomain finishDomain middle_eq]
  rewrite [Gram.quadrance, Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  have nonzero := finishDomain.2.2.ne'
  generalize factor_eq : scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) = factor at nonzero ⊢
  have cancel := Fraction.Field.mul_inv_cancel factor nonzero
  generalize point_eq : (Step.rotation frozen start).point finish -
    (Step.rotation frozen start).point middle * (Step.rotation middleFrozen middle).point finish = difference
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = initial ^ 2 * difference.normSq * ((factor * factor⁻¹) * (factor * factor⁻¹)) := by
      dsimp only [Canonical.normSq]
      ring1
    _ = _ := by rewrite [cancel]; ring1

/-- Two half-step generators have the genuine variation plus cubic rational-circle composition error. -/
theorem rotation_halves_le (frozen middleFrozen start span bound : Rational)
    (variation : (middleFrozen - frozen) ^ 2 ≤ bound) :
    ((Step.rotation frozen start).point (start + span) -
      (Step.rotation frozen start).point (start + span / 2) *
        (Step.rotation middleFrozen (start + span / 2)).point (start + span)).normSq ≤
      8 * ((span / 4) ^ 2 * bound +
        (-frozen * span / 2) ^ 2 * (-frozen * span / 4) ^ 2 * (-middleFrozen * span / 4) ^ 2) := by
  have halfQuarter : (2 : Rational)⁻¹ = 2 * (4 : Rational)⁻¹ := by decide
  have squareHalf : (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
  have firstParameter : -frozen * (start + span / 2 - start) / 2 = -frozen * span / 4 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = -frozen * span * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [squareHalf]; rfl
  have secondParameter : -middleFrozen * (start + span - (start + span / 2)) / 2 =
      -middleFrozen * span / 4 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct, halfQuarter]
    have twoQuarter : 4 * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹) = (4 : Rational)⁻¹ := by decide
    calc
      _ = -middleFrozen * span * (2 * (4 : Rational)⁻¹ -
        4 * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹)) := by ring1
      _ = _ := by rewrite [twoQuarter]; ring1
  rewrite [rotation_point, rotation_point, rotation_point, firstParameter, secondParameter,
    show -frozen * (start + span - start) / 2 = -frozen * span / 2 by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1]
  apply (Circle.product_difference_normSq_le _ _ _).trans
  have error : (-frozen * span / 2) * (1 - (-frozen * span / 4) * (-middleFrozen * span / 4)) -
      (-frozen * span / 4 + -middleFrozen * span / 4) =
        (span / 4) * (middleFrozen - frozen) -
          (-frozen * span / 2) * (-frozen * span / 4) * (-middleFrozen * span / 4) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct, halfQuarter]
    ring1
  rewrite [error]
  have square := Bounds.Square.add_sq_le_two ((span / 4) * (middleFrozen - frozen))
    (-((-frozen * span / 2) * (-frozen * span / 4) * (-middleFrozen * span / 4)))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct variation (Arithmetic.sq_nonneg_direct (span / 4))
  calc
    _ = 4 * ((span / 4) * (middleFrozen - frozen) +
        -((-frozen * span / 2) * (-frozen * span / 4) * (-middleFrozen * span / 4))) ^ 2 := by ring1
    _ ≤ 4 * (2 * (((span / 4) * (middleFrozen - frozen)) ^ 2 +
        (-((-frozen * span / 2) * (-frozen * span / 4) * (-middleFrozen * span / 4))) ^ 2)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide)
    _ = 8 * ((span / 4) ^ 2 * (middleFrozen - frozen) ^ 2 +
        (-frozen * span / 2) ^ 2 * (-frozen * span / 4) ^ 2 * (-middleFrozen * span / 4) ^ 2) := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_right_direct paid _) (by decide)

/-- Actual rational-circle composition at an arbitrary retained cut is bounded by genuine generator variation.

The three original angles use the actual start, cut and finish. Their exact
product identity separates the coefficient variation from the rational
circle's cubic composition term; no midpoint or endpoint equality is assumed.
-/
theorem rotation_cut_le (frozen middleFrozen start middle finish bound : Rational)
    (variation : (middleFrozen - frozen) ^ 2 ≤ bound) :
    ((Step.rotation frozen start).point finish -
      (Step.rotation frozen start).point middle * (Step.rotation middleFrozen middle).point finish).normSq ≤
      8 * (((finish - middle) / 2) ^ 2 * bound +
        (-frozen * (finish - start) / 2) ^ 2 * (-frozen * (middle - start) / 2) ^ 2 *
          (-middleFrozen * (finish - middle) / 2) ^ 2) := by
  rewrite [rotation_point, rotation_point, rotation_point]
  apply (Circle.product_difference_normSq_le _ _ _).trans
  have error : (-frozen * (finish - start) / 2) *
      (1 - (-frozen * (middle - start) / 2) * (-middleFrozen * (finish - middle) / 2)) -
      (-frozen * (middle - start) / 2 + -middleFrozen * (finish - middle) / 2) =
        ((finish - middle) / 2) * (middleFrozen - frozen) -
          (-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
            (-middleFrozen * (finish - middle) / 2) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [error]
  have square := Bounds.Square.add_sq_le_two (((finish - middle) / 2) * (middleFrozen - frozen))
    (-((-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
      (-middleFrozen * (finish - middle) / 2)))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct variation
    (Arithmetic.sq_nonneg_direct ((finish - middle) / 2))
  calc
    _ = 4 * (((finish - middle) / 2) * (middleFrozen - frozen) +
        -((-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
          (-middleFrozen * (finish - middle) / 2))) ^ 2 := by ring1
    _ ≤ 4 * (2 * ((((finish - middle) / 2) * (middleFrozen - frozen)) ^ 2 +
        (-((-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
          (-middleFrozen * (finish - middle) / 2))) ^ 2)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide)
    _ = 8 * (((finish - middle) / 2) ^ 2 * (middleFrozen - frozen) ^ 2 +
        (-frozen * (finish - start) / 2) ^ 2 * (-frozen * (middle - start) / 2) ^ 2 *
          (-middleFrozen * (finish - middle) / 2) ^ 2) := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_right_direct paid _) (by decide)

/-- Actual right-half interior readings obey the same endpoint allowance from their original generator bounds.

The retained cut is the actual midpoint. Genuine interval membership bounds
each truncated angle by its original whole-step angle size. The variation
and both generator bounds concern the original coefficient observations.
-/
theorem rotation_right_le (frozen middleFrozen start middle finish width variationBound valueBound : Rational)
    (widthNonnegative : 0 ≤ width) (midpoint : middle = start + width / 2)
    (lower : middle ≤ finish) (upper : finish ≤ start + width)
    (variation : (middleFrozen - frozen) ^ 2 ≤ (width / 2) ^ 2 * variationBound)
    (variationNonnegative : 0 ≤ variationBound) (valueNonnegative : 0 ≤ valueBound)
    (frozenBound : frozen ^ 2 ≤ valueBound) (middleBound : middleFrozen ^ 2 ≤ valueBound) :
    ((Step.rotation frozen start).point finish -
      (Step.rotation frozen start).point middle * (Step.rotation middleFrozen middle).point finish).normSq ≤
      8 * ((width / 4) ^ 2 * (width / 2) ^ 2 * variationBound +
        (width / 2) ^ 2 * (width / 4) ^ 4 * valueBound ^ 3) := by
  have halfNonnegative := Fraction.Order.Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 2 by decide)
  have leftLength : middle - start = width / 2 := by rewrite [midpoint]; ring1
  have totalNonnegative : 0 ≤ finish - start :=
    Arithmetic.sub_nonneg_direct ((Arithmetic.le_of_sub_nonneg_direct (leftLength.symm ▸ halfNonnegative)).trans lower)
  have totalUpper : finish - start ≤ width :=
    (Arithmetic.sub_le_sub_right_direct upper start).trans_eq (by ring1)
  have rightNonnegative := Arithmetic.sub_nonneg_direct lower
  have rightUpper : finish - middle ≤ width / 2 :=
    (Arithmetic.sub_le_sub_right_direct upper middle).trans_eq (by
      rewrite [midpoint]
      have halfSubtract : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = width * (1 - (2 : Rational)⁻¹) := by ring1
        _ = _ := by rewrite [halfSubtract]; rfl)
  have halfTotal := Arithmetic.pow_le_pow_direct
    (Fraction.Order.Field.div_nonneg_direct totalNonnegative (show (0 : Rational) ≤ 2 by decide))
    (Fraction.Order.Field.divide_mono totalUpper (show (0 : Rational) < 2 by decide)) 2
  have quarterRight : ((finish - middle) / 2) ^ 2 ≤ (width / 4) ^ 2 := Arithmetic.pow_le_pow_direct
    (Fraction.Order.Field.div_nonneg_direct rightNonnegative (show (0 : Rational) ≤ 2 by decide))
    ((Fraction.Order.Field.divide_mono rightUpper (show (0 : Rational) < 2 by decide)).trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      have halves : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide
      calc
        _ = width * ((2 : Rational)⁻¹) ^ 2 := by ring1
        _ = _ := by rewrite [halves]; rfl)) 2
  have quarterLeft : ((middle - start) / 2) ^ 2 = (width / 4) ^ 2 := by
    rewrite [leftLength]
    apply congrArg (· ^ 2)
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have halves : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide
    calc
      _ = width * ((2 : Rational)⁻¹) ^ 2 := by ring1
      _ = _ := by rewrite [halves]; rfl
  have firstTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct quarterRight
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2)) variationNonnegative)
  have generators := Arithmetic.mul_le_mul_direct
    (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct frozen) frozenBound 2) middleBound
    (Arithmetic.sq_nonneg_direct middleFrozen) (Arithmetic.pow_nonneg_direct valueNonnegative 2)
  have lengths := Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct halfTotal (Arithmetic.sq_nonneg_direct (width / 4)))
    quarterRight (Arithmetic.sq_nonneg_direct ((finish - middle) / 2))
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2))
      (Arithmetic.sq_nonneg_direct (width / 4)))
  have secondTerm := Arithmetic.mul_le_mul_direct lengths generators
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct frozen) 2)
      (Arithmetic.sq_nonneg_direct middleFrozen))
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2))
        (Arithmetic.sq_nonneg_direct (width / 4))) (Arithmetic.sq_nonneg_direct (width / 4)))
  apply (rotation_cut_le frozen middleFrozen start middle finish _ variation).trans
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (show (0 : Rational) ≤ 8 by decide)
  apply Arithmetic.add_le_add_direct (firstTerm.trans_eq (by ring1))
  calc
    _ = (((finish - start) / 2) ^ 2 * ((middle - start) / 2) ^ 2 * ((finish - middle) / 2) ^ 2) *
        ((frozen ^ 2) ^ 2 * middleFrozen ^ 2) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (((finish - start) / 2) ^ 2 * ((width / 4) ^ 2) * ((finish - middle) / 2) ^ 2) *
        ((frozen ^ 2) ^ 2 * middleFrozen ^ 2) := by rewrite [quarterLeft]; rfl
    _ ≤ _ := secondTerm
    _ = _ := by ring1

/-- The actual physical coarse/two-fine endpoint difference is paid by the same original coefficient secant.

The three original step caches retain the same path map, with their actual
initial and midpoint coefficient observations. The quotient-domain and
polynomial secant evidence derive the variation term rather than assuming a
transport refinement bound.
-/
theorem Values.refinement_le
    {scale : RationalFunction 2} {map : RationalMap}
    {initial middleInitial frozen middleFrozen start middle span : Rational}
    (coarse first : Values scale map initial frozen start)
    (second : Values scale map middleInitial middleFrozen middle)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential)
    (startDomain : Domain scale map start) (middleDomain : Domain scale map middle)
    (finishDomain : Domain scale map (start + span))
    (midpoint_eq : middle = start + span / 2)
    (middle_eq : middleInitial = scale.eval (Point.environment (map.eval ⟨middle, 0⟩)))
    (frozen_eq : frozen = Square.curveAngular scale source start)
    (middleFrozen_eq : middleFrozen = Square.curveAngular scale source middle)
    (expression : RationalPolynomial) (original : expression = angularExpression scale map) (floor bound : Rational)
    (bounds : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate middle)
      (Gaussian.Cast.Path.ofCoordinate start) floor bound) :
    let difference := coarse.curve.point (start + span) -
      first.curve.point middle * second.curve.point (start + span)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨start + span, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ ≤
        8 * initial ^ 2 * ((span / 4) ^ 2 * (span / 2) ^ 2 * (bound / (floor * floor)) +
          (-frozen * span / 2) ^ 2 * (-frozen * span / 4) ^ 2 * (-middleFrozen * span / 4) ^ 2) := by
  have variation : (middleFrozen - frozen) ^ 2 ≤ (span / 2) ^ 2 * (bound / (floor * floor)) := by
    rewrite [frozen_eq, middleFrozen_eq]
    have bound := angular_variation_bound scale path source middle start
      middleDomain startDomain expression original floor bound bounds
    have displacement : middle - start = span / 2 := by rewrite [midpoint_eq]; ring1
    exact bound.trans_eq (by rewrite [displacement]; rfl)
  dsimp only
  rewrite [coarse.composition_quadrance first second (start + span) middleDomain finishDomain middle_eq]
  rewrite [midpoint_eq]
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (rotation_halves_le frozen middleFrozen start span _ variation) (Arithmetic.sq_nonneg_direct initial)
  exact paid.trans_eq (by ring1)

/-- Uniform original quotient and secant certificates give an explicit fourth/sixth-order local refinement payment.

The finite numerator bounds are read at the original start and midpoint;
the original secant numerator pays their variation. All three physical step
owners are unchanged. This is a finite endpoint comparison, not a completed
transport or global filling certificate.
-/
theorem Values.refinement_uniform_le
    {scale : RationalFunction 2} {map : RationalMap}
    {initial middleInitial frozen middleFrozen start middle span : Rational}
    (coarse first : Values scale map initial frozen start)
    (second : Values scale map middleInitial middleFrozen middle)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential)
    (startDomain : Domain scale map start) (middleDomain : Domain scale map middle)
    (finishDomain : Domain scale map (start + span))
    (midpoint_eq : middle = start + span / 2)
    (middle_eq : middleInitial = scale.eval (Point.environment (map.eval ⟨middle, 0⟩)))
    (frozen_eq : frozen = Square.curveAngular scale source start)
    (middleFrozen_eq : middleFrozen = Square.curveAngular scale source middle)
    (expression : RationalPolynomial) (original : expression = angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate middle)
      (Gaussian.Cast.Path.ofCoordinate start) floor secantBound)
    (startValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate start) floor valueBound)
    (middleValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate middle) floor valueBound) :
    let difference := coarse.curve.point (start + span) -
      first.curve.point middle * second.curve.point (start + span)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨start + span, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ ≤
        8 * initial ^ 2 * ((span / 4) ^ 2 * (span / 2) ^ 2 * (secantBound / (floor * floor)) +
          (span / 2) ^ 2 * (span / 4) ^ 4 * (valueBound / floor) ^ 3) := by
  have frozenBound : frozen ^ 2 ≤ valueBound / floor := by
    rewrite [frozen_eq]
    exact angular_value_bound scale path source start startDomain expression original floor valueBound startValue
  have middleBound : middleFrozen ^ 2 ≤ valueBound / floor := by
    rewrite [middleFrozen_eq]
    exact angular_value_bound scale path source middle middleDomain expression original floor valueBound middleValue
  have nonnegative : 0 ≤ valueBound / floor := (Arithmetic.sq_nonneg_direct frozen).trans frozenBound
  have quartic := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct frozen) frozenBound 2
  have generators := Arithmetic.mul_le_mul_direct quartic middleBound
    (Arithmetic.sq_nonneg_direct middleFrozen) (Arithmetic.pow_nonneg_direct nonnegative 2)
  have spansNonnegative : 0 ≤ (span / 2) ^ 2 * (span / 4) ^ 4 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      ((Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (span / 4)) 2).trans_eq (by ring1))
  have productPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct generators spansNonnegative
  have freezing :
      (-frozen * span / 2) ^ 2 * (-frozen * span / 4) ^ 2 * (-middleFrozen * span / 4) ^ 2 ≤
        (span / 2) ^ 2 * (span / 4) ^ 4 * (valueBound / floor) ^ 3 := by
    calc
      _ = ((span / 2) ^ 2 * (span / 4) ^ 4) * ((frozen ^ 2) ^ 2 * middleFrozen ^ 2) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ ≤ _ := productPaid
      _ = _ := by ring1
  apply (coarse.refinement_le first second path source startDomain middleDomain finishDomain midpoint_eq
    middle_eq frozen_eq middleFrozen_eq expression original floor secantBound secant).trans
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) freezing)
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct initial))

namespace Gram

/-- Genuine generator variation controls the same positive-parameter rotation product at its actual retained cut.

The original three Cayley points retain the supplied determinant and true
start, cut and finish. Their exact product discrepancy separates coefficient
variation from the parameter-weighted cubic term without a restoring chart.
-/
theorem rotation_cut_le {determinant : Rational} (positive : 0 < determinant)
    (frozen middleFrozen start middle finish bound : Rational)
    (variation : (middleFrozen - frozen) ^ 2 ≤ bound) :
    ((⟨((rotation determinant frozen start).point finish).re,
      ((rotation determinant frozen start).point finish).im⟩ : Pair Rational determinant) -
    (⟨((rotation determinant frozen start).point middle).re,
      ((rotation determinant frozen start).point middle).im⟩ : Pair Rational determinant) *
      (⟨((rotation determinant middleFrozen middle).point finish).re,
      ((rotation determinant middleFrozen middle).point finish).im⟩ : Pair Rational determinant)).norm ≤
      8 * determinant * (((finish - middle) / 2) ^ 2 * bound +
        determinant ^ 2 * ((-frozen * (finish - start) / 2) ^ 2 * (-frozen * (middle - start) / 2) ^ 2 *
          (-middleFrozen * (finish - middle) / 2) ^ 2)) := by
  rewrite [rotation_point, rotation_point, rotation_point]
  apply (Circle.quadratic_product_difference_norm_le positive _ _ _).trans
  have error : (-frozen * (finish - start) / 2) *
      (1 - determinant * (-frozen * (middle - start) / 2) * (-middleFrozen * (finish - middle) / 2)) -
      (-frozen * (middle - start) / 2 + -middleFrozen * (finish - middle) / 2) =
        ((finish - middle) / 2) * (middleFrozen - frozen) -
          determinant * (-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
            (-middleFrozen * (finish - middle) / 2) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [error]
  have square := Bounds.Square.add_sq_le_two (((finish - middle) / 2) * (middleFrozen - frozen))
    (-(determinant * (-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
      (-middleFrozen * (finish - middle) / 2)))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct variation
    (Arithmetic.sq_nonneg_direct ((finish - middle) / 2))
  calc
    _ = 4 * determinant * (((finish - middle) / 2) * (middleFrozen - frozen) +
        -(determinant * (-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
          (-middleFrozen * (finish - middle) / 2))) ^ 2 := by ring1
    _ ≤ 4 * determinant * (2 * ((((finish - middle) / 2) * (middleFrozen - frozen)) ^ 2 +
        (-(determinant * (-frozen * (finish - start) / 2) * (-frozen * (middle - start) / 2) *
          (-middleFrozen * (finish - middle) / 2))) ^ 2)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct square
        (Arithmetic.mul_nonneg_direct (by decide) positive.le)
    _ = 8 * determinant * (((finish - middle) / 2) ^ 2 * (middleFrozen - frozen) ^ 2 +
        determinant ^ 2 * ((-frozen * (finish - start) / 2) ^ 2 * (-frozen * (middle - start) / 2) ^ 2 *
          (-middleFrozen * (finish - middle) / 2) ^ 2)) := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_right_direct paid _) (Arithmetic.mul_nonneg_direct (by decide) positive.le)

/-- The actual midpoint specialization retains its positive quadratic norm and determinant-weighted cubic error. -/
theorem rotation_halves_le {determinant : Rational} (positive : 0 < determinant)
    (frozen middleFrozen start span bound : Rational)
    (variation : (middleFrozen - frozen) ^ 2 ≤ bound) :
    ((⟨((rotation determinant frozen start).point (start + span)).re,
      ((rotation determinant frozen start).point (start + span)).im⟩ : Pair Rational determinant) -
    (⟨((rotation determinant frozen start).point (start + span / 2)).re,
      ((rotation determinant frozen start).point (start + span / 2)).im⟩ : Pair Rational determinant) *
      (⟨((rotation determinant middleFrozen (start + span / 2)).point (start + span)).re,
      ((rotation determinant middleFrozen (start + span / 2)).point (start + span)).im⟩ :
        Pair Rational determinant)).norm ≤
      8 * determinant * ((span / 4) ^ 2 * bound + determinant ^ 2 *
        ((-frozen * span / 2) ^ 2 * (-frozen * span / 4) ^ 2 * (-middleFrozen * span / 4) ^ 2)) := by
  apply (rotation_cut_le positive frozen middleFrozen start (start + span / 2)
    (start + span) bound variation).trans_eq
  have halfSubtract : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
  have halves : (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
  have totalLength : start + span - start = span := by ring1
  have leftLength : start + span / 2 - start = span / 2 := by ring1
  have rightLength : start + span - (start + span / 2) = span / 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = span * (1 - (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [halfSubtract]; rfl
  have quarter : (span / 2) / 2 = span / 4 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = span * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [halves]; rfl
  have generator (coefficient : Rational) : -coefficient * (span / 2) / 2 = -coefficient * span / 4 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = -coefficient * span * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [halves]; rfl
  rewrite [totalLength, leftLength, rightLength, quarter, generator frozen, generator middleFrozen]
  rfl

/-- Actual right-half times obey the same retained positive-parameter endpoint allowance.

The cut is the actual midpoint of a nonnegative width. Supplied bounds
concern the original frozen generators; genuine interval membership bounds
the truncated angles, including the determinant-squared cubic correction.
-/
theorem rotation_right_le {determinant : Rational} (positive : 0 < determinant)
    (frozen middleFrozen start middle finish width variationBound valueBound : Rational)
    (widthNonnegative : 0 ≤ width) (midpoint : middle = start + width / 2)
    (lower : middle ≤ finish) (upper : finish ≤ start + width)
    (variation : (middleFrozen - frozen) ^ 2 ≤ (width / 2) ^ 2 * variationBound)
    (variationNonnegative : 0 ≤ variationBound) (valueNonnegative : 0 ≤ valueBound)
    (frozenBound : frozen ^ 2 ≤ valueBound) (middleBound : middleFrozen ^ 2 ≤ valueBound) :
    ((⟨((rotation determinant frozen start).point finish).re,
      ((rotation determinant frozen start).point finish).im⟩ : Pair Rational determinant) -
    (⟨((rotation determinant frozen start).point middle).re,
      ((rotation determinant frozen start).point middle).im⟩ : Pair Rational determinant) *
      (⟨((rotation determinant middleFrozen middle).point finish).re,
      ((rotation determinant middleFrozen middle).point finish).im⟩ : Pair Rational determinant)).norm ≤
      8 * determinant * ((width / 4) ^ 2 * (width / 2) ^ 2 * variationBound +
        determinant ^ 2 * ((width / 2) ^ 2 * (width / 4) ^ 4 * valueBound ^ 3)) := by
  have halfNonnegative := Fraction.Order.Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 2 by decide)
  have leftLength : middle - start = width / 2 := by rewrite [midpoint]; ring1
  have totalNonnegative : 0 ≤ finish - start :=
    Arithmetic.sub_nonneg_direct ((Arithmetic.le_of_sub_nonneg_direct (leftLength.symm ▸ halfNonnegative)).trans lower)
  have totalUpper : finish - start ≤ width :=
    (Arithmetic.sub_le_sub_right_direct upper start).trans_eq (by ring1)
  have rightNonnegative := Arithmetic.sub_nonneg_direct lower
  have rightUpper : finish - middle ≤ width / 2 :=
    (Arithmetic.sub_le_sub_right_direct upper middle).trans_eq (by
      rewrite [midpoint]
      have halfSubtract : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = width * (1 - (2 : Rational)⁻¹) := by ring1
        _ = _ := by rewrite [halfSubtract]; rfl)
  have halfTotal := Arithmetic.pow_le_pow_direct
    (Fraction.Order.Field.div_nonneg_direct totalNonnegative (show (0 : Rational) ≤ 2 by decide))
    (Fraction.Order.Field.divide_mono totalUpper (show (0 : Rational) < 2 by decide)) 2
  have quarterRight : ((finish - middle) / 2) ^ 2 ≤ (width / 4) ^ 2 := Arithmetic.pow_le_pow_direct
    (Fraction.Order.Field.div_nonneg_direct rightNonnegative (show (0 : Rational) ≤ 2 by decide))
    ((Fraction.Order.Field.divide_mono rightUpper (show (0 : Rational) < 2 by decide)).trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      have halves : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide
      calc
        _ = width * ((2 : Rational)⁻¹) ^ 2 := by ring1
        _ = _ := by rewrite [halves]; rfl)) 2
  have quarterLeft : ((middle - start) / 2) ^ 2 = (width / 4) ^ 2 := by
    rewrite [leftLength]
    apply congrArg (· ^ 2)
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have halves : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide
    calc
      _ = width * ((2 : Rational)⁻¹) ^ 2 := by ring1
      _ = _ := by rewrite [halves]; rfl
  have firstTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct quarterRight
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2)) variationNonnegative)
  have generators := Arithmetic.mul_le_mul_direct
    (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct frozen) frozenBound 2) middleBound
    (Arithmetic.sq_nonneg_direct middleFrozen) (Arithmetic.pow_nonneg_direct valueNonnegative 2)
  have lengths := Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct halfTotal (Arithmetic.sq_nonneg_direct (width / 4)))
    quarterRight (Arithmetic.sq_nonneg_direct ((finish - middle) / 2))
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2))
      (Arithmetic.sq_nonneg_direct (width / 4)))
  have secondTerm := Arithmetic.mul_le_mul_direct lengths generators
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct frozen) 2)
      (Arithmetic.sq_nonneg_direct middleFrozen))
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (width / 2))
        (Arithmetic.sq_nonneg_direct (width / 4))) (Arithmetic.sq_nonneg_direct (width / 4)))
  apply (rotation_cut_le positive frozen middleFrozen start middle finish _ variation).trans
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _
    (Arithmetic.mul_nonneg_direct (by decide) positive.le)
  apply Arithmetic.add_le_add_direct (firstTerm.trans_eq (by ring1))
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Arithmetic.sq_nonneg_direct determinant)
  calc
    _ = (((finish - start) / 2) ^ 2 * ((middle - start) / 2) ^ 2 * ((finish - middle) / 2) ^ 2) *
        ((frozen ^ 2) ^ 2 * middleFrozen ^ 2) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (((finish - start) / 2) ^ 2 * ((width / 4) ^ 2) * ((finish - middle) / 2) ^ 2) *
        ((frozen ^ 2) ^ 2 * middleFrozen ^ 2) := by rewrite [quarterLeft]; rfl
    _ ≤ _ := secondTerm
    _ = _ := by ring1

/-- Actual quotient and secant certificates pay the midpoint quadratic rotation error of the same frozen readings.

Both generator values are exact reads of the supplied original rational
expression at the true start and midpoint. Its actual numerator bounds,
positive denominator floors and polynomial secant kernel derive the fourth-
and sixth-order allowance; no variation or transport residual is assumed.
-/
theorem rotation_halves_uniform_le {determinant : Rational} (positive : 0 < determinant)
    (frozen middleFrozen start span : Rational) (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational)
    (startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate start))
    (middleDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate (start + span / 2)))
    (frozenOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate start) = (⟨frozen, 0⟩ : Canonical))
    (middleOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate (start + span / 2)) =
      (⟨middleFrozen, 0⟩ : Canonical))
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate (start + span / 2))
      (Gaussian.Cast.Path.ofCoordinate start) floor secantBound)
    (startValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate start) floor valueBound)
    (middleValue : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate (start + span / 2)) floor valueBound) :
    ((⟨((rotation determinant frozen start).point (start + span)).re,
        ((rotation determinant frozen start).point (start + span)).im⟩ : Pair Rational determinant) -
      (⟨((rotation determinant frozen start).point (start + span / 2)).re,
        ((rotation determinant frozen start).point (start + span / 2)).im⟩ : Pair Rational determinant) *
        ⟨((rotation determinant middleFrozen (start + span / 2)).point (start + span)).re,
          ((rotation determinant middleFrozen (start + span / 2)).point (start + span)).im⟩).norm ≤
      8 * determinant * ((span / 4) ^ 2 * (span / 2) ^ 2 * (secantBound / (floor * floor)) +
        determinant ^ 2 * ((span / 2) ^ 2 * (span / 4) ^ 4 * (valueBound / floor) ^ 3)) := by
  have frozenBound : frozen ^ 2 ≤ valueBound / floor := by
    have bounded := expression.eval_normSq_le _ startDefined floor valueBound
      startValue.1 startValue.2.1 startValue.2.2
    rewrite [frozenOriginal] at bounded
    change frozen * frozen + 0 * 0 ≤ _ at bounded
    exact (show frozen ^ 2 = frozen * frozen + 0 * 0 by ring1).trans_le bounded
  have middleBound : middleFrozen ^ 2 ≤ valueBound / floor := by
    have bounded := expression.eval_normSq_le _ middleDefined floor valueBound
      middleValue.1 middleValue.2.1 middleValue.2.2
    rewrite [middleOriginal] at bounded
    change middleFrozen * middleFrozen + 0 * 0 ≤ _ at bounded
    exact (show middleFrozen ^ 2 = middleFrozen * middleFrozen + 0 * 0 by ring1).trans_le bounded
  have variation : (middleFrozen - frozen) ^ 2 ≤ (span / 2) ^ 2 * (secantBound / (floor * floor)) := by
    have kernelBound := expression.kernel_normSq_le _ _ middleDefined startDefined floor secantBound
      secant.1 secant.2.1 secant.2.2.1 secant.2.2.2
    have bounded := expression.difference_normSq_le _ _ middleDefined startDefined _ kernelBound
    rewrite [middleOriginal, frozenOriginal] at bounded
    change (middleFrozen - frozen) * (middleFrozen - frozen) + (0 - 0) * (0 - 0) ≤
      (((start + span / 2) - start) * ((start + span / 2) - start) + (0 - 0) * (0 - 0)) * _ at bounded
    calc
      _ = _ := by ring1
      _ ≤ _ := bounded
      _ = _ := by ring1
  have nonnegative : 0 ≤ valueBound / floor := (Arithmetic.sq_nonneg_direct frozen).trans frozenBound
  have quartic := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct frozen) frozenBound 2
  have generators := Arithmetic.mul_le_mul_direct quartic middleBound
    (Arithmetic.sq_nonneg_direct middleFrozen) (Arithmetic.pow_nonneg_direct nonnegative 2)
  have spansNonnegative : 0 ≤ (span / 2) ^ 2 * (span / 4) ^ 4 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      ((Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (span / 4)) 2).trans_eq (by ring1))
  have productPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct generators spansNonnegative
  have freezing :
      (-frozen * span / 2) ^ 2 * (-frozen * span / 4) ^ 2 * (-middleFrozen * span / 4) ^ 2 ≤
        (span / 2) ^ 2 * (span / 4) ^ 4 * (valueBound / floor) ^ 3 := by
    calc
      _ = ((span / 2) ^ 2 * (span / 4) ^ 4) * ((frozen ^ 2) ^ 2 * middleFrozen ^ 2) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ ≤ _ := productPaid
      _ = _ := by ring1
  apply (rotation_halves_le positive frozen middleFrozen start span _ variation).trans
  have firstTerm : (span / 4) ^ 2 * ((span / 2) ^ 2 * (secantBound / (floor * floor))) ≤
      (span / 4) ^ 2 * (span / 2) ^ 2 * (secantBound / (floor * floor)) :=
    (Fraction.Order.Basic.le_refl _).trans_eq (by ring1)
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct firstTerm
      (Arithmetic.mul_le_mul_of_nonneg_left_direct freezing (Arithmetic.sq_nonneg_direct determinant)))
    (Arithmetic.mul_nonneg_direct (by decide) positive.le)

end Gram

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step
