module

public import Purelib.RootIsolation.Power.Frame.Preparation
public import Purelib.RootIsolation.Newton.Restart.Separated.Radius
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Monotonicity
import Purelib.Polynomial.Clearance.Box.Interior
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Geometry.Rational.Box.Interior
import Purelib.RootIsolation.Power.Track.Comparison
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Clearance.Box.Line
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Newton.Restart

/-! Common power-frame preparation consumes positive scalar radicand bounds.
The original numerical caches, owner preparations and root-program rows
serve both polynomial affine paths and reciprocal coordinate paths. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}

/-- The common coefficient root-radius ceiling from a displayed radicand quadrance ceiling. -/
@[expose] def rootRadius (degree : Nat.Positive.RootDegree) (upper : Fraction.Rational) : Fraction.Rational :=
  (degree.value : Fraction.Rational) * upper + 1

/-- The common coefficient root-radius ceiling is positive for a positive radicand ceiling. -/
theorem rootRadius_positive (degree : Nat.Positive.RootDegree) {upper : Fraction.Rational} (positive : 0 < upper) :
    0 < rootRadius degree upper := by
  have product := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le degree.value)) positive.le
  have bounded := Order.Arithmetic.add_le_add_right_direct product (1 : Fraction.Rational)
  rewrite [Fraction.Field.zero_add] at bounded
  exact (show (0 : Fraction.Rational) < 1 by decide).trans_le bounded

/-- The common unpadded root square for all radicands below the retained ceiling. -/
@[expose] def innerBox (degree : Nat.Positive.RootDegree) (upper : Fraction.Rational) (positive : 0 < upper) : Box :=
  Box.symmetric (rootRadius degree upper) (rootRadius_positive degree positive).le

/-- The same common root square with one unit of padding on each side. -/
@[expose] def rootBox (degree : Nat.Positive.RootDegree) (upper : Fraction.Rational) (positive : 0 < upper) : Box :=
  Box.symmetric (rootRadius degree upper + 1) (by
    have nonnegative := Order.Arithmetic.add_le_add_direct (rootRadius_positive degree positive).le
      (show (0 : Fraction.Rational) ≤ 1 by decide)
    rewrite [Fraction.Field.zero_add] at nonnegative
    exact nonnegative)

/-- The clipped positive derivative margin from a displayed radicand quadrance floor. -/
@[expose] def margin (lowerBound : Fraction.Rational) : Fraction.Rational := min (1 / 8) (lowerBound / 4)

/-- A positive displayed floor gives the same positive clipped derivative margin. -/
theorem margin_positive {lowerBound : Fraction.Rational} (positive : 0 < lowerBound) :
    0 < margin lowerBound := Fraction.Order.Basic.lt_min (by decide)
  (Fraction.Order.Field.div_pos_direct positive (by decide))

set_option genInjectivity false in
/-- Retained positive lower and upper radicand quadrance bounds matching their scalar indices. -/
structure ScalarRange (lowerBound ceiling : Fraction.Rational) where
  /-- The actual retained radicand quadrance floor. -/
  lower : Fraction.Rational
  /-- The actual retained floor is positive. -/
  lower_positive : 0 < lower
  /-- The retained floor is the same displayed scalar index. -/
  lower_eq : lower = lowerBound
  /-- The retained radicand quadrance ceiling. -/
  upper : Fraction.Rational
  /-- The retained evaluation ceiling is positive. -/
  upper_positive : 0 < upper
  /-- The retained ceiling is the supplied same numerical bound. -/
  upper_eq : upper = ceiling

constructive_injectivity ScalarRange

set_option genInjectivity false in
/-- Defining slope, Taylor, derivative, radius and clearance-bound equations for `Budget`. -/
structure BudgetLaws (lowerBound ceiling : Fraction.Rational) (degree : Nat.Positive.RootDegree)
    (range : ScalarRange lowerBound ceiling) (lipschitz taylor derivative radius bound : Fraction.Rational) :
    Prop where
  /-- The slope cache is computed once on the same padded root box. -/
  lipschitz_eq : lipschitz = Bounds.Box.denseLipschitzBound
    (Power.Gaussian.rootPolynomial 0 degree) (rootBox degree range.upper range.upper_positive)
  /-- The Taylor cache is computed once on the same padded root box. -/
  taylor_eq : taylor = Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 degree) (rootBox degree range.upper range.upper_positive)
  /-- The derivative cache uses the same formal derivative on the same padded root box. -/
  derivative_eq : derivative = Bounds.Box.denseEvalNormMajorant
    (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree))
    (rootBox degree range.upper range.upper_positive)
  /-- The radius pays the same displayed margin and retained Taylor bound. -/
  radius_eq : radius = Separated.Radius.ofBounds (margin range.lower) taylor
  /-- The common clearance uses the same cached radius, Taylor coefficient and derivative majorant. -/
  bound_eq : bound = (margin range.lower * radius ^ 2 - 36 * taylor * (radius ^ 2) ^ 2) ^ 2 /
    (4 * (2 * derivative * radius ^ 2))

set_option genInjectivity false in
/-- Retained numerical bounds and a common root-preparation radius for nonzero power radicands.

The displayed quadrance floor, ceiling and power degree remain indices.
Every original scalar cache keeps its defining equation on the same common
root box; coordinate queries consume these values without rescanning coefficients.
-/
structure Budget (lowerBound ceiling : Fraction.Rational) (degree : Nat.Positive.RootDegree) where
  /-- The retained positive lower and upper radicand quadrance bounds. -/
  range : ScalarRange lowerBound ceiling
  /-- The retained common power-polynomial slope bound. -/
  lipschitz : Fraction.Rational
  /-- The retained common power-polynomial Taylor-remainder bound. -/
  taylor : Fraction.Rational
  /-- The retained common derivative evaluation majorant. -/
  derivative : Fraction.Rational
  /-- The retained common positive-radius construction. -/
  radius : Fraction.Rational
  /-- The retained common positive boundary-clearance formula. -/
  bound : Fraction.Rational
  /-- Defining equations for the five cached numerical bounds. -/
  laws : BudgetLaws lowerBound ceiling degree range lipschitz taylor derivative radius bound

constructive_injectivity Budget

namespace Budget

/-- The slope cache is computed once on the same padded root box. -/
theorem lipschitz_eq (budget : Budget lowerBound ceiling degree) :
    budget.lipschitz = Bounds.Box.denseLipschitzBound
      (Power.Gaussian.rootPolynomial 0 degree) (rootBox degree budget.range.upper budget.range.upper_positive) :=
  budget.laws.lipschitz_eq

/-- The Taylor cache is computed once on the same padded root box. -/
theorem taylor_eq (budget : Budget lowerBound ceiling degree) :
    budget.taylor = Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 degree) (rootBox degree budget.range.upper budget.range.upper_positive) :=
  budget.laws.taylor_eq

/-- The derivative cache uses the same formal derivative on the same padded root box. -/
theorem derivative_eq (budget : Budget lowerBound ceiling degree) :
    budget.derivative = Bounds.Box.denseEvalNormMajorant
      (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree))
      (rootBox degree budget.range.upper budget.range.upper_positive) :=
  budget.laws.derivative_eq

/-- The radius pays the same displayed margin and retained Taylor bound. -/
theorem radius_eq (budget : Budget lowerBound ceiling degree) :
    budget.radius = Separated.Radius.ofBounds (margin budget.range.lower) budget.taylor :=
  budget.laws.radius_eq

/-- The common clearance uses the same cached radius, Taylor coefficient and derivative majorant. -/
theorem bound_eq (budget : Budget lowerBound ceiling degree) :
    budget.bound = (margin budget.range.lower * budget.radius ^ 2 - 36 * budget.taylor * (budget.radius ^ 2) ^ 2) ^ 2 /
      (4 * (2 * budget.derivative * budget.radius ^ 2)) :=
  budget.laws.bound_eq

/-- The actual retained radicand quadrance floor. -/
@[expose] def lower (budget : Budget lowerBound ceiling degree) : Fraction.Rational :=
  budget.range.lower

/-- The actual retained floor is positive. -/
theorem lower_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.lower :=
  budget.range.lower_positive

/-- The retained floor is the same displayed scalar index. -/
theorem lower_eq (budget : Budget lowerBound ceiling degree) : budget.lower = lowerBound :=
  budget.range.lower_eq

/-- The retained radicand quadrance ceiling. -/
@[expose] def upper (budget : Budget lowerBound ceiling degree) : Fraction.Rational :=
  budget.range.upper

/-- The retained evaluation ceiling is positive. -/
theorem upper_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.upper :=
  budget.range.upper_positive

/-- The retained ceiling is the supplied same numerical bound. -/
theorem upper_eq (budget : Budget lowerBound ceiling degree) : budget.upper = ceiling :=
  budget.range.upper_eq

/-- Compute the original common preparation caches once from positive lower and upper radicand bounds.

The same reference power polynomial, padded root box, slope, Taylor and
derivative bounds determine the original radius and boundary formula.
The supplied scalars are values; no path or synthetic clearance owner is constructed.
-/
def ofBounds (lowerBound : Fraction.Rational) (lowerPositive : 0 < lowerBound)
    (ceiling : Fraction.Rational) (ceilingPositive : 0 < ceiling) (degree : Nat.Positive.RootDegree) :
    Budget lowerBound ceiling degree :=
  let ambient := rootBox degree ceiling ceilingPositive
  let reference := Power.Gaussian.rootPolynomial 0 degree
  let lipschitz := Bounds.Box.denseLipschitzBound reference ambient
  let taylor := Bounds.Box.Taylor.denseTaylorRemainderBound reference ambient
  let derivative := Bounds.Box.denseEvalNormMajorant (Dense.Gaussian.GCD.derivative reference) ambient
  let radius := Separated.Radius.ofBounds (margin lowerBound) taylor
  let bound := (margin lowerBound * radius ^ 2 - 36 * taylor * (radius ^ 2) ^ 2) ^ 2 /
    (4 * (2 * derivative * radius ^ 2))
  ⟨⟨lowerBound, lowerPositive, rfl, ceiling, ceilingPositive, rfl⟩, lipschitz, taylor,
    derivative, radius, bound, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The retained scalar budget's same common padded root ambient. -/
@[expose] def ambient (budget : Budget lowerBound ceiling degree) : Box :=
  rootBox degree budget.upper budget.upper_positive

/-- Reuse the same displayed derivative margin at any radicand paying its same retained quadrance floor. -/
@[expose] def separationAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) budget.ambient :=
  Power.Gaussian.DerivativeSeparation.parameterDerivativeSeparation
    budget.lower budget.lower_positive (budget.lower_eq.trans_le lower) degree budget.ambient

/-- Every actual radicand preparation uses the same retained clipped derivative margin. -/
theorem separationAt_margin (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) :
    (budget.separationAt parameter lower).margin = margin budget.lower := rfl

/-- The stored slope cache is the actual power-polynomial bound at every radicand. -/
theorem lipschitzAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical) :
    budget.lipschitz = Bounds.Box.denseLipschitzBound
      (Power.Gaussian.rootPolynomial parameter degree) budget.ambient :=
  budget.lipschitz_eq.trans (Power.Bounds.denseLipschitzBound_polynomial_eq 0 parameter degree budget.ambient)

/-- The stored Taylor cache is the actual power-polynomial bound at every radicand. -/
theorem taylorAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical) :
    budget.taylor = Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial parameter degree) budget.ambient :=
  budget.taylor_eq.trans (Power.Bounds.denseTaylorRemainderBound_polynomial_eq 0 parameter degree budget.ambient)

/-- The retained common Taylor-remainder cache is positive. -/
theorem taylor_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.taylor := by
  rewrite [budget.taylor_eq]
  exact Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _

/-- The retained common preparation radius is positive. -/
theorem radius_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.radius := by
  rewrite [budget.radius_eq]
  exact Separated.Radius.positive (margin_positive budget.lower_positive) budget.taylor_positive

/-- The stored radius pays the Taylor request at every radicand meeting the same original quadrance floor. -/
theorem taylorSmallAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) :
    2 * (36 * Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial parameter degree) budget.ambient * budget.radius ^ 2) ≤
        (budget.separationAt parameter lower).margin := by
  change 2 * (36 * _ * budget.radius ^ 2) ≤ margin budget.lower
  rewrite [← budget.taylorAt parameter, budget.radius_eq]
  exact Separated.Radius.taylorSmall (margin_positive budget.lower_positive) budget.taylor_positive

/-- The stored radius pays the derivative uniqueness request at every radicand meeting the original floor. -/
theorem radiusSmallAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) :
    32 * budget.radius ^ 2 <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold budget.ambient
        (budget.separationAt parameter lower) := by
  change 32 * budget.radius ^ 2 < margin budget.lower / (8 * _)
  rewrite [← budget.taylorAt parameter, budget.radius_eq]
  exact Separated.Radius.uniquenessSmall (margin_positive budget.lower_positive) budget.taylor_positive

/-- The same stored radius supports a thirty-two-fold square below the common derivative uniqueness threshold. -/
theorem radiusExpandedSmallAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) :
    8 * (32 * budget.radius) ^ 2 <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold budget.ambient
        (budget.separationAt parameter lower) := by
  have taylorFloor : (1 : Fraction.Rational) ≤ budget.taylor := by
    rewrite [budget.taylor_eq]
    exact Fraction.Order.Basic.le_max_left _ _
  change 8 * (32 * budget.radius) ^ 2 < margin budget.lower / (8 * _)
  rewrite [← budget.taylorAt parameter, budget.radius_eq]
  exact Separated.Radius.expandedUniquenessSmall (margin_positive budget.lower_positive)
    (Fraction.Order.Basic.min_le_left _ _) taylorFloor

/-- Prepare a supplied original frame at a radicand meeting the same stored lower and upper quadrance bounds.

The retained scalar bounds remain the numerical-cache owner. The supplied
quadrance bounds pay its common derivative and root-box requests. Padding
supplies all side margins, and the stored radius and slope cache serve
every same original root occurrence.
-/
@[expose] def prepareAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) :
    Preparation frame (budget.separationAt parameter lower) := by
  have twiceSmall : 2 * budget.radius < 1 := by
    rewrite [budget.radius_eq]
    exact Separated.Radius.twice_small
  let inner := innerBox degree budget.upper budget.upper_positive
  have leftMargin : budget.ambient.xLower + 2 * budget.radius < inner.xLower := by
    change -(rootRadius degree budget.upper + 1) + 2 * budget.radius < -rootRadius degree budget.upper
    have shifted := Order.Arithmetic.add_lt_add_right_direct twiceSmall
      (-(rootRadius degree budget.upper + 1))
    calc
      -(rootRadius degree budget.upper + 1) + 2 * budget.radius =
          2 * budget.radius + -(rootRadius degree budget.upper + 1) := Fraction.Field.add_comm _ _
      _ < 1 + -(rootRadius degree budget.upper + 1) := shifted
      _ = -rootRadius degree budget.upper := by ring1
  have rightMargin : inner.xUpper + 2 * budget.radius < budget.ambient.xUpper := by
    change rootRadius degree budget.upper + 2 * budget.radius < rootRadius degree budget.upper + 1
    exact Order.Arithmetic.add_lt_add_left_direct twiceSmall _
  have globalRefines : (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
      (Power.Gaussian.rootPolynomial parameter degree)).Refines inner := by
    have radii := Power.Bounds.denseLargeSquareRadius_le_of_parameter_bound upper degree
    exact ⟨Order.Arithmetic.neg_le_neg_direct radii, radii,
      Order.Arithmetic.neg_le_neg_direct radii, radii⟩
  exact Preparation.ofRadius frame (budget.separationAt parameter lower) inner
    (fun index => (supported index).trans globalRefines)
    budget.lipschitz (budget.lipschitzAt parameter) budget.radius budget.radius_positive
    (budget.radiusSmallAt parameter lower) leftMargin rightMargin leftMargin rightMargin
    (budget.taylorSmallAt parameter lower)

/-- Every reused radicand preparation retains exactly the same stored numerical radius. -/
theorem prepareAt_radius (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) :
    (budget.prepareAt parameter lower upper frame supported).radius = budget.radius := rfl

/-- The retained derivative majorant is positive. -/
theorem derivative_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.derivative := by
  rewrite [budget.derivative_eq]
  exact Bounds.Box.denseEvalNormMajorant_pos _ _

/-- The retained derivative cache bounds the same formal derivative at every radicand. -/
theorem derivativeAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical) :
    budget.derivative = Bounds.Box.denseEvalNormMajorant
      (Dense.Gaussian.GCD.derivative
        (Power.Gaussian.rootPolynomial parameter degree))
      budget.ambient := by
  rewrite [budget.derivative_eq, Power.Gaussian.derivative_polynomial_eq
    0 parameter degree]
  rfl

/-- The retained Newton dominance numerator is positive for the same common radius.

The original doubled Taylor allowance makes its Taylor error strictly
smaller than the positive clipped margin. Multiplication by the same
positive radius quadrance gives the retained dominance numerator.
-/
theorem dominance_positive (budget : Budget lowerBound ceiling degree) :
    0 < margin budget.lower * budget.radius ^ 2 - 36 * budget.taylor * (budget.radius ^ 2) ^ 2 := by
  let error := 36 * budget.taylor * budget.radius ^ 2
  have squarePositive : 0 < budget.radius ^ 2 :=
    Order.Arithmetic.pow_pos_direct budget.radius_positive 2
  have errorPositive : 0 < error := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 36) (by decide)) budget.taylor_positive) squarePositive
  have paid : 2 * error ≤ margin budget.lower := by
    change 2 * (36 * budget.taylor * budget.radius ^ 2) ≤ margin budget.lower
    rewrite [budget.radius_eq]
    exact Separated.Radius.taylorSmall
      (margin_positive budget.lower_positive) budget.taylor_positive
  have strict := Order.Arithmetic.mul_lt_mul_of_pos_right_direct
    (show (1 : Fraction.Rational) < 2 by decide) errorPositive
  have errorSmall : error < margin budget.lower :=
    (Fraction.Field.one_mul error).symm.trans_lt (strict.trans_le paid)
  have positive := Order.Arithmetic.mul_pos_direct squarePositive
    (Order.Arithmetic.sub_pos_direct errorSmall)
  exact positive.trans_eq (by dsimp only [error]; ring1)

/-- The retained common boundary margin is strictly positive for the retained scalar bounds. -/
theorem bound_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.bound := by
  rewrite [budget.bound_eq]
  exact Fraction.Order.Field.div_pos_direct (Order.Arithmetic.pow_pos_direct budget.dominance_positive 2)
    (Order.Arithmetic.mul_pos_direct (by decide)
      (Order.Arithmetic.mul_pos_direct
        (Order.Arithmetic.mul_pos_direct (by decide) budget.derivative_positive)
        (Order.Arithmetic.pow_pos_direct budget.radius_positive 2)))

/-- The original common power-polynomial slope cache is strictly positive. -/
theorem lipschitz_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.lipschitz :=
  Eq.mpr (congrArg (fun value : Fraction.Rational => 0 < value) (budget.lipschitzAt 0))
    (Bounds.Box.denseLipschitzBound_pos
      (Power.Gaussian.rootPolynomial 0 degree) budget.ambient)

/-- One common source-strip width computed from the retained boundary clearance and slope.

The cap at one and clearance-to-slope ratio use the same original scalar
budget. The width is independent of the actual radicand, root label and
prepared source box.
-/
def sourceStrip (budget : Budget lowerBound ceiling degree) : Fraction.Rational :=
  min 1 (budget.bound / (4 * budget.lipschitz))

/-- The retained positive clearance and slope give a strictly positive common source strip. -/
theorem sourceStrip_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.sourceStrip :=
  Fraction.Order.Basic.lt_min (by decide +kernel)
    (Fraction.Order.Field.div_pos_direct budget.bound_positive
      (Order.Arithmetic.mul_pos_direct (by decide +kernel) budget.lipschitz_positive))

/-- The original continuation clearance is at most one sixty-fourth of the same derivative margin.

The exact cached numerator is bounded by its linear part. The original
radius cap, clipped margin and derivative-majorant floor pay the denominator
comparison without another numerical search or preparation.
-/
theorem bound_small (budget : Budget lowerBound ceiling degree) : budget.bound ≤ margin budget.lower / 64 := by
  let bound := margin budget.lower
  let square := budget.radius ^ 2
  let gap := bound * square - 36 * budget.taylor * square ^ 2
  let denominator := 4 * (2 * budget.derivative * square)
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  have squarePositive : 0 < square := Order.Arithmetic.pow_pos_direct budget.radius_positive 2
  have denominatorPositive : 0 < denominator := Order.Arithmetic.mul_pos_direct (by decide)
    (Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.mul_pos_direct (by decide) budget.derivative_positive) squarePositive)
  have marginCap : bound ≤ 1 := (Fraction.Order.Basic.min_le_left _ _).trans (by decide)
  have radiusCap : budget.radius ≤ (1 / 8 : Fraction.Rational) := by
    rewrite [budget.radius_eq]
    exact Separated.Radius.le_eighth _ _
  have radiusOne : budget.radius ≤ 1 := radiusCap.trans (by decide)
  have squareCap : square ≤ 1 / 8 := by
    change budget.radius ^ 2 ≤ 1 / 8
    rewrite [pow_two]
    exact ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusOne budget.radius_positive.le).trans_eq
      (Fraction.Field.one_mul budget.radius)).trans radiusCap
  have derivativeFloor : (1 : Fraction.Rational) ≤ budget.derivative := by
    rewrite [budget.derivative_eq]
    exact Fraction.Order.Basic.le_max_left _ _
  have gapUpper : gap ≤ bound * square :=
    (Order.Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _)
      (Order.Arithmetic.mul_nonneg_direct
        (Order.Arithmetic.mul_nonneg_direct
          (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le 36)) budget.taylor_positive.le)
        (Order.Arithmetic.sq_nonneg_direct square))).trans_eq (by ring1)
  have scalarBound : 64 * bound * square ≤ 8 * budget.derivative := by
    calc
      64 * bound * square ≤ 64 * 1 * square :=
        Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct marginCap sixtyFourPositive.le) squarePositive.le
      _ ≤ 64 * 1 * (1 / 8) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareCap
          (Order.Arithmetic.mul_nonneg_direct sixtyFourPositive.le (by decide))
      _ = 8 := by
        have cancellation := Fraction.Field.div_mul_cancel_of_ne (1 : Fraction.Rational) 8 (by decide)
        exact (show (64 : Fraction.Rational) * 1 * (1 / 8) = ((1 / 8) * 8) * 8 by ring1).trans
          ((congrArg (fun value : Fraction.Rational => value * 8) cancellation).trans (Fraction.Field.one_mul _))
      _ = 8 * 1 := (Fraction.Field.mul_one_direct _).symm
      _ ≤ 8 * budget.derivative :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct derivativeFloor (by decide)
  have quotient : budget.bound = gap ^ 2 / denominator := budget.bound_eq
  rewrite [quotient]
  apply (Fraction.Order.Field.le_div_iff_pos sixtyFourPositive).mpr
  have identity : (gap ^ 2 / denominator) * 64 = (gap ^ 2 * 64) / denominator := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [identity]
  apply (Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr
  calc
    gap ^ 2 * 64 ≤ (bound * square) ^ 2 * 64 :=
      Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Order.Arithmetic.pow_le_pow_direct budget.dominance_positive.le gapUpper 2) sixtyFourPositive.le
    _ = (bound * square) * (64 * bound * square) := by ring1
    _ ≤ (bound * square) * (8 * budget.derivative) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct scalarBound
        (Order.Arithmetic.mul_nonneg_direct (margin_positive budget.lower_positive).le squarePositive.le)
    _ = bound * denominator := by unfold denominator; ring1

/-- Original-owner preparations and actual root programs at a radicand paying the same stored quadrance floor. -/
@[expose] def RealizationAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) : Type 1 :=
  (prepared : {value : Preparation frame (budget.separationAt parameter lower) // value.radius = budget.radius}) ×
    {roots : Preparation.Realization prepared.val // roots.bound = budget.bound}

namespace RealizationAt

variable {budget : Budget lowerBound ceiling degree} {parameter : Gaussian.Basic.Canonical}
  {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter} {nonzero : parameter ≠ 0}
  {frame : Frame nonzero degree}

/-- Read the retained same original-frame preparation at the supplied radicand. -/
@[expose] def prepared (realized : RealizationAt budget parameter lower frame) :
    Preparation frame (budget.separationAt parameter lower) := realized.1.val

/-- Read all actual prepared root programs at that same radicand. -/
@[expose] def roots (realized : RealizationAt budget parameter lower frame) :
    Preparation.Realization realized.prepared := realized.2.val

/-- The retained actual preparation has the same original budget's radius. -/
theorem radius_eq (realized : RealizationAt budget parameter lower frame) :
    realized.prepared.radius = budget.radius := realized.1.property

/-- The retained actual root programs have the same original budget's boundary margin. -/
theorem bound_eq (realized : RealizationAt budget parameter lower frame) : realized.roots.bound = budget.bound :=
  realized.2.property

/-- Every stored actual root occurrence retains the common original budget's boundary margin. -/
theorem root_bound (realized : RealizationAt budget parameter lower frame) (index : Fin degree.value) :
    (realized.roots.toFrame.owners index).2.initial.clearance.bound = budget.bound :=
  (realized.roots.toFrame_bound index).trans realized.bound_eq

end RealizationAt

/-- Construct actual root programs using one supplied input, elimination and clearance cache.

The original frame, support and input remain values. The supplied
elimination and its clearance provider are shared by all root callbacks;
the scalar radius and margins are the same original budget caches.
-/
def realizeAtWithInput (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame)
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial parameter degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination) :
    RealizationAt budget parameter lower frame := by
  let prepared := budget.prepareAt parameter lower upper frame supported
  have radiusSame : prepared.radius = budget.radius := budget.prepareAt_radius parameter lower upper frame supported
  let majorant := 2 * budget.derivative * budget.radius ^ 2
  have majorantPositive : 0 < majorant := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct (by decide) budget.derivative_positive)
    (Order.Arithmetic.pow_pos_direct budget.radius_positive 2)
  have majorant_eq : majorant = Dense.Gaussian.Newton.Box.Square.Bounds.separatedNewtonLinearizationMajorant
      (Power.Gaussian.rootPolynomial parameter degree)
      budget.ambient prepared.radius := by
    change 2 * budget.derivative * budget.radius ^ 2 = 2 * _ * prepared.radius ^ 2
    rewrite [radiusSame, budget.derivativeAt parameter]
    rfl
  have bound_eq : budget.bound =
      Dense.Gaussian.Newton.Box.Square.Separated.separatedNewtonDominanceMargin
        (budget.separationAt parameter lower) prepared.radius ^ 2 / (4 * majorant) := by
    unfold Dense.Gaussian.Newton.Box.Square.Separated.separatedNewtonDominanceMargin
      Dense.Gaussian.Newton.Box.Square.Bounds.newtonErrorBudget
    rewrite [radiusSame, ← budget.taylorAt parameter, budget.bound_eq]
    rfl
  let rows := Vector.DependentVector.ofFn
    (Preparation.realizeOwner prepared input elimination clearances majorant majorantPositive majorant_eq
      budget.bound budget.bound_positive bound_eq)
  let roots : Preparation.Realization prepared := ⟨⟨budget.bound, budget.bound_positive⟩, rows⟩
  exact ⟨⟨prepared, radiusSame⟩, roots, rfl⟩

/-- Construct actual root programs using the original automatic power-family input.

The original frame and support remain inputs. One parameter-specific
elimination serves all stored roots, while the radius, Taylor and derivative
majorants and positive boundary margin are the original numerical caches.
-/
def realizeAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) (atLeastTwo : 2 ≤ degree.value) :
    RealizationAt budget parameter lower frame :=
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  let elimination := input.elimination
  let clearances := Elimination.Provider.AxisClearances.canonical elimination
  budget.realizeAtWithInput parameter lower upper frame supported input elimination clearances

/-- An original frame, its prepared root bank and the same materialized prepared frame at one radicand. -/
@[expose] def FibreAt (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter) : Type 1 :=
  (original : Frame.Realization parameter degree) ×
    (prepared : RealizationAt budget parameter lower original.2.val) ×
      {frame : Frame original.1 degree // frame = prepared.roots.toFrame}

namespace FibreAt

variable {budget : Budget lowerBound ceiling degree} {parameter : Gaussian.Basic.Canonical}
  {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}

/-- Read the same original complete frame retained at the supplied radicand. -/
@[expose] def original (fibre : FibreAt budget parameter lower) : Frame.Realization parameter degree := fibre.1

/-- Read the stored preparation and root programs of that same original frame. -/
@[expose] def prepared (fibre : FibreAt budget parameter lower) :
    RealizationAt budget parameter lower fibre.original.2.val := fibre.2.1

/-- Read the same materialized prepared frame without rebuilding its owner vector. -/
@[expose] def frame (fibre : FibreAt budget parameter lower) : Frame fibre.original.1 degree := fibre.2.2.val

/-- The cached frame is exactly the complete frame of its same stored prepared root bank. -/
theorem frame_eq (fibre : FibreAt budget parameter lower) : fibre.frame = fibre.prepared.roots.toFrame :=
  fibre.2.2.property

/-- Each actual prepared-frame occurrence is the same retained row occurrence at its original index. -/
theorem frame_owner (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    fibre.frame.owners index = (fibre.prepared.roots.row index).continued.val :=
  (congrArg (fun actual : Frame fibre.original.1 degree => actual.owners index) fibre.frame_eq).trans
    (fibre.prepared.roots.toFrame_owner index)

/-- Read the original occurrence's actual numerical cache at the same original frame index. -/
@[expose] def originalCache (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    Track.Cache (fibre.original.2.val.owners index).2 := (fibre.prepared.roots.row index).originalCache

/-- The retained original fibre occurrence is this same supplied power-root occurrence. -/
@[expose] def OriginalOwnerAt (fibre : FibreAt budget parameter lower) (index : Fin degree.value)
    (occurrence : Occurrence parameter degree) : Prop :=
  fibre.original.2.val.owners index = occurrence

/-- The retained original fibre approximation is the supplied occurrence's raw track approximation. -/
@[expose] def OriginalApproximationAt (fibre : FibreAt budget parameter lower) (index : Fin degree.value)
    (occurrence : Occurrence parameter degree) : Prop :=
  (fibre.originalCache index).approximation.val = CoherentRoot.approximation occurrence.2

/-- An exact original occurrence identity reads the same cached raw approximation. -/
theorem originalCache_approximation_of_owner (fibre : FibreAt budget parameter lower)
    (index : Fin degree.value) (occurrence : Occurrence parameter degree)
    (same : OriginalOwnerAt fibre index occurrence) : OriginalApproximationAt fibre index occurrence := by
  change fibre.original.2.val.owners index = occurrence at same
  change (fibre.originalCache index).approximation.val = CoherentRoot.approximation occurrence.2
  exact (fibre.originalCache index).approximation_eq.trans
    (congrArg (fun actual : Occurrence parameter degree => CoherentRoot.approximation actual.2) same)

/-- Read the prepared occurrence's actual cache through its complete original owner equality.

The whole occurrence equality preserves both ambient and track. Only its
cache type is transported; the saved prefix, approximation, scale, floor
and tail remain the same data, with no numerical preparation repeated.
-/
def preparedCache (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    Track.Cache (fibre.frame.owners index).2 :=
  Eq.mpr (congrArg (fun actual : Occurrence parameter degree => Track.Cache actual.2) (fibre.frame_owner index))
    (fibre.prepared.roots.row index).preparedCache

/-- The transported prepared cache reads the same numerical approximation retained by its original row. -/
theorem preparedCache_approximation (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.preparedCache index).approximation.val =
      (fibre.prepared.roots.row index).preparedCache.approximation.val := by
  have readback {first last : Occurrence parameter degree} (same : first = last) (cached : Track.Cache last.2) :
      (Eq.mpr (congrArg (fun actual : Occurrence parameter degree => Track.Cache actual.2) same)
        cached).approximation.val =
        cached.approximation.val := by
    cases same
    rfl
  exact readback (fibre.frame_owner index) (fibre.prepared.roots.row index).preparedCache

/-- Read the saved raw comparison between the actual original and prepared cache approximations.

The row's original comparison procedure and selected indices are retained.
Only the prepared endpoint name is transported through its exact scalar
approximation readback; no new comparison or refinement is performed.
-/
def rawComparison (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    NamedEquivalent (fibre.originalCache index).approximation.val.toNamed
      (fibre.preparedCache index).approximation.val.toNamed :=
  (fibre.prepared.roots.row index).rawComparison.transport rfl
    (congrArg (fun actual : CoherentRoot.Approximation => actual.toNamed)
      (fibre.preparedCache_approximation index)).symm

/-- Package the actual prepared root certificate from its same retained numerical cache.

Only the higher-universe certificate and coherent-name wrappers are formed.
The prefix and approximation are the values already used by the saved raw
comparison; no root cache, approximation or track is prepared again.
-/
def preparedRoot (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    CoherentRoot.CertifiedName (fibre.frame.owners index).2 := (fibre.preparedCache index).root

/-- The prepared certificate reads the exact approximation of its actual cache. -/
theorem preparedRoot_approximation (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.preparedRoot index).approximation = (fibre.preparedCache index).approximation.val :=
  (fibre.preparedCache index).root_approximation

/-- The prepared certificate keeps the exact root-state prefix of its actual cache. -/
theorem preparedRoot_stateCache (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.preparedRoot index).stateCache = (fibre.preparedCache index).stateCache.val :=
  (fibre.preparedCache index).root_stateCache

/-- The prepared certificate's name is exactly the productive name of its same retained approximation. -/
theorem preparedRoot_name (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.preparedRoot index).value.name = (fibre.preparedCache index).approximation.val.toNamed := by
  have named : (fibre.preparedRoot index).value.name = (fibre.preparedRoot index).approximation.toNamed :=
    congrArg (fun actual : CoherentRoot.CoherentNamed => actual.name)
      (fibre.preparedRoot index).value_approximation
  exact named.trans (congrArg (fun actual : CoherentRoot.Approximation => actual.toNamed)
    (fibre.preparedRoot_approximation index))

/-- Each original prepared occurrence has its exact initial root square as its complete track ambient. -/
theorem frame_ambient (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.frame.owners index).1 = (fibre.frame.owners index).2.initial.box := by
  rewrite [fibre.frame_eq]
  exact fibre.prepared.roots.toFrame_ambient index

/-- Read the cached root-program agreement from each original occurrence to its same prepared sheet index. -/
def original_equivalent (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    NamedEquivalent (((fibre.original.2.val.owners index).value fibre.original.1).name)
      (((fibre.frame.owners index).value fibre.original.1).name) := by
  rewrite [fibre.frame_eq, fibre.prepared.roots.toFrame_owner index]
  exact (fibre.prepared.roots.row index).agreement

/-- The retained actual prepared frame has positively separated initial root boxes. -/
theorem separated (fibre : FibreAt budget parameter lower) : InitialSeparated fibre.frame := by
  rewrite [fibre.frame_eq]
  exact fibre.prepared.roots.toFrame_separated fibre.original.separated

/-- Every retained prepared occurrence keeps the same original numerical budget's positive boundary margin. -/
theorem bound (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.frame.owners index).2.initial.clearance.bound = budget.bound := by
  rewrite [fibre.frame_eq]
  exact fibre.prepared.root_bound index

/-- Read the cached coordinate midpoint of a retained actual prepared root square. -/
@[expose] def center (fibre : FibreAt budget parameter lower) (index : Fin degree.value) : Gaussian.Basic.Canonical :=
  (fibre.frame.owners index).2.initial.box.center

/-- The cached frame centre is the same original prepared root's retained Newton centre. -/
theorem center_eq (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    fibre.center index = fibre.prepared.roots.center index := by
  change (fibre.frame.owners index).2.initial.box.center = fibre.prepared.roots.center index
  rewrite [fibre.frame_eq, fibre.prepared.roots.toFrame_owner index]
  rfl

/-- The retained actual root box is a square of the original numerical budget's same radius at its cached centre. -/
theorem frame_box (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.frame.owners index).2.initial.box =
      Box.Square.Centered.Affine.centeredSquare (fibre.center index) budget.radius budget.radius_positive.le := by
  have originalBox := fibre.prepared.roots.toFrame_box index
  rewrite [← fibre.frame_eq] at originalBox
  have transported :
      Box.Square.Centered.Affine.centeredSquare (fibre.prepared.roots.center index) fibre.prepared.prepared.radius
        fibre.prepared.prepared.radius_positive.le =
      Box.Square.Centered.Affine.centeredSquare (fibre.center index) budget.radius budget.radius_positive.le := by
    apply Box.ext <;>
      simp only [-eq_self, -iff_self, Box.Square.Centered.Affine.centeredSquare,
        ← fibre.center_eq index, fibre.prepared.radius_eq] <;> rfl
  exact originalBox.trans transported

/-- Every retained actual root box remains supported in the same original budget's padded root ambient. -/
theorem frame_supported (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.frame.owners index).2.initial.box.Refines budget.ambient := by
  rewrite [fibre.frame_eq, fibre.prepared.roots.toFrame_owner index, fibre.prepared.roots.row_box index]
  exact (fibre.prepared.prepared.owner index).input.centeredBox_refines

/-- The common source strip fits the actual retained clearance's original residual-interior strip.

The original source box refines the budget ambient, so its polynomial slope
is no larger than the retained common slope. The exact source-clearance
readback identifies its numerator with the same common boundary bound.
-/
theorem sourceStrip_le_residualInteriorRadius
    (fibre : FibreAt budget parameter lower) (index : Fin degree.value) :
    budget.sourceStrip ≤ (fibre.frame.owners index).2.initial.clearance.residualInteriorRadius := by
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let state := (fibre.frame.owners index).2.initial
  let localSlope := Bounds.Box.denseLipschitzBound polynomial state.box
  have localPositive : 0 < localSlope := Bounds.Box.denseLipschitzBound_pos _ _
  have slopeLe : localSlope ≤ budget.lipschitz :=
    (Bounds.Box.Monotonicity.denseLipschitzBound_le_of_refines polynomial
      (fibre.frame_supported index)).trans_eq (budget.lipschitzAt parameter).symm
  have fourPositive : (0 : Fraction.Rational) < 4 := by decide +kernel
  have denominatorPositive : 0 < 4 * localSlope := Order.Arithmetic.mul_pos_direct fourPositive localPositive
  have denominatorLe : 4 * localSlope ≤ 4 * budget.lipschitz :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct slopeLe fourPositive.le
  have ratioLe : budget.bound / (4 * budget.lipschitz) ≤ budget.bound / (4 * localSlope) :=
    Fraction.Order.Field.div_le_div_of_nonneg_left_direct budget.bound_positive.le denominatorPositive denominatorLe
  have clipped : min 1 (budget.bound / (4 * budget.lipschitz)) ≤
      min 1 (budget.bound / (4 * localSlope)) :=
    Fraction.Order.Basic.min_le_min (Fraction.Order.Basic.le_refl _) ratioLe
  change min 1 (budget.bound / (4 * budget.lipschitz)) ≤
    min 1 (state.clearance.bound / (4 * localSlope))
  exact Eq.mpr (congrArg (fun bound : Fraction.Rational =>
    min 1 (budget.bound / (4 * budget.lipschitz)) ≤ min 1 (bound / (4 * localSlope)))
      (fibre.bound index)) clipped

/-- A contained sample paying the same common residual quarter has all four uniform source-strip margins.

The actual original frame box and polynomial remain unchanged. The retained
clearance supplies its strict residual margins, and the common strip fits
each displayed side without a new root or box construction.
-/
theorem sourceStrip_margins (fibre : FibreAt budget parameter lower)
    (index : Fin degree.value) {point : Gaussian.Basic.Canonical}
    (inside : (fibre.frame.owners index).2.initial.box.Contains point)
    (residualSmall : Gaussian.Norm.Basic.normSq
      ((Power.Gaussian.rootPolynomial parameter degree).eval point) < budget.bound / 4) :
    let box := (fibre.frame.owners index).2.initial.box
    box.xLower + budget.sourceStrip < point.re ∧ point.re + budget.sourceStrip < box.xUpper ∧
      box.yLower + budget.sourceStrip < point.im ∧ point.im + budget.sourceStrip < box.yUpper := by
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let state := (fibre.frame.owners index).2.initial
  have originalResidual : Gaussian.Norm.Basic.normSq (polynomial.eval point) < state.clearance.bound / 4 :=
    Eq.mpr (congrArg (fun bound : Fraction.Rational => Gaussian.Norm.Basic.normSq (polynomial.eval point) < bound / 4)
      (fibre.bound index)) residualSmall
  have margins := state.clearance.residualInteriorMargins inside originalResidual
  have stripLe := fibre.sourceStrip_le_residualInteriorRadius index
  exact ⟨(Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) stripLe).trans_lt margins.1,
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) stripLe).trans_lt margins.2.1,
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) stripLe).trans_lt margins.2.2.1,
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) stripLe).trans_lt margins.2.2.2⟩

/-- A sample within the uniform strip of a residual-small source sample lies in its original source box.

The reference sample, its residual payment and the candidate's squared
displacement all concern the same retained frame occurrence. The resulting
strict containment uses the original box and the budget's common strip.
-/
theorem sourceStrip_strictContains (fibre : FibreAt budget parameter lower)
    (index : Fin degree.value) {reference candidate : Gaussian.Basic.Canonical}
    (inside : (fibre.frame.owners index).2.initial.box.Contains reference)
    (residualSmall : Gaussian.Norm.Basic.normSq
      ((Power.Gaussian.rootPolynomial parameter degree).eval reference) < budget.bound / 4)
    (near : Gaussian.Norm.Basic.normSq (candidate - reference) ≤ budget.sourceStrip ^ 2) :
    (fibre.frame.owners index).2.initial.box.StrictContains candidate :=
  Box.Interior.strictContains_of_margins_of_normSq_sub_le budget.sourceStrip_positive.le
    (fibre.sourceStrip_margins index inside residualSmall) near

/-- A retained prepared square is supported by any scalar budget whose radicand ceiling bounds its original parameter.

Its original winding anchor lies in the coefficient-computed global root
square. The same restart's Newton displacement and radius consume less
than one unit of padding, independently of the other budget's radius.
-/
theorem frame_supportedIn (fibre : FibreAt budget parameter lower)
    {otherLower otherCeiling : Fraction.Rational} (other : Budget otherLower otherCeiling degree)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ other.upper)
    (index : Fin degree.value) : (fibre.frame.owners index).2.initial.box.Refines other.ambient := by
  let owner := fibre.prepared.prepared.owner index
  let inner := innerBox degree other.upper other.upper_positive
  have radii := Power.Bounds.denseLargeSquareRadius_le_of_parameter_bound upper degree
  have globalRefines : (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
      (Power.Gaussian.rootPolynomial parameter degree)).Refines inner :=
    ⟨Order.Arithmetic.neg_le_neg_direct radii, radii,
      Order.Arithmetic.neg_le_neg_direct radii, radii⟩
  have sourceRefines := (Box.Refinement.StrictInterior.refines owner.source_strict_original).trans
    ((fibre.original.supported index).trans globalRefines)
  have anchorInside : inner.Contains owner.input.source.anchor := by
    rewrite [owner.anchor_eq]
    exact sourceRefines.contains owner.source.box.contains_anchor
  have radiusSame : owner.input.radius = budget.radius := owner.radius_eq.trans fibre.prepared.radius_eq
  have twiceSmall : 2 * owner.input.radius < 1 := by
    rewrite [radiusSame, budget.radius_eq]
    exact Separated.Radius.twice_small
  have leftMargin : other.ambient.xLower + 2 * owner.input.radius ≤ inner.xLower := by
    change -(rootRadius degree other.upper + 1) + 2 * owner.input.radius ≤ -rootRadius degree other.upper
    exact (Order.Arithmetic.add_lt_add_left_direct twiceSmall _).le.trans_eq
      (show -(rootRadius degree other.upper + 1) + 1 = -rootRadius degree other.upper by ring1)
  have rightMargin : inner.xUpper + 2 * owner.input.radius ≤ other.ambient.xUpper :=
    (Order.Arithmetic.add_lt_add_left_direct twiceSmall (rootRadius degree other.upper)).le
  rewrite [fibre.frame_eq, fibre.prepared.roots.toFrame_owner index, fibre.prepared.roots.row_box index]
  exact Box.CenteredSquare.centeredSquare_refines_of_anchor_near owner.input.radiusPositive.le
    anchorInside owner.input.displacementSmall leftMargin rightMargin leftMargin rightMargin

/-- A stored local move between same-budget fibres keeps matched cached centres within three common radii. -/
theorem move_centers_close (first : FibreAt budget parameter lower)
    {target : Gaussian.Basic.Canonical} {targetLower : lowerBound ≤ Gaussian.Norm.Basic.normSq target}
    (last : FibreAt budget target targetLower) (move : Move first.frame last.frame) (index : Fin degree.value) :
    (Box.Square.Centered.Affine.centeredSquare (first.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains
        (last.center (move.targetIndex index)) := by
  let row := move.row index
  have firstBox := row.initial_eq.trans
    ((congrArg (fun occurrence : Occurrence parameter degree => occurrence.2.initial.box) row.original_eq).trans
      (first.frame_box index))
  exact Power.Track.centres_close_of_rootEquivalent last.original.1 row.continued.2
    (last.frame.owners (move.targetIndex index)).2 _ _ budget.radius budget.radius
    budget.radius_positive budget.radius_positive firstBox (last.frame_box (move.targetIndex index))
    budget.radius budget.radius_positive (Fraction.Order.Basic.le_refl _) (Fraction.Order.Basic.le_refl _)
    row.selected.equivalent

/-- Prepare a supplied same original frame and retain its actual complete prepared frame once. -/
@[expose] def ofOriginal (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree)
    (atLeastTwo : 2 ≤ degree.value) : FibreAt budget parameter lower :=
  let prepared := budget.realizeAt parameter lower upper original.2.val original.supported atLeastTwo
  let frame := prepared.roots.toFrame
  ⟨original, prepared, frame, rfl⟩

/-- Prepare a supplied original frame using the same supplied input and elimination caches.

The complete original frame remains the fibre parent. All owner callbacks
consume the supplied input, elimination and clearance provider, retaining
the budget's original scalar radius and boundary margin.
-/
def ofOriginalWithInput (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree)
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial parameter degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination) :
    FibreAt budget parameter lower :=
  let prepared := budget.realizeAtWithInput parameter lower upper original.2.val original.supported
    input elimination clearances
  ⟨original, prepared, prepared.roots.toFrame, rfl⟩

/-- The cached-input construction retains exactly its supplied original frame. -/
theorem ofOriginalWithInput_original (budget : Budget lowerBound ceiling degree)
    (parameter : Gaussian.Basic.Canonical) (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree)
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial parameter degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination) :
    (ofOriginalWithInput budget parameter lower upper original input elimination clearances).original = original :=
  (rfl)

/-- Prepare a budget fibre from one retained power-isolation localization.

The input and localization are supplied values. The original frame uses
that localization's complete isolation, and every prepared root uses its
same elimination with one shared clearance provider.
-/
def ofLocalization (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (nonzero : parameter ≠ 0)
    (atLeastTwo : 2 ≤ degree.value)
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Residual.Global.Assignment.Preparation input) : FibreAt budget parameter lower :=
  let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree) =>
      Residual.Global.Assignment.Preparation value) inputEq) localized
  let frame := Frame.ofPreparation canonical
  let original : Frame.Realization parameter degree :=
    ⟨nonzero, frame, Frame.ofPreparation_separated canonical, Frame.ofPreparation_supported canonical⟩
  let elimination := localized.elimination
  let clearances := Elimination.Provider.AxisClearances.canonical elimination
  ofOriginalWithInput budget parameter lower upper original input elimination clearances

/-- The localization-backed fibre retains the frame constructed from that exact supplied localization. -/
theorem ofLocalization_original (budget : Budget lowerBound ceiling degree)
    (parameter : Gaussian.Basic.Canonical) (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (nonzero : parameter ≠ 0)
    (atLeastTwo : 2 ≤ degree.value)
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Residual.Global.Assignment.Preparation input) :
    (ofLocalization budget parameter lower upper nonzero atLeastTwo input inputEq localized).original =
      let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
        (Power.Gaussian.rootPolynomial parameter degree) =>
          Residual.Global.Assignment.Preparation value) inputEq) localized
      ⟨nonzero, Frame.ofPreparation canonical,
        Frame.ofPreparation_separated canonical, Frame.ofPreparation_supported canonical⟩ := (rfl)

/-- The automatic original-frame construction uses the same complete canonical-input result. -/
theorem ofOriginalWithInput_eq_ofOriginal (budget : Budget lowerBound ceiling degree)
    (parameter : Gaussian.Basic.Canonical) (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree)
    (atLeastTwo : 2 ≤ degree.value) :
    let input := Power.Isolation.isolationInput original.1 degree atLeastTwo
    let elimination := input.elimination
    ofOriginalWithInput budget parameter lower upper original input elimination
      (Elimination.Provider.AxisClearances.canonical elimination) =
        ofOriginal budget parameter lower upper original atLeastTwo := (rfl)

/-- The retained preparation keeps exactly the supplied original frame and indices. -/
theorem ofOriginal_original (budget : Budget lowerBound ceiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree)
    (atLeastTwo : 2 ≤ degree.value) :
    (ofOriginal budget parameter lower upper original atLeastTwo).original = original :=
  rfl

end FibreAt

end Budget

end Purelib.RootIsolation.Power.Frame.Preparation

end
