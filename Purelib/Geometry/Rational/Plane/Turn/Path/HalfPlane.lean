module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Quantitative coordinate views of original strict half-plane cells

Each view retains the original polynomial edge and whole-cell strict sign
certificate. A quarter rotation puts its certified coordinate first, while
the actual transverse coordinate and finite coefficient bounds determine
the rational slope chart. No replacement path or interval certificate is built.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

set_option genInjectivity false in
/-- A sampled sign certificate or a direct coordinate bound for one original axis.

Both alternatives retain their original evidence and provide a positive
squared floor for the same polynomial throughout the same interval.
-/
inductive PivotCertificate (polynomial : CoordinatePolynomial) (interval : Interval.Bounds) where
  /-- Retain a sampled whole-interval strict-sign certificate. -/
  | sampled (certificate : Certificate polynomial interval)
  /-- Retain an original whole-interval coordinate magnitude bound. -/
  | bounded {edge : PolynomialEdge} {axis : Bool} (bound : CoordinateBound edge interval axis)
      (same : coordinate edge axis = polynomial)

constructive_injectivity PivotCertificate

namespace PivotCertificate

/-- The original certificate's quantitative squared floor. -/
@[expose] def squaredFloor {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) : Rational :=
  match certificate with
  | .sampled original => original.squaredFloor
  | .bounded original _ => original.squaredFloor

/-- The retained quantitative floor is positive. -/
theorem squaredFloor_pos {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) : 0 < certificate.squaredFloor := by
  cases certificate with
  | sampled original => exact original.squaredFloor_pos
  | bounded original _ => exact original.squaredFloor_pos

/-- The retained floor bounds the square of the original coordinate throughout the interval. -/
theorem squaredFloor_le_eval_sq {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) {time : Rational} (inside : interval.Contains time) :
    certificate.squaredFloor ≤ polynomial.eval time ^ 2 := by
  cases certificate with
  | sampled original => exact original.squaredFloor_le_eval_sq inside
  | bounded original same =>
      change original.squaredFloor ≤ polynomial.eval time ^ 2
      rw [← same]
      exact original.squaredFloor_le_eval_sq inside

/-- The same original coordinate is nonzero throughout the interval. -/
theorem eval_ne_zero {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) {time : Rational} (inside : interval.Contains time) :
    polynomial.eval time ≠ 0 := by
  cases certificate with
  | sampled original => exact original.eval_ne_zero inside
  | bounded original same =>
      rw [← same]
      exact original.eval_ne_zero inside

/-- Any two values of the original coordinate have the same strict sign. -/
theorem eval_mul_pos {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) {first last : Rational}
    (firstInside : interval.Contains first) (lastInside : interval.Contains last) :
    0 < polynomial.eval first * polynomial.eval last := by
  cases certificate with
  | sampled original => exact original.eval_mul_pos firstInside lastInside
  | bounded original same =>
      rw [← same]
      exact original.eval_mul_pos firstInside lastInside

/-- A numerator bound and the retained floor bound the original coordinate ratio. -/
theorem ratio_sq_le {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) {time numerator bound : Rational}
    (inside : interval.Contains time) (upper : numerator ^ 2 ≤ bound) :
    (numerator / polynomial.eval time) ^ 2 ≤ bound / certificate.squaredFloor := by
  have floor := certificate.squaredFloor_le_eval_sq inside
  have denominatorPositive := certificate.squaredFloor_pos.trans_le floor
  have ratio : (numerator / polynomial.eval time) ^ 2 = numerator ^ 2 / polynomial.eval time ^ 2 := by
    rewrite [pow_two, pow_two, pow_two, Fraction.Field.div_mul_div_direct]
    rfl
  rewrite [ratio]
  exact (Field.divide_mono upper denominatorPositive).trans
    (Field.div_le_div_of_nonneg_left_direct
      ((Arithmetic.sq_nonneg_direct numerator).trans upper) certificate.squaredFloor_pos floor)

/-- A second polynomial's original Horner bound controls its ratio to the retained pivot. -/
theorem eval_ratio_sq_le {polynomial : CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : PivotCertificate polynomial interval) (numerator : CoordinatePolynomial)
    {time : Rational} (inside : interval.Contains time) :
    (numerator.eval time / polynomial.eval time) ^ 2 ≤
      Lipschitz.denseEvalSqBound numerator interval / certificate.squaredFloor :=
  certificate.ratio_sq_le inside (Lipschitz.eval_sq_le numerator interval inside)

end PivotCertificate

/-- Read the axis selected by the original whole-cell evidence. -/
@[expose] def axis {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval) : Bool :=
  match cell with
  | .real _ => false
  | .imaginary _ => true
  | .realBound _ => false
  | .imaginaryBound _ => true

/-- Read the same original coordinate whose strict sign certifies this whole cell. -/
@[expose] def pivot {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval) :
    CoordinatePolynomial := coordinate edge cell.axis

/-- Read the original transverse coordinate after the same orientation-preserving coordinate rotation. -/
@[expose] def transverse {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval) :
    CoordinatePolynomial :=
  match cell with
  | .real _ => edge.imagPart
  | .imaginary _ => -edge.realPart
  | .realBound _ => edge.imagPart
  | .imaginaryBound _ => -edge.realPart

/-- Retain the original sampled certificate or coordinate bound for the same pivot and whole interval. -/
@[expose] def pivotCertificate {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval) :
    PivotCertificate cell.pivot interval :=
  match cell with
  | .real certificate => .sampled certificate
  | .imaginary certificate => .sampled certificate
  | .realBound bound => .bounded bound rfl
  | .imaginaryBound bound => .bounded bound rfl

/-- Adopt the same original half-plane object under an exact equality of its polynomial-edge indices. -/
def cast {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) : HalfPlane target interval := by
  cases same
  exact cell

/-- Exact edge-index adoption preserves the complete original half-plane certificate object. -/
theorem cast_original {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) : HEq (cell.cast same) cell := by
  cases same
  rfl

/-- Exact edge-index adoption retains the same pivot polynomial and its original coefficient owner. -/
theorem cast_pivot {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) : (cell.cast same).pivot = cell.pivot := by
  cases same
  rfl

/-- Exact edge-index adoption retains the same oriented transverse coordinate polynomial. -/
theorem cast_transverse {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) : (cell.cast same).transverse = cell.transverse := by
  cases same
  rfl

/-- Exact edge-index adoption preserves the same strict pivot certificate and all its retained quantitative bounds. -/
theorem cast_pivotCertificate {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) :
    HEq (cell.cast same).pivotCertificate cell.pivotCertificate := by
  cases same
  rfl

/-- Adopt the same original strict half-plane certificate under an endpoint view of its polynomial edge.

Only the original edge's oriented endpoint indices change. Its actual
coordinate polynomials, whole interval and strict-sign payload remain
unchanged; no checker or coefficient table is reconstructed.
-/
def withEndpoints {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (start stop : Rational) :
    HalfPlane (edge.restrict start stop) interval :=
  match cell with
  | .real certificate => .real certificate
  | .imaginary certificate => .imaginary certificate
  | .realBound (.lower magnitude positive bounded) => .realBound (.lower magnitude positive bounded)
  | .realBound (.upper magnitude positive bounded) => .realBound (.upper magnitude positive bounded)
  | .imaginaryBound (.lower magnitude positive bounded) => .imaginaryBound (.lower magnitude positive bounded)
  | .imaginaryBound (.upper magnitude positive bounded) => .imaginaryBound (.upper magnitude positive bounded)

/-- Endpoint viewing keeps the same original strict pivot polynomial. -/
theorem withEndpoints_pivot {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (start stop : Rational) :
    (cell.withEndpoints start stop).pivot = cell.pivot := by
  cases cell with
  | real certificate => rfl
  | imaginary certificate => rfl
  | realBound bound => cases bound <;> rfl
  | imaginaryBound bound => cases bound <;> rfl

/-- Endpoint viewing preserves the original oriented transverse polynomial. -/
theorem withEndpoints_transverse {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (start stop : Rational) :
    (cell.withEndpoints start stop).transverse = cell.transverse := by
  cases cell with
  | real certificate => rfl
  | imaginary certificate => rfl
  | realBound bound => cases bound <;> rfl
  | imaginaryBound bound => cases bound <;> rfl

/-- The same original half-plane endpoint view retains its actual geometric crossing rule. -/
theorem withEndpoints_crossings {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (start stop : Rational) :
    (cell.withEndpoints start stop).crossings = cell.crossings := by
  cases cell with
  | real certificate => rfl
  | imaginary certificate => rfl
  | realBound bound => cases bound <;> rfl
  | imaginaryBound bound => cases bound <;> rfl

/-- The same original certified pivot is nonzero throughout its actual retained cell. -/
theorem pivot_ne_zero {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval)
    {time : Rational} (inside : interval.Contains time) : cell.pivot.eval time ≠ 0 :=
  cell.pivotCertificate.eval_ne_zero inside

/-- The original strict certificate gives a positive squared pivot floor on the same whole cell. -/
theorem pivot_squared_floor {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval)
    {time : Rational} (inside : interval.Contains time) :
    0 < cell.pivotCertificate.squaredFloor ∧ cell.pivotCertificate.squaredFloor ≤ cell.pivot.eval time ^ 2 :=
  ⟨cell.pivotCertificate.squaredFloor_pos, cell.pivotCertificate.squaredFloor_le_eval_sq inside⟩

/-- The same strict pivot floor bounds the entire original parameter-one cleared norm on its retained cell.

The other coordinate contributes a nonnegative square. Both possible
pivot choices use their original strict certificate, including every
closed endpoint; no coordinate normalization or replacement cell is built.
-/
theorem norm_one_lower {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval)
    {time : Rational} (inside : interval.Contains time) :
    cell.pivotCertificate.squaredFloor ≤ (value edge 1 time).norm := by
  have reading : (value edge 1 time).norm = edge.realPart.eval time ^ 2 + edge.imagPart.eval time ^ 2 := by
    change edge.realPart.eval time * edge.realPart.eval time +
      1 * edge.imagPart.eval time * edge.imagPart.eval time = _
    ring1
  rewrite [reading]
  cases cell with
  | real certificate =>
      exact (show certificate.squaredFloor = certificate.squaredFloor + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (certificate.squaredFloor_le_eval_sq inside)
          (Arithmetic.sq_nonneg_direct _))
  | imaginary certificate =>
      exact (show certificate.squaredFloor = 0 + certificate.squaredFloor by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _)
          (certificate.squaredFloor_le_eval_sq inside))
  | realBound bound =>
      exact (show bound.squaredFloor = bound.squaredFloor + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (bound.squaredFloor_le_eval_sq inside)
          (Arithmetic.sq_nonneg_direct _))
  | imaginaryBound bound =>
      exact (show bound.squaredFloor = 0 + bound.squaredFloor by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _)
          (bound.squaredFloor_le_eval_sq inside))

/-- An actual supplied transverse Horner cache bounds the same original slope ratio over this whole cell. -/
theorem ratio_sq_le {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval)
    (bounds : Bounds.Horner) (original : bounds = Lipschitz.denseHornerSqBounds cell.transverse interval)
    (floor : Rational) (floor_original : floor = cell.pivotCertificate.squaredFloor)
    {time : Rational} (inside : interval.Contains time) :
    (cell.transverse.eval time / cell.pivot.eval time) ^ 2 ≤ bounds.value / floor := by
  rewrite [floor_original, original]
  exact cell.pivotCertificate.eval_ratio_sq_le cell.transverse inside

/-- The actual nonnegative ratio-square budget gives this rational symmetric slope-chart radius. -/
def ratioRadius (bounds : Bounds.Horner) (floor : Rational) : Rational := bounds.value / floor + 1

/-- The original radius reads its exact quotient bound and additive unit margin. -/
theorem ratioRadius_original (bounds : Bounds.Horner) (floor : Rational) :
    ratioRadius bounds floor = bounds.value / floor + 1 := by rfl

/-- Read the exact quotient-square budget used by the same retained rational slope radius. -/
theorem ratioRadius_eq (bounds : Bounds.Horner) (floor : Rational) :
    ratioRadius bounds floor = bounds.value / floor + 1 := by rfl

/-- A genuine nonnegative numerator budget and positive pivot floor give a positive finite slope-chart radius. -/
theorem ratioRadius_pos (bounds : Bounds.Horner) (floor : Rational)
    (numeratorNonnegative : 0 ≤ bounds.value) (floorPositive : 0 < floor) :
    0 < ratioRadius bounds floor := by
  change 0 < bounds.value / floor + 1
  have nonnegative := Field.div_nonneg_direct numeratorNonnegative floorPositive.le
  have shifted := Arithmetic.add_lt_add_right_direct (by decide : (0 : Rational) < 1) (bounds.value / floor)
  exact nonnegative.trans_lt ((show bounds.value / floor = 0 + bounds.value / floor by ring1).trans_lt
    (shifted.trans_eq (by ring1)))

/-- Genuine pivot and numerator bounds put the same original slope inside its finite symmetric rational interval. -/
theorem ratio_inside {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval)
    (bounds : Bounds.Horner) (original : bounds = Lipschitz.denseHornerSqBounds cell.transverse interval)
    (floor : Rational) (floor_original : floor = cell.pivotCertificate.squaredFloor)
    {time : Rational} (inside : interval.Contains time) :
    -ratioRadius bounds floor ≤ cell.transverse.eval time / cell.pivot.eval time ∧
      cell.transverse.eval time / cell.pivot.eval time ≤ ratioRadius bounds floor := by
  have floorPositive : 0 < floor := floor_original.symm ▸ cell.pivotCertificate.squaredFloor_pos
  have numeratorNonnegative : 0 ≤ bounds.value := by
    rewrite [original]
    exact (Lipschitz.denseHornerSqBounds_nonneg cell.transverse interval).1
  have budgetNonnegative := Field.div_nonneg_direct numeratorNonnegative floorPositive.le
  let budget := bounds.value / floor
  have larger : budget ≤ (budget + 1) ^ 2 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have nonnegative := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct budget)
      (Arithmetic.add_le_add_direct budgetNonnegative (by decide : (0 : Rational) ≤ 1))
    exact (show (0 : Rational) = 0 + (0 + 0) by ring1).trans_le
      (nonnegative.trans_eq (by ring1))
  have squared := (cell.ratio_sq_le bounds original floor floor_original inside).trans larger
  have radiusNonnegative : 0 ≤ ratioRadius bounds floor :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct budgetNonnegative (by decide : (0 : Rational) ≤ 1))
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radiusNonnegative squared,
    Arithmetic.le_of_sq_le_sq_direct radiusNonnegative squared⟩

/-- The same original polynomial derivatives identify the genuine half-plane ratio pullback of the turning form.

The supplied derivative vector belongs to the original edge. Both scalar
coordinate-derivative tables retain the actual rotated pivot/transverse
identities. The strict certificate justifies the slope denominator, while
its quarter rotation preserves orientation and the original turning form.
-/
theorem turning_ratio {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval)
    (partials : VectorData CoordinatePolynomial 2) (same : partials = edge.derivatives)
    (pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivotDerivative = Dense.Derivative.derivative cell.pivot)
    (transverse_original : transverseDerivative = Dense.Derivative.derivative cell.transverse)
    {time : Rational} (inside : interval.Contains time) :
    turning edge partials 1 time =
      ((cell.pivot.eval time * transverseDerivative.eval time -
        cell.transverse.eval time * pivotDerivative.eval time) / cell.pivot.eval time ^ 2) /
        (1 + (cell.transverse.eval time / cell.pivot.eval time) ^ 2) := by
  dsimp only [turning]
  rewrite [PolynomialEdge.tangent_readback edge partials same]
  rewrite [pivot_original, transverse_original]
  cases cell with
  | real certificate =>
      change Differential.eta
        (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩ = _
      have original := Differential.coordinate_ratio (by decide : (0 : Rational) < 1)
        (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩
        (certificate.eval_ne_zero inside)
      rewrite [Fraction.Field.one_mul] at original
      exact original
  | imaginary certificate =>
      change Differential.eta
        (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩ =
          ((edge.imagPart.eval time * (Dense.Derivative.derivative (-edge.realPart)).eval time -
            (-edge.realPart).eval time * (Dense.Derivative.derivative edge.imagPart).eval time) /
              edge.imagPart.eval time ^ 2) / (1 + ((-edge.realPart).eval time / edge.imagPart.eval time) ^ 2)
      rewrite [Dense.Derivative.eval_derivative_neg, Dense.Basic.DensePolynomial.eval_neg]
      have original := Differential.coordinate_ratio (by decide : (0 : Rational) < 1)
        (⟨edge.imagPart.eval time, -edge.realPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.imagPart).eval time,
          -(Dense.Derivative.derivative edge.realPart).eval time⟩
        (certificate.eval_ne_zero inside)
      rewrite [Fraction.Field.one_mul] at original
      have rotated : Differential.eta
          (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
          ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩ =
        Differential.eta (⟨edge.imagPart.eval time, -edge.realPart.eval time⟩ : Pair Rational 1)
          ⟨(Dense.Derivative.derivative edge.imagPart).eval time,
          -(Dense.Derivative.derivative edge.realPart).eval time⟩ := by
        dsimp only [Differential.eta, Pair.norm]
        apply congrArg₂ (fun first second : Rational => first / second)
        · ring1
        · ring1
      exact rotated.trans original

  | realBound bound =>
      change Differential.eta
        (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩ = _
      have original := Differential.coordinate_ratio (by decide : (0 : Rational) < 1)
        (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩
        (bound.eval_ne_zero inside)
      rewrite [Fraction.Field.one_mul] at original
      exact original
  | imaginaryBound bound =>
      change Differential.eta
        (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩ =
          ((edge.imagPart.eval time * (Dense.Derivative.derivative (-edge.realPart)).eval time -
            (-edge.realPart).eval time * (Dense.Derivative.derivative edge.imagPart).eval time) /
              edge.imagPart.eval time ^ 2) / (1 + ((-edge.realPart).eval time / edge.imagPart.eval time) ^ 2)
      rewrite [Dense.Derivative.eval_derivative_neg, Dense.Basic.DensePolynomial.eval_neg]
      have original := Differential.coordinate_ratio (by decide : (0 : Rational) < 1)
        (⟨edge.imagPart.eval time, -edge.realPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative edge.imagPart).eval time,
          -(Dense.Derivative.derivative edge.realPart).eval time⟩
        (bound.eval_ne_zero inside)
      rewrite [Fraction.Field.one_mul] at original
      have rotated : Differential.eta
          (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational 1)
          ⟨(Dense.Derivative.derivative edge.realPart).eval time,
          (Dense.Derivative.derivative edge.imagPart).eval time⟩ =
        Differential.eta (⟨edge.imagPart.eval time, -edge.realPart.eval time⟩ : Pair Rational 1)
          ⟨(Dense.Derivative.derivative edge.imagPart).eval time,
          -(Dense.Derivative.derivative edge.realPart).eval time⟩ := by
        dsimp only [Differential.eta, Pair.norm]
        apply congrArg₂ (fun first second : Rational => first / second)
        · ring1
        · ring1
      exact rotated.trans original

/-- The selected axis reads the same original retained pivot polynomial. -/
theorem pivot_axis {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval) :
    cell.pivot = if cell.axis then edge.imagPart else edge.realPart := by
  cases cell <;> exact Eq.trans rfl rfl

/-- The selected axis reads the same original oriented transverse polynomial. -/
theorem transverse_axis {edge : PolynomialEdge} {interval : Interval.Bounds} (cell : HalfPlane edge interval) :
    cell.transverse = if cell.axis then -edge.realPart else edge.imagPart := by
  cases cell <;> exact Eq.trans rfl rfl

/-- Proved edge-index adoption preserves the same retained coordinate selection. -/
theorem axis_cast {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) : (cell.cast same).axis = cell.axis := by
  cases same
  exact Eq.trans rfl rfl

/-- Original endpoint viewing keeps that same strict coordinate and certificate selection. -/
theorem axis_withEndpoints {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (start stop : Rational) :
    (cell.withEndpoints start stop).axis = cell.axis := by
  cases cell with
  | real certificate => rfl
  | imaginary certificate => rfl
  | realBound bound => cases bound <;> rfl
  | imaginaryBound bound => cases bound <;> rfl

/-- Proved edge-index adoption retains the same actual strict-certificate squared floor. -/
theorem cast_squaredFloor {edge target : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (same : edge = target) :
    (cell.cast same).pivotCertificate.squaredFloor = cell.pivotCertificate.squaredFloor := by
  cases same
  exact Eq.trans rfl rfl

/-- Endpoint viewing keeps the actual original strict-certificate squared-floor value. -/
theorem withEndpoints_squaredFloor {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (start stop : Rational) :
    (cell.withEndpoints start stop).pivotCertificate.squaredFloor = cell.pivotCertificate.squaredFloor := by
  cases cell with
  | real certificate => rfl
  | imaginary certificate => rfl
  | realBound bound => cases bound <;> rfl
  | imaginaryBound bound => cases bound <;> rfl

end Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
