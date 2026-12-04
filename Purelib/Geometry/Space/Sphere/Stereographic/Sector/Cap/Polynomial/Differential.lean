module

import Purelib.Geometry.Plane.PolynomialForm
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Genuine partials of the original cap coefficient models

Actual sparse partials differentiate the retained finite geometric factors.
The angular scale variation vanishes, and the two genuine chord parameter
partials give the ordered density factor. The exact differentiated finite
remainder concerns the unchanged map's original density and Jacobian.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {map : RationalMap} {boundaries : Boundaries} {index : Quadrant}

/-- The original sparse coordinate atom has its actual original coordinate partial. -/
private theorem atom_partial (environment : Fin 2 → Rational) (coordinate direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom coordinate)).eval environment =
      if coordinate = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom coordinate)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment coordinate direction)

/-- The original angular parameter has zero actual scale variation on the whole parameter plane. -/
theorem angular_partial_scale (point : Point Rational) :
    (Sparse.derivative 0 angularParameter).eval (Point.environment point) = 0 := by
  dsimp only [angularParameter]
  simp only [-eq_self, -iff_self, Sparse.eval_partial_mul, Sparse.eval_partial_sub,
    Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_sub, Sparse.eval_mul,
    Sparse.eval_atom, atom_partial, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  ring1

/-- The actual chord parameter scale partial reads the original polynomial scale and time coordinates. -/
theorem chord_partial_scale (point : Point Rational) :
    (Sparse.derivative 0 chordParameter).eval (Point.environment point) = (1 - 2 * point.x) * point.y ^ 2 := by
  dsimp only [chordParameter]
  simp only [-eq_self, -iff_self, Sparse.eval_partial_mul, Sparse.eval_partial_add, Sparse.eval_partial_sub,
    Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_sub, Sparse.eval_add, Sparse.eval_mul,
    Sparse.eval_atom, atom_partial, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl,
    Point.environment_zero, Point.environment_one]
  have half : (1 / 2 : Rational) * 2 = 1 := by decide
  calc
    _ = ((1 / 2 : Rational) * 2) * ((1 - 2 * point.x) * point.y ^ 2) := by ring1
    _ = _ := by rewrite [half]; ring1

/-- The actual chord parameter time partial retains its same original radial polynomial factor. -/
theorem chord_partial_time (point : Point Rational) :
    (Sparse.derivative 1 chordParameter).eval (Point.environment point) =
      -(1 - 2 * point.x + 2 * point.x ^ 2) * point.y := by
  dsimp only [chordParameter]
  simp only [-eq_self, -iff_self, Sparse.eval_partial_mul, Sparse.eval_partial_add, Sparse.eval_partial_sub,
    Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_sub, Sparse.eval_add, Sparse.eval_mul,
    Sparse.eval_atom, atom_partial, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl,
    Point.environment_zero, Point.environment_one]
  have half : (1 / 2 : Rational) * 2 = 1 := by decide
  calc
    _ = ((1 / 2 : Rational) * 2) * (-(1 - 2 * point.x + 2 * point.x ^ 2) * point.y) := by ring1
    _ = _ := by rewrite [half]; ring1

/-- Every actual original angular finite factor has zero scale partial by its genuine multiplication recurrence. -/
private theorem angular_sum_partial_scale (depth : Nat) (point : Point Rational) :
    (Sparse.derivative 0 (Sparse.Geometric.sum angularParameter depth)).eval (Point.environment point) = 0 := by
  induction depth with
  | zero => rewrite [Sparse.Geometric.sum_zero, Sparse.eval_partial_constant]; rfl
  | succ depth induction =>
      rewrite [Sparse.Geometric.partial_succ, angular_partial_scale, induction]
      ring1

/-- The actual differentiated coefficient bank cancels its shared original chord factor and angular scale term. -/
theorem exterior_readback (depth : Nat) (point : Point Rational) :
    (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) =
      (point.x - 1) * (Sparse.derivative 0 (Sparse.Geometric.sum chordParameter depth)).eval (Point.environment point) -
        point.y * (Sparse.derivative 1 (Sparse.Geometric.sum chordParameter depth)).eval (Point.environment point) := by
  dsimp only [PolynomialForm.exterior]
  rewrite [Sparse.eval_sub, coefficients_second, coefficients_first]
  simp only [-eq_self, -iff_self, Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_sub,
    Sparse.eval_partial_constant, atom_partial, ite_eq_left rfl,
    Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_constant, Point.environment_zero, Point.environment_one,
    angular_sum_partial_scale]
  ring1

/-- The genuine ordered chord parameter partials give the original signed density factor. -/
theorem parameter_density (point : Point Rational) :
    (point.x - 1) * (Sparse.derivative 0 chordParameter).eval (Point.environment point) -
        point.y * (Sparse.derivative 1 chordParameter).eval (Point.environment point) = point.x * point.y ^ 2 := by
  rewrite [chord_partial_scale, chord_partial_time]
  ring1

/-- Clearing the original squared complement gives the exact genuine differentiated finite remainder. -/
theorem exterior_product (depth : Nat) (point : Point Rational) :
    (1 - chordParameter.eval (Point.environment point)) ^ 2 *
        (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) =
      point.x * point.y ^ 2 * (1 - (chordParameter.eval (Point.environment point)) ^ (depth + 1) -
        ((depth + 1 : Nat) : Rational) * (1 - chordParameter.eval (Point.environment point)) *
          (chordParameter.eval (Point.environment point)) ^ depth) := by
  let parameter := chordParameter.eval (Point.environment point)
  let factor := (Sparse.Geometric.sum chordParameter depth).eval (Point.environment point)
  let complement := 1 - parameter
  let densityFactor := point.x * point.y ^ 2
  have first := Sparse.Geometric.partial_remainder chordParameter (Point.environment point) 0 depth
  have second := Sparse.Geometric.partial_remainder chordParameter (Point.environment point) 1 depth
  have remainder := Sparse.Geometric.remainder chordParameter (Point.environment point) depth
  have mixed : complement * (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) -
      densityFactor * factor = -((depth + 1 : Nat) : Rational) * parameter ^ depth * densityFactor := by
    calc
      _ = (point.x - 1) *
          (complement * (Sparse.derivative 0 (Sparse.Geometric.sum chordParameter depth)).eval
              (Point.environment point) -
            (Sparse.derivative 0 chordParameter).eval (Point.environment point) * factor) -
        point.y *
          (complement * (Sparse.derivative 1 (Sparse.Geometric.sum chordParameter depth)).eval
              (Point.environment point) -
            (Sparse.derivative 1 chordParameter).eval (Point.environment point) * factor) := by
          rewrite [exterior_readback]
          have same := parameter_density point
          change (point.x - 1) * _ - point.y * _ = densityFactor at same
          rewrite [← same]
          ring1
      _ = -((depth + 1 : Nat) : Rational) * parameter ^ depth *
          ((point.x - 1) * (Sparse.derivative 0 chordParameter).eval (Point.environment point) -
            point.y * (Sparse.derivative 1 chordParameter).eval (Point.environment point)) := by
          rewrite [first, second]
          ring1
      _ = _ := by rewrite [parameter_density]; rfl
  change complement ^ 2 * _ = densityFactor *
    (1 - parameter ^ (depth + 1) - ((depth + 1 : Nat) : Rational) * complement * parameter ^ depth)
  calc
    _ = complement * (complement * (PolynomialForm.exterior (coefficients depth)).eval
          (Point.environment point) - densityFactor * factor) + densityFactor * (complement * factor) := by ring1
    _ = _ := by rewrite [mixed, remainder]; ring1

/-- The unchanged original cap density clears against the square of the same actual chord-model complement. -/
theorem density_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    (1 - chordParameter.eval (Point.environment point)) ^ 2 *
        (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point)) =
      point.x * point.y ^ 2 := by
  rewrite [chord_complement, Pullback.density_kernel prepared same expressions point]
  let denominator := 1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2
  have defined := (Pullback.denominator_positive boundaries index point.x point.y).ne'
  have square := Fraction.Field.mul_ne_zero_direct defined defined
  change (denominator / 2) ^ 2 * ((4 * point.x * point.y ^ 2) / (denominator * denominator)) = _
  have half : (4 : Rational) * ((1 / 2) * (1 / 2)) = 1 := by decide
  have reading : denominator / 2 = denominator * (1 / 2) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [reading]
  calc
    _ = (((4 * point.x * point.y ^ 2) / (denominator * denominator)) *
        (denominator * denominator)) * ((1 / 2) * (1 / 2)) := by ring1
    _ = (4 * ((1 / 2) * (1 / 2))) * (point.x * point.y ^ 2) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square]
      ring1
    _ = _ := by rewrite [half, Fraction.Field.one_mul]; rfl

/-- The actual differentiated model's density error has the exact retained finite geometric remainder.

The same original map, determinant and coefficient bank occur on both
sides. This follows from actual sparse partial recurrences and exact
unchanged-map density readback, without differentiating an assumed scalar
approximation identity.
-/
theorem density_remainder_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (depth : Nat) (point : Point Rational) :
    (1 - chordParameter.eval (Point.environment point)) ^ 2 *
        (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
          (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point)) =
      point.x * point.y ^ 2 * (chordParameter.eval (Point.environment point)) ^ depth *
        (chordParameter.eval (Point.environment point) + ((depth + 1 : Nat) : Rational) *
          (1 - chordParameter.eval (Point.environment point))) := by
  calc
    _ = (1 - chordParameter.eval (Point.environment point)) ^ 2 *
        (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point)) -
      (1 - chordParameter.eval (Point.environment point)) ^ 2 *
        (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) := by ring1
    _ = point.x * point.y ^ 2 - point.x * point.y ^ 2 *
        (1 - (chordParameter.eval (Point.environment point)) ^ (depth + 1) -
          ((depth + 1 : Nat) : Rational) * (1 - chordParameter.eval (Point.environment point)) *
            (chordParameter.eval (Point.environment point)) ^ depth) := by
      rewrite [density_product prepared same expressions point, exterior_product]
      rfl
    _ = _ := by rewrite [pow_succ]; ring1

/-- Every actual original unit-box point pays the genuine differentiated model error by its finite dyadic remainder. -/
theorem density_error_le (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (depth : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point)) ^ 2 ≤
        (4 * ((depth + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ depth) ^ 2 := by
  let parameter := chordParameter.eval (Point.environment point)
  let complement := 1 - parameter
  let densityFactor := point.x * point.y ^ 2
  let count : Rational := ((depth + 1 : Nat) : Rational)
  let error := density.eval (Point.environment (map.eval point)) *
      expressions.determinant.eval (Point.environment point) -
    (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point)
  have bounds := chord_bounds point scaleLower scaleUpper timeLower timeUpper
  have reading := density_remainder_product prepared same expressions depth point
  change complement ^ 2 * error = densityFactor * parameter ^ depth * (parameter + count * complement) at reading
  have complementLower : (1 / 2 : Rational) ≤ complement := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct bounds.2) 1
    calc
      (1 / 2 : Rational) = -(1 / 2) + 1 := by decide
      _ ≤ -parameter + 1 := translated
      _ = complement := by dsimp only [complement]; ring1
  have complementPositive : 0 < complement := by
    change 0 < 1 - chordParameter.eval (Point.environment point)
    rewrite [chord_complement]
    exact Fraction.Order.Field.div_pos_direct
      (Pullback.denominator_positive boundaries index point.x point.y) (by decide)
  have complementSquarePositive : 0 < complement ^ 2 := by
    rewrite [pow_two]
    exact Arithmetic.mul_pos_direct complementPositive complementPositive
  have complementSquareLower := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2)
    complementLower 2
  have countNonnegative : 0 ≤ count := (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos depth)).le
  have depthNonnegative : (0 : Rational) ≤ (depth : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := depth) (Nat.zero_le depth)
  have countReading : count = (depth : Rational) + 1 := by
    dsimp only [count]
    rewrite [Fraction.Cast.natCast_add_direct, Nat.cast_one]
    rfl
  have termNonnegative : 0 ≤ parameter + count * complement := by
    calc
      (0 : Rational) = 0 + 0 := by ring1
      _ ≤ parameter + count * complement := Arithmetic.add_le_add_direct bounds.1
        (Arithmetic.mul_nonneg_direct countNonnegative complementPositive.le)
  have termUpper : parameter + count * complement ≤ count := by
    have translated := Arithmetic.add_le_add_right_direct
      (Arithmetic.neg_le_neg_direct (Arithmetic.mul_nonneg_direct depthNonnegative bounds.1)) count
    calc
      _ = -((depth : Rational) * parameter) + count := by
        dsimp only [complement]
        rewrite [countReading]
        ring1
      _ ≤ -(0 : Rational) + count := translated
      _ = count := by ring1
  have powerNonnegative := Arithmetic.pow_nonneg_direct bounds.1 depth
  have powerUpper := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 depth
  have halfNonnegative := Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2) depth
  have factorNonnegative : 0 ≤ densityFactor :=
    Arithmetic.mul_nonneg_direct scaleLower (Arithmetic.sq_nonneg_direct point.y)
  have timeSquare := Arithmetic.pow_le_pow_direct timeLower timeUpper 2
  rewrite [one_pow] at timeSquare
  have factorUpper : densityFactor ≤ 1 := by
    have paid := Arithmetic.mul_le_mul_direct scaleUpper timeSquare (Arithmetic.sq_nonneg_direct point.y)
      (by decide : (0 : Rational) ≤ 1)
    rewrite [Fraction.Field.one_mul] at paid
    exact paid
  have numeratorNonnegative : 0 ≤ densityFactor * parameter ^ depth * (parameter + count * complement) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct factorNonnegative powerNonnegative) termNonnegative
  have numeratorUpper : densityFactor * parameter ^ depth * (parameter + count * complement) ≤
      count * (1 / 2 : Rational) ^ depth := by
    have first := Arithmetic.mul_le_mul_direct factorUpper powerUpper powerNonnegative
      (by decide : (0 : Rational) ≤ 1)
    rewrite [Fraction.Field.one_mul] at first
    have second := Arithmetic.mul_le_mul_direct first termUpper termNonnegative halfNonnegative
    calc
      _ ≤ (1 / 2 : Rational) ^ depth * count := second
      _ = _ := by ring1
  have errorNonnegative : 0 ≤ error := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := complement ^ 2) _ complementSquarePositive
    calc
      (0 : Rational) * complement ^ 2 = 0 := Fraction.Field.zero_mul_direct _
      _ ≤ densityFactor * parameter ^ depth * (parameter + count * complement) := numeratorNonnegative
      _ = error * complement ^ 2 := by rewrite [← reading]; ring1
  have boundNonnegative : 0 ≤ 4 * count * (1 / 2 : Rational) ^ depth :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) countNonnegative) halfNonnegative
  have errorUpper : error ≤ 4 * count * (1 / 2 : Rational) ^ depth := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := complement ^ 2) _ complementSquarePositive
    calc
      _ = densityFactor * parameter ^ depth * (parameter + count * complement) := by rewrite [← reading]; ring1
      _ ≤ count * (1 / 2 : Rational) ^ depth := numeratorUpper
      _ = (4 * count * (1 / 2 : Rational) ^ depth) * (1 / 2 : Rational) ^ 2 := by
        have exactHalf : (4 : Rational) * (1 / 2 : Rational) ^ 2 = 1 := by decide
        calc
          _ = ((4 : Rational) * (1 / 2 : Rational) ^ 2) * (count * (1 / 2 : Rational) ^ depth) := by
            rewrite [exactHalf, Fraction.Field.one_mul]
            rfl
          _ = _ := by ring1
      _ ≤ (4 * count * (1 / 2 : Rational) ^ depth) * complement ^ 2 :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct complementSquareLower boundNonnegative
  exact Arithmetic.pow_le_pow_direct errorNonnegative errorUpper 2

/-- The actual doubled-depth cap coefficient bank pays its true density error at every original unit-box point. -/
theorem density_error_rate (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients (2 * stage))).eval (Point.environment point)) ^ 2 ≤
        (8 * (1 / 2 : Rational) ^ stage) ^ 2 := by
  have original := density_error_le prepared same expressions (2 * stage) point
    scaleLower scaleUpper timeLower timeUpper
  have weight := doubled_weight stage
  have power : (1 / 2 : Rational) ^ (2 * stage) = (1 / 2 : Rational) ^ stage * (1 / 2 : Rational) ^ stage := by
    rewrite [Nat.mul_comm 2 stage, pow_mul, pow_two]
    rfl
  have nonnegative := Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2) stage
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct weight nonnegative
  have scaledFour := Arithmetic.mul_le_mul_of_nonneg_left_direct scaled (by decide : (0 : Rational) ≤ 4)
  have bound : 4 * ((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ (2 * stage) ≤
      8 * (1 / 2 : Rational) ^ stage := by
    rewrite [power]
    calc
      _ = 4 * ((((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ stage) *
          (1 / 2 : Rational) ^ stage) := by ring1
      _ ≤ 4 * (2 * (1 / 2 : Rational) ^ stage) := scaledFour
      _ = _ := by ring1
  have countNonnegative := (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos (2 * stage))).le
  have lower : 0 ≤ 4 * ((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ (2 * stage) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) countNonnegative)
      (Arithmetic.pow_nonneg_direct (by decide) (2 * stage))
  exact original.trans (Arithmetic.pow_le_pow_direct lower bound 2)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
