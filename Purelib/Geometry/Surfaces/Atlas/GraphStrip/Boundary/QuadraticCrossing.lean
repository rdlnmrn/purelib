module

public import Purelib.Algebra.Quadratic.Pair.Norm
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Finite graph intersections and tangent trigonometry in a rational quadratic extension. -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Plane (Point)

/-- The discriminant of the difference of two quadratic graph polynomials. -/
@[expose] def discriminant (a b c : Rational) : Rational := b ^ 2 - 4 * a * c

/-- Read the plus branch of the quadratic formula in the original quadratic extension.

The radicand is represented by the generator relation, and the sign of the
quadratic coefficient determines which of the two ordered roots this denotes. -/
@[expose] def positiveGeneratorRoot (a b c : Rational) : Pair Rational (-discriminant a b c) :=
  ⟨-b / (2 * a), 1 / (2 * a)⟩

/-- The displayed quadratic-extension coordinate is an exact root of the original difference. -/
theorem positiveGeneratorRoot_zero (a b c : Rational) (nonzero : a ≠ 0) :
    let x := positiveGeneratorRoot a b c
    Pair.scalar a * x ^ 2 + Pair.scalar b * x + Pair.scalar c = 0 := by
  let d := 2 * a
  have dNonzero : d ≠ 0 := Field.mul_ne_zero_direct (by decide +kernel : (2 : Rational) ≠ 0) nonzero
  let x := positiveGeneratorRoot a b c
  have real : x.re * d = -b := Field.div_mul_cancel_of_ne _ _ dNonzero
  have imaginary : x.im * d = 1 := Field.div_mul_cancel_of_ne _ _ dNonzero
  change Pair.scalar a * x ^ 2 + Pair.scalar b * x + Pair.scalar c = 0
  rw [pow_two]
  apply Pair.ext
  · simp only [Pair.add_re, Pair.mul_re, Pair.scalar_re, Pair.scalar_im, Pair.zero_re]
    apply Field.mul_right_cancel_of_ne (Field.mul_ne_zero_direct dNonzero dNonzero)
    calc
      _ = a * ((x.re * d) ^ 2 + discriminant a b c * (x.im * d) ^ 2) +
        b * (x.re * d) * d + c * d ^ 2 := by ring1
      _ = _ := by
        rw [real, imaginary]
        dsimp only [d, discriminant]
        ring1
  · simp only [Pair.add_im, Pair.mul_im, Pair.mul_re, Pair.scalar_re, Pair.scalar_im, Pair.zero_im]
    apply Field.mul_right_cancel_of_ne (Field.mul_ne_zero_direct dNonzero dNonzero)
    calc
      _ = 2 * a * (x.re * d) * (x.im * d) + b * (x.im * d) * d := by ring1
      _ = _ := by
        rw [real, imaginary]
        dsimp only [d]
        ring1

/-- The positively directed tangent of the displayed quadratic graph at an exact extension coordinate. -/
@[expose] def quadraticTangent {delta : Rational} (a b : Rational) (x : Pair Rational (-delta)) :
    Point (Pair Rational (-delta)) :=
  ⟨1, Pair.scalar (2 * a) * x + Pair.scalar b⟩

/-- The norm of a Euclidean graph tangent quadrance is strictly positive whenever `0 ≤ delta`.

Writing `(1 + slope^2).norm = 1 + 2 u^2 + 2 δ v^2 + (u^2 - δ v^2)^2` shows the norm is at least
one without requiring `delta` to be positive or nonsquare. -/
private theorem tangentQuadrance_norm_pos {delta : Rational} (nonnegative : 0 ≤ delta)
    (slope : Pair Rational (-delta)) : 0 < (1 + slope ^ 2).norm := by
  have firstNonneg : 0 ≤ 2 * slope.re ^ 2 :=
    mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) (sq_nonneg_direct slope.re)
  have secondNonneg : 0 ≤ 2 * delta * slope.im ^ 2 :=
    mul_nonneg_direct (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) nonnegative)
      (sq_nonneg_direct slope.im)
  have thirdNonneg : 0 ≤ (slope.re ^ 2 - delta * slope.im ^ 2) ^ 2 :=
    sq_nonneg_direct _
  have tailNonneg :
      0 ≤ 2 * slope.re ^ 2 + 2 * delta * slope.im ^ 2 + (slope.re ^ 2 - delta * slope.im ^ 2) ^ 2 := by
    have ab := add_le_add_direct firstNonneg secondNonneg
    rw [Field.zero_add] at ab
    have abc := add_le_add_direct ab thirdNonneg
    rwa [Field.zero_add] at abc
  have identity : (1 + slope ^ 2).norm =
      1 + (2 * slope.re ^ 2 + 2 * delta * slope.im ^ 2 + (slope.re ^ 2 - delta * slope.im ^ 2) ^ 2) := by
    rw [pow_two, Pair.norm, Pair.add_re, Pair.add_im, Pair.one_re, Pair.one_im, Pair.mul_re, Pair.mul_im]
    ring1
  exact identity.symm ▸ add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1) tailNonneg

/-- The product quadrance used in spread and cross for graph tangents. -/
@[expose] def tangentNormProduct {delta : Rational} (left right : Pair Rational (-delta)) :
    Pair Rational (-delta) :=
  (1 + left ^ 2) * (1 + right ^ 2)

/-- The original quadrance product is a unit for every nonnegative radicand. -/
theorem tangentNormProduct_inverse {delta : Rational} (nonnegative : 0 ≤ delta)
    (left right : Pair Rational (-delta)) :
    tangentNormProduct left right * (tangentNormProduct left right).inverse = 1 := by
  unfold tangentNormProduct
  apply Pair.mul_inverse
  rw [Pair.norm_mul]
  exact Field.mul_ne_zero_direct (tangentQuadrance_norm_pos nonnegative left).ne'
    (tangentQuadrance_norm_pos nonnegative right).ne'

/-- Euclidean spread of graph directions with original slopes `left` and `right`. -/
@[expose] def tangentSpread {delta : Rational} (left right : Pair Rational (-delta)) :
    Pair Rational (-delta) :=
  (right - left) ^ 2 * (tangentNormProduct left right).inverse

/-- Euclidean cross of graph directions with original slopes `left` and `right`. -/
@[expose] def tangentCross {delta : Rational} (left right : Pair Rational (-delta)) :
    Pair Rational (-delta) :=
  (1 + left * right) ^ 2 * (tangentNormProduct left right).inverse

/-- The exact spread and cross add to one in the original quadratic extension. -/
theorem tangentSpread_add_cross {delta : Rational} (nonnegative : 0 ≤ delta)
    (left right : Pair Rational (-delta)) :
    tangentSpread left right + tangentCross left right = 1 := by
  have lagrange : (right - left) ^ 2 + (1 + left * right) ^ 2 = tangentNormProduct left right := by
    unfold tangentNormProduct
    ring1
  rw [tangentSpread, tangentCross, ← add_mul, lagrange, tangentNormProduct_inverse nonnegative]

/-- The lifted-projection displacement between two graph directions, with the original
positive scale given by the quadrances of any intermediate directions. -/
@[expose] def graphDisplacement {delta : Rational} (source target : Pair Rational (-delta)) :
    Pair (Pair Rational (-delta)) 1 :=
  ⟨1 + source * target, target - source⟩

/-- Replacing a direct graph tangent turn with two turns through the retained crossing
tangent leaves the same projected direction. The extra factor is the middle quadrance. -/
theorem graphDisplacement_compose {delta : Rational} (source middle target : Pair Rational (-delta)) :
    graphDisplacement source middle * graphDisplacement middle target =
      Pair.scale (1 + middle ^ 2) (graphDisplacement source target) := by
  apply Pair.ext
  · simp only [Pair.mul_re, graphDisplacement, Pair.scale]
    ring1
  · simp only [Pair.mul_im, graphDisplacement, Pair.scale]
    ring1

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

end
