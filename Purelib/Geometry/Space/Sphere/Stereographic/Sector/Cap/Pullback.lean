module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Exact sphere primitive pullbacks on the original chord caps

The original sphere primitive pullback bank consumes the supplied actual
cap map and its original first-partial entries. Its exact chord-kernel and
boundary readbacks retain that same map, arc preparation and derivative
bank, including collapsed parameter boundaries.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Pullback

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational.Plane
open Primitive.Pullback (coefficients coefficients_eval)

variable {map : RationalMap} {boundaries : Boundaries} {index : Quadrant}

/-- The scale entry reads the same exact cap displacement and supplied original sphere primitive. -/
theorem scale_eval (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    (coefficients expressions 0).eval (Point.environment point) =
      Primitive.value (parameterize boundaries index point.x point.y)
        (Differential.scalePartial prepared point.y) := by
  cases same
  rewrite [coefficients_eval expressions point (Map.defined prepared point), Map.eval prepared point]
  have variation := Map.scale_partial prepared point
  rewrite [expressions.first_eq, expressions.first_eq, Point.environment_zero, Point.environment_one]
  rewrite [variation]
  rfl

/-- The time entry consumes scale times the same stored original quarter-arc tangent. -/
theorem time_eval (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    (coefficients expressions 1).eval (Point.environment point) =
      Primitive.value (parameterize boundaries index point.x point.y)
        (Differential.timePartial prepared point.x point.y) := by
  cases same
  rewrite [coefficients_eval expressions point (Map.defined prepared point), Map.eval prepared point]
  have variation := Map.time_partial prepared point
  rewrite [expressions.first_eq, expressions.first_eq, Point.environment_zero, Point.environment_one]
  rewrite [variation]
  rfl

/-- The actual sphere denominator on the unchanged cap map reduces to its exact positive chord factor. -/
theorem denominator_product (boundaries : Boundaries) (index : Quadrant) (scale time : Rational) :
    Stereographic.denominator.eval (Point.environment (parameterize boundaries index scale time)) * (time ^ 2 + 1) =
      2 * (1 + (1 - 2 * scale + 2 * scale ^ 2) * time ^ 2) := by
  let horizontal := 1 - scale + scale * (1 - time ^ 2) / (time ^ 2 + 1)
  let vertical := scale * (2 * time) / (time ^ 2 + 1)
  have nonzero := Circle.denominator_real_nonzero time
  have first : horizontal * (time ^ 2 + 1) = (time ^ 2 + 1) - 2 * scale * time ^ 2 := by
    dsimp only [horizontal]
    calc
      _ = (1 - scale) * (time ^ 2 + 1) +
          (scale * (1 - time ^ 2) / (time ^ 2 + 1)) * (time ^ 2 + 1) := by ring1
      _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1
  have second : vertical * (time ^ 2 + 1) = scale * (2 * time) :=
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  rewrite [denominator_eval, parameterize_readback]
  have radius := Quadrant.rotate_radius index (⟨horizontal, vertical⟩ : Point Rational)
  change (1 + (Quadrant.rotate index ⟨horizontal, vertical⟩).x *
      (Quadrant.rotate index ⟨horizontal, vertical⟩).x +
      (Quadrant.rotate index ⟨horizontal, vertical⟩).y *
      (Quadrant.rotate index ⟨horizontal, vertical⟩).y) * _ = _
  calc
    _ = (1 + ((Quadrant.rotate index ⟨horizontal, vertical⟩).x *
        (Quadrant.rotate index ⟨horizontal, vertical⟩).x +
        (Quadrant.rotate index ⟨horizontal, vertical⟩).y *
        (Quadrant.rotate index ⟨horizontal, vertical⟩).y)) * (time ^ 2 + 1) := by ring1
    _ = (1 + (horizontal * horizontal + vertical * vertical)) * (time ^ 2 + 1) := by
      rewrite [radius]
      rfl
    _ = _ := by
      apply Fraction.Field.mul_right_cancel_of_ne nonzero
      calc
        _ = (time ^ 2 + 1) * (time ^ 2 + 1) +
            (horizontal * (time ^ 2 + 1)) * (horizontal * (time ^ 2 + 1)) +
            (vertical * (time ^ 2 + 1)) * (vertical * (time ^ 2 + 1)) := by ring1
        _ = _ := by rewrite [first, second]; ring1

/-- Clearing the actual sphere denominator reads twice the original ordered tangent determinant. -/
private theorem value_product (point tangent : Point Rational) :
    Primitive.value point tangent * Stereographic.denominator.eval (Point.environment point) =
      2 * Determinant.positionDeterminant point tangent := by
  have nonzero := (denominator_positive point).ne'
  rewrite [denominator_eval] at nonzero
  rewrite [Primitive.value_readback, denominator_eval]
  calc
    _ = -((2 * point.y / (1 + point.x * point.x + point.y * point.y)) *
          (1 + point.x * point.x + point.y * point.y)) * tangent.x +
        ((2 * point.x / (1 + point.x * point.x + point.y * point.y)) *
          (1 + point.x * point.x + point.y * point.y)) * tangent.y := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      dsimp only [Determinant.positionDeterminant]
      ring1

/-- The actual cap scale variation has the exact original chord determinant at every parameter. -/
private theorem scale_determinant (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) :
    Determinant.positionDeterminant (parameterize boundaries index scale time)
        (Differential.scalePartial prepared time) = 2 * time / (time ^ 2 + 1) := by
  rewrite [Differential.scalePartial, Radial.arcPoint_eq]
  have affine : Determinant.positionDeterminant (parameterize boundaries index scale time)
      (Point.Vector.displacement (Quadrant.axis index) (boundaries.point index 1 time)) =
      Determinant.positionDeterminant (Quadrant.axis index) (boundaries.point index 1 time) := by
    dsimp only [parameterize, Point.Affine.affineCombination, Point.Vector.displacement,
      Determinant.positionDeterminant]
    ring1
  rewrite [affine, boundaries.arc_coordinates]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Determinant.positionDeterminant] <;> ring1

/-- The actual cap time variation clears to the same retained axis and arc tangent determinants. -/
private theorem time_determinant_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) :
    Determinant.positionDeterminant (parameterize boundaries index scale time)
        (Differential.timePartial prepared scale time) * ((time ^ 2 + 1) * (time ^ 2 + 1)) =
      2 * scale * (1 + (2 * scale - 1) * time ^ 2) := by
  have axis := Differential.axis_determinant prepared time
  have arc := (Radial.arc_determinant prepared time).trans (Radial.arc_eta prepared time)
  have order : 1 + time ^ 2 = time ^ 2 + 1 := by ring1
  rewrite [order] at arc
  have arcProduct : Determinant.positionDeterminant (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) *
      ((time ^ 2 + 1) * (time ^ 2 + 1)) = 2 * (time ^ 2 + 1) := by
    rewrite [arc]
    calc
      _ = ((2 / (time ^ 2 + 1)) * (time ^ 2 + 1)) * (time ^ 2 + 1) := by ring1
      _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Circle.denominator_real_nonzero time)]; rfl
  have affine : Determinant.positionDeterminant (parameterize boundaries index scale time)
      (Differential.timePartial prepared scale time) =
      scale * (1 - scale) * Determinant.positionDeterminant (Quadrant.axis index) (Radial.arcTangent prepared time) +
        scale * scale * Determinant.positionDeterminant
          (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) := by
    rewrite [parameterize, ← Radial.arcPoint_eq prepared time]
    dsimp only [Point.Affine.affineCombination, Differential.timePartial, Point.Vector.scale,
      Determinant.positionDeterminant]
    ring1
  rewrite [affine]
  calc
    _ = scale * (1 - scale) *
        (Determinant.positionDeterminant (Quadrant.axis index) (Radial.arcTangent prepared time) *
          ((time ^ 2 + 1) * (time ^ 2 + 1))) +
      scale * scale * (Determinant.positionDeterminant
        (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) *
        ((time ^ 2 + 1) * (time ^ 2 + 1))) := by ring1
    _ = _ := by rewrite [axis, arcProduct]; ring1

/-- The reduced exact chord denominator is positive on the whole original rational parameter plane. -/
theorem denominator_positive (boundaries : Boundaries) (index : Quadrant) (scale time : Rational) :
    0 < 1 + (1 - 2 * scale + 2 * scale ^ 2) * time ^ 2 := by
  have angular := Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Fraction.Order.Arithmetic.sq_nonneg_direct time) (by decide : (0 : Rational) < 1)
  have actual := Fraction.Order.Arithmetic.mul_pos_direct
    (Stereographic.denominator_positive (parameterize boundaries index scale time)) angular
  rewrite [denominator_product] at actual
  exact Fraction.Order.Arithmetic.pos_of_mul_pos_right_direct actual (by decide : (0 : Rational) ≤ 2)

/-- The true scale pullback coefficient has its exact unchanged-map reciprocal chord kernel. -/
theorem scale_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    (coefficients expressions 0).eval (Point.environment point) =
      2 * point.y / (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) := by
  rewrite [scale_eval prepared same expressions point]
  have primitive := value_product (parameterize boundaries index point.x point.y)
    (Differential.scalePartial prepared point.y)
  have denominator := denominator_product boundaries index point.x point.y
  have nonzero := Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0)
    (denominator_positive boundaries index point.x point.y).ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (Primitive.value (parameterize boundaries index point.x point.y) (Differential.scalePartial prepared point.y) *
        Stereographic.denominator.eval (Point.environment (parameterize boundaries index point.x point.y))) *
        (point.y ^ 2 + 1) := by rewrite [← denominator]; ring1
    _ = 2 * ((2 * point.y / (point.y ^ 2 + 1)) * (point.y ^ 2 + 1)) := by
      rewrite [primitive, scale_determinant]
      ring1
    _ = 4 * point.y := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Circle.denominator_real_nonzero point.y)]
      ring1
    _ = _ := by
      have chord := (denominator_positive boundaries index point.x point.y).ne'
      calc
        _ = 2 * ((2 * point.y / (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) *
            (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ chord]
          ring1
        _ = _ := by ring1

/-- The true time pullback coefficient reads the same actual arc tangent through two exact reciprocal factors. -/
theorem time_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    (coefficients expressions 1).eval (Point.environment point) =
      (2 * point.x * (1 + (2 * point.x - 1) * point.y ^ 2)) /
        ((point.y ^ 2 + 1) * (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) := by
  rewrite [time_eval prepared same expressions point]
  have primitive := value_product (parameterize boundaries index point.x point.y)
    (Differential.timePartial prepared point.x point.y)
  have denominator := denominator_product boundaries index point.x point.y
  have angular := Circle.denominator_real_nonzero point.y
  have chord := (denominator_positive boundaries index point.x point.y).ne'
  have nonzero := Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0)
    (Fraction.Field.mul_ne_zero_direct angular chord)
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (Primitive.value (parameterize boundaries index point.x point.y)
          (Differential.timePartial prepared point.x point.y) *
        Stereographic.denominator.eval (Point.environment (parameterize boundaries index point.x point.y))) *
        ((point.y ^ 2 + 1) * (point.y ^ 2 + 1)) := by
      calc
        _ = (Primitive.value (parameterize boundaries index point.x point.y)
            (Differential.timePartial prepared point.x point.y) *
          (2 * (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2))) * (point.y ^ 2 + 1) := by ring1
        _ = _ := by rewrite [← denominator]; ring1
    _ = 2 * (Determinant.positionDeterminant (parameterize boundaries index point.x point.y)
        (Differential.timePartial prepared point.x point.y) * ((point.y ^ 2 + 1) * (point.y ^ 2 + 1))) := by
      rewrite [primitive]
      ring1
    _ = 2 * (2 * point.x * (1 + (2 * point.x - 1) * point.y ^ 2)) := by
      rewrite [time_determinant_product]
      rfl
    _ = _ := by
      calc
        _ = 2 * (((2 * point.x * (1 + (2 * point.x - 1) * point.y ^ 2)) /
            ((point.y ^ 2 + 1) * (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2))) *
          ((point.y ^ 2 + 1) * (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2))) := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct angular chord)]
          rfl
        _ = _ := by ring1

/-- The unchanged cap time coefficient separates into its exact angular and chord reciprocal terms. -/
theorem time_kernel_sum (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    (coefficients expressions 1).eval (Point.environment point) =
      2 / (point.y ^ 2 + 1) +
        (point.x - 1) * (2 / (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) := by
  rewrite [time_kernel prepared same expressions point]
  have angular := Circle.denominator_real_nonzero point.y
  have chord := (denominator_positive boundaries index point.x point.y).ne'
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct angular chord)
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct angular chord)]
  calc
    _ = (2 / (point.y ^ 2 + 1) * (point.y ^ 2 + 1)) *
        (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) +
      (point.x - 1) * ((2 / (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) *
        (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) * (point.y ^ 2 + 1) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ angular, Fraction.Field.div_mul_cancel_of_ne _ _ chord]
      ring1
    _ = _ := by ring1

/-- The actual original sphere density and retained cap Jacobian have the exact reciprocal-square reading. -/
theorem density_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (point : Point Rational) :
    density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) =
      (4 * point.x * point.y ^ 2) /
        ((1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) *
          (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2)) := by
  cases same
  rewrite [Map.determinant_eval prepared expressions point, Map.eval prepared point,
    Differential.jacobian_kernel, density_eval]
  let actual := 1 + (parameterize boundaries index point.x point.y).x *
      (parameterize boundaries index point.x point.y).x +
    (parameterize boundaries index point.x point.y).y * (parameterize boundaries index point.x point.y).y
  let angular := point.y ^ 2 + 1
  let chord := 1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2
  have relation := denominator_product boundaries index point.x point.y
  rewrite [denominator_eval] at relation
  change actual * angular = 2 * chord at relation
  have actualNonzero := (Stereographic.denominator_positive (parameterize boundaries index point.x point.y)).ne'
  rewrite [denominator_eval] at actualNonzero
  have angularNonzero := Circle.denominator_real_nonzero point.y
  have chordNonzero := (denominator_positive boundaries index point.x point.y).ne'
  have actualSquare := Fraction.Field.mul_ne_zero_direct actualNonzero actualNonzero
  have angularSquare := Fraction.Field.mul_ne_zero_direct angularNonzero angularNonzero
  have chordSquare := Fraction.Field.mul_ne_zero_direct chordNonzero chordNonzero
  change (4 / (actual * actual)) * ((point.x * (4 * point.y ^ 2)) / (angular * angular)) =
    (4 * point.x * point.y ^ 2) / (chord * chord)
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct actualSquare angularSquare)
  calc
    _ = ((4 / (actual * actual)) * (actual * actual)) *
        (((point.x * (4 * point.y ^ 2)) / (angular * angular)) * (angular * angular)) := by ring1
    _ = 4 * (point.x * (4 * point.y ^ 2)) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ actualSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ angularSquare]
      rfl
    _ = ((4 * point.x * point.y ^ 2) / (chord * chord)) * ((2 * chord) * (2 * chord)) := by
      calc
        _ = 4 * (((4 * point.x * point.y ^ 2) / (chord * chord)) * (chord * chord)) := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ chordSquare]
          ring1
        _ = _ := by ring1
    _ = _ := by rewrite [← relation]; ring1

/-- The actual collapsed scale-zero side has zero time coefficient from the same retained pullback bank. -/
theorem time_zero (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (time : Rational) :
    (coefficients expressions 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  rewrite [time_eval prepared same expressions]
  dsimp only [Differential.timePartial, Point.Vector.scale]
  rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct]
  dsimp only [Primitive.value]
  rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct]
  ring1

/-- The actual initial-time side has zero scale coefficient, including its original collapsed endpoint. -/
theorem scale_initial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (scale : Rational) :
    (coefficients expressions 0).eval (Point.environment (⟨scale, 0⟩ : Point Rational)) = 0 := by
  rewrite [scale_kernel prepared same expressions]
  change 2 * 0 / _ = 0
  rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.zero_div_direct]
  rfl

/-- The outer side reads the genuine eta of the same supplied original arc preparation and tangent. -/
theorem time_outer (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (time : Rational) :
    (coefficients expressions 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) := by
  rewrite [time_eval prepared same expressions, parameterize_one, ← Radial.arcPoint_eq prepared time]
  dsimp only [Differential.timePartial, Point.Vector.scale]
  rewrite [Fraction.Field.one_mul, Fraction.Field.one_mul,
    Primitive.value_unit _ _ (Radial.arc_radius prepared time)]
  calc
    _ = Determinant.positionDeterminant (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) := by
      dsimp only [Determinant.positionDeterminant]
      ring1
    _ = _ := Radial.arc_determinant prepared time

/-- The actual shared chord retains its original triangle point and original ordered axis displacement. -/
theorem scale_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (scale : Rational) :
    (coefficients expressions 0).eval (Point.environment (⟨scale, 1⟩ : Point Rational)) =
      Primitive.value (Triangle.parameterize index (1 - scale) scale)
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) := by
  rewrite [scale_eval prepared same expressions, parameterize_terminal]
  rewrite [Differential.scalePartial, Radial.arcPoint_eq, (boundaries.arc_endpoints index).2]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Pullback
