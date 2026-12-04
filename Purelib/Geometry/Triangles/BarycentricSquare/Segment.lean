module

public import Purelib.Geometry.Triangles.BarycentricSquare
public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Tactic.Ring

/-! # Exact projective segment position and velocity in the original barycentric square chart -/

public section

namespace Purelib.Geometry.Triangles.BarycentricSquare

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Vector (displacement scale transform transform_mul transform_scale)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The positive affine normalizer of the original rational barycentric chart. -/
@[expose] def normalizer (point : Point Rational) : Rational := 1 + point.x + point.y

/-- The actual affine normalizer reads the same weighted original endpoint normalizers. -/
theorem normalizer_affine (first last : Point Rational) (time : Rational) :
    normalizer (affineCombination (1 - time) first time last) =
      (1 - time) * normalizer first + time * normalizer last := by
  unfold normalizer affineCombination
  ring1

/-- An original quotient times its nonzero denominator reads its literal numerator. -/
private theorem mul_quotient (numerator denominator : Rational) (nonzero : denominator ≠ 0) :
    denominator * (numerator / denominator) = numerator :=
  (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero)

/-- The original rational square sends the actual native segment to its weighted physical endpoint interpolation.

The weights retain the original two endpoint normalizers and the
normalizer of the displayed native parameter. This gives a common exact
physical position for two charts with the same reversed weights.
-/
theorem segment_position (first last : Point Rational) (firstMember : Domain first) (lastMember : Domain last)
    (time : Rational) :
    let native := affineCombination (1 - time) first time last
    let normal := (1 - time) * normalizer first + time * normalizer last
    map.eval native =
      scale normal⁻¹ (affineCombination ((1 - time) * normalizer first) (map.eval first)
        (time * normalizer last) (map.eval last)) := by
  let native := affineCombination (1 - time) first time last
  let a := normalizer first
  let b := normalizer last
  let c := (1 - time) * a + time * b
  have aNonzero : a ≠ 0 := ((show (0 : Rational) < 1 by decide).trans_le
    (map_denominator_bounds first firstMember).1).ne'
  have bNonzero : b ≠ 0 := ((show (0 : Rational) < 1 by decide).trans_le
    (map_denominator_bounds last lastMember).1).ne'
  have blend (x y : Rational) :
      ((1 - time) * x + time * y) / c =
        c⁻¹ * ((1 - time) * a * (x / a) + time * b * (y / b)) := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = c⁻¹ * ((1 - time) * (a * (x / a)) + time * (b * (y / b))) := by
        rw [mul_quotient x a aNonzero, mul_quotient y b bNonzero]
        ring1
      _ = _ := by ring1
  dsimp only
  rw [map_eval native, map_eval first, map_eval last]
  have ownNormalizer : 1 + native.x + native.y = c := normalizer_affine first last time
  rw [ownNormalizer]
  exact Point.ext (blend first.x last.x) (blend first.y last.y)

/-- The two endpoint normalizers convert the actual native Jacobian velocity to its physical endpoint displacement.

The factor is positive on a unit-square side. The original chart and
Jacobian expressions are retained, so the formula compares signed
velocities at their original parameters.
-/
theorem segment_velocity (expressions : RationalMap.Expressions map)
    (first last : Point Rational) (firstMember : Domain first) (lastMember : Domain last) (time : Rational) :
    let native := affineCombination (1 - time) first time last
    let normal := (1 - time) * normalizer first + time * normalizer last
    transform (Matrix.RationalFunctions.eval (environment native) expressions.jacobian)
      (displacement first last) =
      scale (normalizer first * normalizer last / (normal * normal))
        (displacement (map.eval first) (map.eval last)) := by
  let native := affineCombination (1 - time) first time last
  let a := normalizer first
  let b := normalizer last
  let c := (1 - time) * a + time * b
  have aNonzero : a ≠ 0 := ((show (0 : Rational) < 1 by decide).trans_le
    (map_denominator_bounds first firstMember).1).ne'
  have bNonzero : b ≠ 0 := ((show (0 : Rational) < 1 by decide).trans_le
    (map_denominator_bounds last lastMember).1).ne'
  have quotientDifference (x y : Rational) :
      a * b / (c * c) * (y / b - x / a) = (a * y - b * x) / (c * c) := by
    rw [Fraction.Field.div_eq_mul_inv_direct (a * b) (c * c),
      Fraction.Field.div_eq_mul_inv_direct (a * y - b * x) (c * c)]
    calc
      _ = (a * (b * (y / b)) - b * (a * (x / a))) * (c * c)⁻¹ := by ring1
      _ = _ := by rw [mul_quotient y b bNonzero, mul_quotient x a aNonzero]
  dsimp only
  rw [jacobian expressions native, map_eval first, map_eval last]
  have ownNormalizer : 1 + native.x + native.y = c := normalizer_affine first last time
  rw [ownNormalizer]
  apply Point.ext
  · change (c - native.x) / (c * c) * (last.x - first.x) + -native.x / (c * c) * (last.y - first.y) =
      a * b / (c * c) * (last.x / b - first.x / a)
    rw [quotientDifference]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have exactNumerator : (c - native.x) * (last.x - first.x) - native.x * (last.y - first.y) =
        a * last.x - b * first.x := by
      unfold c native a b normalizer affineCombination
      ring1
    rw [← exactNumerator]
    ring1
  · change -native.y / (c * c) * (last.x - first.x) + (c - native.y) / (c * c) * (last.y - first.y) =
      a * b / (c * c) * (last.y / b - first.y / a)
    rw [quotientDifference]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have exactNumerator : -native.y * (last.x - first.x) + (c - native.y) * (last.y - first.y) =
        a * last.y - b * first.y := by
      unfold c native a b normalizer affineCombination
      ring1
    rw [← exactNumerator]
    ring1

/-- Affine postcomposition keeps the exact physical weighted-segment position and velocity laws.

The target chart expression is the literal composition. The equalities
use its actual evaluated position and the original Jacobian cache.
-/
theorem segment_postcompose_affine {inner outer : RationalMap} (matrix : Matrix Rational) (offset : Point Rational)
    (outerOriginal : outer = RationalMap.Affine.ofMatrix matrix offset)
    (derivatives : RationalMap.Expressions inner)
    (composed : RationalMap.Expressions (outer.compose inner))
    (first last : Point Rational) (time : Rational)
    (firstDefined : inner.Defined first) (lastDefined : inner.Defined last)
    (nativeDefined : inner.Defined (affineCombination (1 - time) first time last))
    (nonzero : (1 - time) * normalizer first + time * normalizer last ≠ 0)
    (position :
      inner.eval (affineCombination (1 - time) first time last) =
        scale ((1 - time) * normalizer first + time * normalizer last)⁻¹
          (affineCombination ((1 - time) * normalizer first) (inner.eval first)
            (time * normalizer last) (inner.eval last)))
    (velocity :
      transform (Matrix.RationalFunctions.eval (environment (affineCombination (1 - time) first time last))
        derivatives.jacobian) (displacement first last) =
        scale (normalizer first * normalizer last /
          (((1 - time) * normalizer first + time * normalizer last) *
            ((1 - time) * normalizer first + time * normalizer last)))
          (displacement (inner.eval first) (inner.eval last))) :
    let native := affineCombination (1 - time) first time last
    let normal := (1 - time) * normalizer first + time * normalizer last
    let actual := outer.compose inner
    actual.eval native =
      scale normal⁻¹ (affineCombination ((1 - time) * normalizer first) (actual.eval first)
        (time * normalizer last) (actual.eval last)) ∧
    transform (Matrix.RationalFunctions.eval (environment native) composed.jacobian) (displacement first last) =
      scale (normalizer first * normalizer last / (normal * normal))
        (displacement (actual.eval first) (actual.eval last)) := by
  cases outerOriginal
  let outer := RationalMap.Affine.ofMatrix matrix offset
  let outerDerivatives := RationalMap.Expressions.ofMap outer
  let native := affineCombination (1 - time) first time last
  have read {point : Point Rational} (defined : inner.Defined point) :
      (outer.compose inner).eval point = outer.eval (inner.eval point) :=
    RationalMap.compose_eval _ _ _ defined (RationalMap.Affine.defined _ _ _)
  dsimp only
  constructor
  · rw [read nativeDefined, read firstDefined, read lastDefined, position]
    exact RationalMap.Affine.eval_scaleCombination matrix offset _ _ _ _ nonzero
  · rw [RationalMap.Expressions.jacobian_compose outerDerivatives derivatives composed native
      nativeDefined (RationalMap.Affine.defined _ _ _),
      RationalMap.Affine.jacobian matrix offset rfl outerDerivatives, transform_mul, velocity, transform_scale,
      read firstDefined, read lastDefined, RationalMap.Affine.transform_displacement matrix offset rfl]

/-- The same native normalizers give weighted segment position and velocity in every actual cyclic chart. -/
theorem vertexMap_segment (vertex : Fin 3) (expressions : RationalMap.Expressions (vertexMap vertex))
    (first last : Point Rational) (time : Rational)
    (firstMember : Domain first) (lastMember : Domain last)
    (nativeMember : Domain (affineCombination (1 - time) first time last)) :
    let native := affineCombination (1 - time) first time last
    let normal := (1 - time) * normalizer first + time * normalizer last
    let chart := vertexMap vertex
    chart.eval native =
      scale normal⁻¹ (affineCombination ((1 - time) * normalizer first) (chart.eval first)
        (time * normalizer last) (chart.eval last)) ∧
    transform (Matrix.RationalFunctions.eval (environment native) expressions.jacobian) (displacement first last) =
      scale (normalizer first * normalizer last / (normal * normal))
        (displacement (chart.eval first) (chart.eval last)) := by
  let native := affineCombination (1 - time) first time last
  have defined : (1 - time) * normalizer first + time * normalizer last ≠ 0 := by
    rw [← normalizer_affine first last time]
    exact ((show 0 < (1 : Rational) by decide).trans_le (map_denominator_bounds native nativeMember).1).ne'
  obtain ⟨matrix, offset, affine⟩ := rotation_affine (reverseVertex vertex)
  exact segment_postcompose_affine matrix offset affine (.ofMap map) expressions first last time
    (map_defined first firstMember) (map_defined last lastMember) (map_defined native nativeMember) defined
    (segment_position first last firstMember lastMember time)
    (segment_velocity (.ofMap map) first last firstMember lastMember time)

end Purelib.Geometry.Triangles.BarycentricSquare

end
