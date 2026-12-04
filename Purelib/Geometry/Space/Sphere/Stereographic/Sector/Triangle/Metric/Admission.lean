module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
public import Purelib.Geometry.Plane.Metric.Field.Admission
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Uniform admission of the original compact stereographic metric -/

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Read the original common denominator of the compact coefficients in native coordinates. -/
private def denominatorBase (u v : Rational) : Rational :=
  let d := 1 + v * v
  d * d + 2 * u * v * v * (1 + v) + u * u * (1 + v) * (1 + v)

/-- The completed-square denominator base lies between one and four on the native triangle. -/
private theorem denominatorBase_bounds {u v : Rational} (hu : 0 ≤ u) (hv : 0 ≤ v) (total : u + v ≤ 1) :
    1 ≤ denominatorBase u v ∧ denominatorBase u v ≤ 4 := by
  let w := 1 + v
  let a := u * w + v * v
  have wNonnegative : 0 ≤ w :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) hv)
  have vUpper : v ≤ 1 := ((show v = 0 + v by ring1).trans_le
    (Arithmetic.add_le_add_direct hu (le_refl _))).trans total
  have aNonnegative : 0 ≤ a :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu wNonnegative)
        (Arithmetic.mul_nonneg_direct hv hv))
  have aUpper : a ≤ 1 := by
    calc
      a = (u + v) * w - v := by dsimp only [a, w]; ring1
      _ ≤ 1 * w - v := Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct total wNonnegative) (-v)
      _ = 1 := by dsimp only [w]; ring1
  have completed : denominatorBase u v = a * a + (1 + 2 * (v * v)) := by
    dsimp only [denominatorBase, a, w]
    ring1
  rw [completed]
  exact ⟨(show (1 : Rational) = 0 + (1 + 2 * 0) by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct aNonnegative aNonnegative)
      (Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.mul_nonneg_direct (by decide +kernel)
        (Arithmetic.mul_nonneg_direct hv hv)))),
    (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_direct aUpper aUpper aNonnegative (by decide +kernel))
      (Arithmetic.add_le_add_direct (le_refl (1 : Rational))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_direct vUpper vUpper hv (by decide +kernel)) (by decide +kernel)))).trans_eq
      (by decide +kernel)⟩

/-- The first-coordinate numerator of either native orientation and the density numerator are at least four. -/
private theorem numerator_lower {u v : Rational} (hu : 0 ≤ u) (hv : 0 ≤ v ∧ v ≤ 1) :
    let w := 1 + v
    let d := 1 + v * v
    let e := 1 + 2 * v - v * v
    4 ≤ 4 * d * w * w ∧ 4 ≤ 4 * (d * d + 2 * u * e + 2 * u * u) ∧
      4 ≤ 4 * w * (d + u * w) := by
  dsimp only
  let w := 1 + v
  let d := 1 + v * v
  let e := 1 + 2 * v - v * v
  have wLower : 1 ≤ w := (show (1 : Rational) = 1 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (le_refl _) hv.1)
  have dLower : 1 ≤ d := (show (1 : Rational) = 1 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.mul_nonneg_direct hv.1 hv.1))
  have wNonnegative : 0 ≤ w := (by decide +kernel : (0 : Rational) ≤ 1).trans wLower
  have dNonnegative : 0 ≤ d := (by decide +kernel : (0 : Rational) ≤ 1).trans dLower
  have eNonnegative : 0 ≤ e := by
    have tail := Arithmetic.mul_nonneg_direct hv.1 (Arithmetic.sub_nonneg_direct
      (hv.2.trans (by decide +kernel : (1 : Rational) ≤ 2)))
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      ((Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) tail).trans_eq
        (by dsimp only [e]; ring1))
  have dp : 1 ≤ d * d :=
    (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct dLower dLower (by decide +kernel) dNonnegative)
  have hLast : 1 ≤ d * d + 2 * u * e + 2 * u * u :=
    (show (1 : Rational) = 1 + 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct dp
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hu) eNonnegative))
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hu) hu))
  have hDensity : 1 ≤ d + u * w :=
    (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct dLower (Arithmetic.mul_nonneg_direct hu wNonnegative))
  have b4 : (0 : Rational) ≤ 4 := by decide +kernel
  change 4 ≤ 4 * d * w * w ∧ 4 ≤ 4 * (d * d + 2 * u * e + 2 * u * u) ∧ 4 ≤ 4 * w * (d + u * w)
  exact ⟨(show (4 : Rational) = 4 * 1 * 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct dLower b4)
          wLower (by decide +kernel) (Arithmetic.mul_nonneg_direct b4 dNonnegative))
        wLower (by decide +kernel)
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct b4 dNonnegative) wNonnegative)),
    (show (4 : Rational) = 4 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hLast b4),
    (show (4 : Rational) = 4 * 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct wLower b4)
        hDensity (by decide +kernel) (Arithmetic.mul_nonneg_direct b4 wNonnegative))⟩

/-- The exact compact coefficient and density evaluations inherit those native scalar bounds. -/
private theorem compact_values (index : Quadrant) (point : Point Rational)
    (inside : Contains index point) :
    let metric := compactMetric index
    let density := compactDensity index metric
    let native := Quadrant.unrotate index point
    let base := denominatorBase native.x native.y
    metric.xx.denominator.eval (environment point) = base ^ 2 ∧
      metric.xy.denominator.eval (environment point) = base ^ 2 ∧
      metric.yy.denominator.eval (environment point) = base ^ 2 ∧
      4 ≤ metric.xx.numerator.eval (environment point) ∧
      4 ≤ density.numerator.eval (environment point) := by
  let native := Quadrant.unrotate index point
  obtain ⟨hu, hv, total, _⟩ := covers index point inside
  have upper : native.y ≤ 1 := ((show native.y = 0 + native.y by ring1).trans_le
    (Arithmetic.add_le_add_direct hu (le_refl _))).trans total
  have readings := numerator_lower hu ⟨hv, upper⟩
  have evalMul (a b : Sparse Rational 2) :
      (a * b).eval (environment point) = a.eval (environment point) * b.eval (environment point) :=
    Sparse.eval_mul _ a b
  have evalAdd (a b : Sparse Rational 2) :
      (a + b).eval (environment point) = a.eval (environment point) + b.eval (environment point) :=
    Sparse.eval_add _ a b
  have evalSub (a b : Sparse Rational 2) :
      (a - b).eval (environment point) = a.eval (environment point) - b.eval (environment point) := by
    change (a + -b).eval (environment point) = _
    rw [evalAdd]
    change a.eval (environment point) + b.neg.eval (environment point) = _
    rw [Sparse.eval_neg]
    rfl
  have evalNeg (a : Sparse Rational 2) :
      (-a).eval (environment point) = -a.eval (environment point) := Sparse.eval_neg _ a
  have evalOne : (1 : Sparse Rational 2).eval (environment point) = 1 := Sparse.eval_constant _ 1
  have evalTwo : (2 : Sparse Rational 2).eval (environment point) = 2 := by
    have same : (2 : Sparse Rational 2) = Sparse.constant 2 := by
      apply Sparse.ext
      intro term
      exact congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient term)
        (by decide +kernel : (2 : Sparse Rational 2).terms = (Sparse.constant 2 : Sparse Rational 2).terms)
    rw [same, Sparse.eval_constant]
  have evalFour : (4 : Sparse Rational 2).eval (environment point) = 4 := by
    have same : (4 : Sparse Rational 2) = Sparse.constant 4 := by
      apply Sparse.ext
      intro term
      exact congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient term)
        (by decide +kernel : (4 : Sparse Rational 2).terms = (Sparse.constant 4 : Sparse Rational 2).terms)
    rw [same, Sparse.eval_constant]
  have choices := (by decide +kernel : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [compactMetric, compactDensity, RationalFunction.neg, denominatorBase,
      Quadrant.unrotate_zero, Quadrant.unrotate_one, Quadrant.unrotate_two, Quadrant.unrotate_three]
    simp (disch := decide) only [ite_eq_left, ite_eq_right]
    simp only [-eq_self, -iff_self, evalMul, evalAdd, evalNeg, evalSub, evalOne, evalTwo, evalFour,
      Sparse.eval_atom, Point.environment_zero, Point.environment_one, pow_two]
  · exact ⟨rfl, rfl, rfl, readings.1, readings.2.2⟩
  · exact ⟨rfl, rfl, rfl, readings.2.1, readings.2.2⟩
  · exact ⟨rfl, rfl, rfl, readings.1, readings.2.2⟩
  · exact ⟨rfl, rfl, rfl, readings.2.1, readings.2.2⟩

/-- Both the original first coefficient and its compact determinant density have a uniform positive lower bound. -/
private theorem compact_principal (index : Quadrant) (point : Point Rational) (inside : Contains index point) :
    let metric := compactMetric index
    let density := compactDensity index metric
    1 ≤ metric.xx.denominator.eval (environment point) ^ 2 ∧
      1 ≤ metric.xy.denominator.eval (environment point) ^ 2 ∧
      1 ≤ metric.yy.denominator.eval (environment point) ^ 2 ∧
      1 / 4 ≤ (metric.formAt point).matrix.a ∧ 1 / 4 ≤ density.eval (environment point) := by
  let metric := compactMetric index
  let native := Quadrant.unrotate index point
  obtain ⟨hu, hv, total, _⟩ := covers index point inside
  have base := denominatorBase_bounds hu hv total
  obtain ⟨xx, xy, yy, first, density⟩ := compact_values index point inside
  have floor : (1 : Rational) ≤ denominatorBase native.x native.y ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) base.1 2)
  have ceiling : denominatorBase native.x native.y ^ 2 ≤ 16 :=
    (Arithmetic.pow_le_pow_direct ((by decide +kernel : (0 : Rational) ≤ 1).trans base.1) base.2 2).trans_eq
      (by decide +kernel)
  have floorSq : (1 : Rational) ≤ (denominatorBase native.x native.y ^ 2) ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) floor 2)
  have ratio (value : Rational) (lower : 4 ≤ value) :
      1 / 4 ≤ value / (denominatorBase native.x native.y ^ 2) :=
    (Fraction.Order.Field.le_div_iff_pos ((by decide +kernel : (0 : Rational) < 1).trans_le floor)).mpr
      (((Arithmetic.mul_le_mul_of_nonneg_left_direct ceiling
        (by decide +kernel : (0 : Rational) ≤ 1 / 4)).trans_eq (by decide +kernel)).trans lower)
  change 1 ≤ metric.xx.denominator.eval (environment point) ^ 2 ∧
    1 ≤ metric.xy.denominator.eval (environment point) ^ 2 ∧
    1 ≤ metric.yy.denominator.eval (environment point) ^ 2 ∧ _ ∧ _
  refine ⟨xx.symm ▸ floorSq, xy.symm ▸ floorSq, yy.symm ▸ floorSq, ?_, ?_⟩
  · change 1 / 4 ≤ metric.xx.numerator.eval (environment point) / metric.xx.denominator.eval (environment point)
    rw [xx]
    exact ratio _ first
  · change 1 / 4 ≤ (compactDensity index metric).numerator.eval (environment point) /
      metric.xx.denominator.eval (environment point)
    rw [xx]
    exact ratio _ density

/-- Uniformly admit the exact original compact metric on its closed native parameter triangle.

The three original common-denominator squares have the floor one. The
original first coefficient has floor one quarter and the original
determinant has the square of that floor, via the retained compact
determinant identity.
-/
public def compactMetricAdmission (index : Quadrant) : (compactMetric index).Admission (Contains index) := by
  let metric := compactMetric index
  let density := compactDensity index metric
  refine ⟨⟨1, by decide +kernel, fun p h => (compact_principal index p h).1⟩,
    ⟨1, by decide +kernel, fun p h => (compact_principal index p h).2.1⟩,
    ⟨1, by decide +kernel, fun p h => (compact_principal index p h).2.2.1⟩,
    ⟨1 / 4, by decide +kernel, fun p h => (compact_principal index p h).2.2.2.1⟩,
    ⟨1 / 16, by decide +kernel, ?_⟩⟩
  intro point inside
  have defined := compactMetric_defined index point inside
  have densityDefined : density.Defined (environment point) := defined.1
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  have originalDefined : metric.determinant.Defined (environment point) := by
    rw [← connection.determinant_eq]
    exact connection.determinant_defined point defined
  have read : metric.determinant.eval (environment point) = (metric.formAt point).determinant := by
    rw [← connection.determinant_eq]
    exact connection.determinant_eval point defined
  have exactDet := (compactDensity_on index).factorization.identity.eval (environment point) originalDefined
    (RationalFunction.defined_mul _ _ _
      (RationalFunction.defined_mul _ _ _ densityDefined densityDefined) (RationalFunction.defined_constant _ _))
  rw [read, RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_constant,
    Fraction.Field.mul_one_direct] at exactDet
  have densityFloor : 1 / 4 ≤ density.eval (environment point) := (compact_principal index point inside).2.2.2.2
  have square : (1 / 4 : Rational) ^ 2 ≤ density.eval (environment point) ^ 2 :=
    Arithmetic.pow_le_pow_direct (by decide +kernel) densityFloor 2
  simp only [pow_two] at square
  change (metric.formAt point).determinant = density.eval (environment point) * density.eval (environment point)
    at exactDet
  rw [← exactDet] at square
  exact (show (1 / 16 : Rational) = (1 / 4) * (1 / 4) by decide +kernel).trans_le square

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
