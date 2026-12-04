module

public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.RationalFunctions.Multivariate.Composition

public import Purelib.Geometry.Space.Sphere.Stereographic
public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Sparse.Ring
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive

/-!
# Opposite stereographic chart and original rational overlap

The opposite ambient expression bank reflects the original second and third
coordinates. The rational overlap retains its original coordinate, Jacobian,
inverse and partial banks, and its actual readings identify both positions
and induced metric fields on the same admitted overlap.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

namespace Opposite

/-- The opposite chart's actual ambient expressions reflect the original second and third coordinates. -/
@[expose] def expressions : Vector3 (RationalFunction 2) :=
  ⟨Stereographic.expressions.t, RationalFunction.neg Stereographic.expressions.r,
    RationalFunction.neg Stereographic.expressions.s⟩

/-- Materialize the opposite chart's actual ambient partial vectors once from its original expression bank. -/
@[expose] def partials : VectorData (Vector3 (RationalFunction 2)) 2 :=
  let original := expressions
  vectorOfFn (fun index => ⟨original.t.derivative index, original.r.derivative index, original.s.derivative index⟩)

/-- Read the opposite chart's actual ambient position at the original plane point. -/
@[expose] def position (point : Point Rational) : Vector3 Rational :=
  let environment := Point.environment point
  ⟨expressions.t.eval environment, expressions.r.eval environment, expressions.s.eval environment⟩

/-- Read a tangent from the opposite chart's same retained partial bank. -/
@[expose] def tangent (point : Point Rational) (direction : Fin 2) : Vector3 Rational :=
  let original := partials direction
  let environment := Point.environment point
  ⟨original.t.eval environment, original.r.eval environment, original.s.eval environment⟩

/-- The opposite chart uses the same original coefficient owner, since its ambient reflection preserves pairings. -/
abbrev metric := Stereographic.metric

/-- Every opposite ambient expression keeps the original denominator domain. -/
theorem expressions_defined (point : Point Rational) : expressions.t.Defined (Point.environment point) ∧
    expressions.r.Defined (Point.environment point) ∧ expressions.s.Defined (Point.environment point) :=
  ⟨(Stereographic.expressions_defined point).1,
    RationalFunction.defined_neg _ _ (Stereographic.expressions_defined point).2.1,
    RationalFunction.defined_neg _ _ (Stereographic.expressions_defined point).2.2⟩

/-- The opposite position reads the original first coordinate and negated second and third coordinates. -/
theorem position_reflection (point : Point Rational) : position point =
    ⟨(Stereographic.position point).t, -(Stereographic.position point).r, -(Stereographic.position point).s⟩ := by
  dsimp only [position, expressions, Stereographic.position]
  rewrite [RationalFunction.eval_neg, RationalFunction.eval_neg]
  rfl

/-- Every original opposite tangent cache retains its same coordinate's denominator domain. -/
theorem partials_defined (point : Point Rational) (direction : Fin 2) :
    (partials direction).t.Defined (Point.environment point) ∧
    (partials direction).r.Defined (Point.environment point) ∧
    (partials direction).s.Defined (Point.environment point) := by
  dsimp only [partials]
  rewrite [vectorOfFn_apply]
  exact ⟨RationalFunction.defined_derivative _ _ _ (expressions_defined point).1,
    RationalFunction.defined_derivative _ _ _ (expressions_defined point).2.1,
    RationalFunction.defined_derivative _ _ _ (expressions_defined point).2.2⟩

/-- The opposite tangent reads the actual reflected derivative of the same original sphere expressions. -/
theorem tangent_reflection (point : Point Rational) (direction : Fin 2) : tangent point direction =
    ⟨(Stereographic.tangent point direction).t, -(Stereographic.tangent point direction).r,
      -(Stereographic.tangent point direction).s⟩ := by
  rewrite [Stereographic.tangent_readback]
  dsimp only [tangent, partials]
  rewrite [vectorOfFn_apply]
  dsimp only [expressions]
  rewrite [RationalFunction.derivative_eval_neg, RationalFunction.derivative_eval_neg]
  rfl

/-- The opposite chart's independently read ambient position lies on the unit sphere. -/
theorem position_unit (point : Point Rational) : (position point).quadrance = 1 := by
  rewrite [position_reflection]
  calc
    _ = (Stereographic.position point).quadrance := by
      dsimp only [Vector3.quadrance, Vector3.dot]
      ring1
    _ = 1 := Stereographic.position_unit point

/-- The opposite coefficient field is induced by its own actual retained ambient tangents. -/
theorem metric_induced (point : Point Rational) : metric.formAt point =
    Face.Chart.gram (tangent point 0) (tangent point 1) := by
  rewrite [Stereographic.metric_induced, tangent_reflection, tangent_reflection]
  apply Gram.eq_of_matrix_eq
  dsimp only [Face.Chart.gram, Gram.ofCoefficients, Gram.ofMatrix, Vector3.quadrance, Vector3.dot]
  apply Matrix.ext <;> ring1

end Opposite

namespace Transition

open Purelib.Geometry.Plane.Point.Vector (transform)

/-- The actual chart overlap excludes the zero squared-radius reading of the original source coordinates. -/
@[expose] def Overlap (point : Point Rational) : Prop :=
  0 < radiusSquared.eval (Point.environment point)

/-- Decide the same original overlap condition by exact rational comparison. -/
instance overlapDecidable (point : Point Rational) : Decidable (Overlap point) :=
  inferInstanceAs (Decidable (0 < radiusSquared.eval (Point.environment point)))

/-- The original rational overlap maps the two source coordinates to their reflected radius quotients. -/
@[expose] def map : RationalMap :=
  ⟨RationalFunction.div (RationalFunction.coordinate 0) radiusSquared,
    RationalFunction.neg (RationalFunction.div (RationalFunction.coordinate 1) radiusSquared)⟩

/-- Construct the overlap's original coordinate, Jacobian, inverse and partial expression caches once. -/
@[expose] def expressions := RationalMap.Expressions.ofMap map

/-- The overlap coordinates retain their actual nonzero squared-radius denominator. -/
theorem map_defined (point : Point Rational) (overlap : Overlap point) : map.Defined point :=
  ⟨RationalFunction.defined_div _ _ _ (RationalFunction.defined_ofPolynomial _ _) overlap.ne',
    RationalFunction.defined_neg _ _
      (RationalFunction.defined_div _ _ _ (RationalFunction.defined_ofPolynomial _ _) overlap.ne')⟩

/-- The original overlap image reads the two actual source coordinates divided by their same squared radius. -/
theorem map_eval (point : Point Rational) (overlap : Overlap point) : map.eval point =
    ⟨point.x / (point.x * point.x + point.y * point.y),
      -(point.y / (point.x * point.x + point.y * point.y))⟩ := by
  dsimp only [RationalMap.eval, map]
  rewrite [RationalFunction.eval_neg,
    RationalFunction.eval_div _ _ _ (radiusSquared_defined point) overlap.ne',
    RationalFunction.eval_div _ _ _ (radiusSquared_defined point) overlap.ne',
    RationalFunction.eval_coordinate, RationalFunction.eval_coordinate, radiusSquared_eval]
  rfl

/-- The actual overlap image has reciprocal squared radius, read from the same original radius expression. -/
theorem image_radius (point : Point Rational) (overlap : Overlap point) :
    radiusSquared.eval (Point.environment (map.eval point)) =
      (radiusSquared.eval (Point.environment point))⁻¹ := by
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  rewrite [radiusSquared_eval, map_eval point overlap, radiusSquared_eval]
  calc
    _ = ((point.x * point.x + point.y * point.y) *
        (point.x * point.x + point.y * point.y)⁻¹) *
        (point.x * point.x + point.y * point.y)⁻¹ := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by
      rewrite [cancel]
      ring1

/-- The same actual original overlap map preserves the admitted overlap domain. -/
theorem image_overlap (point : Point Rational) (overlap : Overlap point) : Overlap (map.eval point) := by
  change 0 < radiusSquared.eval (Point.environment (map.eval point))
  rewrite [image_radius point overlap]
  exact Fraction.Order.Field.inv_pos_direct overlap

/-- Applying the same original rational overlap twice recovers the original point on its actual domain. -/
theorem map_involutive (point : Point Rational) (overlap : Overlap point) :
    map.eval (map.eval point) = point := by
  have image := image_radius point overlap
  have cancel := Fraction.Field.mul_inv_cancel _ overlap.ne'
  rewrite [map_eval (map.eval point) (image_overlap point overlap)]
  rewrite [← radiusSquared_eval (map.eval point), image, radiusSquared_eval]
  rewrite [map_eval point overlap]
  have reciprocalNonzero := Fraction.Field.inv_ne_zero_direct overlap.ne'
  rewrite [radiusSquared_eval] at reciprocalNonzero cancel
  apply Point.ext
  · apply Fraction.Field.mul_right_cancel_of_ne reciprocalNonzero
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ reciprocalNonzero]
    rfl
  · apply Fraction.Field.mul_right_cancel_of_ne reciprocalNonzero
    calc
      _ = -((-(point.y / (point.x * point.x + point.y * point.y)) /
          (point.x * point.x + point.y * point.y)⁻¹) *
          (point.x * point.x + point.y * point.y)⁻¹) := by ring1
      _ = -(-(point.y / (point.x * point.x + point.y * point.y))) :=
        congrArg (fun value : Rational => -value)
          (Fraction.Field.div_mul_cancel_of_ne _ _ reciprocalNonzero)
      _ = _ := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1

/-- The original first-partial bank reads the actual quotient variation of both overlap coordinates. -/
theorem first_eval (point : Point Rational) (overlap : Overlap point) (direction : Fin 2) :
    (⟨((expressions.first.get direction).get 0).eval (Point.environment point),
      ((expressions.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      let radius := point.x * point.x + point.y * point.y
      let coordinate := Point.environment point direction
      ⟨((if (0 : Fin 2) = direction then 1 else 0) * radius - 2 * point.x * coordinate) / (radius * radius),
        -(((if (1 : Fin 2) = direction then 1 else 0) * radius - 2 * point.y * coordinate) / (radius * radius))⟩ := by
  rewrite [expressions.first_eq direction 0, expressions.first_eq direction 1,
    Point.environment_zero, Point.environment_one]
  dsimp only [map]
  rewrite [RationalFunction.derivative_eval_neg,
    RationalFunction.derivative_eval_div direction (Point.environment point)
      (RationalFunction.coordinate 0) radiusSquared (RationalFunction.defined_ofPolynomial _ _)
      (radiusSquared_defined point) overlap.ne',
    RationalFunction.derivative_eval_div direction (Point.environment point)
      (RationalFunction.coordinate 1) radiusSquared (RationalFunction.defined_ofPolynomial _ _)
      (radiusSquared_defined point) overlap.ne',
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.eval_coordinate, RationalFunction.eval_coordinate, Point.environment_zero, Point.environment_one,
    radiusSquared_derivative, radiusSquared_eval]
  apply Point.ext
  · apply congrArg (fun numerator : Rational => numerator /
      ((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y)))
    ring1
  · apply congrArg (fun numerator : Rational => -(numerator /
      ((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y))))
    ring1

/-- The same retained original Jacobian reads the actual non-affine orientation-preserving overlap matrix. -/
theorem jacobian_eval (point : Point Rational) (overlap : Overlap point) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
      let radius := point.x * point.x + point.y * point.y
      ⟨(point.y * point.y - point.x * point.x) / (radius * radius),
        (-2 * point.x * point.y) / (radius * radius),
        (2 * point.x * point.y) / (radius * radius),
        (point.y * point.y - point.x * point.x) / (radius * radius)⟩ := by
  have first := first_eval point overlap 0
  have second := first_eval point overlap 1
  have a := congrArg Point.x first
  have b := congrArg Point.x second
  have c := congrArg Point.y first
  have d := congrArg Point.y second
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Point.environment_zero] at a c
  simp only [-eq_self, -iff_self, ite_eq_left (show (1 : Fin 2) = 1 from rfl),
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1), Point.environment_one] at b d
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  · exact a.trans (by apply congrArg (fun numerator : Rational => numerator / _); ring1)
  · exact b.trans (by apply congrArg (fun numerator : Rational => numerator / _); ring1)
  · exact c.trans (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1)
  · exact d.trans (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1)

/-- The actual original Jacobian determinant is the reciprocal of the same squared-radius square. -/
theorem determinant_eval (point : Point Rational) (overlap : Overlap point) :
    expressions.determinant.eval (Point.environment point) =
      1 / ((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y)) := by
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  rewrite [expressions.determinant_eval point (map_defined point overlap), jacobian_eval point overlap]
  dsimp only [Matrix.determinant]
  calc
    _ = ((point.x * point.x + point.y * point.y) *
        (point.x * point.x + point.y * point.y)⁻¹) *
      ((point.x * point.x + point.y * point.y) *
        (point.x * point.x + point.y * point.y)⁻¹) *
      ((point.x * point.x + point.y * point.y)⁻¹ *
        (point.x * point.x + point.y * point.y)⁻¹) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1
    _ = _ := by
      rewrite [cancel]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1

/-- The retained overlap determinant has actual positive orientation throughout its same original domain. -/
theorem determinant_positive (point : Point Rational) (overlap : Overlap point) :
    0 < expressions.determinant.eval (Point.environment point) := by
  rewrite [determinant_eval point overlap]
  have positive := overlap
  change 0 < radiusSquared.eval (Point.environment point) at positive
  rewrite [radiusSquared_eval] at positive
  exact Fraction.Order.Field.div_pos_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.mul_pos_direct positive positive)

/-- The same original coordinate and positive determinant witnesses admit the retained overlap expression bank. -/
theorem admitted (point : Point Rational) (overlap : Overlap point) : expressions.Admitted point :=
  ⟨map_defined point overlap, (determinant_positive point overlap).ne'⟩

/-- Construct the original overlap image, Jacobian, inverse and partial caches at the same admitted source point. -/
@[expose] def differential (point : Point Rational) (overlap : Overlap point) :=
  RationalMap.Differential.ofPoint expressions point (admitted point overlap)

/-- The original retained overlap factor is positive without an orientation premise. -/
theorem factor_positive {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) : 0 < data.factor := by
  rewrite [data.factor_original]
  exact determinant_positive point overlap

/-- The original retained numeric Jacobian reads the same actual overlap matrix. -/
theorem jacobian_cached {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    data.jacobian =
      let radius := point.x * point.x + point.y * point.y
      ⟨(point.y * point.y - point.x * point.x) / (radius * radius),
        (-2 * point.x * point.y) / (radius * radius),
        (2 * point.x * point.y) / (radius * radius),
        (point.y * point.y - point.x * point.x) / (radius * radius)⟩ :=
  data.jacobian_eq.trans (jacobian_eval point overlap)

/-- Every actual nonzero original plane point lies in the checked squared-radius overlap. -/
theorem overlap_of_ne_zero (point : Point Rational) (nonzero : point ≠ ⟨0, 0⟩) : Overlap point := by
  change 0 < radiusSquared.eval (Point.environment point)
  rewrite [radiusSquared_eval]
  by_cases first : point.x = 0
  · have second : point.y ≠ 0 := fun zero => nonzero (Point.ext first zero)
    have positive := Arithmetic.exact_rational_sq_pos second
    rewrite [pow_two] at positive
    rewrite [first]
    have value : (0 : Rational) * 0 + point.y * point.y = point.y * point.y := by ring1
    rewrite [value]
    exact positive
  · have positive := Arithmetic.exact_rational_sq_pos first
    have nonnegative := Arithmetic.sq_nonneg_direct point.y
    rewrite [pow_two] at positive nonnegative
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct positive nonnegative

/-- The actual squared-radius overlap excludes precisely the original chart center. -/
theorem overlap_ne_zero (point : Point Rational) (overlap : Overlap point) : point ≠ ⟨0, 0⟩ := by
  intro zero
  subst point
  change 0 < radiusSquared.eval (Point.environment (⟨0, 0⟩ : Point Rational)) at overlap
  rewrite [radiusSquared_eval] at overlap
  exact (by decide : ¬ ((0 : Rational) < 0 * 0 + 0 * 0)) overlap

/-- The same retained actual inverse Jacobian cache has a polynomial entry reading on the original overlap. -/
theorem inverse_cached {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    data.inverse = ⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y,
      -2 * point.x * point.y, point.y * point.y - point.x * point.x⟩ := by
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have squareNonzero := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have product : Matrix.mul data.jacobian
      ⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y,
        -2 * point.x * point.y, point.y * point.y - point.x * point.x⟩ = Matrix.identity := by
    rewrite [jacobian_cached data overlap]
    dsimp only [Matrix.mul, Matrix.identity]
    apply Matrix.ext
    · calc
        _ = (((point.x * point.x + point.y * point.y) *
            (point.x * point.x + point.y * point.y)) /
            ((point.x * point.x + point.y * point.y) *
            (point.x * point.x + point.y * point.y))) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ = 1 := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          exact Fraction.Field.mul_inv_cancel _ squareNonzero
    · simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · calc
        _ = (((point.x * point.x + point.y * point.y) *
            (point.x * point.x + point.y * point.y)) /
            ((point.x * point.x + point.y * point.y) *
            (point.x * point.x + point.y * point.y))) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ = 1 := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          exact Fraction.Field.mul_inv_cancel _ squareNonzero
  rewrite [data.inverse_original]
  exact (data.invertible.inverse_unique _ product).symm

/-- The actual Jacobian at the retained overlap image is the same original inverse Jacobian cache.

Both original map differentials and their admitted points remain inputs.
The original coordinate and squared-radius image laws identify the actual
second Jacobian with the first differential's retained inverse.
-/
theorem image_jacobian_inverse {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission)
    {imageAdmission : expressions.Admitted data.image}
    (imageData : RationalMap.Differential expressions data.image imageAdmission) (overlap : Overlap point) :
    imageData.jacobian = data.inverse := by
  have imageOverlap : Overlap data.image := by
    rewrite [data.image_eq]
    exact image_overlap point overlap
  have image := data.image_eq.trans (map_eval point overlap)
  have first := congrArg Point.x image
  have second := congrArg Point.y image
  have radius := (congrArg (fun original => radiusSquared.eval (Point.environment original)) data.image_eq).trans
    (image_radius point overlap)
  rewrite [radiusSquared_eval, radiusSquared_eval] at radius
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have inverseNonzero := Fraction.Field.inv_ne_zero_direct nonzero
  have inverseInverse : ((point.x * point.x + point.y * point.y)⁻¹)⁻¹ =
      point.x * point.x + point.y * point.y := by
    apply Fraction.mul_left_cancel_of_nonzero inverseNonzero
    exact (Fraction.Field.mul_inv_cancel _ inverseNonzero).trans
      (Fraction.Field.inv_mul_cancel _ nonzero).symm
  have cancelSquare (coefficient : Rational) :
      (coefficient * (point.x * point.x + point.y * point.y)⁻¹ *
        (point.x * point.x + point.y * point.y)⁻¹) *
          ((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y)) = coefficient := by
    calc
      _ = coefficient * ((point.x * point.x + point.y * point.y)⁻¹ *
          (point.x * point.x + point.y * point.y)) *
        ((point.x * point.x + point.y * point.y)⁻¹ * (point.x * point.x + point.y * point.y)) := by ring1
      _ = _ := by rewrite [Fraction.Field.inv_mul_cancel _ nonzero]; ring1
  rewrite [jacobian_cached imageData imageOverlap, inverse_cached data overlap, radius, first, second]
  apply Matrix.ext
  all_goals
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct, inverseInverse]
    apply Eq.trans ?_ (cancelSquare _)
    ring1

/-- The two actual original overlap Jacobians compose to identity in the original source-to-image order. -/
theorem jacobian_cocycle {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission)
    {imageAdmission : expressions.Admitted data.image}
    (imageData : RationalMap.Differential expressions data.image imageAdmission) (overlap : Overlap point) :
    Matrix.mul imageData.jacobian data.jacobian = Matrix.identity := by
  rewrite [image_jacobian_inverse data imageData overlap]
  exact data.inverse_mul

/-- The same retained actual overlap Jacobians compose to identity in the reverse order as well. -/
theorem jacobian_cocycle_reverse {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission)
    {imageAdmission : expressions.Admitted data.image}
    (imageData : RationalMap.Differential expressions data.image imageAdmission) (overlap : Overlap point) :
    Matrix.mul data.jacobian imageData.jacobian = Matrix.identity := by
  rewrite [image_jacobian_inverse data imageData overlap]
  exact data.mul_inverse

/-- The original denominator and radius readings retain their literal scalar relation. -/
private theorem denominator_radius (point : Point Rational) :
    denominator.eval (Point.environment point) = 1 + radiusSquared.eval (Point.environment point) := by
  rewrite [denominator_eval, radiusSquared_eval]
  ring1

/-- The actual image denominator times the original squared radius equals the original source denominator. -/
theorem denominator_transport (point : Point Rational) (overlap : Overlap point) :
    denominator.eval (Point.environment (map.eval point)) * radiusSquared.eval (Point.environment point) =
      denominator.eval (Point.environment point) := by
  rewrite [denominator_radius, image_radius point overlap, denominator_radius]
  calc
    _ = radiusSquared.eval (Point.environment point) +
        (radiusSquared.eval (Point.environment point))⁻¹ * radiusSquared.eval (Point.environment point) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.inv_mul_cancel _ overlap.ne']
      ring1

/-- A supplied common nonzero denominator scale transports the actual numerator quotient. -/
private theorem quotientTransport (sourceNumerator targetNumerator sourceDenominator targetDenominator scale : Rational)
    (sourceNonzero : sourceDenominator ≠ 0) (targetNonzero : targetDenominator ≠ 0)
    (numerator : targetNumerator * scale = sourceNumerator)
    (denominator : targetDenominator * scale = sourceDenominator) :
    targetNumerator / targetDenominator = sourceNumerator / sourceDenominator := by
  apply Fraction.Field.div_eq_div_of_cross_mul targetNonzero sourceNonzero
  rewrite [← denominator]
  calc
    _ = (targetNumerator * scale) * targetDenominator := by ring1
    _ = _ := congrArg (fun value : Rational => value * targetDenominator) numerator

/-- The original position uses the same retained radius and denominator readings. -/
private theorem position_radius (point : Point Rational) : Stereographic.position point =
    ⟨2 * point.x / denominator.eval (Point.environment point),
      2 * point.y / denominator.eval (Point.environment point),
      (radiusSquared.eval (Point.environment point) - 1) / denominator.eval (Point.environment point)⟩ := by
  rewrite [position_readback, radiusSquared_eval, denominator_eval]
  rfl

/-- The opposite chart at the actual original overlap image is the same ambient sphere position.

The quotient numerators and positive chart denominators are transported by
the actual squared-radius scale. Both original chart expression owners and
the original rational map remain inputs to their readback laws.
-/
theorem position_agreement (point : Point Rational) (overlap : Overlap point) :
    Opposite.position (map.eval point) = Stereographic.position point := by
  have denominators := denominator_transport point overlap
  have first : (map.eval point).x * radiusSquared.eval (Point.environment point) = point.x := by
    rewrite [map_eval point overlap, radiusSquared_eval]
    have nonzero := overlap.ne'
    rewrite [radiusSquared_eval] at nonzero
    exact Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  have second : (map.eval point).y * radiusSquared.eval (Point.environment point) = -point.y := by
    rewrite [map_eval point overlap, radiusSquared_eval]
    have nonzero := overlap.ne'
    rewrite [radiusSquared_eval] at nonzero
    calc
      _ = -((point.y / (point.x * point.x + point.y * point.y)) *
          (point.x * point.x + point.y * point.y)) := by ring1
      _ = _ := congrArg (fun value : Rational => -value) (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero)
  rewrite [Opposite.position_reflection, position_radius, position_radius]
  apply Vector3.ext
  · apply quotientTransport _ _ _ _ _ (denominator_positive point).ne'
      (denominator_positive (map.eval point)).ne' _ denominators
    calc
      _ = 2 * ((map.eval point).x * radiusSquared.eval (Point.environment point)) := by ring1
      _ = _ := congrArg (fun value : Rational => 2 * value) first
  · calc
      _ = (-2 * (map.eval point).y) / denominator.eval (Point.environment (map.eval point)) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := quotientTransport _ _ _ _ _ (denominator_positive point).ne'
        (denominator_positive (map.eval point)).ne' (by
          calc
            _ = -2 * ((map.eval point).y * radiusSquared.eval (Point.environment point)) := by ring1
            _ = 2 * point.y := by rewrite [second]; ring1) denominators
  · calc
      _ = (1 - radiusSquared.eval (Point.environment (map.eval point))) /
          denominator.eval (Point.environment (map.eval point)) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := quotientTransport _ _ _ _ _ (denominator_positive point).ne'
        (denominator_positive (map.eval point)).ne' (by
          rewrite [image_radius point overlap]
          calc
            _ = radiusSquared.eval (Point.environment point) -
                (radiusSquared.eval (Point.environment point))⁻¹ * radiusSquared.eval (Point.environment point) := by
              ring1
            _ = _ := by rewrite [Fraction.Field.inv_mul_cancel _ overlap.ne']; rfl) denominators

/-- The original chart density at the actual overlap image has the same squared-radius-square scale. -/
theorem density_transport (point : Point Rational) (overlap : Overlap point) :
    density.eval (Point.environment (map.eval point)) =
      density.eval (Point.environment point) *
        (radiusSquared.eval (Point.environment point) * radiusSquared.eval (Point.environment point)) := by
  have denominators := denominator_transport point overlap
  have sourceNonzero := Fraction.Field.mul_ne_zero_direct
    (denominator_positive point).ne' (denominator_positive point).ne'
  have targetNonzero := Fraction.Field.mul_ne_zero_direct
    (denominator_positive (map.eval point)).ne' (denominator_positive (map.eval point)).ne'
  have sourceReading : density.eval (Point.environment point) =
      4 / (denominator.eval (Point.environment point) * denominator.eval (Point.environment point)) := by
    rewrite [density_eval, denominator_eval]
    rfl
  have targetReading : density.eval (Point.environment (map.eval point)) =
      4 / (denominator.eval (Point.environment (map.eval point)) *
        denominator.eval (Point.environment (map.eval point))) := by
    rewrite [density_eval, denominator_eval]
    rfl
  rewrite [sourceReading, targetReading]
  calc
    _ = (4 * (radiusSquared.eval (Point.environment point) * radiusSquared.eval (Point.environment point))) /
        (denominator.eval (Point.environment point) * denominator.eval (Point.environment point)) :=
      quotientTransport _ _ _ _ _ sourceNonzero targetNonzero rfl (by
        calc
          _ = (denominator.eval (Point.environment (map.eval point)) *
              radiusSquared.eval (Point.environment point)) *
              (denominator.eval (Point.environment (map.eval point)) *
                radiusSquared.eval (Point.environment point)) := by
            ring1
          _ = _ := congrArg (fun value : Rational => value * value) denominators)
    _ = _ := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Both original chart positions agree at the same retained numeric overlap image. -/
theorem position_cached {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    Opposite.position data.image = Stereographic.position point := by
  rewrite [data.image_eq]
  exact position_agreement point overlap

/-- Applying the same original map to its retained image recovers the original source point. -/
theorem inverse_image {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    map.eval data.image = point := by
  rewrite [data.image_eq]
  exact map_involutive point overlap

/-- The original retained overlap Jacobian preserves pairings up to its same actual positive determinant factor. -/
theorem jacobian_pairing {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    Matrix.mul data.jacobian.transpose data.jacobian = Matrix.scalarScale data.factor Matrix.identity := by
  rewrite [data.factor_eq, jacobian_cached data overlap]
  dsimp only [Matrix.mul, Matrix.transpose, Matrix.scalarScale, Matrix.identity, Matrix.determinant]
  apply Matrix.ext <;> simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The actual original target density times the same stored positive Jacobian factor equals the source density. -/
theorem density_factor {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    density.eval (Point.environment data.image) * data.factor = density.eval (Point.environment point) := by
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have cancel := Fraction.Field.mul_inv_cancel _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
  rewrite [data.image_eq, density_transport point overlap, data.factor_original, determinant_eval point overlap,
    radiusSquared_eval]
  calc
    _ = density.eval (Point.environment point) *
        (((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y)) *
        ((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y))⁻¹) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The original retained sphere coefficient matrix is its density times the identity. -/
private theorem metric_matrix (point : Point Rational) : metric.coefficientMatrix point =
    Matrix.scalarScale (density.eval (Point.environment point)) Matrix.identity := by
  dsimp only [Field.coefficientMatrix, metric, Matrix.scalarScale, Matrix.identity]
  rewrite [RationalFunction.eval_constant]
  apply Matrix.ext <;> ring1

/-- The two original sphere coefficient forms transform by the same actual retained overlap Jacobian.

The density scale and the actual Jacobian pairing law are derived above from
the original rational expressions. Both original point and image readings
remain attached to the supplied differential cache.
-/
theorem metric_pullback {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    metric.formAt point = (Opposite.metric.formAt data.image).pullback data.jacobian := by
  apply Gram.eq_of_matrix_eq
  change metric.coefficientMatrix point =
    Matrix.mul data.jacobian.transpose (Matrix.mul (metric.coefficientMatrix data.image) data.jacobian)
  rewrite [metric_matrix point, metric_matrix data.image]
  have matrix : Matrix.mul data.jacobian.transpose
      (Matrix.mul (Matrix.scalarScale (density.eval (Point.environment data.image)) Matrix.identity) data.jacobian) =
      Matrix.scalarScale (density.eval (Point.environment data.image))
        (Matrix.mul data.jacobian.transpose data.jacobian) := by
    dsimp only [Matrix.mul, Matrix.transpose, Matrix.scalarScale, Matrix.identity]
    apply Matrix.ext <;> ring1
  rewrite [matrix, jacobian_pairing data overlap]
  have scales : Matrix.scalarScale (density.eval (Point.environment data.image))
      (Matrix.scalarScale data.factor Matrix.identity) =
      Matrix.scalarScale (density.eval (Point.environment data.image) * data.factor) Matrix.identity := by
    dsimp only [Matrix.scalarScale]
    apply Matrix.ext <;> ring1
  rewrite [scales, density_factor data overlap]
  rfl

/-- The original overlap Jacobian relates the Gram forms of both charts' actual retained ambient tangents. -/
theorem induced_pullback {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    Face.Chart.gram (Stereographic.tangent point 0) (Stereographic.tangent point 1) =
      (Face.Chart.gram (Opposite.tangent data.image 0) (Opposite.tangent data.image 1)).pullback data.jacobian := by
  rewrite [← Stereographic.metric_induced, ← Opposite.metric_induced]
  exact metric_pullback data overlap

/-- Construct the original opposite metric pullback once with the same retained overlap expression bank. -/
@[expose] def pullback : Field.Pullback Opposite.metric expressions := Field.Pullback.ofMap Opposite.metric expressions

/-- The actual constructed pullback source retains the same sphere metric reading at the original overlap point. -/
theorem source_form {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    pullback.source.formAt point = metric.formAt point := by
  have source := pullback.source_form point admission.1 (Stereographic.metric_admitted (map.eval point)).1
  rewrite [← data.image_eq, ← data.jacobian_eq] at source
  exact source.trans (metric_pullback data overlap).symm

/-- Retain the original opposite-chart sphere density composed with the same actual overlap map once. -/
def composedDensity : RationalFunction 2 := density.compose (Point.environment map)

/-- Retain the signed source density from the same original overlap determinant and composed density cache. -/
def sourceDensity : RationalFunction 2 := RationalFunction.mul expressions.determinant composedDensity

/-- The original opaque composed density retains its actual construction equation inside its owner. -/
private theorem composedDensity_spec : composedDensity = density.compose (Point.environment map) := rfl

/-- The retained composed density keeps the actual original quotient-composition procedure. -/
theorem composedDensity_original : composedDensity = density.compose (Point.environment map) := composedDensity_spec

/-- The original opaque source density retains its actual supplied determinant and composition caches. -/
private theorem sourceDensity_spec : sourceDensity = RationalFunction.mul expressions.determinant composedDensity := rfl

/-- The retained signed source density keeps the actual original Jacobian and composed-density inputs. -/
theorem sourceDensity_original : sourceDensity = RationalFunction.mul expressions.determinant composedDensity :=
  sourceDensity_spec

/-- The actual nonunit rational overlap has a computed determinant factorization on the same retained pullback.

Any genuine overlap point witnesses the polynomial guards required by the
general original constructor. The original sphere coefficient certificate,
opposite metric, rational map, formal Jacobian and both density caches remain
the actual inputs. No target/source metric equality is supplied as a premise.
-/
theorem source_factorization (witness : Point Rational) (inside : Overlap witness) :
    Field.DeterminantFactor.Factorization pullback.source 1 sourceDensity :=
  densityFactor.factorization.pullback pullback composedDensity sourceDensity composedDensity_original
    sourceDensity_original witness (map_defined witness inside)
    (metric_admitted (map.eval witness)).1 (density_defined (map.eval witness))

/-- The actual retained composed density reads the same original opposite-chart point. -/
theorem composedDensity_eval (point : Point Rational) (overlap : Overlap point) :
    composedDensity.eval (Point.environment point) = density.eval (Point.environment (map.eval point)) := by
  rewrite [composedDensity_original]
  exact (RationalFunction.eval_compose _ _ _ (map.coordinate_defined point (map_defined point overlap))
    (RationalFunction.defined_congr density _ _ (map.coordinate_eval point)
      (density_defined (map.eval point)))).trans
    (RationalFunction.eval_congr density _ _ (fun index => (map.coordinate_eval point index).symm))

/-- Both genuine original overlap coordinate domains define the same retained signed source density. -/
theorem sourceDensity_defined (point : Point Rational) (overlap : Overlap point) :
    sourceDensity.Defined (Point.environment point) := by
  rewrite [sourceDensity_original]
  apply RationalFunction.defined_mul
  · exact expressions.determinant_defined point (map_defined point overlap)
  · rewrite [composedDensity_original]
    exact density.defined_compose (Point.environment map) (Point.environment point)
      (map.coordinate_defined point (map_defined point overlap))
      (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) (density_defined (map.eval point)))

/-- The retained signed source density consumes the actual supplied original overlap image and Jacobian factor. -/
theorem sourceDensity_cached {point : Point Rational} {admission : expressions.Admitted point}
    (retained : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    sourceDensity.eval (Point.environment point) =
      retained.factor * density.eval (Point.environment retained.image) := by
  rewrite [sourceDensity_original, RationalFunction.eval_mul, composedDensity_eval point overlap,
    retained.image_eq, retained.factor_original]
  rfl

/-- The same actual overlap's retained signed density equals its genuine positive sphere density. -/
theorem sourceDensity_value {point : Point Rational} {admission : expressions.Admitted point}
    (retained : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    sourceDensity.eval (Point.environment point) = density.eval (Point.environment point) :=
  (sourceDensity_cached retained overlap).trans
    ((Fraction.Field.mul_comm _ _).trans (density_factor retained overlap))

/-- The computed source certificate has its genuine original positive density on the actual overlap domain.

The retained source metric and its admission stay independent inputs to each
local reading. Positivity follows from the actual determinant and sphere
density transport; no global extension across the excluded pole is asserted.
-/
theorem source_factor (witness : Point Rational) (inside : Overlap witness) :
    Field.DeterminantFactor.On pullback.source 1 sourceDensity Overlap := by
  apply Field.DeterminantFactor.On.ofIdentity (source_factorization witness inside).parameter_positive
  · intro point overlap _
    exact sourceDensity_defined point overlap
  · intro point overlap _
    rewrite [sourceDensity_value (differential point overlap) overlap]
    exact density_positive point
  · exact (source_factorization witness inside).identity

/-- The original supplied overlap cache reads the computed source determinant certificate at its actual point. -/
theorem source_determinant {point : Point Rational} {admission : expressions.Admitted point}
    (retained : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    (pullback.source.formAt point).determinant =
      sourceDensity.eval (Point.environment point) * sourceDensity.eval (Point.environment point) * 1 :=
  (source_factorization point overlap).eval point
    (pullback.source_admitted retained (metric_admitted retained.image)) (sourceDensity_defined point overlap)

/-- The original constant numerator retains its one actual coefficient occurrence. -/
private theorem density_numerator : density.numerator.terms = [⟨.cons 0 (.cons 0 .nil), 4⟩] := by decide

/-- The original squared denominator retains its six actual coefficient occurrences. -/
private theorem density_denominator : density.denominator.terms =
    [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 2⟩,
      ⟨.cons 0 (.cons 4 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 2⟩,
      ⟨.cons 2 (.cons 2 .nil), 2⟩, ⟨.cons 4 (.cons 0 .nil), 1⟩] := by decide

/-- A literal rational coefficient two is the same sparse ring numeral. -/
private theorem constant_two : (Sparse.constant (2 : Rational) : Sparse Rational 2) = 2 := by
  apply Sparse.ext
  intro index
  have same : (Sparse.constant (2 : Rational) : Sparse Rational 2).terms = (2 : Sparse Rational 2).terms := by decide
  exact congrArg (Terms.coefficient index) same

/-- A literal rational coefficient four is the same sparse ring numeral. -/
private theorem constant_four : (Sparse.constant (4 : Rational) : Sparse Rational 2) = 4 := by
  apply Sparse.ext
  intro index
  have same : (Sparse.constant (4 : Rational) : Sparse Rational 2).terms = (4 : Sparse Rational 2).terms := by decide
  exact congrArg (Terms.coefficient index) same

/-- The retained rational multiplication operation is its original displayed constructor. -/
private theorem mul_readback (left right : RationalFunction 2) : left * right = RationalFunction.mul left right := rfl

/-- The retained rational addition operation is its original displayed constructor. -/
private theorem add_readback (left right : RationalFunction 2) : left + right = RationalFunction.add left right := rfl

/-- The retained rational negation operation is its original displayed constructor. -/
private theorem neg_readback (value : RationalFunction 2) : -value = RationalFunction.neg value := rfl

/-- The original empty exponent spine substitutes the retained unit. -/
private theorem monomial_nil (coordinates : Fin 0 → RationalFunction 2) :
    Monomial.substitute .nil coordinates = RationalFunction.constant 1 := rfl

/-- The original successor exponent spine multiplies its same coordinate power and supplied tail. -/
private theorem monomial_cons {arity : Nat} (exponent : Nat) (tail : Monomial arity)
    (coordinates : Fin (arity + 1) → RationalFunction 2) :
    Monomial.substitute (.cons exponent tail) coordinates =
      RationalFunction.mul (RationalFunction.pow (coordinates 0) exponent)
        (Monomial.substitute tail (fun index => coordinates index.succ)) := rfl

/-- Finite coordinate zero retains its literal value. -/
private theorem zero_val {arity : Nat} : (0 : Fin (arity + 1)).val = 0 := rfl

/-- Sparse convolution is the same original ring multiplication. -/
private theorem sparse_mul (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl

/-- Sparse accumulation is the same original ring addition. -/
private theorem sparse_add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl

/-- Sparse signed coefficients use the same original ring negation. -/
private theorem sparse_neg (value : Sparse Rational 2) : Sparse.neg value = -value := rfl

/-- The original six-term substitution retains its exact two finite coefficient factors. -/
private theorem density_compose (x y q : Sparse Rational 2) :
    density.compose (Point.environment (⟨⟨x, q⟩, ⟨-y, q⟩⟩ : RationalMap)) =
      ⟨4 * q ^ 16, q ^ 12 * ((q * q + x * x + y * y) * (q * q + x * x + y * y))⟩ := by
  apply congrArg₂ RationalFunction.mk
  · dsimp only [RationalFunction.compose, Sparse.substitute]
    rewrite [density_numerator, density_denominator]
    dsimp only [Terms.substitute, Term.substitute, Monomial.substitute, RationalFunction.pow,
      RationalFunction.add, RationalFunction.mul, RationalFunction.neg, RationalFunction.div,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial,
      Point.environment]
    simp only [monomial_cons, monomial_nil]
    dsimp only [RationalFunction.pow, RationalFunction.add, RationalFunction.mul,
      RationalFunction.neg, RationalFunction.constant, RationalFunction.ofPolynomial, Point.environment]
    simp only [zero_val, ite_eq_left (Eq.refl (0 : Nat)), show (Fin.succ (0 : Fin 1)).val = 1 from rfl,
      ite_eq_right (by decide : ¬ (1 : Nat) = 0), -eq_self, -iff_self]
    simp only [Sparse.constant_zero, Sparse.constant_one, constant_four, sparse_mul, sparse_add]
    ring1
  · dsimp only [RationalFunction.compose, Sparse.substitute]
    rewrite [density_numerator, density_denominator]
    dsimp only [Terms.substitute, Term.substitute, Monomial.substitute, RationalFunction.pow,
      RationalFunction.add, RationalFunction.mul, RationalFunction.neg, RationalFunction.div,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial,
      Point.environment]
    simp only [monomial_cons, monomial_nil]
    dsimp only [RationalFunction.pow, RationalFunction.add, RationalFunction.mul,
      RationalFunction.neg, RationalFunction.constant, RationalFunction.ofPolynomial, Point.environment]
    simp only [zero_val, ite_eq_left (Eq.refl (0 : Nat)), show (Fin.succ (0 : Fin 1)).val = 1 from rfl,
      ite_eq_right (by decide : ¬ (1 : Nat) = 0), -eq_self, -iff_self]
    simp only [Sparse.constant_zero, Sparse.constant_one, constant_two, sparse_mul, sparse_add]
    ring1

/-- The genuine transposed coefficient product preserves its retained quadratic quotient identity.

The hypothesis is the scalar coefficient identity for the supplied original
quadratic quotient factors. No point, source or integrated output relation
is assumed.
-/
private theorem quadratic_pullback (a b q c e s : Sparse Rational 2)
    (balance : (a * a + b * b) * c * s = 4 * e * (q * q)) :
    let first : RationalFunction 2 := ⟨a, q⟩
    let second : RationalFunction 2 := ⟨b, q⟩
    let jacobian : Matrix (RationalFunction 2) := ⟨first, -second, second, first⟩
    let target : Field := ⟨⟨c, e⟩, RationalFunction.constant 0, ⟨c, e⟩⟩
    let product := Matrix.mul jacobian.transpose (Matrix.mul target.matrixExpressions jacobian)
    product.a.Identity ⟨4, s⟩ ∧ product.b.Identity (RationalFunction.constant 0) ∧
      product.d.Identity ⟨4, s⟩ := by
  dsimp only
  constructor
  · apply congrArg Sparse.terms
    dsimp only [Matrix.mul, Matrix.transpose, Field.matrixExpressions]
    simp only [mul_readback, add_readback]
    dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
      RationalFunction.ofPolynomial]
    simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
    calc
      _ = ((a * a + b * b) * c * s) * (e * q ^ 4) := by ring1
      _ = (4 * e * (q * q)) * (e * q ^ 4) := congrArg (fun value => value * (e * q ^ 4)) balance
      _ = _ := by ring1
  · constructor
    · apply congrArg Sparse.terms
      dsimp only [Matrix.mul, Matrix.transpose, Field.matrixExpressions]
      simp only [mul_readback, add_readback, neg_readback]
      dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.neg, RationalFunction.constant,
      RationalFunction.ofPolynomial]
      simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add, sparse_neg]
      ring1
    · apply congrArg Sparse.terms
      dsimp only [Matrix.mul, Matrix.transpose, Field.matrixExpressions]
      simp only [mul_readback, add_readback, neg_readback]
      dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.neg, RationalFunction.constant,
      RationalFunction.ofPolynomial]
      simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add, sparse_neg]
      calc
        _ = ((a * a + b * b) * c * s) * (e * q ^ 4) := by ring1
        _ = (4 * e * (q * q)) * (e * q ^ 4) := congrArg (fun value => value * (e * q ^ 4)) balance
        _ = _ := by ring1

/-- Equal original coefficient tables identify the same sparse polynomial owner. -/
private theorem sparse_eq {left right : Sparse Rational 2} (same : left.terms = right.terms) : left = right := by
  cases left
  cases right
  cases same
  rfl

/-- A zero original coefficient keeps the same constant quotient under coordinate substitution. -/
private theorem zero_compose (map : RationalMap) :
    (RationalFunction.constant 0).compose (Point.environment map) = RationalFunction.constant 0 := by
  rfl

/-- The retained squared-radius factors give the exact scalar coefficient balance. -/
private theorem radius_balance (q : Sparse Rational 2) :
    (q * q) * (4 * q ^ 16) * ((1 + q) * (1 + q)) =
      4 * (q ^ 12 * ((q * q + q) * (q * q + q))) * ((q * q) * (q * q)) := by
  ring1

/-- All three original pullback coefficients retain their actual finite cross-product identities. -/
private theorem source_identities : pullback.source.xx.Identity metric.xx ∧
    pullback.source.xy.Identity metric.xy ∧ pullback.source.yy.Identity metric.yy := by
  let x : Sparse Rational 2 := (RationalFunction.coordinate 0).numerator
  let y : Sparse Rational 2 := (RationalFunction.coordinate 1).numerator
  let q := x * x + y * y
  have map_polynomial : map =
      ⟨⟨x, q⟩, ⟨-y, q⟩⟩ := by
    dsimp only [x, y, q]
    apply congrArg₂ Point.mk <;> apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
  have density_polynomial : density =
      ⟨4, (1 + q) * (1 + q)⟩ := by
    dsimp only [x, y, q]
    apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
  have metric_polynomial : metric =
      ⟨⟨4, (1 + q) * (1 + q)⟩, RationalFunction.constant 0,
        ⟨4, (1 + q) * (1 + q)⟩⟩ := by
    dsimp only [metric]
    rewrite [density_polynomial]
    rfl
  have jacobian_polynomial : expressions.jacobian =
      let first : RationalFunction 2 :=
        ⟨y * y - x * x, q * q⟩
      let second : RationalFunction 2 := ⟨2 * x * y, q * q⟩
      ⟨first, -second, second, first⟩ := by
    dsimp only [x, y, q]
    rewrite [expressions.jacobian_eq]
    apply Matrix.ext
    · change ((expressions.first.get 0).get 0) = _
      rewrite [expressions.first_eq 0 0]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
    · change ((expressions.first.get 1).get 0) = _
      rewrite [expressions.first_eq 1 0]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
    · change ((expressions.first.get 0).get 1) = _
      rewrite [expressions.first_eq 0 1]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
    · change ((expressions.first.get 1).get 1) = _
      rewrite [expressions.first_eq 1 1]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
  have metric_composed_polynomial : metric.compose map =
      let coefficient : RationalFunction 2 :=
        ⟨4 * q ^ 16,
          q ^ 12 * ((q * q + q) *
            (q * q + q))⟩
      ⟨coefficient, RationalFunction.constant 0, coefficient⟩ := by
    have radius : q * q + x * x + y * y =
        q * q + q := by
      dsimp only [q]
      ring1
    rewrite [map_polynomial]
    dsimp only [Field.compose, metric]
    rewrite [density_compose, zero_compose, radius]
    rfl
  have norm :
      (y * y - x * x) * (y * y - x * x) +
        (2 * x * y) * (2 * x * y) = q * q := by
    dsimp only [q]
    ring1
  have balance :
      ((y * y - x * x) * (y * y - x * x) +
        (2 * x * y) * (2 * x * y)) *
          (4 * q ^ 16) * ((1 + q) * (1 + q)) =
      4 * (q ^ 12 * ((q * q + q) *
        (q * q + q))) *
          ((q * q) * (q * q)) := by
    rewrite [norm]
    exact radius_balance q
  rewrite [pullback.source_eq, pullback.product_eq, pullback.composed_eq,
    jacobian_polynomial, metric_composed_polynomial, metric_polynomial]
  exact quadratic_pullback _ _ _ _ _ _ balance

/-- The original first pullback coefficient has the same finite rational identity as the sphere coefficient. -/
theorem source_xx_identity : pullback.source.xx.Identity metric.xx := source_identities.1

/-- The original mixed pullback coefficient has the same finite rational identity as the sphere coefficient. -/
theorem source_xy_identity : pullback.source.xy.Identity metric.xy := source_identities.2.1

/-- The original last pullback coefficient has the same finite rational identity as the sphere coefficient. -/
theorem source_yy_identity : pullback.source.yy.Identity metric.yy := source_identities.2.2

/-- The sphere primitive contracts with the directed position-tangent determinant. -/
private theorem primitive_determinant (point velocity : Point Rational) :
    Primitive.value point velocity = (2 / (1 + radiusSquared.eval (Point.environment point))) *
      (point.x * velocity.y - point.y * velocity.x) := by
  rewrite [Primitive.value_readback, radiusSquared_eval]
  have volume : 1 + point.x * point.x + point.y * point.y =
      1 + (point.x * point.x + point.y * point.y) := by ring1
  rewrite [volume]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The overlap first jets reverse the directed determinant with its reciprocal-square factor. -/
private theorem primitive_determinant_pullback (point velocity : Point Rational) (overlap : Overlap point) :
    (map.eval point).x *
        (transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).y -
      (map.eval point).y *
        (transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).x =
      -(point.x * velocity.y - point.y * velocity.x) *
        (radiusSquared.eval (Point.environment point))⁻¹ *
          (radiusSquared.eval (Point.environment point))⁻¹ := by
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  rewrite [map_eval point overlap, jacobian_eval point overlap, radiusSquared_eval]
  dsimp only [transform]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = (-(point.x * velocity.y - point.y * velocity.x) *
        (point.x * point.x + point.y * point.y)⁻¹ * (point.x * point.x + point.y * point.y)⁻¹) *
      ((point.x * point.x + point.y * point.y) * (point.x * point.x + point.y * point.y)⁻¹) := by ring1
    _ = _ := by
      rewrite [cancel]
      ring1

/-- The original overlap map and formal Jacobian derive the actual signed primitive coefficient.

The original source point, tangent and overlap exclusions remain inputs.
This is a first-jet contraction identity, independent of source programmes,
frame corrections, path endpoints and winding values.
-/
theorem primitive_pullback (point velocity : Point Rational) (overlap : Overlap point) :
    Primitive.value (map.eval point)
      (transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity) =
    -(Primitive.value point velocity) / radiusSquared.eval (Point.environment point) := by
  let radius := radiusSquared.eval (Point.environment point)
  have positive : 0 < radius := overlap
  have cancel := Fraction.Field.mul_inv_cancel radius positive.ne'
  have volumePositive : 0 < 1 + radius := by
    have actual := denominator_positive point
    rewrite [denominator_eval] at actual
    apply actual.trans_eq
    dsimp only [radius]
    rewrite [radiusSquared_eval]
    ring1
  have imageVolumePositive : 0 < 1 + radius⁻¹ :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (by decide : (0 : Rational) ≤ 1)
      (Fraction.Order.Field.inv_pos_direct positive)
  have inverseVolume : (1 + radius⁻¹)⁻¹ = radius * (1 + radius)⁻¹ := by
    apply Fraction.Field.mul_right_cancel_of_ne imageVolumePositive.ne'
    have rearrange : radius * (1 + radius)⁻¹ * (1 + radius⁻¹) =
        (radius + radius * radius⁻¹) * (1 + radius)⁻¹ := by ring1
    rewrite [Fraction.Field.inv_mul_cancel _ imageVolumePositive.ne', rearrange, cancel]
    have order : radius + 1 = 1 + radius := by ring1
    rewrite [order, Fraction.Field.mul_inv_cancel _ volumePositive.ne']
    rfl
  rewrite [primitive_determinant, primitive_determinant_pullback point velocity overlap,
    image_radius point overlap, primitive_determinant]
  change (2 / (1 + radius⁻¹)) *
    (-(point.x * velocity.y - point.y * velocity.x) * radius⁻¹ * radius⁻¹) =
      -((2 / (1 + radius)) * (point.x * velocity.y - point.y * velocity.x)) / radius
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rewrite [inverseVolume]
  calc
    _ = (-((2 * (1 + radius)⁻¹) * (point.x * velocity.y - point.y * velocity.x)) * radius⁻¹) *
        (radius * radius⁻¹) := by ring1
    _ = _ := by
      rewrite [cancel]
      ring1

end Transition

end Purelib.Geometry.Space.Sphere.Stereographic

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The two original opposite-chart tangent columns have the same retained chart denominator. -/
private theorem opposite_tangents (point : Point Rational) :
    Opposite.tangent point 0 =
      (let d := denominator.eval (Point.environment point)
      ⟨(2 * d - 4 * point.x * point.x) / (d * d),
        4 * point.x * point.y / (d * d), -4 * point.x / (d * d)⟩) ∧
    Opposite.tangent point 1 =
      (let d := denominator.eval (Point.environment point)
      ⟨-4 * point.x * point.y / (d * d),
        (-2 * d + 4 * point.y * point.y) / (d * d), -4 * point.y / (d * d)⟩) := by
  constructor
  · rewrite [Opposite.tangent_reflection, tangent_first, ← denominator_eval]
    apply Vector3.ext <;> dsimp only <;> simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1
  · rewrite [Opposite.tangent_reflection, tangent_second, ← denominator_eval]
    apply Vector3.ext <;> dsimp only <;> simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Original radius-scaled coordinate and denominator readings identify both first-jet numerator columns.

The supplied radius and coordinate equations retain the same source and
target denominator scales. Positive radius permits finite cancellation
in the six scalar components, without a derivative of a point identity.
-/
private theorem tangent_numerators (x y r d first last target : Rational)
    (positive : 0 < r) (radius : r = x * x + y * y) (denominator : d = 1 + r)
    (first_original : first * r = x) (last_original : last * r = -y)
    (target_original : target * r = d) :
    (r - 2 * x * x) * (2 * target - 4 * first * first) +
        (2 * x * y) * (-4 * first * last) = 2 * d - 4 * x * x ∧
    (r - 2 * x * x) * (4 * first * last) +
        (2 * x * y) * (-2 * target + 4 * last * last) = -4 * x * y ∧
    (r - 2 * x * x) * (-4 * first) + (2 * x * y) * (-4 * last) = 4 * x ∧
    (-2 * x * y) * (2 * target - 4 * first * first) +
        (-r + 2 * y * y) * (-4 * first * last) = -4 * x * y ∧
    (-2 * x * y) * (4 * first * last) +
        (-r + 2 * y * y) * (-2 * target + 4 * last * last) = 2 * d - 4 * y * y ∧
    (-2 * x * y) * (-4 * first) + (-r + 2 * y * y) * (-4 * last) = 4 * y := by
  have square : r * r ≠ 0 := (Arithmetic.mul_pos_direct positive positive).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Fraction.Field.mul_right_cancel_of_ne square
    calc
      _ = 2 * (r - 2 * x * x) * (target * r) * r -
          4 * (r - 2 * x * x) * (first * r) * (first * r) -
          8 * x * y * (first * r) * (last * r) := by ring1
      _ = _ := by rewrite [first_original, last_original, target_original, denominator, radius]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne square
    calc
      _ = 4 * (r - 2 * x * x) * (first * r) * (last * r) -
          4 * x * y * (target * r) * r + 8 * x * y * (last * r) * (last * r) := by ring1
      _ = _ := by rewrite [first_original, last_original, target_original, denominator, radius]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = -4 * (r - 2 * x * x) * (first * r) - 8 * x * y * (last * r) := by ring1
      _ = _ := by rewrite [first_original, last_original, radius]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne square
    calc
      _ = -4 * x * y * (target * r) * r + 8 * x * y * (first * r) * (first * r) -
          4 * (-r + 2 * y * y) * (first * r) * (last * r) := by ring1
      _ = _ := by rewrite [first_original, last_original, target_original, denominator, radius]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne square
    calc
      _ = -8 * x * y * (first * r) * (last * r) -
          2 * (-r + 2 * y * y) * (target * r) * r +
          4 * (-r + 2 * y * y) * (last * r) * (last * r) := by ring1
      _ = _ := by rewrite [first_original, last_original, target_original, denominator, radius]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = 8 * x * y * (first * r) - 4 * (-r + 2 * y * y) * (last * r) := by ring1
      _ = _ := by rewrite [first_original, last_original, radius]; ring1

/-- A common denominator scale transports one original first-jet contraction.

Both positive denominator squares and their original scale equation
justify cancellation. The two quotient terms retain the same numerator
contraction as the supplied source component.
-/
private theorem quotient_chain (source a b first last radius target denominator : Rational)
    (radius_positive : 0 < radius) (target_positive : 0 < target) (denominator_positive : 0 < denominator)
    (denominator_original : target * radius = denominator) (numerator : a * first + b * last = source) :
    source / (denominator * denominator) =
      a / (radius * radius) * (first / (target * target)) +
        b / (radius * radius) * (last / (target * target)) := by
  have radiusNonzero := (Arithmetic.mul_pos_direct radius_positive radius_positive).ne'
  have targetNonzero := (Arithmetic.mul_pos_direct target_positive target_positive).ne'
  have denominatorNonzero := (Arithmetic.mul_pos_direct denominator_positive denominator_positive).ne'
  have scale : denominator * denominator = (radius * radius) * (target * target) := by
    rewrite [← denominator_original]
    ring1
  have product (left right : Rational) : left * right =
      (left / (radius * radius)) * (right / (target * target)) * (denominator * denominator) := by
    rewrite [scale]
    exact (congrArg₂ (fun x y : Rational => x * y)
      (Fraction.Field.div_mul_cancel_of_ne left _ radiusNonzero)
      (Fraction.Field.div_mul_cancel_of_ne right _ targetNonzero)).symm.trans (by ring1)
  apply Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  exact (Fraction.Field.div_mul_cancel_of_ne source _ denominatorNonzero).trans
    (numerator.symm.trans ((congrArg₂ (fun x y : Rational => x + y) (product a first) (product b last)).trans
      (by ring1)))

/-- The cached overlap Jacobian relates both actual ambient tangent columns.

The original image, denominator and Jacobian readbacks supply the six
scalar contraction identities. Both chart tangent banks remain the
original operands; no new differential or tangent cache is constructed.
-/
private theorem tangent_columns {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point) :
    Chart.coordinates (Opposite.tangent data.image 0) (Opposite.tangent data.image 1)
        ⟨data.jacobian.a, data.jacobian.c⟩ = Stereographic.tangent point 0 ∧
      Chart.coordinates (Opposite.tangent data.image 0) (Opposite.tangent data.image 1)
        ⟨data.jacobian.b, data.jacobian.d⟩ = Stereographic.tangent point 1 := by
  let radius := radiusSquared.eval (Point.environment point)
  let source := denominator.eval (Point.environment point)
  let target := denominator.eval (Point.environment data.image)
  have radius_original : radius = point.x * point.x + point.y * point.y := radiusSquared_eval point
  have source_original : source = 1 + radius := denominator_radius point
  have radiusNonzero := overlap.ne'
  rewrite [radiusSquared_eval] at radiusNonzero
  have first_original : data.image.x * radius = point.x := by
    rewrite [data.image_eq, map_eval point overlap]
    dsimp only [radius]
    rewrite [radiusSquared_eval]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ radiusNonzero
  have last_original : data.image.y * radius = -point.y := by
    rewrite [data.image_eq, map_eval point overlap]
    dsimp only [radius]
    rewrite [radiusSquared_eval]
    exact (show -(point.y / (point.x * point.x + point.y * point.y)) *
        (point.x * point.x + point.y * point.y) =
      -((point.y / (point.x * point.x + point.y * point.y)) *
        (point.x * point.x + point.y * point.y)) by ring1).trans
      (congrArg (fun value : Rational => -value) (Fraction.Field.div_mul_cancel_of_ne _ _ radiusNonzero))
  have scale : target * radius = source := by
    have actual := denominator_transport point overlap
    rewrite [← data.image_eq] at actual
    exact actual
  have numerator := tangent_numerators point.x point.y radius source data.image.x data.image.y target
    overlap radius_original source_original first_original last_original scale
  have jacobian : data.jacobian =
      ⟨(radius - 2 * point.x * point.x) / (radius * radius),
        (-2 * point.x * point.y) / (radius * radius),
        (2 * point.x * point.y) / (radius * radius),
        (-radius + 2 * point.y * point.y) / (radius * radius)⟩ := by
    apply (jacobian_cached data overlap).trans
    rewrite [radius_original]
    apply Matrix2.ext
    · apply congrArg (fun value : Rational => value / _)
      ring1
    · rfl
    · rfl
    · apply congrArg (fun value : Rational => value / _)
      ring1
  constructor
  · rewrite [jacobian, (opposite_tangents data.image).1, (opposite_tangents data.image).2,
      tangent_first point, ← denominator_eval point]
    apply Vector3.ext
    · exact (quotient_chain _ _ _ _ _ _ _ _ overlap (denominator_positive data.image)
        (denominator_positive point) scale numerator.1).symm
    · exact (quotient_chain _ _ _ _ _ _ _ _ overlap (denominator_positive data.image)
        (denominator_positive point) scale numerator.2.1).symm
    · exact (quotient_chain _ _ _ _ _ _ _ _ overlap (denominator_positive data.image)
        (denominator_positive point) scale numerator.2.2.1).symm
  · rewrite [jacobian, (opposite_tangents data.image).1, (opposite_tangents data.image).2,
      tangent_second point, ← denominator_eval point]
    apply Vector3.ext
    · exact (quotient_chain _ _ _ _ _ _ _ _ overlap (denominator_positive data.image)
        (denominator_positive point) scale numerator.2.2.2.1).symm
    · exact (quotient_chain _ _ _ _ _ _ _ _ overlap (denominator_positive data.image)
        (denominator_positive point) scale numerator.2.2.2.2.1).symm
    · exact (quotient_chain _ _ _ _ _ _ _ _ overlap (denominator_positive data.image)
        (denominator_positive point) scale numerator.2.2.2.2.2).symm

/-- The actual retained overlap Jacobian transports the original ambient chart first jet.

Both tangent banks and the supplied original differential remain operands.
The coordinate and denominator readbacks derive the full vector identity
on the genuine overlap, including signed and zero source velocities.
No derivative of a pointwise position equality is used.
-/
theorem tangent_chain {point : Point Rational} {admission : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admission) (overlap : Overlap point)
    (velocity : Point Rational) :
    Chart.coordinates (Opposite.tangent data.image 0) (Opposite.tangent data.image 1)
        (Point.Vector.transform data.jacobian velocity) = Stereographic.pushforward point velocity := by
  have columns := tangent_columns data overlap
  change Chart.coordinates _ _ _ =
    Chart.coordinates (Stereographic.tangent point 0) (Stereographic.tangent point 1) velocity
  rewrite [← columns.1, ← columns.2]
  apply Vector3.ext <;>
    dsimp only [Chart.coordinates, Vector3.add, Vector3.scale, Point.Vector.transform] <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Transition

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Every original overlap-coordinate denominator reads the same original squared radius.

This coefficient reading includes the excluded zero-radius point. It does
not assert the quotient's domain or cancel its original pole.
-/
theorem map_denominator (point : Point Rational) (axis : Fin 2) :
    (Point.environment map axis).denominator.eval (Point.environment point) =
      radiusSquared.eval (Point.environment point) := by
  have numerator := radiusSquared.numerator_eval (Point.environment point) (radiusSquared_defined point)
  have constant : radiusSquared.denominator = Sparse.constant 1 := rfl
  rewrite [constant, Sparse.eval_constant, Fraction.Field.mul_one_direct] at numerator
  have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
  rcases cases axis with rfl | rfl
  all_goals
    change (Sparse.mul (Sparse.constant 1) radiusSquared.numerator).eval (Point.environment point) = _
    rewrite [Sparse.eval_mul, Sparse.eval_constant, numerator]
    exact Fraction.Field.one_mul _

/-- The original sphere density tables retain their two literal substitution-denominator factors.

The six denominator monomial occurrences contribute total exponent sixteen
under a common coordinate-denominator reading. This is the ordered original
substitution, including its coefficient occurrences, rather than a reduced
quotient or a replacement total-degree approximation.
-/
private theorem density_substitution_factors (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (radius : Rational)
    (same : ∀ axis, (coordinates axis).denominator.eval environment = radius) :
    (density.numerator.terms.map (fun term => term.monomial.eval
      (fun axis => (coordinates axis).denominator.eval environment))).foldr
        (fun first last : Rational => first * last) 1 = 1 ∧
      (density.denominator.terms.map (fun term => term.monomial.eval
        (fun axis => (coordinates axis).denominator.eval environment))).foldr
          (fun first last : Rational => first * last) 1 = radius ^ 16 := by
  constructor
  · rewrite [density_numerator]
    change ((coordinates 0).denominator.eval environment ^ 0 *
      ((coordinates 1).denominator.eval environment ^ 0 * 1)) * 1 = 1
    rewrite [pow_zero, pow_zero]
    decide
  · rewrite [density_denominator]
    change ((coordinates 0).denominator.eval environment ^ 0 *
      ((coordinates 1).denominator.eval environment ^ 0 * 1)) *
      (((coordinates 0).denominator.eval environment ^ 0 *
        ((coordinates 1).denominator.eval environment ^ 2 * 1)) *
      (((coordinates 0).denominator.eval environment ^ 0 *
        ((coordinates 1).denominator.eval environment ^ 4 * 1)) *
      (((coordinates 0).denominator.eval environment ^ 2 *
        ((coordinates 1).denominator.eval environment ^ 0 * 1)) *
      (((coordinates 0).denominator.eval environment ^ 2 *
        ((coordinates 1).denominator.eval environment ^ 2 * 1)) *
      (((coordinates 0).denominator.eval environment ^ 4 *
        ((coordinates 1).denominator.eval environment ^ 0 * 1)) * 1))))) = radius ^ 16
    rewrite [same 0, same 1]
    ring1

/-- The same retained composed density keeps its actual radius-power and outer-denominator factors.

The genuine overlap supplies both original inner-coordinate domains.
The original finite density tables determine exponent sixteen, and the
outer denominator is read at the same actual image. No guard is cancelled,
no unit-radius assumption is made, and no frame or Trace is evaluated.
-/
theorem composedDensity_denominator (point : Point Rational) (overlap : Overlap point) :
    composedDensity.denominator.eval (Point.environment point) =
      radiusSquared.eval (Point.environment point) ^ 16 *
        density.denominator.eval (Point.environment (map.eval point)) := by
  have domains : ∀ axis, (Point.environment map axis).Defined (Point.environment point) := by
    intro axis
    have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
    rcases cases axis with rfl | rfl
    · exact (map_defined point overlap).1
    · exact (map_defined point overlap).2
  have actual := density.compose_denominator (Point.environment map) (Point.environment point) domains
  have factors := density_substitution_factors (Point.environment map) (Point.environment point)
    (radiusSquared.eval (Point.environment point)) (map_denominator point)
  rewrite [factors.1, factors.2, Fraction.Field.one_mul] at actual
  have image := density.denominator.eval_congr
    (fun axis => (Point.environment map axis).eval (Point.environment point))
    (Point.environment (map.eval point)) (by
      intro axis
      have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
      rcases cases axis with rfl | rfl <;> rfl)
  rewrite [image, ← composedDensity_original] at actual
  exact actual.trans (Fraction.Field.mul_comm _ _)

end Purelib.Geometry.Space.Sphere.Stereographic.Transition
