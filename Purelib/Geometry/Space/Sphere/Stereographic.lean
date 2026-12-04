module

public import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
public import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Space.Face.Chart
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Original rational stereographic sphere coordinates

The retained rational expressions map each original plane point to the unit
sphere. Their actual coordinate partials induce the original positive metric
field. Position and tangent readings consume the same retained expression
and derivative banks; no chord-triangle approximation is used.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original two-coordinate squared radius as a retained rational expression. -/
@[expose] def radiusSquared : RationalFunction 2 :=
  RationalFunction.add
    (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.coordinate 0))
    (RationalFunction.mul (RationalFunction.coordinate 1) (RationalFunction.coordinate 1))

/-- The actual stereographic denominator, with constant term one. -/
@[expose] def denominator : RationalFunction 2 := RationalFunction.add (RationalFunction.constant 1) radiusSquared

/-- The original three ambient rational expressions of the stereographic map. -/
@[expose] def expressions : Vector3 (RationalFunction 2) :=
  ⟨RationalFunction.div
      (RationalFunction.mul (RationalFunction.constant 2) (RationalFunction.coordinate 0)) denominator,
    RationalFunction.div
      (RationalFunction.mul (RationalFunction.constant 2) (RationalFunction.coordinate 1)) denominator,
    RationalFunction.div (RationalFunction.sub radiusSquared (RationalFunction.constant 1)) denominator⟩

/-- Materialize the two original ambient coordinate partial vectors once from the same expression bank. -/
@[expose] def partials : VectorData (Vector3 (RationalFunction 2)) 2 :=
  let original := expressions
  vectorOfFn (fun index => ⟨original.t.derivative index, original.r.derivative index, original.s.derivative index⟩)

/-- Read the actual ambient position from the original three expressions at the original plane point. -/
@[expose] def position (point : Point Rational) : Vector3 Rational :=
  let environment := Point.environment point
  ⟨expressions.t.eval environment, expressions.r.eval environment, expressions.s.eval environment⟩

/-- Read an original coordinate tangent from its same retained derivative-vector cache. -/
@[expose] def tangent (point : Point Rational) (index : Fin 2) : Vector3 Rational :=
  let original := partials index
  let environment := Point.environment point
  ⟨original.t.eval environment, original.r.eval environment, original.s.eval environment⟩

/-- Apply the actual retained stereographic derivative columns to the supplied original plane vector. -/
@[expose] def pushforward (point velocity : Point Rational) : Vector3 Rational :=
  let first := tangent point 0
  let second := tangent point 1
  Face.Chart.coordinates first second velocity

/-- The retained conformal density expression of the round sphere chart. -/
@[expose] def density : RationalFunction 2 :=
  RationalFunction.div (RationalFunction.constant 4) (RationalFunction.mul denominator denominator)

/-- The original rational coefficient field whose induced-metric equality is proved below. -/
@[expose] def metric : Field := ⟨density, RationalFunction.constant 0, density⟩

/-- Each original coordinate expression has denominator one. -/
private theorem coordinate_defined (point : Point Rational) (index : Fin 2) :
    (RationalFunction.coordinate index).Defined (Point.environment point) :=
  RationalFunction.defined_ofPolynomial _ _

/-- The original squared-radius expression is defined at every original plane point. -/
theorem radiusSquared_defined (point : Point Rational) : radiusSquared.Defined (Point.environment point) :=
  RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 0))
    (RationalFunction.defined_mul _ _ _ (coordinate_defined point 1) (coordinate_defined point 1))

/-- The actual squared-radius reading uses precisely the two original coordinates. -/
theorem radiusSquared_eval (point : Point Rational) :
    radiusSquared.eval (Point.environment point) = point.x * point.x + point.y * point.y := by
  dsimp only [radiusSquared]
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 0))
    (RationalFunction.defined_mul _ _ _ (coordinate_defined point 1) (coordinate_defined point 1)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_coordinate,
    RationalFunction.eval_coordinate]
  rfl

/-- The original denominator expression is defined at every original plane point. -/
theorem denominator_defined (point : Point Rational) : denominator.Defined (Point.environment point) :=
  RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _) (radiusSquared_defined point)

/-- The retained denominator reads one plus the original squared radius. -/
theorem denominator_eval (point : Point Rational) :
    denominator.eval (Point.environment point) = 1 + point.x * point.x + point.y * point.y := by
  dsimp only [denominator]
  rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _) (radiusSquared_defined point),
    RationalFunction.eval_constant, radiusSquared_eval]
  ring1

/-- The actual retained denominator is positive on the whole rational plane. -/
theorem denominator_positive (point : Point Rational) : 0 < denominator.eval (Point.environment point) := by
  rewrite [denominator_eval]
  have first := Arithmetic.sq_nonneg_direct point.x
  have second := Arithmetic.sq_nonneg_direct point.y
  rewrite [pow_two] at first second
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) first) second

/-- Every original ambient coordinate has its actual nonzero-denominator certificate on the whole plane. -/
theorem expressions_defined (point : Point Rational) : expressions.t.Defined (Point.environment point) ∧
    expressions.r.Defined (Point.environment point) ∧ expressions.s.Defined (Point.environment point) :=
  ⟨RationalFunction.defined_div _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) (coordinate_defined point 0))
      (denominator_positive point).ne',
    RationalFunction.defined_div _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) (coordinate_defined point 1))
      (denominator_positive point).ne',
    RationalFunction.defined_div _ _ _
      (RationalFunction.defined_sub _ _ _ (radiusSquared_defined point) (RationalFunction.defined_constant _ _))
      (denominator_positive point).ne'⟩

/-- The ambient reading is the actual stereographic formula on the same original coordinates. -/
theorem position_readback (point : Point Rational) :
    position point = ⟨2 * point.x / (1 + point.x * point.x + point.y * point.y),
      2 * point.y / (1 + point.x * point.x + point.y * point.y),
      (point.x * point.x + point.y * point.y - 1) / (1 + point.x * point.x + point.y * point.y)⟩ := by
  apply Vector3.ext
  · dsimp only [position, expressions]
    rewrite [RationalFunction.eval_div _ _ _ (denominator_defined point) (denominator_positive point).ne',
      RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_coordinate, denominator_eval]
    rfl
  · dsimp only [position, expressions]
    rewrite [RationalFunction.eval_div _ _ _ (denominator_defined point) (denominator_positive point).ne',
      RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_coordinate, denominator_eval]
    rfl
  · dsimp only [position, expressions]
    rewrite [RationalFunction.eval_div _ _ _ (denominator_defined point) (denominator_positive point).ne',
      RationalFunction.eval_sub _ _ _ (radiusSquared_defined point) (RationalFunction.defined_constant _ _),
      radiusSquared_eval, RationalFunction.eval_constant, denominator_eval]
    rfl

/-- The independently constructed actual ambient point lies on the unit sphere. -/
theorem position_unit (point : Point Rational) : (position point).quadrance = 1 := by
  have positive := denominator_positive point
  rewrite [denominator_eval] at positive
  have cancel := Fraction.Field.mul_inv_cancel _ positive.ne'
  rewrite [position_readback]
  unfold Vector3.quadrance Vector3.dot
  calc
    _ = ((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y)⁻¹) *
        ((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y)⁻¹) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = 1 := by
      rewrite [cancel]
      decide

/-- The actual original chart position on its unit circle reads the same two coordinates at zero height. -/
theorem position_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    position point = ⟨point.x, point.y, 0⟩ := by
  have radius : point.x * point.x + point.y * point.y = 1 := (radiusSquared_eval point).symm.trans unit
  have denominator : 1 + point.x * point.x + point.y * point.y = (2 : Rational) := by
    calc
      _ = 1 + (point.x * point.x + point.y * point.y) := by ring1
      _ = 2 := by rewrite [radius]; decide
  rewrite [position_readback, denominator, radius]
  apply Vector3.ext
  · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    exact (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)).trans (by ring1)
  · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    exact (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)).trans (by ring1)
  · change ((1 : Rational) - 1) / 2 = 0
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- The density expression retains its original nonzero denominator on the whole plane. -/
theorem density_defined (point : Point Rational) : density.Defined (Point.environment point) := by
  apply RationalFunction.defined_div _ _ _ (RationalFunction.defined_constant _ _)
  rewrite [RationalFunction.eval_mul]
  exact Fraction.Field.mul_ne_zero_direct (denominator_positive point).ne' (denominator_positive point).ne'

/-- The original density reading is four divided by the square of the same retained denominator. -/
theorem density_eval (point : Point Rational) : density.eval (Point.environment point) =
    4 / ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y)) := by
  dsimp only [density]
  have nonzero : (RationalFunction.mul denominator denominator).eval (Point.environment point) ≠ 0 := by
    rewrite [RationalFunction.eval_mul]
    exact Fraction.Field.mul_ne_zero_direct (denominator_positive point).ne' (denominator_positive point).ne'
  rewrite [RationalFunction.eval_div _ _ _
    (RationalFunction.defined_mul _ _ _ (denominator_defined point) (denominator_defined point))
    nonzero,
    RationalFunction.eval_constant, RationalFunction.eval_mul, denominator_eval]
  rfl

/-- The same retained density reading is strictly positive at every original point. -/
theorem density_positive (point : Point Rational) : 0 < density.eval (Point.environment point) := by
  rewrite [density_eval]
  have positive := denominator_positive point
  rewrite [denominator_eval] at positive
  exact Fraction.Order.Field.div_pos_direct (by decide : (0 : Rational) < 4)
    (Arithmetic.mul_pos_direct positive positive)

/-- Every original plane point is admitted by the same retained round-sphere coefficient field. -/
theorem metric_admitted (point : Point Rational) : metric.Admitted point := by
  constructor
  · exact ⟨density_defined point, RationalFunction.defined_constant _ _, density_defined point⟩
  · constructor
    · exact density_positive point
    · change 0 < (Gram.ofCoefficients (density.eval (Point.environment point))
        ((RationalFunction.constant 0).eval (Point.environment point))
        (density.eval (Point.environment point))).determinant
      rewrite [RationalFunction.eval_constant]
      change 0 < density.eval (Point.environment point) * density.eval (Point.environment point) - 0 * 0
      have same : density.eval (Point.environment point) * density.eval (Point.environment point) - 0 * 0 =
          density.eval (Point.environment point) * density.eval (Point.environment point) := by ring1
      rewrite [same]
      exact Arithmetic.mul_pos_direct (density_positive point) (density_positive point)

/-- Every retained ambient partial preserves its original coordinate's denominator domain. -/
theorem partials_defined (point : Point Rational) (direction : Fin 2) :
    (partials direction).t.Defined (Point.environment point) ∧
    (partials direction).r.Defined (Point.environment point) ∧
    (partials direction).s.Defined (Point.environment point) := by
  dsimp only [partials]
  rewrite [vectorOfFn_apply]
  exact ⟨RationalFunction.defined_derivative _ _ _ (expressions_defined point).1,
    RationalFunction.defined_derivative _ _ _ (expressions_defined point).2.1,
    RationalFunction.defined_derivative _ _ _ (expressions_defined point).2.2⟩

/-- Reading a retained tangent cache gives the derivative of the same original ambient expressions. -/
theorem tangent_readback (point : Point Rational) (index : Fin 2) : tangent point index =
    ⟨(expressions.t.derivative index).eval (Point.environment point),
      (expressions.r.derivative index).eval (Point.environment point),
      (expressions.s.derivative index).eval (Point.environment point)⟩ := by
  dsimp only [tangent, partials]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual original squared-radius partial reads twice the matching coordinate. -/
theorem radiusSquared_derivative (point : Point Rational) (direction : Fin 2) :
    (radiusSquared.derivative direction).eval (Point.environment point) =
      2 * Point.environment point direction := by
  dsimp only [radiusSquared]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 0))
    (RationalFunction.defined_mul _ _ _ (coordinate_defined point 1) (coordinate_defined point 1)),
    RationalFunction.derivative_eval_mul _ _ _ _ (coordinate_defined point 0) (coordinate_defined point 0),
    RationalFunction.derivative_eval_mul _ _ _ _ (coordinate_defined point 1) (coordinate_defined point 1)]
  simp only [RationalFunction.derivative_eval_coordinate, RationalFunction.eval_coordinate]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl
  · change 1 * point.x + point.x * 1 + (0 * point.y + point.y * 0) = 2 * point.x
    ring1
  · change 0 * point.x + point.x * 0 + (1 * point.y + point.y * 1) = 2 * point.y
    ring1

/-- The same retained denominator's actual partial reads twice the matching coordinate. -/
theorem denominator_derivative (point : Point Rational) (direction : Fin 2) :
    (denominator.derivative direction).eval (Point.environment point) =
      2 * Point.environment point direction := by
  dsimp only [denominator]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_constant _ _) (radiusSquared_defined point),
    RationalFunction.derivative_eval_constant, radiusSquared_derivative]
  ring1

/-- Each retained ambient partial has its actual quotient-rule reading at the original point. -/
theorem tangent_eval (point : Point Rational) (direction : Fin 2) :
    tangent point direction =
      let d := 1 + point.x * point.x + point.y * point.y
      let coordinate := Point.environment point direction
      ⟨(2 * (if (0 : Fin 2) = direction then 1 else 0) * d - 4 * point.x * coordinate) / (d * d),
        (2 * (if (1 : Fin 2) = direction then 1 else 0) * d - 4 * point.y * coordinate) / (d * d),
        4 * coordinate / (d * d)⟩ := by
  rewrite [tangent_readback]
  apply Vector3.ext
  · dsimp only [expressions]
    rewrite [RationalFunction.derivative_eval_div _ _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) (coordinate_defined point 0))
      (denominator_defined point) (denominator_positive point).ne',
      RationalFunction.derivative_eval_mul _ _ _ _
      (RationalFunction.defined_constant _ _) (coordinate_defined point 0),
      RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate,
      RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_coordinate,
      denominator_derivative, denominator_eval]
    apply congrArg (fun numerator : Rational => numerator /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y)))
    rewrite [Point.environment_zero]
    ring1
  · dsimp only [expressions]
    rewrite [RationalFunction.derivative_eval_div _ _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) (coordinate_defined point 1))
      (denominator_defined point) (denominator_positive point).ne',
      RationalFunction.derivative_eval_mul _ _ _ _
      (RationalFunction.defined_constant _ _) (coordinate_defined point 1),
      RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate,
      RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_coordinate,
      denominator_derivative, denominator_eval]
    apply congrArg (fun numerator : Rational => numerator /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y)))
    rewrite [Point.environment_one]
    ring1
  · dsimp only [expressions]
    rewrite [RationalFunction.derivative_eval_div _ _ _ _
      (RationalFunction.defined_sub _ _ _ (radiusSquared_defined point) (RationalFunction.defined_constant _ _))
      (denominator_defined point) (denominator_positive point).ne',
      RationalFunction.derivative_eval_sub _ _ _ _
      (radiusSquared_defined point) (RationalFunction.defined_constant _ _),
      radiusSquared_derivative, RationalFunction.derivative_eval_constant,
      RationalFunction.eval_sub _ _ _ (radiusSquared_defined point) (RationalFunction.defined_constant _ _),
      radiusSquared_eval, RationalFunction.eval_constant, denominator_derivative, denominator_eval]
    apply congrArg (fun numerator : Rational => numerator /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y)))
    dsimp only [Point.environment]
    ring1

/-- The first actual retained coordinate tangent has this rational vector reading. -/
theorem tangent_first (point : Point Rational) : tangent point 0 =
    let d := 1 + point.x * point.x + point.y * point.y
    ⟨(2 * d - 4 * point.x * point.x) / (d * d),
      (-4 * point.x * point.y) / (d * d), 4 * point.x / (d * d)⟩ := by
  rewrite [tangent_eval]
  apply Vector3.ext <;>
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Point.environment_zero] <;>
    apply congrArg (fun numerator : Rational => numerator /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y))) <;> ring1

/-- The second actual retained coordinate tangent has this rational vector reading. -/
theorem tangent_second (point : Point Rational) : tangent point 1 =
    let d := 1 + point.x * point.x + point.y * point.y
    ⟨(-4 * point.x * point.y) / (d * d),
      (2 * d - 4 * point.y * point.y) / (d * d), 4 * point.y / (d * d)⟩ := by
  rewrite [tangent_eval]
  apply Vector3.ext <;>
    simp only [-eq_self, -iff_self, ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1), Point.environment_one] <;>
    apply congrArg (fun numerator : Rational => numerator /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y))) <;> ring1

/-- On the actual equator the retained pushforward separates its tangential and radial source components.

The source point and both original partial columns are unchanged. The
normal component reads the original plane radial pairing, while the two
horizontal coordinates remove that same radial part.
-/
theorem pushforward_on_circle (point velocity : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    pushforward point velocity =
      ⟨velocity.x - point.x * (point.x * velocity.x + point.y * velocity.y),
        velocity.y - point.y * (point.x * velocity.x + point.y * velocity.y),
        point.x * velocity.x + point.y * velocity.y⟩ := by
  have radius : point.x * point.x + point.y * point.y = 1 := (radiusSquared_eval point).symm.trans unit
  have denominator : 1 + point.x * point.x + point.y * point.y = (2 : Rational) := by
    calc
      _ = 1 + (point.x * point.x + point.y * point.y) := by ring1
      _ = 2 := by rewrite [radius]; decide
  unfold pushforward
  rewrite [tangent_first, tangent_second, denominator]
  have scalar (left right first second : Rational) :
      (left * (first / 4) + right * (second / 4)) * 4 = left * first + right * second := by
    calc
      _ = left * ((first / 4) * 4) + right * ((second / 4) * 4) := by ring1
      _ = _ := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (4 : Rational) ≠ 0),
          Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (4 : Rational) ≠ 0)]
        rfl
  apply Vector3.ext
  · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
    exact (scalar velocity.x velocity.y (4 - 4 * point.x * point.x) (-4 * point.x * point.y)).trans (by ring1)
  · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
    exact (scalar velocity.x velocity.y (-4 * point.x * point.y) (4 - 4 * point.y * point.y)).trans (by ring1)
  · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
    exact (scalar velocity.x velocity.y (4 * point.x) (4 * point.y)).trans (by ring1)

/-- Each actual coordinate tangent has squared length equal to the original conformal density. -/
theorem tangent_quadrance (point : Point Rational) (direction : Fin 2) :
    (tangent point direction).quadrance = density.eval (Point.environment point) := by
  have positive := denominator_positive point
  rewrite [denominator_eval] at positive
  have nonzero := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  rewrite [density_eval]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl
  · rewrite [tangent_first]
    unfold Vector3.quadrance Vector3.dot
    calc
      _ = 4 * (((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y)) *
          ((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y))⁻¹) *
          ((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y))⁻¹ := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by
        rewrite [cancel, Fraction.Field.div_eq_mul_inv_direct]
        ring1
  · rewrite [tangent_second]
    unfold Vector3.quadrance Vector3.dot
    calc
      _ = 4 * (((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y)) *
          ((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y))⁻¹) *
          ((1 + point.x * point.x + point.y * point.y) *
          (1 + point.x * point.x + point.y * point.y))⁻¹ := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by
        rewrite [cancel, Fraction.Field.div_eq_mul_inv_direct]
        ring1

/-- The two actual coordinate tangents are orthogonal at every original point. -/
theorem tangent_orthogonal (point : Point Rational) :
    Vector3.dot (tangent point 0) (tangent point 1) = 0 := by
  rewrite [tangent_first, tangent_second]
  unfold Vector3.dot
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original coefficient field equals the Gram form induced by the same retained ambient partials. -/
theorem metric_induced (point : Point Rational) : metric.formAt point =
    Face.Chart.gram (tangent point 0) (tangent point 1) := by
  dsimp only [Field.formAt, metric, Face.Chart.gram]
  rewrite [RationalFunction.eval_constant, tangent_quadrance, tangent_quadrance, tangent_orthogonal]
  rfl

/-- The original metric pairing is the ambient dot product of the same retained derivative pushforwards. -/
theorem pushforward_pairing (point left right : Point Rational) :
    Vector3.dot (pushforward point left) (pushforward point right) = (metric.formAt point).pairing left right := by
  rewrite [metric_induced]
  exact (Face.Chart.gram_pairing (tangent point 0) (tangent point 1) left right).symm

/-- The same round-sphere coefficient lies between one and four on the actual closed unit disk. -/
theorem density_bounds (point : Point Rational) (disk : point.x * point.x + point.y * point.y ≤ 1) :
    1 ≤ density.eval (Point.environment point) ∧
      density.eval (Point.environment point) ≤ 4 := by
  let denominator := 1 + point.x * point.x + point.y * point.y
  have firstSquare : 0 ≤ point.x * point.x := (Arithmetic.sq_nonneg_direct point.x).trans_eq (by ring1)
  have lastSquare : 0 ≤ point.y * point.y := (Arithmetic.sq_nonneg_direct point.y).trans_eq (by ring1)
  have denominatorLower : 1 ≤ denominator :=
    ((show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl 1) firstSquare) lastSquare))
  have denominatorUpper : denominator ≤ 2 :=
    ((show denominator = 1 + (point.x * point.x + point.y * point.y) by dsimp only [denominator]; ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) disk)).trans_eq (by decide)
  have denominatorPositive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le denominatorLower
  have squarePositive := Arithmetic.mul_pos_direct denominatorPositive denominatorPositive
  have squareLower : 1 ≤ denominator * denominator :=
    (show (1 : Rational) = 1 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct denominatorLower denominatorLower (by decide) denominatorPositive.le)
  have squareUpper : denominator * denominator ≤ 4 :=
    (Arithmetic.mul_le_mul_direct denominatorUpper denominatorUpper denominatorPositive.le (by decide)).trans_eq
      (by decide)
  rewrite [density_eval]
  change 1 ≤ 4 / (denominator * denominator) ∧ 4 / (denominator * denominator) ≤ 4
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos squarePositive).mpr
    exact (show (1 : Rational) * (denominator * denominator) = denominator * denominator by ring1).trans_le
      squareUpper
  · apply (Fraction.Order.Field.div_le_iff_pos squarePositive).mpr
    exact (show (4 : Rational) = 4 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct squareLower (by decide))

end Purelib.Geometry.Space.Sphere.Stereographic
