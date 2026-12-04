module

public import Purelib.Geometry.Plane.Metric.Turning
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Uniform rational bounds for positive Gram turning forms

The original matrix and determinant give explicit positive quadrance bounds
on the entire coordinate L1 diamond. A sum-of-squares identity supplies the
lower bound; no root, compactness or pointwise-to-uniform inference is used.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Point.Affine (affineCombination)
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

/-- Read the sum of the two original diagonal coefficients. -/
@[expose] def trace (form : Gram Rational) : Rational := form.matrix.a + form.matrix.d

/-- Compute the original form's uniform positive lower quadrance bound on the coordinate L1 diamond. -/
@[expose] def quadranceLowerBound (form : Gram Rational) : Rational := form.determinant / (2 * form.trace)

/-- Compute a uniform upper quadrance bound on the original unit coordinate box. -/
@[expose] def quadranceUpperBound (form : Gram Rational) : Rational :=
  form.trace + 2 * Fraction.abs form.matrix.b

/-- The second diagonal coefficient of the same original positive form is positive. -/
theorem second_diagonal_pos (form : Gram Rational) (positive : form.Positive) : 0 < form.matrix.d := by
  have actual := form.quadrance_pos positive ⟨0, 1⟩ (by decide)
  simp only [quadrance, pairing, mul_zero, mul_one, zero_add, add_zero, -eq_self, -iff_self] at actual
  exact actual

/-- The trace of the same original positive form is positive. -/
theorem trace_pos (form : Gram Rational) (positive : form.Positive) : 0 < form.trace :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct positive.1 (form.second_diagonal_pos positive).le

/-- The retained lower quadrance bound is strictly positive. -/
theorem quadranceLowerBound_pos (form : Gram Rational) (positive : form.Positive) :
    0 < form.quadranceLowerBound :=
  Field.div_pos_direct positive.2 (Arithmetic.mul_pos_direct (by decide) (form.trace_pos positive))

/-- The retained upper quadrance bound is strictly positive. -/
theorem quadranceUpperBound_pos (form : Gram Rational) (positive : form.Positive) :
    0 < form.quadranceUpperBound :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct (form.trace_pos positive)
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.abs_nonneg_direct _))

/-- The original trace times quadrance is the matrix-action square sum plus determinant times coordinate square sum. -/
theorem quadrance_trace_identity (form : Gram Rational) (position : Point Rational) :
    form.trace * form.quadrance position =
      (form.matrix.a * position.x + form.matrix.b * position.y) ^ 2 +
        (form.matrix.b * position.x + form.matrix.d * position.y) ^ 2 +
          form.determinant * (position.x ^ 2 + position.y ^ 2) := by
  dsimp only [trace, quadrance, pairing]
  rewrite [form.determinant_coordinate, form.symmetric]
  ring1

/-- The determinant-scaled coordinate square sum uniformly bounds the original trace-scaled quadrance from below. -/
theorem determinant_squares_le_trace_quadrance (form : Gram Rational) (position : Point Rational) :
    form.determinant * (position.x ^ 2 + position.y ^ 2) ≤ form.trace * form.quadrance position := by
  have squares := Arithmetic.add_le_add_direct
    (Arithmetic.sq_nonneg_direct (form.matrix.a * position.x + form.matrix.b * position.y))
    (Arithmetic.sq_nonneg_direct (form.matrix.b * position.x + form.matrix.d * position.y))
  rewrite [zero_add] at squares
  have shifted := Arithmetic.add_le_add_direct squares
    (Basic.le_refl (form.determinant * (position.x ^ 2 + position.y ^ 2)))
  rewrite [zero_add, ← form.quadrance_trace_identity position] at shifted
  exact shifted

/-- The entire original coordinate L1 diamond has twice its coordinate square sum at least one. -/
private theorem diamond_squares (position : Point Rational)
    (normalized : Fraction.abs position.x + Fraction.abs position.y = 1) :
    1 ≤ 2 * (position.x ^ 2 + position.y ^ 2) := by
  have square := Arithmetic.sq_nonneg_direct (Fraction.abs position.x - Fraction.abs position.y)
  have shifted := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) square
  rewrite [add_zero] at shifted
  have identity : 1 + (Fraction.abs position.x - Fraction.abs position.y) ^ 2 =
      2 * (position.x ^ 2 + position.y ^ 2) := by
    calc
      _ = (Fraction.abs position.x + Fraction.abs position.y) ^ 2 +
          (Fraction.abs position.x - Fraction.abs position.y) ^ 2 := by rewrite [normalized]; ring1
      _ = 2 * ((Fraction.abs position.x) ^ 2 + (Fraction.abs position.y) ^ 2) := by ring1
      _ = _ := by rewrite [Bounds.Abs.abs_sq_direct, Bounds.Abs.abs_sq_direct]; rfl
  exact shifted.trans_eq identity

/-- Every point of the original coordinate L1 diamond has quadrance at least the same explicit positive bound. -/
theorem quadrance_lower_of_l1 (form : Gram Rational) (positive : form.Positive) (position : Point Rational)
    (normalized : Fraction.abs position.x + Fraction.abs position.y = 1) :
    form.quadranceLowerBound ≤ form.quadrance position := by
  apply (Field.div_le_iff_pos (Arithmetic.mul_pos_direct (by decide) (form.trace_pos positive))).mpr
  have normBound := Arithmetic.mul_le_mul_of_nonneg_left_direct (diamond_squares position normalized) positive.2.le
  have metricBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (form.determinant_squares_le_trace_quadrance position) (by decide : (0 : Rational) ≤ 2)
  calc
    form.determinant = form.determinant * 1 := (mul_one _).symm
    _ ≤ form.determinant * (2 * (position.x ^ 2 + position.y ^ 2)) := normBound
    _ = 2 * (form.determinant * (position.x ^ 2 + position.y ^ 2)) := by ring1
    _ ≤ 2 * (form.trace * form.quadrance position) := metricBound
    _ = form.quadrance position * (2 * form.trace) := by ring1

/-- A scalar whose original absolute value is at most one has square at most one. -/
private theorem square_le_one {value : Rational} (bound : Fraction.abs value ≤ 1) : value ^ 2 ≤ 1 := by
  have squares := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct value) bound 2
  rewrite [Bounds.Abs.abs_sq_direct, one_pow] at squares
  exact squares

/-- The complete original unit coordinate box has the same explicit upper bound on metric quadrance. -/
theorem quadrance_upper_of_coordinates (form : Gram Rational) (positive : form.Positive) (position : Point Rational)
    (first : Fraction.abs position.x ≤ 1) (second : Fraction.abs position.y ≤ 1) :
    form.quadrance position ≤ form.quadranceUpperBound := by
  have product := Arithmetic.mul_le_mul_direct first second
    (Arithmetic.abs_nonneg_direct position.y) (by decide : (0 : Rational) ≤ 1)
  rewrite [one_mul] at product
  have absolute := Arithmetic.mul_le_mul_of_nonneg_left_direct product (Arithmetic.abs_nonneg_direct form.matrix.b)
  rewrite [mul_one] at absolute
  have scalar : form.matrix.b * position.x * position.y ≤ Fraction.abs form.matrix.b := by
    calc
      _ ≤ Fraction.abs (form.matrix.b * position.x * position.y) := Basic.le_max_left _ _
      _ = Fraction.abs form.matrix.b * (Fraction.abs position.x * Fraction.abs position.y) := by
        rewrite [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
        ring1
      _ ≤ Fraction.abs form.matrix.b := absolute
  have firstTerm := Arithmetic.mul_le_mul_of_nonneg_left_direct (square_le_one first) positive.1.le
  have lastTerm := Arithmetic.mul_le_mul_of_nonneg_left_direct (square_le_one second)
    (form.second_diagonal_pos positive).le
  have middleTerm := Arithmetic.mul_le_mul_of_nonneg_left_direct scalar (by decide : (0 : Rational) ≤ 2)
  rewrite [mul_one] at firstTerm lastTerm
  calc
    form.quadrance position = form.matrix.a * position.x ^ 2 +
        2 * (form.matrix.b * position.x * position.y) + form.matrix.d * position.y ^ 2 := by
      dsimp only [quadrance, pairing]
      rewrite [form.symmetric]
      ring1
    _ ≤ form.matrix.a + 2 * Fraction.abs form.matrix.b + form.matrix.d :=
      Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstTerm middleTerm) lastTerm
    _ = form.quadranceUpperBound := by dsimp only [quadranceUpperBound, trace]; ring1

/-- The complete original coordinate L1 diamond has the same explicit upper metric bound. -/
theorem quadrance_upper_of_l1 (form : Gram Rational) (positive : form.Positive) (position : Point Rational)
    (normalized : Fraction.abs position.x + Fraction.abs position.y = 1) :
    form.quadrance position ≤ form.quadranceUpperBound := by
  have first := Arithmetic.add_le_add_direct (Basic.le_refl (Fraction.abs position.x))
    (Arithmetic.abs_nonneg_direct position.y)
  have second := Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct position.x)
    (Basic.le_refl (Fraction.abs position.y))
  rewrite [add_zero, normalized] at first
  rewrite [zero_add, normalized] at second
  exact form.quadrance_upper_of_coordinates positive position first second

/-- Reciprocal quadrance on the whole original L1 diamond lies between the same positive reciprocal bounds. -/
theorem reciprocal_quadrance_bounds (form : Gram Rational) (positive : form.Positive) (position : Point Rational)
    (normalized : Fraction.abs position.x + Fraction.abs position.y = 1) :
    1 / form.quadranceUpperBound ≤ 1 / form.quadrance position ∧
      1 / form.quadrance position ≤ 1 / form.quadranceLowerBound := by
  have lower := form.quadrance_lower_of_l1 positive position normalized
  have actualPositive := (form.quadranceLowerBound_pos positive).trans_le lower
  constructor
  · exact Field.div_le_div_of_nonneg_left_direct (by decide) actualPositive
      (form.quadrance_upper_of_l1 positive position normalized)
  · exact Field.div_le_div_of_nonneg_left_direct (by decide) (form.quadranceLowerBound_pos positive) lower

/-- The actual nonnegative turning numerator has uniform quotient bounds on the whole original L1 diamond. -/
theorem turningForm_bounds_of_l1 (form : Gram Rational) (positive : form.Positive)
    (position tangent : Point Rational) (normalized : Fraction.abs position.x + Fraction.abs position.y = 1)
    (nonnegative : 0 ≤ Point.Determinant.positionDeterminant position tangent) :
    Point.Determinant.positionDeterminant position tangent / form.quadranceUpperBound ≤
        form.turningForm position tangent ∧
      form.turningForm position tangent ≤
        Point.Determinant.positionDeterminant position tangent / form.quadranceLowerBound := by
  have lower := form.quadrance_lower_of_l1 positive position normalized
  have actualPositive := (form.quadranceLowerBound_pos positive).trans_le lower
  constructor
  · exact Field.div_le_div_of_nonneg_left_direct nonnegative actualPositive
      (form.quadrance_upper_of_l1 positive position normalized)
  · exact Field.div_le_div_of_nonneg_left_direct nonnegative (form.quadranceLowerBound_pos positive) lower

/-- The same original metric-turn pair has a uniform norm lower bound for every position on the L1 diamond. -/
theorem turn_norm_lower_of_l1 (form : Gram Rational) (positive : form.Positive) (base position : Point Rational)
    (normalized : Fraction.abs position.x + Fraction.abs position.y = 1) :
    form.quadrance base * form.quadranceLowerBound ≤ (form.turn base position).norm := by
  rewrite [form.turn_norm]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (form.quadrance_lower_of_l1 positive position normalized)
    (form.quadrance_nonneg positive base)

/-- The original affine quadrance is its endpoint interpolation minus the same segment-direction correction. -/
theorem quadrance_affine_identity (form : Gram Rational) (first last : Point Rational) (time : Rational) :
    form.quadrance (affineCombination (1 - time) first time last) +
        time * (1 - time) * form.quadrance (displacement first last) =
      (1 - time) * form.quadrance first + time * form.quadrance last := by
  dsimp only [quadrance, pairing, affineCombination, displacement]
  ring1

/-- Nonzero original area makes the actual segment direction have strictly positive original metric quadrance. -/
private theorem segmentDirection_quadrance_pos (form : Gram Rational) (positive : form.Positive)
    (first last : Point Rational) (area : positionDeterminant first last ≠ 0) :
    0 < form.quadrance (displacement first last) := by
  apply form.quadrance_pos positive
  intro zero
  have determinant : positionDeterminant first (displacement first last) = positionDeterminant first last := by
    dsimp only [positionDeterminant, displacement]
    ring1
  have collapsed : positionDeterminant first (displacement first last) = 0 := by
    rewrite [zero]
    dsimp only [positionDeterminant]
    ring1
  exact area (determinant.symm.trans collapsed)

/-- Compute the exact metric distance floor of a nonradial affine line from its original two endpoint vectors.

The determinant and direction quadrance use the same original Gram form
and endpoints. Positivity requires nonzero area and a positive form; the
lower-bound law itself holds for every original rational line parameter.
-/
@[expose] def segmentLowerBound (form : Gram Rational) (first last : Point Rational) : Rational :=
  form.determinant * positionDeterminant first last ^ 2 / form.quadrance (displacement first last)

/-- Nonzero original area gives a strictly positive floor in the same actual metric. -/
theorem segmentLowerBound_pos (form : Gram Rational) (positive : form.Positive) (first last : Point Rational)
    (area : positionDeterminant first last ≠ 0) : 0 < form.segmentLowerBound first last :=
  Field.div_pos_direct
    (Arithmetic.mul_pos_direct positive.2 (Arithmetic.exact_rational_sq_pos area))
    (form.segmentDirection_quadrance_pos positive first last area)

/-- The same original oriented line has this positive quadrance floor at every rational parameter. -/
theorem quadrance_affine_lower (form : Gram Rational) (positive : form.Positive) (first last : Point Rational)
    (area : positionDeterminant first last ≠ 0) (time : Rational) :
    form.segmentLowerBound first last ≤ form.quadrance (affineCombination (1 - time) first time last) := by
  let point := affineCombination (1 - time) first time last
  let direction := displacement first last
  have determinant : positionDeterminant point direction = positionDeterminant first last := by
    dsimp only [point, direction, affineCombination, displacement, positionDeterminant]
    ring1
  have identity := form.pairing_determinant point direction
  rewrite [determinant] at identity
  have square := Arithmetic.sq_nonneg_direct (form.pairing point direction)
  have shifted := Arithmetic.add_le_add_direct square
    (Basic.le_refl (form.determinant * positionDeterminant first last ^ 2))
  rewrite [zero_add] at shifted
  have bounded := shifted.trans_eq identity
  exact (Field.div_le_iff_pos (form.segmentDirection_quadrance_pos positive first last area)).mpr bounded

/-- The original positive metric bounds an entire closed segment by the sum of its actual endpoint quadrances. -/
theorem quadrance_affine_upper (form : Gram Rational) (positive : form.Positive) (first last : Point Rational)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    form.quadrance (affineCombination (1 - time) first time last) ≤
      form.quadrance first + form.quadrance last := by
  have weight : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct inside.2
  have correction := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct inside.1 weight)
    (form.quadrance_nonneg positive (displacement first last))
  have drop := Arithmetic.add_le_add_direct
    (Basic.le_refl (form.quadrance (affineCombination (1 - time) first time last))) correction
  rewrite [add_zero, form.quadrance_affine_identity] at drop
  have firstWeight : 1 - time ≤ 1 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have same : 1 - (1 - time) = time := by ring1
    rewrite [same]
    exact inside.1
  have firstTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct firstWeight
    (form.quadrance_nonneg positive first)
  have lastTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2
    (form.quadrance_nonneg positive last)
  rewrite [one_mul] at firstTerm lastTerm
  exact drop.trans (Arithmetic.add_le_add_direct firstTerm lastTerm)

end Purelib.Geometry.Plane.Metric.Gram
