module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Pullback
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite coefficient models on the unchanged original cap

Two retained finite geometric factors model the exact angular and chord
reciprocals of the original rational cap pullback. The coefficient bank is
`(t G_E, G_D + (s-1) G_E)`. The actual geometric map, coverage and derivative
owners remain the originals; only the two scalar coefficient factors are
modelled. Both original factors are computed once before the entries.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {map : RationalMap} {boundaries : Boundaries} {index : Quadrant}

/-- The angular reciprocal parameter uses the same original cap time coordinate. -/
@[expose] def angularParameter : Sparse Rational 2 :=
  let time := Sparse.atom 1
  Sparse.mul (Sparse.constant (1 / 2)) (Sparse.sub (Sparse.constant 1) (Sparse.mul time time))

/-- The chord reciprocal parameter uses the exact original scale and time coordinates. -/
@[expose] def chordParameter : Sparse Rational 2 :=
  let scale := Sparse.atom 0
  let time := Sparse.atom 1
  let radial := Sparse.add (Sparse.sub (Sparse.constant 1) (Sparse.mul (Sparse.constant 2) scale))
    (Sparse.mul (Sparse.constant 2) (Sparse.mul scale scale))
  Sparse.mul (Sparse.constant (1 / 2)) (Sparse.sub (Sparse.constant 1) (Sparse.mul radial (Sparse.mul time time)))

/-- Read the actual angular parameter polynomial at the same original source point. -/
theorem angularParameter_eval (point : Point Rational) :
    angularParameter.eval (Point.environment point) = (1 - point.y ^ 2) / 2 := by
  dsimp only [angularParameter]
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_sub, Sparse.eval_constant,
    Sparse.eval_mul, Sparse.eval_atom, Point.environment_one]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual chord parameter polynomial is half the complement of the original reduced denominator. -/
theorem chordParameter_eval (point : Point Rational) :
    chordParameter.eval (Point.environment point) =
      (1 - (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) / 2 := by
  dsimp only [chordParameter]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_sub,
    Sparse.eval_add, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The true angular reciprocal denominator is twice the original model complement. -/
theorem angular_complement (point : Point Rational) :
    1 - angularParameter.eval (Point.environment point) = (point.y ^ 2 + 1) / 2 := by
  rewrite [angularParameter_eval]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  calc
    _ = (2 * (2 : Rational)⁻¹) - (1 - point.y ^ 2) * (2 : Rational)⁻¹ := by rewrite [half]; rfl
    _ = _ := by ring1

/-- The original reduced chord denominator is twice the same actual model complement. -/
theorem chord_complement (point : Point Rational) :
    1 - chordParameter.eval (Point.environment point) =
      (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) / 2 := by
  rewrite [chordParameter_eval]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  calc
    _ = (2 * (2 : Rational)⁻¹) -
        (1 - (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) * (2 : Rational)⁻¹ := by rewrite [half]; rfl
    _ = _ := by ring1

/-- A scalar unit-interval reading has its half-complement in the original dyadic interval. -/
private theorem half_complement_bounds (value : Rational) (lower : 0 ≤ value) (upper : value ≤ 1) :
    0 ≤ (1 - value) / 2 ∧ (1 - value) / 2 ≤ 1 / 2 := by
  constructor
  · exact Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct upper) (by decide)
  · apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct lower) 1
    calc
      _ = -value + 1 := by ring1
      _ ≤ -(0 : Rational) + 1 := translated
      _ = (1 / 2 : Rational) * 2 := by decide

/-- Squaring an actual original unit-interval coordinate preserves its same interval bounds. -/
private theorem unit_square (value : Rational) (lower : 0 ≤ value) (upper : value ≤ 1) :
    0 ≤ value ^ 2 ∧ value ^ 2 ≤ 1 := by
  constructor
  · exact Arithmetic.sq_nonneg_direct value
  · have bound := Arithmetic.pow_le_pow_direct lower upper 2
    rewrite [one_pow] at bound
    exact bound

/-- The angular parameter has its genuine nonnegative half bound on every original unit-time point. -/
theorem angular_bounds (point : Point Rational) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    0 ≤ angularParameter.eval (Point.environment point) ∧
      angularParameter.eval (Point.environment point) ≤ 1 / 2 := by
  rewrite [angularParameter_eval]
  have square := unit_square point.y timeLower timeUpper
  exact half_complement_bounds _ square.1 square.2

/-- The original chord radial factor is nonnegative throughout the rational scale line. -/
private theorem radial_nonnegative (scale : Rational) : 0 ≤ 1 - 2 * scale + 2 * scale ^ 2 := by
  have positive := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (1 - scale))
    (Arithmetic.sq_nonneg_direct scale)
  calc
    0 = (0 : Rational) + 0 := by ring1
    _ ≤ (1 - scale) ^ 2 + scale ^ 2 := positive
    _ = _ := by ring1

/-- The same original chord radial factor is at most one on the actual unit-scale interval. -/
private theorem radial_upper (scale : Rational) (lower : 0 ≤ scale) (upper : scale ≤ 1) :
    1 - 2 * scale + 2 * scale ^ 2 ≤ 1 := by
  have positive := Arithmetic.mul_nonneg_direct lower (Arithmetic.sub_nonneg_direct upper)
  have translated := Arithmetic.add_le_add_right_direct
    (Arithmetic.neg_le_neg_direct (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) positive)) 1
  calc
    _ = -(2 * (scale * (1 - scale))) + 1 := by ring1
    _ ≤ -(0 : Rational) + 1 := translated
    _ = 1 := by ring1

/-- Both actual original cap coordinates bound the genuine chord parameter between zero and one half. -/
theorem chord_bounds (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    0 ≤ chordParameter.eval (Point.environment point) ∧
      chordParameter.eval (Point.environment point) ≤ 1 / 2 := by
  have square := unit_square point.y timeLower timeUpper
  have lower := Arithmetic.mul_nonneg_direct (radial_nonnegative point.x) square.1
  have upper := Arithmetic.mul_le_mul_direct (radial_upper point.x scaleLower scaleUpper) square.2
    square.1 (by decide : (0 : Rational) ≤ 1)
  have product : (1 : Rational) * 1 = 1 := by decide
  rewrite [product] at upper
  rewrite [chordParameter_eval]
  exact half_complement_bounds _ lower upper

/-- Compute both original finite reciprocal factors once and retain them in the actual coefficient entries. -/
@[expose] def coefficients (depth : Nat) : VectorData (Sparse Rational 2) 2 :=
  let angular := Sparse.Geometric.sum angularParameter depth
  let chord := Sparse.Geometric.sum chordParameter depth
  let first := Sparse.mul (Sparse.atom 1) chord
  let second := Sparse.add angular (Sparse.mul (Sparse.sub (Sparse.atom 0) (Sparse.constant 1)) chord)
  vectorOfFn (fun component => if component = 0 then first else second)

/-- The actual scale model retains the same original chord factor and time coordinate. -/
theorem coefficients_first (depth : Nat) : coefficients depth 0 =
    Sparse.mul (Sparse.atom 1) (Sparse.Geometric.sum chordParameter depth) := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual time model consumes both original finite factors without replacing the cap map. -/
theorem coefficients_second (depth : Nat) : coefficients depth 1 =
    Sparse.add (Sparse.Geometric.sum angularParameter depth)
      (Sparse.mul (Sparse.sub (Sparse.atom 0) (Sparse.constant 1)) (Sparse.Geometric.sum chordParameter depth)) := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- The retained scale model reads time times the same actual original chord factor. -/
theorem coefficients_eval_first (depth : Nat) (point : Point Rational) :
    (coefficients depth 0).eval (Point.environment point) =
      point.y * (Sparse.Geometric.sum chordParameter depth).eval (Point.environment point) := by
  rewrite [coefficients_first, Sparse.eval_mul, Sparse.eval_atom, Point.environment_one]
  rfl

/-- The retained time model reads the sum of its two original exact reciprocal-model occurrences. -/
theorem coefficients_eval_second (depth : Nat) (point : Point Rational) :
    (coefficients depth 1).eval (Point.environment point) =
      (Sparse.Geometric.sum angularParameter depth).eval (Point.environment point) +
        (point.x - 1) * (Sparse.Geometric.sum chordParameter depth).eval (Point.environment point) := by
  rewrite [coefficients_second, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_sub,
    Sparse.eval_atom, Point.environment_zero, Sparse.eval_constant]
  rfl

/-- The actual shared chord parameter is exactly the original triangle ratio at terminal arc time. -/
theorem chord_parameter (scale : Rational) :
    chordParameter.eval (Point.environment (⟨scale, 1⟩ : Point Rational)) = scale - scale ^ 2 := by
  rewrite [chordParameter_eval]
  change (1 - (1 - 2 * scale + 2 * scale ^ 2) * (1 : Rational) ^ 2) / 2 = _
  have two : (2 : Rational) ≠ 0 := by decide
  apply Fraction.Field.mul_right_cancel_of_ne two
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ two]
  ring1

/-- Both original parameter readings agree on the actual collapsed scale-zero side. -/
theorem parameter_zero (time : Rational) :
    chordParameter.eval (Point.environment (⟨0, time⟩ : Point Rational)) =
      angularParameter.eval (Point.environment (⟨0, time⟩ : Point Rational)) := by
  rewrite [chordParameter_eval, angularParameter_eval]
  change (1 - (1 - 2 * (0 : Rational) + 2 * (0 : Rational) ^ 2) * time ^ 2) / 2 = (1 - time ^ 2) / 2
  congr 1
  ring1

/-- Both original reciprocal factors agree on the actual outer scale-one side. -/
theorem parameter_one (time : Rational) :
    chordParameter.eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      angularParameter.eval (Point.environment (⟨1, time⟩ : Point Rational)) := by
  rewrite [chordParameter_eval, angularParameter_eval]
  change (1 - (1 - 2 * (1 : Rational) + 2 * (1 : Rational) ^ 2) * time ^ 2) / 2 = (1 - time ^ 2) / 2
  congr 1
  ring1

/-- The same original finite bank has exactly zero time coefficient along the collapsed scale-zero side. -/
theorem time_zero (depth : Nat) (time : Rational) :
    (coefficients depth 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  have factors := Sparse.Geometric.sum_eval_congr chordParameter angularParameter _ _ (parameter_zero time) depth
  rewrite [coefficients_eval_second, factors]
  change _ + ((0 : Rational) - 1) * _ = 0
  ring1

/-- The actual outer time coefficient is exactly the original angular finite reciprocal model. -/
theorem time_outer (depth : Nat) (time : Rational) :
    (coefficients depth 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      (Sparse.Geometric.sum angularParameter depth).eval (Point.environment (⟨1, time⟩ : Point Rational)) := by
  rewrite [coefficients_eval_second]
  change _ + ((1 : Rational) - 1) * _ = _
  ring1

/-- The same original finite bank has zero scale coefficient along the actual initial-time side. -/
theorem scale_initial (depth : Nat) (scale : Rational) :
    (coefficients depth 0).eval (Point.environment (⟨scale, 0⟩ : Point Rational)) = 0 := by
  rewrite [coefficients_eval_first]
  exact Fraction.Field.zero_mul_direct _

section ErrorBounds

open Purelib.RationalFunctions.Curve.Canonical

/-- A true complement identity gives the exact remainder of the same retained finite reciprocal model. -/
private theorem reciprocal_remainder (parameter : Sparse Rational 2) (depth : Nat) (point : Point Rational)
    (value : Rational) (complement : (1 - parameter.eval (Point.environment point)) * value = 1) :
    value - (Sparse.Geometric.sum parameter depth).eval (Point.environment point) =
      (parameter.eval (Point.environment point)) ^ (depth + 1) * value := by
  have actual := Sparse.Geometric.remainder parameter (Point.environment point) depth
  have difference (value power : Rational) : value - (1 - power) * value = power * value := by ring1
  have product (parameter model value : Rational) : ((1 - parameter) * model) * value =
      model * ((1 - parameter) * value) := by ring1
  calc
    _ = value - ((1 - parameter.eval (Point.environment point)) *
        (Sparse.Geometric.sum parameter depth).eval (Point.environment point)) * value := by
      rewrite [product, complement]
      ring1
    _ = _ := by rewrite [actual]; exact difference _ _

/-- The original dyadic parameter bound pays its genuine reciprocal-model squared error at every finite depth. -/
private theorem reciprocal_error (parameter : Sparse Rational 2) (depth : Nat) (point : Point Rational)
    (value : Rational) (bounds : 0 ≤ parameter.eval (Point.environment point) ∧
      parameter.eval (Point.environment point) ≤ 1 / 2)
    (complement : (1 - parameter.eval (Point.environment point)) * value = 1)
    (valueSquare : value ^ 2 ≤ 4) :
    (value - (Sparse.Geometric.sum parameter depth).eval (Point.environment point)) ^ 2 ≤
      quarterRadius 4 depth := by
  have power := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 (depth + 1)
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.pow_nonneg_direct bounds.1 (depth + 1)) power 2
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct squared (Arithmetic.sq_nonneg_direct value)
  have second := Arithmetic.mul_le_mul_of_nonneg_left_direct valueSquare
    (Arithmetic.sq_nonneg_direct ((1 / 2 : Rational) ^ (depth + 1)))
  have expand (first second : Rational) : (first * second) ^ 2 = first ^ 2 * second ^ 2 := by ring1
  have powerSquare (exponent : Nat) : ((1 / 2 : Rational) ^ exponent) ^ 2 = (1 / 4 : Rational) ^ exponent := by
    rewrite [← pow_mul, Nat.mul_comm exponent 2, pow_mul]
    rfl
  rewrite [reciprocal_remainder parameter depth point value complement]
  calc
    _ = ((parameter.eval (Point.environment point)) ^ (depth + 1)) ^ 2 * value ^ 2 := expand _ _
    _ ≤ ((1 / 2 : Rational) ^ (depth + 1)) ^ 2 * value ^ 2 := first
    _ ≤ ((1 / 2 : Rational) ^ (depth + 1)) ^ 2 * 4 := second
    _ = quarterRadius 4 (depth + 1) := by
      rewrite [powerSquare, quarterRadius_eq_mul_pow]
      have commute (value : Rational) : value * 4 = 4 * value := by ring1
      exact commute _
    _ ≤ _ := quarterRadius_antitone (by decide : (0 : Rational) ≤ 4) (Nat.le_succ depth)

/-- The actual reduced denominator complement retains its own nonzero reciprocal factor. -/
private theorem factor_complement (parameter denominator : Rational)
    (original : 1 - parameter = denominator / 2) (nonzero : denominator ≠ 0) :
    (1 - parameter) * (2 / denominator) = 1 := by
  rewrite [original, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have product (value : Rational) : (value * (2 : Rational)⁻¹) * (2 * value⁻¹) =
      (value * value⁻¹) * (2 * (2 : Rational)⁻¹) := by ring1
  rewrite [product, Fraction.Field.mul_inv_cancel _ nonzero]
  decide

/-- The same exact lower denominator bound derives strict positivity by direct scalar translation. -/
private theorem positive_of_one_le (denominator : Rational) (lower : 1 ≤ denominator) : 0 < denominator := by
  have positive := Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sub_nonneg_direct lower)
    (by decide : (0 : Rational) < 1)
  exact positive.trans_eq (by ring1)

/-- Every genuine positive reduced denominator above one bounds its reciprocal factor by two. -/
private theorem factor_square (denominator : Rational) (lower : 1 ≤ denominator) :
    (2 / denominator) ^ 2 ≤ 4 := by
  have positive := positive_of_one_le denominator lower
  have nonnegative : (0 : Rational) ≤ 2 / denominator :=
    Fraction.Order.Field.div_nonneg_direct (by decide) positive.le
  have upper := Fraction.Order.Field.div_le_div_of_nonneg_left_direct
    (by decide : (0 : Rational) ≤ 2) (by decide : (0 : Rational) < 1) lower
  have bound : 2 / denominator ≤ (2 : Rational) := upper.trans_eq (by decide : (2 : Rational) / 1 = 2)
  exact Arithmetic.pow_le_pow_direct nonnegative bound 2

/-- The same original angular model pays its actual reciprocal error on the whole original unit-time interval. -/
private theorem angular_error (stage : Nat) (point : Point Rational) (lower : 0 ≤ point.y) (upper : point.y ≤ 1) :
    (2 / (point.y ^ 2 + 1) -
      (Sparse.Geometric.sum angularParameter (2 * stage)).eval (Point.environment point)) ^ 2 ≤
      quarterRadius 4 stage := by
  have denominatorLower : (1 : Rational) ≤ point.y ^ 2 + 1 := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct point.y) 1
    calc
      _ = 0 + (1 : Rational) := by ring1
      _ ≤ point.y ^ 2 + 1 := translated
  have first := reciprocal_error angularParameter (2 * stage) point _ (angular_bounds point lower upper)
    (factor_complement _ _ (angular_complement point) (Circle.denominator_real_nonzero point.y))
    (factor_square _ denominatorLower)
  have order : stage ≤ 2 * stage := by omega0
  exact first.trans (quarterRadius_antitone (by decide : (0 : Rational) ≤ 4) order)

/-- The same original chord model pays its actual reciprocal error on the whole original unit box. -/
private theorem chord_error (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (2 / (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) -
      (Sparse.Geometric.sum chordParameter (2 * stage)).eval (Point.environment point)) ^ 2 ≤
      quarterRadius 4 stage := by
  have positive := Arithmetic.mul_nonneg_direct (radial_nonnegative point.x) (Arithmetic.sq_nonneg_direct point.y)
  have denominatorLower : (1 : Rational) ≤ 1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2 := by
    have translated := Arithmetic.add_le_add_right_direct positive 1
    calc
      _ = 0 + (1 : Rational) := by ring1
      _ ≤ (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2 + 1 := translated
      _ = _ := by ring1
  have nonzero := (positive_of_one_le _ denominatorLower).ne'
  have first := reciprocal_error chordParameter (2 * stage) point _
    (chord_bounds point scaleLower scaleUpper timeLower timeUpper)
    (factor_complement _ _ (chord_complement point) nonzero) (factor_square _ denominatorLower)
  have order : stage ≤ 2 * stage := by omega0
  exact first.trans (quarterRadius_antitone (by decide : (0 : Rational) ≤ 4) order)

/-- Genuine cap scale coefficients have a whole-box stage error against their same retained polynomial models.

The original rational map and supplied first-partial bank identify the
exact chord reciprocal. Its actual parameter and unit-time factor pay
scale four at every doubled model depth, including collapsed boundaries.
-/
theorem scale_error_quarter (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    ((Primitive.Pullback.coefficients expressions 0).eval (Point.environment point) -
      (coefficients (2 * stage) 0).eval (Point.environment point)) ^ 2 ≤
        quarterRadius 4 stage := by
  rewrite [Pullback.scale_kernel prepared same expressions, coefficients_eval_first]
  have timeSquare := Arithmetic.pow_le_pow_direct timeLower timeUpper 2
  rewrite [one_pow] at timeSquare
  have paid := chord_error stage point scaleLower scaleUpper timeLower timeUpper
  have scaled := Arithmetic.mul_le_mul_direct timeSquare paid
    (Arithmetic.sq_nonneg_direct _) (by decide : (0 : Rational) ≤ 1)
  have identity (time actual model : Rational) : (2 * time / actual - time * model) ^ 2 =
      time ^ 2 * (2 / actual - model) ^ 2 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [identity]
  exact scaled.trans_eq (Fraction.Field.one_mul _)

/-- Genuine cap time coefficients have a whole-box stage error against their same retained polynomial models.

The two original reciprocal factors share their actual stored coefficient
entries. Their separate scale-four residuals and the genuine unit-box
complement weight derive scale sixteen; no Jacobian norm estimate or
boundary-source equality is an input.
-/
theorem time_error_quarter (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    ((Primitive.Pullback.coefficients expressions 1).eval (Point.environment point) -
      (coefficients (2 * stage) 1).eval (Point.environment point)) ^ 2 ≤
        quarterRadius 16 stage := by
  rewrite [Pullback.time_kernel_sum prepared same expressions, coefficients_eval_second]
  have first := angular_error stage point timeLower timeUpper
  have second := chord_error stage point scaleLower scaleUpper timeLower timeUpper
  have complementLower := Arithmetic.sub_nonneg_direct scaleUpper
  have complementUpper : 1 - point.x ≤ (1 : Rational) := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct scaleLower) 1
    calc
      _ = -point.x + 1 := by ring1
      _ ≤ -(0 : Rational) + 1 := translated
      _ = _ := by ring1
  have weight := Arithmetic.pow_le_pow_direct complementLower complementUpper 2
  rewrite [one_pow] at weight
  have sign (value : Rational) : (1 - value) ^ 2 = (value - 1) ^ 2 := by ring1
  rewrite [sign] at weight
  have paid := Arithmetic.mul_le_mul_direct weight second
    (Arithmetic.sq_nonneg_direct _) (by decide : (0 : Rational) ≤ 1)
  rewrite [Fraction.Field.one_mul] at paid
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first paid)
    (by decide : (0 : Rational) ≤ 2)
  have separate (first second third fourth weight : Rational) :
      (first + weight * second - (third + weight * fourth)) ^ 2 =
        ((first - third) + weight * (second - fourth)) ^ 2 := by ring1
  have product (weight value : Rational) : (weight * value) ^ 2 = weight ^ 2 * value ^ 2 := by ring1
  rewrite [separate]
  calc
    _ ≤ 2 * ((2 / (point.y ^ 2 + 1) -
        (Sparse.Geometric.sum angularParameter (2 * stage)).eval (Point.environment point)) ^ 2 +
      ((point.x - 1) * (2 / (1 + (1 - 2 * point.x + 2 * point.x ^ 2) * point.y ^ 2) -
        (Sparse.Geometric.sum chordParameter (2 * stage)).eval (Point.environment point))) ^ 2) :=
      Bounds.Square.add_sq_le_two _ _
    _ = _ := by rewrite [product]; rfl
    _ ≤ 2 * (quarterRadius 4 stage + quarterRadius 4 stage) := bound
    _ = _ := by
      simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
      have distribute (value : Rational) : 2 * (4 * value + 4 * value) = 16 * value := by ring1
      exact distribute _

end ErrorBounds

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
