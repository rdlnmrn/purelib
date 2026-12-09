module

public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Natural.Inverse
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.Ring
import Purelib.Algebra.Semiring.Normalization
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Geometry.Rational.Box.Square.Centered
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Data.Rat.Fraction.Order

public section

/-!
# Finite polynomial refinement of reciprocal positive powers

Reciprocal-power refinement uses finite polynomial operations only. A cached
residual `e = 1 - P q^m` is updated alongside `q`; it is not recomputed from
scratch. The original square update remains the degree-two specialization.
A small residual contracts by an explicit rational factor at every
finite step.  No infinite series or completed square root is used.

The semantic cache interface also accepts generated polynomial data checked
by the same exact equations and bounds.  Residual control alone does not
identify a sheet; that identification must retain the initial root owner.
-/

namespace Purelib.Riemann.Normalization.InverseRootPolynomial

section
open Purelib.Data
/-- The rational scalar type for inverse-root coordinates and bounds. -/
abbrev Coordinate := Rat.Fraction.Rational
/-- The executable Gaussian rational type for inverse-root evaluations. -/
abbrev Gaussian := Gaussian.Basic.Canonical
end

open Purelib.Polynomial in
/-- The dense Gaussian polynomial type used by the inverse-root cache. -/
abbrev Polynomial := Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial
open Purelib.Geometry in
/-- The rational coordinate box on which the inverse-root cache is certified. -/
abbrev Box := Rational.Box

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Polynomial.Dense.Basic.DensePolynomial

section
open Purelib.Data
/-- The Gaussian rational scalar one half. -/
@[expose] def half : Gaussian.Basic.Canonical := ⟨1 / 2, 0⟩

/-- Apply the Newton–Schulz value update using the retained square residual. -/
@[expose] def correction (value residual : Gaussian.Basic.Canonical) : Gaussian.Basic.Canonical := value * (1 + half *
  residual)

/-- Compute the polynomial residual update e squared times (3 plus e), divided by four. -/
@[expose] def residualStep (residual : Gaussian.Basic.Canonical) : Gaussian.Basic.Canonical := residual ^ 2 * (3 +
  residual) * half ^ 2

end

section
open Purelib.Riemann
open Purelib.Data
/-- The Newton–Schulz value correction has the displayed exact polynomial residual update.

The retained input residual equals one minus the parameter times the value squared. -/
theorem correction_residual (parameter value residual : Gaussian.Basic.Canonical)
    (residual_eq : residual = 1 - parameter * value ^ 2) :
    1 - parameter * correction value residual ^ 2 =
      residualStep residual := by
  have twice : (2 : Gaussian.Basic.Canonical) * half = 1 := by decide
  have squared : (4 : Gaussian.Basic.Canonical) * half ^ 2 = 1 := by decide
  calc
    _ = residualStep residual + residual * (1 - 2 * half) +
        residual ^ 2 * (2 * half - 4 * half ^ 2) := by
      rw [residual_eq]
      unfold correction residualStep
      ring1
    _ = residualStep residual := by rw [twice, squared]; ring1

/-- A square residual of quadrance at most one sixteenth contracts by a factor of at least four.

The estimate applies to the exact finite polynomial residual update. -/
theorem residualStep_contracts {residual : Gaussian.Basic.Canonical}
    (small : normSq residual <= 1 / 16) :
    normSq (residualStep residual) <=
      normSq residual / 4 := by
  have residualNonnegative := normSq_nonneg residual
  have residualLeOne : normSq residual <= 1 := small.trans (by decide)
  have factorBound : normSq ((3 : Gaussian.Basic.Canonical) + residual) <= 20 := by
    calc
      _ <= 2 * (normSq (3 : Gaussian.Basic.Canonical) + normSq
        residual) := by
        simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
          Gaussian.Norm.Bounds.normSq_add_le_two _ _
      _ <= 2 * (9 + 1) := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add (le_of_eq (by decide)) residualLeOne) (by decide)
      _ = 20 := by decide
  have scaledSmall : normSq residual * 16 <= 1 :=
    (Field.le_div_iff_pos (by decide : (0 : Rat.Fraction.Rational) < 16)).1 small
  have numeratorBound : normSq residual ^ 2 * 20 <= normSq residual *
    4 := by
    calc
      _ <= normSq residual ^ 2 * 64 :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
        (show (20 : Rat.Fraction.Rational) <= 64 by decide +kernel) (Arithmetic.sq_nonneg_direct _)
      _ = (normSq residual * 16) * (normSq residual * 4) := by ring1
      _ <= 1 * (normSq residual * 4) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
        scaledSmall (Arithmetic.mul_nonneg_direct residualNonnegative (by decide))
      _ = normSq residual * 4 := Rat.Fraction.Field.one_mul _
  calc
    normSq (residualStep residual) =
      normSq residual ^ 2 * normSq (3 + residual) * (1 / 16) := by
      unfold residualStep
      rw [pow_two residual, pow_two half,
        normSq_mul, normSq_mul,
        normSq_mul, normSq_mul]
      have halfNorm : normSq half = (1 / 4 : Rat.Fraction.Rational) := by decide
      rw [halfNorm]
      rw [show (1 / 4 : Rat.Fraction.Rational) * (1 / 4) = 1 / 16 by decide]
      ring1
    _ <= normSq residual ^ 2 * 20 * (1 / 16) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct factorBound
          (Arithmetic.sq_nonneg_direct _)) (by decide)
    _ <= (normSq residual * 4) * (1 / 16) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorBound (by decide)
    _ = normSq residual * (4 * (1 / 16)) := by ring1
    _ = normSq residual * (1 / 4) := by rw [show (4 : Rat.Fraction.Rational) * (1 / 16) = 1 / 4
      by decide]
    _ = normSq residual / 4 := by
      rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.one_mul]
      exact Eq.refl _

end

namespace Power

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial

/-- The affine residual factor for one retained reciprocal-degree scalar. -/
def factor (inverse : Gaussian) : Polynomial :=
  constant 1 + Monomial.Coordinate.coordinatePolynomial.scale inverse

/-- The original affine residual factor evaluates with the supplied inverse scalar. -/
theorem factor_eval (inverse point : Gaussian) :
    (factor inverse).eval point = 1 + inverse * point := by
  rw [factor, eval_add, eval_constant, eval_scale,
    Monomial.Coordinate.coordinatePolynomial_eval]

/-- The affine residual factor's derivative is its supplied inverse scalar. -/
theorem factor_derivative (inverse point : Gaussian) :
    (Dense.Derivative.derivative (factor inverse)).eval point = inverse := by
  have coordinateDerivative :
      (Dense.Derivative.derivative Monomial.Coordinate.coordinatePolynomial).eval point = 1 := by
    rw [Dense.Derivative.eval_derivative]
    change (0 * point + 0) * point + (0 * point + 1) = (1 : Gaussian)
    ring1
  rw [factor, Dense.Derivative.eval_derivative_add, Dense.Power.eval_derivative_constant,
    Dense.Derivative.eval_derivative_scale, coordinateDerivative]
  ring1

/-- Apply one reciprocal-power correction with the supplied retained inverse degree. -/
def correction (inverse value residual : Gaussian) : Gaussian := value * (1 + inverse * residual)

/-- Read the finite reciprocal-power residual after the same correction. -/
def residualStep (power : Nat) (inverse residual : Gaussian) : Gaussian :=
  1 - (1 - residual) * (1 + inverse * residual) ^ power

/-- The correction and residual step preserve the original reciprocal-power equation. -/
theorem correction_residual (power : Nat) (inverse parameter value residual : Gaussian)
    (residual_eq : residual = 1 - parameter * value ^ power) :
    1 - parameter * (correction inverse value residual) ^ power = residualStep power inverse residual := by
  have cancel (product : Gaussian) : product = 1 - (1 - product) := by ring1
  have balance : parameter * value ^ power = 1 - residual :=
    (cancel (parameter * value ^ power)).trans (congrArg (fun current : Gaussian => 1 - current) residual_eq.symm)
  unfold correction residualStep
  rw [Algebra.Semiring.Normalization.product_pow]
  calc
    _ = 1 - (parameter * value ^ power) * (1 + inverse * residual) ^ power :=
      congrArg (fun current : Gaussian => 1 - current)
        (Data.Gaussian.Basic.Canonical.mul_assoc parameter (value ^ power) ((1 + inverse * residual) ^ power)).symm
    _ = _ := congrArg (fun current : Gaussian => 1 - current * (1 + inverse * residual) ^ power) balance

/-- The retained finite polynomial for the reciprocal-power residual update. -/
def residualPolynomial (power : Nat) (inverse : Gaussian) : Polynomial :=
  constant 1 - (constant 1 - Monomial.Coordinate.coordinatePolynomial) *
    Dense.Power.power (factor inverse) power

/-- The finite residual table reads exactly the same scalar update. -/
theorem residualPolynomial_eval (power : Nat) (inverse residual : Gaussian) :
    (residualPolynomial power inverse).eval residual = residualStep power inverse residual := by
  rw [residualPolynomial, eval_sub, eval_mul, eval_sub, eval_constant,
    Monomial.Coordinate.coordinatePolynomial_eval, Dense.Power.eval_power, factor_eval]
  rfl

/-- The residual polynomial vanishes at zero for every supplied finite power. -/
theorem residualPolynomial_zero (power : Nat) (inverse : Gaussian) :
    (residualPolynomial power inverse).eval 0 = 0 := by
  rw [residualPolynomial_eval, residualStep, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero,
    Gaussian.Basic.sub_zero, one_pow, Gaussian.Basic.one_mul, Gaussian.Basic.sub_self]

/-- The residual polynomial has no linear term when the actual inverse degree is paid. -/
theorem residualPolynomial_derivative_zero (power : Nat) (inverse : Gaussian)
    (inverse_eq : (power : Gaussian) * inverse = 1) :
    (Dense.Gaussian.GCD.derivative (residualPolynomial power inverse)).eval 0 = 0 := by
  have factorZero : (factor inverse).eval 0 = 1 :=
    (factor_eval inverse 0).trans (by ring1)
  have powerDerivative := Dense.Power.eval_derivative_power_mul (factor inverse) power (0 : Gaussian)
  rw [factorZero, factor_derivative, Gaussian.Basic.mul_one, one_pow, Gaussian.Basic.mul_one] at powerDerivative
  have coordinateDerivative :
      (Dense.Derivative.derivative Monomial.Coordinate.coordinatePolynomial).eval 0 = 1 := by
    rw [Dense.Derivative.eval_derivative]
    change (0 * 0 + 0) * 0 + (0 * 0 + 1) = (1 : Gaussian)
    ring1
  change (Dense.Derivative.derivative (residualPolynomial power inverse)).eval 0 = 0
  rw [residualPolynomial, Dense.Derivative.eval_derivative_sub, Dense.Power.eval_derivative_constant,
    Dense.Derivative.eval_derivative_mul, Dense.Derivative.eval_derivative_sub,
    Dense.Power.eval_derivative_constant, coordinateDerivative, Dense.Power.eval_power, factorZero, one_pow,
    eval_sub, eval_constant, Monomial.Coordinate.coordinatePolynomial_eval,
    powerDerivative, inverse_eq]
  ring1

/-- The original centered unit square used by the finite residual Taylor table. -/
def residualBox : Box :=
  Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox 0 1 (by decide)

/-- Unit quadrance places the actual residual in the original centered Taylor square. -/
theorem residualBox_contains {residual : Gaussian} (small : normSq residual ≤ 1) :
    residualBox.Contains residual := by
  apply Geometry.Rational.Box.Square.Centered.centeredBox_contains_of_normSq_sub_le (by decide)
  simpa only [Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_eq_canonical, one_pow] using small

/-- A supplied cached Taylor coefficient bounds the same reciprocal-power residual quadratically.

The actual finite polynomial and coefficient are values with their original
readbacks. Both its zero value and zero derivative are scalar transports;
the original Taylor theorem performs no new approximation construction.
-/
theorem residualStep_quadratic (power : Nat) (inverse : Gaussian)
    (inverse_eq : (power : Gaussian) * inverse = 1)
    (polynomial : Polynomial) (polynomial_eq : polynomial = residualPolynomial power inverse)
    (coefficient : Coordinate)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound polynomial residualBox)
    {residual : Gaussian} (small : normSq residual ≤ 1) :
    normSq (residualStep power inverse residual) ≤ coefficient * normSq residual ^ 2 := by
  have atZero : polynomial.eval 0 = 0 :=
    (congrArg (fun current : Polynomial => current.eval 0) polynomial_eq).trans
      (residualPolynomial_zero power inverse)
  have derivativeZero : (Dense.Gaussian.GCD.derivative polynomial).eval 0 = 0 :=
    (congrArg (fun current : Polynomial => (Dense.Gaussian.GCD.derivative current).eval 0) polynomial_eq).trans
      (residualPolynomial_derivative_zero power inverse inverse_eq)
  have estimate := Box.Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
    polynomial (residualBox_contains small) (residualBox_contains (by rw [normSq_zero]; decide))
  rw [atZero, derivativeZero, Gaussian.Basic.zero_mul, Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at estimate
  have scalar : normSq (polynomial.eval residual) ≤
      Box.Taylor.denseTaylorRemainderBound polynomial residualBox * normSq residual ^ 2 := by
    simpa only [Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_eq_canonical] using estimate
  have reading : polynomial.eval residual = residualStep power inverse residual :=
    (congrArg (fun current : Polynomial => current.eval residual) polynomial_eq).trans
      (residualPolynomial_eval power inverse residual)
  exact ((congrArg normSq reading).symm.trans_le scalar).trans_eq
    (congrArg (fun current : Coordinate => current * normSq residual ^ 2) coefficient_eq).symm

/-- The paid finite Taylor coefficient contracts the same residual by one quarter. -/
theorem residualStep_contracts (power : Nat) (inverse : Gaussian)
    (inverse_eq : (power : Gaussian) * inverse = 1)
    (polynomial : Polynomial) (polynomial_eq : polynomial = residualPolynomial power inverse)
    (coefficient : Coordinate)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound polynomial residualBox)
    {residual : Gaussian} (unit : normSq residual ≤ 1)
    (paid : normSq residual ≤ 1 / (4 * coefficient)) :
    normSq (residualStep power inverse residual) ≤ normSq residual / 4 := by
  have coefficientPositive : 0 < coefficient := coefficient_eq.symm ▸
    Box.Taylor.denseTaylorRemainderBound_pos polynomial residualBox
  have denominatorPositive : 0 < 4 * coefficient :=
    Order.Arithmetic.mul_pos_direct (by decide) coefficientPositive
  have cleared := (Fraction.Order.Field.le_div_iff_pos denominatorPositive).mp paid
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct cleared (normSq_nonneg residual)
  apply (residualStep_quadratic power inverse inverse_eq polynomial polynomial_eq coefficient coefficient_eq unit).trans
  apply (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Coordinate) < 4)).mpr
  exact (show (coefficient * normSq residual ^ 2) * 4 =
    normSq residual * (normSq residual * (4 * coefficient)) by ring1).trans_le
      (scaled.trans_eq (by ring1))

end Power

namespace Power

open Purelib.Data.Rat
open Purelib.Polynomial

/-- The original square-root power as a positive degree. -/
abbrev squareDegree : Data.Nat.Positive.RootDegree := ⟨2, by decide⟩

/-- Retain the original half scalar at degree two and the owned reciprocal at every other positive degree. -/
def inverse (degree : Data.Nat.Positive.RootDegree) : Gaussian :=
  if degree.value = 2 then half else Data.Gaussian.Natural.Inverse.inverseDegree degree

/-- The degree-two reciprocal reads the same original Gaussian half. -/
theorem inverse_square (degree : Data.Nat.Positive.RootDegree) (square : degree.value = 2) :
    inverse degree = half := by
  unfold inverse
  rw [ite_eq_left square]

/-- The supplied positive degree times its retained reciprocal is one. -/
theorem inverse_balance (degree : Data.Nat.Positive.RootDegree) :
    (degree.value : Gaussian) * inverse degree = 1 := by
  unfold inverse
  split
  · rename_i square
    rw [square]
    decide
  · have original := Data.Gaussian.Natural.Inverse.repeatedCoefficient_inverseDegree degree
    rw [Data.Gaussian.Natural.repeatedCoefficient_eq] at original
    have cast : Data.Gaussian.Natural.naturalGaussian degree.value = (degree.value : Gaussian) := by
      apply Data.Gaussian.Basic.ext
      · exact (Data.Gaussian.Cast.natCast_re degree.value).symm
      · exact (Data.Gaussian.Cast.natCast_im degree.value).symm
    exact (congrArg (fun current : Gaussian => current *
      Data.Gaussian.Natural.Inverse.inverseDegree degree) cast).symm.trans original

/-- The retained residual Taylor coefficient for the actual supplied reciprocal-degree scalar. -/
def coefficient (power : Nat) (inverse : Gaussian) : Coordinate :=
  Box.Taylor.denseTaylorRemainderBound (residualPolynomial power inverse) residualBox

/-- Every retained residual Taylor coefficient is positive. -/
theorem coefficient_positive (power : Nat) (inverse : Gaussian) : 0 < coefficient power inverse :=
  Box.Taylor.denseTaylorRemainderBound_pos _ _

/-- The paid residual ceiling preserves the original square rule and pays both general-power contractions.

The inverse scalar, finite Taylor coefficient and derivative multiplier
are bound before forming the three-way minimum. Degree two keeps the
original one-sixteenth value without constructing a different polynomial.
-/
@[expose] def threshold (degree : Data.Nat.Positive.RootDegree) : Coordinate :=
  if degree.value = 2 then 1 / 16 else
    let inverse := inverse degree
    let coefficient := coefficient degree.value inverse
    let derivative := normSq (((degree.value : Gaussian) + 1) * inverse)
    min (1 / 16) (min (1 / (4 * coefficient)) (1 / (4 * (derivative + 1))))

/-- The same original degree-two residual ceiling is retained literally. -/
theorem threshold_square (degree : Data.Nat.Positive.RootDegree) (square : degree.value = 2) :
    threshold degree = 1 / 16 := by
  unfold threshold
  rw [ite_eq_left square]

/-- The general-power residual ceiling is positive. -/
theorem threshold_positive (degree : Data.Nat.Positive.RootDegree) : 0 < threshold degree := by
  unfold threshold
  split
  · decide
  · apply Fraction.Order.Basic.lt_min (by decide)
    apply Fraction.Order.Basic.lt_min
    · exact Fraction.Order.Field.div_pos_direct (by decide)
        (Order.Arithmetic.mul_pos_direct (by decide) (coefficient_positive _ _))
    · exact Fraction.Order.Field.div_pos_direct (by decide)
        (Order.Arithmetic.mul_pos_direct (by decide)
          (Order.Arithmetic.add_pos_of_nonneg_of_pos_direct (normSq_nonneg _) (by decide)))

/-- Every paid ceiling is at most the original one sixteenth. -/
theorem threshold_le_sixteenth (degree : Data.Nat.Positive.RootDegree) : threshold degree ≤ 1 / 16 := by
  unfold threshold
  split
  · exact Fraction.Order.Basic.le_refl _
  · exact Fraction.Order.Basic.min_le_left _ _

/-- Every nonsquare ceiling pays the retained residual Taylor coefficient. -/
theorem threshold_le_taylor (degree : Data.Nat.Positive.RootDegree) (square : degree.value ≠ 2) :
    threshold degree ≤ 1 / (4 * coefficient degree.value (inverse degree)) := by
  unfold threshold
  rw [ite_eq_right square]
  exact (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)

/-- Every paid general-power model residual contracts by the original quarter factor. -/
theorem contracts (degree : Data.Nat.Positive.RootDegree) (suppliedInverse : Gaussian)
    (suppliedInverse_eq : suppliedInverse = inverse degree) {residual : Gaussian}
    (small : normSq residual ≤ threshold degree) :
    normSq (if degree.value = 2 then InverseRootPolynomial.residualStep residual else
      residualStep degree.value suppliedInverse residual) ≤ normSq residual / 4 := by
  split
  · rename_i square
    exact InverseRootPolynomial.residualStep_contracts
      (small.trans_eq (threshold_square degree square))
  · rename_i square
    have unit : normSq residual ≤ 1 :=
      small.trans ((threshold_le_sixteenth degree).trans (by decide))
    have paid : normSq residual ≤ 1 / (4 * coefficient degree.value suppliedInverse) :=
      (small.trans (threshold_le_taylor degree square)).trans_eq
        (congrArg (fun current : Gaussian => 1 / (4 * coefficient degree.value current)) suppliedInverse_eq).symm
    exact residualStep_contracts degree.value suppliedInverse
      ((congrArg (fun current : Gaussian => (degree.value : Gaussian) * current) suppliedInverse_eq).trans
        (inverse_balance degree))
      (residualPolynomial degree.value suppliedInverse) rfl (coefficient degree.value suppliedInverse) rfl unit paid

/-- Every nonsquare ceiling pays the retained derivative multiplier. -/
theorem threshold_le_derivative (degree : Data.Nat.Positive.RootDegree) (square : degree.value ≠ 2) :
    threshold degree ≤ 1 / (4 * (normSq (((degree.value : Gaussian) + 1) * inverse degree) + 1)) := by
  unfold threshold
  rw [ite_eq_right square]
  exact (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)

/-- The same residual ceiling makes the inherited correction derivative contract quadratically. -/
theorem derivative_payment (degree : Data.Nat.Positive.RootDegree) (suppliedInverse : Gaussian)
    (suppliedInverse_eq : suppliedInverse = inverse degree) :
    normSq (((degree.value : Gaussian) + 1) * suppliedInverse) * threshold degree ≤ 1 / 4 := by
  have ceilingNonnegative := (threshold_positive degree).le
  by_cases square : degree.value = 2
  · have inverseHalf : suppliedInverse = half :=
      suppliedInverse_eq.trans (by unfold inverse; rw [ite_eq_left square])
    rw [square, inverseHalf, threshold_square degree square]
    decide +kernel
  · have original := threshold_le_derivative degree square
    have paid : threshold degree ≤
        1 / (4 * (normSq (((degree.value : Gaussian) + 1) * suppliedInverse) + 1)) :=
      original.trans_eq (congrArg (fun current : Gaussian =>
        1 / (4 * (normSq (((degree.value : Gaussian) + 1) * current) + 1))) suppliedInverse_eq).symm
    have multiplierNonnegative := normSq_nonneg (((degree.value : Gaussian) + 1) * suppliedInverse)
    have positive : 0 < 4 * (normSq (((degree.value : Gaussian) + 1) * suppliedInverse) + 1) :=
      Order.Arithmetic.mul_pos_direct (by decide)
        (Order.Arithmetic.add_pos_of_nonneg_of_pos_direct multiplierNonnegative (by decide))
    have cleared := (Fraction.Order.Field.le_div_iff_pos positive).mp paid
    apply (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Coordinate) < 4)).mpr
    have lower : normSq (((degree.value : Gaussian) + 1) * suppliedInverse) ≤
        normSq (((degree.value : Gaussian) + 1) * suppliedInverse) + 1 :=
      le_add_of_nonneg_right (by decide : (0 : Coordinate) ≤ 1)
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct lower
      (Order.Arithmetic.mul_nonneg_direct ceilingNonnegative (by decide : (0 : Coordinate) ≤ 4))
    calc
      (normSq (((degree.value : Gaussian) + 1) * suppliedInverse) * threshold degree) * 4 =
          (threshold degree * 4) * normSq (((degree.value : Gaussian) + 1) * suppliedInverse) := by ring1
      _ ≤ (threshold degree * 4) * (normSq (((degree.value : Gaussian) + 1) * suppliedInverse) + 1) := scaled
      _ = threshold degree * (4 * (normSq (((degree.value : Gaussian) + 1) * suppliedInverse) + 1)) := by ring1
      _ ≤ 1 := cleared

end Power

open Purelib.Data in
set_option genInjectivity false in
/-- Cached polynomial value and residual with a uniform small quadrance bound on a rational box.

The pointwise residual equation retains the supplied positive degree. The
nonnegative bound pays its finite Taylor and derivative ceilings, and is
always at most one sixteenth; degree two keeps the original ceiling. -/
structure Model (polynomial : Polynomial) (box : Box)
    (degree : Data.Nat.Positive.RootDegree := Power.squareDegree) where
  /-- The retained polynomial approximation to the reciprocal power. -/ value : Polynomial
  /-- The retained polynomial residual, updated alongside the value. -/ residual : Polynomial
  /-- The residual is one minus the source value times the cached value to the retained degree. -/
  residual_eq : forall
    point, residual.eval point = 1 - polynomial.eval point * (value.eval point) ^ degree.value
  /-- The uniform rational bound for residual quadrance on the box. -/ bound : Rat.Fraction.Rational
  /-- The retained quadrance bound is nonnegative. -/ bound_nonnegative : 0 <= bound
  /-- The retained bound pays the same degree-dependent ceiling. -/ bound_small : bound <= Power.threshold degree
  /-- Every point in the box satisfies the retained residual quadrance bound. -/ residualBound : forall point,
    box.Contains point -> normSq (residual.eval point) <= bound

constructive_injectivity Model

namespace Model

variable {polynomial : Polynomial} {box : Box}

/-- The same retained paid model bound is always at most one sixteenth. -/
theorem bound_sixteenth {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree) :
    model.bound ≤ 1 / 16 := model.bound_small.trans (Power.threshold_le_sixteenth degree)

open Purelib.Data in
open Purelib.Polynomial in
/-- Construct the initial polynomial cache from a constant inverse-root seed.

The supplied pointwise proof bounds the seed's residual quadrance by one sixteenth throughout the same box. -/
@[expose] def ofSeed (polynomial : Polynomial) (box : Box) (seed : Gaussian.Basic.Canonical)
    (small : forall point, box.Contains point -> normSq (1 - polynomial.eval point * seed ^ 2)
      <= 1 / 16) :
    Model polynomial box where
  value := constant seed
  residual := constant 1 - polynomial * constant (seed ^ 2)
  residual_eq := fun point => by
    rw [eval_sub, eval_mul,
      eval_constant, eval_constant,
      eval_constant]
  bound := 1 / 16
  bound_nonnegative := by decide
  bound_small := (Power.threshold_square Power.squareDegree rfl).symm.le
  residualBound := fun point inside => by
    simpa only [eval_sub, eval_mul,
      eval_constant] using small point inside

open Purelib.Riemann in
open Purelib.Data in
open Purelib.Polynomial in
/-- Refine the polynomial value and residual together by one Newton–Schulz step.

Consume the retained residual directly in both updates, preserve its exact equation, and divide the uniform bound by
four. -/
@[expose] def step (model : Model polynomial box) : Model polynomial box :=
  { value := model.value * (constant 1 + model.residual.scale half)
    residual := (model.residual * model.residual * (constant 3 + model.residual)).scale
      (half ^ 2)
    residual_eq := fun point => by
      simp only [eval_mul, eval_add,
        eval_constant, eval_scale]
      have identity := correction_residual (polynomial.eval point) (model.value.eval
        point)
        (model.residual.eval point) (model.residual_eq point)
      unfold correction residualStep at identity
      exact (by ring1 : half ^ 2 *
          (model.residual.eval point * model.residual.eval point * (3 + model.residual.eval point)) =
        model.residual.eval point ^ 2 * (3 + model.residual.eval point) * half ^ 2).trans identity.symm
    bound := model.bound / 4
    bound_nonnegative := Field.div_nonneg_direct model.bound_nonnegative (by decide)
    bound_small := (Field.divide_le_self model.bound_nonnegative (by decide)).trans model.bound_small
    residualBound := fun point inside => by
      have initial := model.residualBound point inside
      have contracted := residualStep_contracts (initial.trans model.bound_small)
      have divided := Arithmetic.mul_le_mul_of_nonneg_right_direct initial
        (by decide : (0 : Rat.Fraction.Rational) <= (4 : Rat.Fraction.Rational)⁻¹)
      have comparison : normSq (model.residual.eval point) / 4 <= model.bound / 4 := by
        simpa only [Rat.Fraction.Field.div_eq_mul_inv_direct] using divided
      have evaluation :
          ((model.residual * model.residual * (constant 3 + model.residual)).scale (half ^
            2)).eval point =
            residualStep (model.residual.eval point) := by
        simp only [eval_scale, eval_mul,
          eval_add, eval_constant,
          residualStep]
        ring1
      rw [evaluation]
      exact contracted.trans comparison }

/-- A single polynomial refinement divides the retained bound by four. -/
@[simp] theorem step_bound (model : Model polynomial box) : model.step.bound = model.bound / 4 := rfl

/-- Perform the requested finite number of cached polynomial refinement steps. -/
@[expose] def refine (model : Model polynomial box) : Nat -> Model polynomial box
  | 0 => model
  | index + 1 => (refine model index).step

/-- Two finite refinements read the same original model at the sum of their actual indices. -/
theorem refine_add (model : Model polynomial box) (first last : Nat) :
    (model.refine first).refine last = model.refine (first + last) := by
  induction last with
  | zero => rfl
  | succ last ih =>
      change ((model.refine first).refine last).step = (model.refine (first + last)).step
      exact congrArg Model.step ih

open Purelib.Riemann in
open Purelib.Approximation in
open Purelib.Data in
/-- The bound after finite refinement is the initial bound times the corresponding power of one quarter. -/
theorem refine_bound (model : Model polynomial box) (index : Nat) :
    (model.refine index).bound = quarterRadius model.bound index := by
  induction index with
  | zero =>
      rw [refine,
        quarterRadius_eq_mul_pow, pow_zero,
        Rat.Fraction.Field.mul_one_direct]
  | succ index inductionHypothesis =>
      rw [refine, step_bound,
        inductionHypothesis]
      simp only [quarterRadius_eq_mul_pow, pow_succ,
        Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.one_mul]
      ring1

open Purelib.Approximation in
open Purelib.Data in
/-- Every finite refinement satisfies its explicit geometric residual bound on the original box.

The evaluated error uses the same retained source polynomial and refined value cache. -/
theorem refine_residualBound (model : Model polynomial box) (index : Nat)
    (point : Gaussian.Basic.Canonical) (inside : box.Contains point) :
    normSq (1 - polynomial.eval point * ((model.refine index).value.eval point) ^ 2) <=
      quarterRadius model.bound index := by
  change normSq (1 - polynomial.eval point * ((model.refine index).value.eval point) ^
    Power.squareDegree.value) ≤ _
  rw [<- (model.refine index).residual_eq, <- model.refine_bound]
  exact (model.refine index).residualBound point inside

open Purelib.Polynomial.Dense.Basic in
open _root_.Purelib.Polynomial.Dense.Basic renaming CoefficientPolynomial -> Dense in
/-- Equal inverse-model values at a point remain equal after synchronized Newton refinement.

The two models may use different boxes; their initial scalar equality is
retained at the same point through every common refinement index. -/
theorem refine_eval_eq {polynomial : Polynomial} {leftBox rightBox : Box}
    (left : Model polynomial leftBox) (right : Model polynomial rightBox) (point : Gaussian)
    (equal : left.value.eval point = right.value.eval point) (index : Nat) :
    (left.refine index).value.eval point = (right.refine index).value.eval point := by
  induction index with
  | zero => exact equal
  | succ index ih =>
      simp only [refine, step, eval_mul,
        eval_add, eval_constant,
        eval_scale, Model.residual_eq, ih, -eq_self]
      rfl

/-- Transport the same retained model along equality of its positive degree. -/
private def atDegree {first last : Data.Nat.Positive.RootDegree} (same : first = last)
    (model : Model polynomial box first) : Model polynomial box last := same ▸ model

/-- Degree transport preserves the actual retained value polynomial. -/
private theorem atDegree_value {first last : Data.Nat.Positive.RootDegree} (same : first = last)
    (model : Model polynomial box first) : (atDegree same model).value = model.value := by
  cases same
  rfl

/-- Degree transport preserves the actual retained residual polynomial. -/
private theorem atDegree_residual {first last : Data.Nat.Positive.RootDegree} (same : first = last)
    (model : Model polynomial box first) : (atDegree same model).residual = model.residual := by
  cases same
  rfl

/-- Degree transport preserves the actual retained scalar bound. -/
private theorem atDegree_bound {first last : Data.Nat.Positive.RootDegree} (same : first = last)
    (model : Model polynomial box first) : (atDegree same model).bound = model.bound := by
  cases same
  rfl

/-- A positive degree with value two is the original square degree. -/
private theorem squareDegree_eq (degree : Data.Nat.Positive.RootDegree) (square : degree.value = 2) :
    degree = Power.squareDegree := by
  cases degree with
  | mk value positive =>
      change value = 2 at square
      cases square
      rfl

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial

/-- Construct the same polynomial model at a supplied positive power from one constant seed.

The actual source polynomial and box are retained, and the supplied seed
residual pays the degree's Taylor and derivative ceiling.
-/
def ofSeedPower (degree : Data.Nat.Positive.RootDegree) (polynomial : Polynomial) (box : Box)
    (seed : Gaussian) (ceiling : Coordinate) (ceiling_eq : ceiling = Power.threshold degree)
    (small : ∀ point, box.Contains point → normSq (1 - polynomial.eval point * seed ^ degree.value) ≤ ceiling) :
    Model polynomial box degree :=
  let seedPower := seed ^ degree.value
  { value := constant seed
    residual := constant 1 - polynomial * constant seedPower
    residual_eq := fun point => by
      rw [eval_sub, eval_mul, eval_constant, eval_constant, eval_constant]
    bound := ceiling
    bound_nonnegative := (Power.threshold_positive degree).le.trans_eq ceiling_eq.symm
    bound_small := ceiling_eq.le
    residualBound := fun point inside => by
      simpa only [eval_sub, eval_mul, eval_constant] using small point inside }

/-- The supplied seed and ceiling are the two actual scalar constructor readings. -/
private theorem seedPower_readback (degree : Data.Nat.Positive.RootDegree) (polynomial : Polynomial) (box : Box)
    (seed : Gaussian) (ceiling : Coordinate) (ceiling_eq : ceiling = Power.threshold degree)
    (small : ∀ point, box.Contains point → normSq (1 - polynomial.eval point * seed ^ degree.value) ≤ ceiling) :
    (ofSeedPower degree polynomial box seed ceiling ceiling_eq small).value = constant seed ∧
      (ofSeedPower degree polynomial box seed ceiling ceiling_eq small).bound = ceiling := by
  exact ⟨rfl, rfl⟩

/-- The seed constructor retains the supplied reciprocal as its constant value polynomial. -/
theorem ofSeedPower_value (degree : Data.Nat.Positive.RootDegree) (polynomial : Polynomial) (box : Box)
    (seed : Gaussian) (ceiling : Coordinate) (ceiling_eq : ceiling = Power.threshold degree)
    (small : ∀ point, box.Contains point → normSq (1 - polynomial.eval point * seed ^ degree.value) ≤ ceiling) :
    (ofSeedPower degree polynomial box seed ceiling ceiling_eq small).value = constant seed :=
  (seedPower_readback degree polynomial box seed ceiling ceiling_eq small).1

/-- The seed constructor stores the supplied paid residual ceiling as its actual bound. -/
theorem ofSeedPower_bound (degree : Data.Nat.Positive.RootDegree) (polynomial : Polynomial) (box : Box)
    (seed : Gaussian) (ceiling : Coordinate) (ceiling_eq : ceiling = Power.threshold degree)
    (small : ∀ point, box.Contains point → normSq (1 - polynomial.eval point * seed ^ degree.value) ≤ ceiling) :
    (ofSeedPower degree polynomial box seed ceiling ceiling_eq small).bound = ceiling :=
  (seedPower_readback degree polynomial box seed ceiling ceiling_eq small).2

/-- Refine a retained positive-power model with the actual supplied inverse-degree scalar.

Degree two uses the original cached square-residual update on the same
model. Every other degree forms its finite power from the single retained
correction factor; each branch divides the same bound by four.
-/
def stepPower {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) : Model polynomial box degree :=
  if square : degree.value = 2 then
    let same := squareDegree_eq degree square
    atDegree same.symm (atDegree same model).step
  else
    let factor := constant 1 + model.residual.scale inverse
    { value := model.value * factor
      residual := constant 1 - (constant 1 - model.residual) * Dense.Power.power factor degree.value
      residual_eq := fun point => by
        simp only [factor, eval_sub, eval_mul, eval_add, eval_constant, eval_scale, Dense.Power.eval_power]
        exact (Power.correction_residual degree.value inverse (polynomial.eval point)
          (model.value.eval point) (model.residual.eval point) (model.residual_eq point)).symm
      bound := model.bound / 4
      bound_nonnegative := Fraction.Order.Field.div_nonneg_direct model.bound_nonnegative (by decide)
      bound_small := (Fraction.Order.Field.divide_le_self model.bound_nonnegative (by decide)).trans model.bound_small
      residualBound := fun point inside => by
        have initial := model.residualBound point inside
        have contracted := Power.contracts degree inverse inverse_eq (initial.trans model.bound_small)
        rw [ite_eq_right square] at contracted
        have divided := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct initial
          (by decide : (0 : Coordinate) ≤ (4 : Coordinate)⁻¹)
        have comparison : normSq (model.residual.eval point) / 4 ≤ model.bound / 4 := by
          simpa only [Fraction.Field.div_eq_mul_inv_direct] using divided
        have reading : (constant 1 - (constant 1 - model.residual) *
            Dense.Power.power factor degree.value).eval point =
            Power.residualStep degree.value inverse (model.residual.eval point) := by
          rw [eval_sub, eval_mul, eval_sub, eval_constant, Dense.Power.eval_power]
          simp only [factor, eval_add, eval_constant, eval_scale]
          rfl
        exact (congrArg normSq reading).trans_le (contracted.trans comparison) }

/-- Every positive-power step preserves the original quarter schedule. -/
theorem stepPower_bound {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) :
    (model.stepPower inverse inverse_eq).bound = model.bound / 4 := by
  unfold stepPower
  split
  · rw [atDegree_bound, step_bound, atDegree_bound]
  · rfl

/-- The retained positive-power value is the same single-factor correction polynomial. -/
theorem stepPower_value {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) :
    (model.stepPower inverse inverse_eq).value = model.value * (constant 1 + model.residual.scale inverse) := by
  unfold stepPower
  split
  · rename_i square
    have inverseHalf : inverse = half := by
      exact inverse_eq.trans (by unfold Power.inverse; rw [ite_eq_left square])
    rw [atDegree_value]
    change ((atDegree (squareDegree_eq degree square) model).value *
      (constant 1 + (atDegree (squareDegree_eq degree square) model).residual.scale half)) = _
    rw [atDegree_value, atDegree_residual, inverseHalf]
  · rfl

/-- Perform finite positive-power refinement using the same supplied inverse scalar at every step. -/
@[expose] def refinePower {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) : Nat → Model polynomial box degree
  | 0 => model
  | index + 1 => (refinePower model inverse inverse_eq index).stepPower inverse inverse_eq

open Purelib.Approximation

/-- Positive-power refinement has the same quarter-radius bound at every finite index. -/
theorem refinePower_bound {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) (index : Nat) :
    (model.refinePower inverse inverse_eq index).bound = quarterRadius model.bound index := by
  have zero : ∀ scale : Coordinate, scale = quarterRadius scale 0 := by
    intro scale
    rw [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
  have successor : ∀ (scale : Coordinate) (index : Nat),
      quarterRadius scale index / 4 =
        quarterRadius scale (index + 1) := by
    intro scale index
    rw [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, pow_succ,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.one_mul]
    ring1
  induction index with
  | zero =>
      exact (show (model.refinePower inverse inverse_eq 0).bound = model.bound from rfl).trans
        (zero model.bound)
  | succ index inductionHypothesis =>
      change ((model.refinePower inverse inverse_eq index).stepPower inverse inverse_eq).bound = _
      exact ((model.refinePower inverse inverse_eq index).stepPower_bound inverse inverse_eq).trans
        ((congrArg (fun current : Coordinate => current / 4) inductionHypothesis).trans
          (successor model.bound index))

/-- The actual refined positive-power value satisfies its original residual equation and quarter bound. -/
theorem refinePower_residualBound {degree : Data.Nat.Positive.RootDegree} (model : Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) (index : Nat)
    (point : Gaussian) (inside : box.Contains point) :
    normSq (1 - polynomial.eval point *
      ((model.refinePower inverse inverse_eq index).value.eval point) ^ degree.value) ≤
      quarterRadius model.bound index := by
  rw [← (model.refinePower inverse inverse_eq index).residual_eq, ← model.refinePower_bound inverse inverse_eq]
  exact (model.refinePower inverse inverse_eq index).residualBound point inside

end Model

end Purelib.Riemann.Normalization.InverseRootPolynomial
