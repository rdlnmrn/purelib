module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
public import Purelib.Polynomial.Ascending.Rational.Secant.Interval
public import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
public import Purelib.Polynomial.Dense.GCD
public import Purelib.Polynomial.Clearance.Pair.Bezout
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Certified secants from original rational coordinate tables

The original rational numerator and denominator, their existing Horner caches,
and a genuine sign certificate supply the same all-pairs secant bounds.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational

variable {numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational}
  {interval : Rat.Interval.Bounds}

/-- The single finite Euclidean reduction of the original numerator and denominator.

Its result retains the common factor, both reduced factors and the ordered
Bézout coefficients together with their pointwise identities. -/
@[expose] def reduction (expression : RationalPolynomial) :
    Dense.GCD.BezoutResult (Dense.toDense expression.numerator) (Dense.toDense expression.denominator) :=
  Dense.GCD.extendedGCD (Dense.toDense expression.numerator) (Dense.toDense expression.denominator)

/-- Original definedness makes the retained common factor nonzero at the same point. -/
theorem common_factor_ne (expression : RationalPolynomial) (time : Rational)
    (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    (reduction expression).gcd.eval time ≠ 0 := by
  have nonzero := expression.dense_denominator_ne _ rfl time defined
  intro zero
  apply nonzero
  rw [(reduction expression).qIdentity time, zero, zero_mul]

/-- Original definedness makes the retained reduced denominator nonzero at the same point. -/
theorem reduced_denominator_ne (expression : RationalPolynomial) (time : Rational)
    (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    (reduction expression).qFactor.eval time ≠ 0 := by
  have nonzero := expression.dense_denominator_ne _ rfl time defined
  intro zero
  apply nonzero
  rw [(reduction expression).qIdentity time, zero, mul_zero]

/-- The original quotient reads the two factors of its own Euclidean reduction.

Cancellation uses the original denominator domain at the displayed point;
no domain or denominator floor is asserted for the unreduced table. -/
theorem reduced_eval (expression : RationalPolynomial) (time : Rational)
    (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(reduction expression).pFactor.eval time / (reduction expression).qFactor.eval time, 0⟩ : Canonical) := by
  have originalNonzero := expression.dense_denominator_ne _ rfl time defined
  have reducedNonzero := expression.reduced_denominator_ne time defined
  rw [expression.dense_eval _ _ rfl rfl time defined]
  congr 1
  apply Fraction.Field.div_eq_div_of_cross_mul originalNonzero reducedNonzero
  rw [(reduction expression).pIdentity time, (reduction expression).qIdentity time]
  ring1

/-- The retained factor Bézout identity certifies the same two reduced factors. -/
@[expose] def reducedCoprime {p q : DensePolynomial Rational} (result : Dense.GCD.BezoutResult p q) :
    Dense.Rational.Bezout.Basic.CoprimeCertificate result.pFactor result.qFactor :=
  ⟨result.factorLeft, result.factorRight, result.factorIdentity⟩

set_option genInjectivity false in
/-- A reduced denominator floor retaining the original Euclidean result.

The floor applies to the right factor of that result throughout the original
interval; the readback preserves the original quotient at every such point. -/
structure ReducedFloor (expression : RationalPolynomial) (interval : Rat.Interval.Bounds) (rangeBound : Rational) where
  /-- The single extended-GCD result for the original dense tables. -/
  result : Dense.GCD.BezoutResult (Dense.toDense expression.numerator) (Dense.toDense expression.denominator)
  /-- The result is the original finite reduction. -/
  result_original : result = reduction expression
  /-- The pair clearance computed from the same factor Bézout coefficients. -/
  clearance : Polynomial.Clearance.Pair.Basic.Certificate result.pFactor result.qFactor interval
  /-- The clearance is computed from the retained coefficient polynomials. -/
  clearance_original : clearance =
    Polynomial.Clearance.Pair.Bezout.certificateOfCoprime (reducedCoprime result) interval
  /-- The positive rational floor for the reduced denominator square. -/
  floor : Rational
  /-- The floor is computed from the retained clearance and original range bound. -/
  floor_original : floor = clearance.bound / (max 0 rangeBound + 1)
  /-- The computed floor is strictly positive. -/
  positive : 0 < floor
  /-- The same reduced denominator square is bounded below on the interval. -/
  lower : ∀ time, interval.Contains time → floor ≤ result.qFactor.eval time ^ 2
  /-- The same original quotient reads the retained factors on the interval. -/
  readback : ∀ time, interval.Contains time →
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨result.pFactor.eval time / result.qFactor.eval time, 0⟩ : Canonical)

constructive_injectivity ReducedFloor

/-- Construct a reduced denominator floor from the original quotient's square bound.

The supplied domain and bound concern the original quotient at every point of
the interval. The retained Euclidean factors and their Bézout coefficients
yield pair clearance; the original range converts it into a floor for the
same reduced denominator. -/
@[expose] def reducedFloor (expression : RationalPolynomial) (interval : Rat.Interval.Bounds)
    (rangeBound : Rational)
    (defined : ∀ time, interval.Contains time → expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (bounded : ∀ time, interval.Contains time →
      (expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re ^ 2 ≤ rangeBound) :
    ReducedFloor expression interval rangeBound := by
  let result := reduction expression
  let bezout := reducedCoprime result
  let clearance := Polynomial.Clearance.Pair.Bezout.certificateOfCoprime bezout interval
  let scale := max 0 rangeBound + 1
  have scalePositive : 0 < scale :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Fraction.Order.Basic.le_max_left _ _) (by decide)
  refine ⟨result, rfl, clearance, rfl, clearance.bound / scale, rfl,
    Fraction.Order.Field.div_pos_direct clearance.positive scalePositive, ?_, ?_⟩
  · intro time inside
    have reducedNonzero := expression.reduced_denominator_ne time (defined time inside)
    have quotientBound := bounded time inside
    rw [expression.reduced_eval time (defined time inside)] at quotientBound
    change (result.pFactor.eval time / result.qFactor.eval time) ^ 2 ≤ rangeBound at quotientBound
    have squareNonnegative := Arithmetic.sq_nonneg_direct (result.qFactor.eval time)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (quotientBound.trans (Fraction.Order.Basic.le_max_right (0 : Rational) rangeBound)) squareNonnegative
    have cancel := Fraction.Field.div_mul_cancel_of_ne
      (result.pFactor.eval time) (result.qFactor.eval time) reducedNonzero
    have numeratorBound : result.pFactor.eval time ^ 2 ≤
        max 0 rangeBound * result.qFactor.eval time ^ 2 := by
      calc
        result.pFactor.eval time ^ 2 =
            ((result.pFactor.eval time / result.qFactor.eval time) * result.qFactor.eval time) ^ 2 := by
          rw [cancel]
        _ = (result.pFactor.eval time / result.qFactor.eval time) ^ 2 * result.qFactor.eval time ^ 2 := by
          ring1
        _ ≤ _ := scaled
    apply (Fraction.Order.Field.div_le_iff_pos scalePositive).2
    exact (clearance.lower time inside).trans (by
      calc
        result.pFactor.eval time ^ 2 + result.qFactor.eval time ^ 2 ≤
            max 0 rangeBound * result.qFactor.eval time ^ 2 + result.qFactor.eval time ^ 2 :=
          Arithmetic.add_le_add_direct numeratorBound (le_refl _)
        _ = result.qFactor.eval time ^ 2 * scale := by dsimp only [scale]; ring1)
  · intro time inside
    exact expression.reduced_eval time (defined time inside)

/-- The original four retained Horner objects determine an all-pairs rational secant ceiling.

Each polynomial's value slope covers unequal arguments, and its retained derivative-value bound covers the
coincident argument. The two resulting original kernel ceilings use the same numerator and denominator bounds.
-/
def secantBound (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Rational :=
  let numeratorKernel := max values.numeratorBounds.slope values.numeratorDerivativeBounds.value
  let denominatorKernel := max values.denominatorBounds.slope values.denominatorDerivativeBounds.value
  2 * (numeratorKernel * values.denominatorBounds.value + values.numeratorBounds.value * denominatorKernel)

/-- Original dense value bounds pay the corresponding ascending Gaussian value at a real interval point. -/
private theorem original_value_bound (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (dense : DensePolynomial Rational) (original : dense = Dense.toDense polynomial) (interval : Rat.Interval.Bounds)
    (bounds : Purelib.Polynomial.Bounds.Horner) (boundsOriginal : bounds = Lipschitz.denseHornerSqBounds dense interval)
    (time : Rational) (inside : interval.Contains time) :
    (GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time)).normSq ≤ bounds.value := by
  have value : GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨dense.eval time, 0⟩ : Canonical) := by
    rewrite [original, Dense.eval]
    exact GaussianEvaluation.eval_scalar time polynomial
  rewrite [value, boundsOriginal]
  have realNorm : (⟨dense.eval time, 0⟩ : Canonical).normSq = dense.eval time ^ 2 := by
    dsimp only [Canonical.normSq]
    ring1
  rewrite [realNorm]
  exact Lipschitz.eval_sq_le dense interval inside

/-- A retained denominator sign certificate bounds its same original Gaussian evaluation. -/
private theorem denominator_lower (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (dense : DensePolynomial Rational) (original : dense = Dense.toDense polynomial)
    (interval : Rat.Interval.Bounds) (certificate : Dense.Rational.Sign.Interval.Basic.Certificate dense interval)
    (time : Rational) (inside : interval.Contains time) :
    certificate.squaredFloor ≤ (GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time)).normSq := by
  have actual := certificate.squaredFloor_le_eval_sq inside
  have value : GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨dense.eval time, 0⟩ : Canonical) := by
    rewrite [original, Dense.eval]
    exact GaussianEvaluation.eval_scalar time polynomial
  rewrite [value]
  have realNorm : (⟨dense.eval time, 0⟩ : Canonical).normSq = dense.eval time ^ 2 := by
    dsimp only [Canonical.normSq]
    ring1
  rewrite [realNorm]
  exact actual

/-- A scalar floor bounds the same original Gaussian denominator reading. -/
private theorem denominator_lower_ofFloor (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (dense : DensePolynomial Rational) (original : dense = Dense.toDense polynomial)
    (floor time : Rational) (lower : floor ≤ dense.eval time ^ 2) :
    floor ≤ (GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time)).normSq := by
  have value : GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨dense.eval time, 0⟩ : Canonical) := by
    rewrite [original, Dense.eval]
    exact GaussianEvaluation.eval_scalar time polynomial
  rewrite [value]
  have realNorm : (⟨dense.eval time, 0⟩ : Canonical).normSq = dense.eval time ^ 2 := by
    dsimp only [Canonical.normSq]
    ring1
  rewrite [realNorm]
  exact lower

/-- Four original squared-factor bounds pay their alternating cross product. -/
private theorem cross_sq_le (a b c d : Canonical) (A B C D : Rational)
    (aBound : a.normSq ≤ A) (bBound : b.normSq ≤ B) (cBound : c.normSq ≤ C) (dBound : d.normSq ≤ D) :
    (a * b - c * d).normSq ≤ 2 * (A * B + C * D) := by
  have first := Arithmetic.mul_le_mul_direct aBound bBound
    (Canonical.normSq_nonneg b) ((Canonical.normSq_nonneg a).trans aBound)
  have second := Arithmetic.mul_le_mul_direct cBound dBound
    (Canonical.normSq_nonneg d) ((Canonical.normSq_nonneg c).trans cBound)
  have estimate := Gaussian.Norm.Bounds.normSq_sub_le_two (a * b) (c * d)
  rewrite [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
    Gaussian.Norm.Basic.normSq_eq_canonical, Canonical.normSq_mul, Canonical.normSq_mul] at estimate
  exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first second) (by decide))

/-- The original polynomial kernels and retained Horner objects bound the same cross numerator. -/
private theorem cross_bound (expression : RationalPolynomial)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (interval : Rat.Interval.Bounds)
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds :
      Purelib.Polynomial.Bounds.Horner)
    (numeratorBoundsOriginal : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominatorBoundsOriginal : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (numeratorDerivativeBoundsOriginal :
      numeratorDerivativeBounds = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
    (denominatorDerivativeBoundsOriginal :
      denominatorDerivativeBounds = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
    (first second : Rational) (firstInside : interval.Contains first) (secondInside : interval.Contains second) :
    (Secant.polynomialKernel expression.numerator (Gaussian.Cast.Path.ofCoordinate first)
        (Gaussian.Cast.Path.ofCoordinate second) *
        GaussianEvaluation.eval expression.denominator (Gaussian.Cast.Path.ofCoordinate second) -
      GaussianEvaluation.eval expression.numerator (Gaussian.Cast.Path.ofCoordinate second) *
        Secant.polynomialKernel expression.denominator (Gaussian.Cast.Path.ofCoordinate first)
          (Gaussian.Cast.Path.ofCoordinate second)).normSq ≤
      2 * (max numeratorBounds.slope numeratorDerivativeBounds.value * denominatorBounds.value +
        numeratorBounds.value * max denominatorBounds.slope denominatorDerivativeBounds.value) := by
  have numeratorValue := original_value_bound expression.numerator numerator numeratorOriginal interval
    numeratorBounds numeratorBoundsOriginal second secondInside
  have denominatorValue := original_value_bound expression.denominator denominator denominatorOriginal interval
    denominatorBounds denominatorBoundsOriginal second secondInside
  have numeratorKernel := Secant.normSq_le_of_horner expression.numerator numerator numeratorDerivative
    numeratorOriginal numeratorDerivativeOriginal interval numeratorBounds numeratorDerivativeBounds
    numeratorBoundsOriginal numeratorDerivativeBoundsOriginal first second firstInside secondInside
  have denominatorKernel := Secant.normSq_le_of_horner expression.denominator denominator denominatorDerivative
    denominatorOriginal denominatorDerivativeOriginal interval denominatorBounds denominatorDerivativeBounds
    denominatorBoundsOriginal denominatorDerivativeBoundsOriginal first second firstInside secondInside
  exact cross_sq_le _ _ _ _ _ _ _ _ numeratorKernel denominatorValue numeratorValue denominatorKernel

/-- Successful original denominator certification and the retained Horner banks give genuine secant bounds.

The certificate concerns the actual original denominator table over the supplied bounded interval. Every
secant point is retained, including equal points; no success is inferred from an inconclusive sign search.
-/
theorem secantBounds_ofSign (expression : RationalPolynomial)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (certificate : Dense.Rational.Sign.Interval.Basic.Certificate denominator interval)
    (first second : Rational) (firstInside : interval.Contains first) (secondInside : interval.Contains second) :
    expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
      certificate.squaredFloor (secantBound values) := by
  have cross := cross_bound expression numerator denominator numeratorDerivative denominatorDerivative
    numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal interval
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorBounds_original values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original first second firstInside secondInside
  exact ⟨certificate.squaredFloor_pos,
    denominator_lower expression.denominator denominator denominatorOriginal interval certificate first firstInside,
    denominator_lower expression.denominator denominator denominatorOriginal interval certificate second secondInside,
    cross⟩

/-- Original polynomial floors and Horner caches bound every pair of interval points.

The floor bounds the original dense denominator on the whole interval. The
same derivative caches pay the coincident-point case without a sign classifier. -/
theorem secantBounds_ofFloor (expression : RationalPolynomial)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, interval.Contains time → floor ≤ denominator.eval time ^ 2)
    (first second : Rational) (firstInside : interval.Contains first) (secondInside : interval.Contains second) :
    expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
      floor (secantBound values) := by
  have cross := cross_bound expression numerator denominator numeratorDerivative denominatorDerivative
    numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal interval
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorBounds_original values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original first second firstInside secondInside
  exact ⟨positive,
    denominator_lower_ofFloor expression.denominator denominator denominatorOriginal floor first
      (lower first firstInside),
    denominator_lower_ofFloor expression.denominator denominator denominatorOriginal floor second
      (lower second secondInside),
    cross⟩

/-- An original dense denominator floor proves the actual quotient domain. -/
theorem defined_ofFloor (expression : RationalPolynomial)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (floor : Rational) (positive : 0 < floor) (time : Rational)
    (lower : floor ≤ denominator.eval time ^ 2) :
    expression.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  intro zero
  have actual := denominator_lower_ofFloor expression.denominator denominator denominatorOriginal floor time lower
  rewrite [zero, Canonical.normSq_zero] at actual
  exact (not_lt_of_ge actual) positive

/-- An original denominator floor and numerator cache bound the original value. -/
theorem valueBounds_ofFloor (expression : RationalPolynomial)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (floor : Rational) (positive : 0 < floor) (time : Rational) (inside : interval.Contains time)
    (lower : floor ≤ denominator.eval time ^ 2) :
    expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor values.numeratorBounds.value :=
  ⟨positive, denominator_lower_ofFloor expression.denominator denominator denominatorOriginal floor time lower,
    original_value_bound expression.numerator numerator numeratorOriginal interval
      values.numeratorBounds values.numeratorBounds_original time inside⟩

/-- A successful original denominator certificate and numerator Horner cache pay the original value bound.

The floor and numerator ceiling refer to the same retained expression and interval as the supplied caches;
the original numerator/denominator tables are not recomputed.
-/
theorem valueBounds_ofSign (expression : RationalPolynomial)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (certificate : Dense.Rational.Sign.Interval.Basic.Certificate denominator interval)
    (time : Rational) (inside : interval.Contains time) :
    expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) certificate.squaredFloor
      values.numeratorBounds.value :=
  ⟨certificate.squaredFloor_pos,
    denominator_lower expression.denominator denominator denominatorOriginal interval certificate time inside,
    original_value_bound expression.numerator numerator numeratorOriginal interval
      values.numeratorBounds values.numeratorBounds_original time inside⟩

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

end
