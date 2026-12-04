module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Approximation.Gaussian.Segment.Increment
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.RationalFunctions.Ascending.Rational.Derivative
public import Purelib.RationalFunctions.Ascending.Rational.Secant
public import Purelib.Polynomial.Ascending.Rational.Coefficientwise.Preparation
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checked supplied rational primitives

Recognition compares the actual cross-product coefficient tables of the
original integrand and supplied candidate derivative. A successful certificate
proves the differential identity on their original nonzero-denominator domain.
A mismatch rejects only that supplied candidate and retains its original bank.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial mul)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)

namespace Primitive

set_option genInjectivity false in
/-- Actual derivative and cross-product tables computed from the two original rational expression owners. -/
structure Computation (integrand candidate : RationalPolynomial) where
  /-- The retained actual candidate derivative expression. -/
  differentiated : RationalPolynomial
  /-- The derivative is the quotient-rule constructor on the original candidate. -/
  differentiated_eq : differentiated = candidate.derivative
  /-- The retained candidate-derivative numerator times the original integrand denominator. -/
  left : CoefficientPolynomial
  /-- The left table uses those same original factors. -/
  left_eq : left = mul differentiated.numerator integrand.denominator
  /-- The retained original integrand numerator times the candidate-derivative denominator. -/
  right : CoefficientPolynomial
  /-- The right table uses those same original factors. -/
  right_eq : right = mul integrand.numerator differentiated.denominator

constructive_injectivity Computation

namespace Computation

/-- Compute the actual candidate derivative once and retain both original cross-product tables. -/
@[expose] def ofCandidate (integrand candidate : RationalPolynomial) : Computation integrand candidate :=
  let differentiated := candidate.derivative
  let left := mul differentiated.numerator integrand.denominator
  let right := mul integrand.numerator differentiated.denominator
  ⟨differentiated, rfl, left, rfl, right, rfl⟩

/-- Original cross-product coefficient agreement proves the actual quotient-rule identity on the common domain. -/
theorem sound {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate)
    (agreement : Coefficientwise.CoefficientwiseEqual computation.left computation.right)
    (point : Canonical) (integrandDefined : integrand.Defined point)
    (candidateDefined : candidate.Defined point) : candidate.derivativeEval point = integrand.eval point := by
  have differentiatedDefined : GaussianEvaluation.eval computation.differentiated.denominator point ≠ 0 := by
    rewrite [computation.differentiated_eq]
    exact candidate.derivative_defined point candidateDefined
  have cross := GaussianEvaluation.eval_eq_of_coefficientwise agreement point
  rewrite [computation.left_eq, computation.right_eq, GaussianEvaluation.eval_mul,
    GaussianEvaluation.eval_mul] at cross
  have quotientEqual : computation.differentiated.eval point = integrand.eval point := by
    dsimp only [eval]
    apply Gaussian.Field.mul_right_cancel_of_ne
      (Gaussian.Field.mul_ne_zero_direct differentiatedDefined integrandDefined)
    calc
      (GaussianEvaluation.eval computation.differentiated.numerator point /
          GaussianEvaluation.eval computation.differentiated.denominator point) *
          (GaussianEvaluation.eval computation.differentiated.denominator point *
            GaussianEvaluation.eval integrand.denominator point) =
          GaussianEvaluation.eval computation.differentiated.numerator point *
            GaussianEvaluation.eval integrand.denominator point := by
        rewrite [← Gaussian.Basic.mul_assoc, ExplicitField.div_mul_cancel _ differentiatedDefined]
        rfl
      _ = GaussianEvaluation.eval integrand.numerator point *
          GaussianEvaluation.eval computation.differentiated.denominator point := cross
      _ = (GaussianEvaluation.eval integrand.numerator point /
          GaussianEvaluation.eval integrand.denominator point) *
          (GaussianEvaluation.eval computation.differentiated.denominator point *
            GaussianEvaluation.eval integrand.denominator point) := by
        rewrite [Gaussian.Basic.mul_comm (GaussianEvaluation.eval computation.differentiated.denominator point),
          ← Gaussian.Basic.mul_assoc, ExplicitField.div_mul_cancel _ integrandDefined]
        rfl
  rewrite [computation.differentiated_eq, derivative_eval] at quotientEqual
  exact quotientEqual

end Computation

set_option genInjectivity false in
/-- A supplied primitive certificate retains the exact computation and its checked original reading bank. -/
structure Certificate (integrand candidate : RationalPolynomial) where
  /-- The retained original quotient-rule and cross-product computations. -/
  computation : Computation integrand candidate
  /-- The exact paired original coefficient readings checked for this computation. -/
  readings : Coefficientwise.Readings computation.left computation.right
  /-- Every retained coefficient pair agrees. -/
  checked : ∀ index, (readings.values index).1 = (readings.values index).2

constructive_injectivity Certificate

namespace Certificate

/-- Adopt an already retained computation and checked original reading bank without rebuilding either. -/
@[expose] def ofChecked {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate)
    (readings : Coefficientwise.Readings computation.left computation.right)
    (checked : ∀ index, (readings.values index).1 = (readings.values index).2) : Certificate integrand candidate :=
  ⟨computation, readings, checked⟩

/-- Adopt the original candidate's already cached actual derivative as its integrand and certify the same tables.

The original candidate and differentiated expression remain indices. One
cross-product table is computed and reused on both sides of the original
coefficient-reading bank. The supplied equality identifies that same retained
derivative cache with the original quotient-rule constructor.
-/
@[expose] def ofDerivative (candidate differentiated : RationalPolynomial)
    (derivative_eq : differentiated = candidate.derivative) : Certificate differentiated candidate :=
  let table := mul differentiated.numerator differentiated.denominator
  let computation : Computation differentiated candidate := ⟨differentiated, derivative_eq, table, rfl, table, rfl⟩
  let readings := Coefficientwise.Readings.ofPolynomials table table
  ofChecked computation readings (by
    intro index
    exact (congrArg Prod.fst (readings.values_eq index)).trans
      (congrArg Prod.snd (readings.values_eq index)).symm)

/-- Actual-derivative certification adopts the supplied original derivative cache without running its constructor
again. -/
theorem ofDerivative_differentiated (candidate differentiated : RationalPolynomial)
    (derivative_eq : differentiated = candidate.derivative) :
    (ofDerivative candidate differentiated derivative_eq).computation.differentiated = differentiated := rfl

/-- The actual-derivative certificate shares the same computed original cross-product table on both sides. -/
theorem ofDerivative_tables (candidate differentiated : RationalPolynomial)
    (derivative_eq : differentiated = candidate.derivative) :
    (ofDerivative candidate differentiated derivative_eq).computation.left =
      (ofDerivative candidate differentiated derivative_eq).computation.right := rfl

/-- The supplied original candidate has the actual integrand derivative at every point of their common domain. -/
theorem sound {integrand candidate : RationalPolynomial} (certificate : Certificate integrand candidate)
    (point : Canonical) (integrandDefined : integrand.Defined point) (candidateDefined : candidate.Defined point) :
    candidate.derivativeEval point = integrand.eval point :=
  certificate.computation.sound (certificate.readings.coefficientwise certificate.checked)
    point integrandDefined candidateDefined

end Certificate

set_option genInjectivity false in
/-- Recognition retains a checked original primitive or the precise unresolved supplied-candidate mismatch. -/
inductive Preparation (integrand candidate : RationalPolynomial) where
  /-- The supplied original candidate derivative agrees with the original integrand on their common domain. -/
  | recognized (certificate : Certificate integrand candidate)
  /-- One actual cross-product coefficient differs; no claim about other possible primitives is made. -/
  | unresolved (computation : Computation integrand candidate)
      (readings : Coefficientwise.Readings computation.left computation.right)
      (index : Fin (Coefficientwise.extent computation.left computation.right))
      (mismatch : (readings.values index).1 ≠ (readings.values index).2)

constructive_injectivity Preparation

namespace Preparation

/-- The original supplied-candidate recognition has a retained successful certificate. -/
@[expose] def Accepted {integrand candidate : RationalPolynomial} : Preparation integrand candidate → Prop
  | .recognized _ => True
  | .unresolved _ _ _ _ => False

/-- Original supplied-candidate recognition has executable success decidability. -/
instance {integrand candidate : RationalPolynomial} (result : Preparation integrand candidate) :
    Decidable result.Accepted :=
  match result with
  | .recognized _ => isTrue ⟨⟩
  | .unresolved _ _ _ _ => isFalse id

/-- Read the exact retained successful primitive certificate without recomputing its original derivative or bank. -/
@[expose] def certificate {integrand candidate : RationalPolynomial} (result : Preparation integrand candidate)
    (accepted : result.Accepted) : Certificate integrand candidate :=
  match result with
  | .recognized checked => checked
  | .unresolved _ _ _ _ => False.elim accepted

end Preparation

/-- Check an already retained original computation, preserving the exact cached bank in either outcome. -/
@[expose] def prepareComputation {integrand candidate : RationalPolynomial}
    (computation : Computation integrand candidate) : Preparation integrand candidate :=
  match Coefficientwise.prepare computation.left computation.right with
  | .equal readings checked => .recognized (.ofChecked computation readings checked)
  | .different readings index mismatch => .unresolved computation readings index mismatch

/-- Compute once and check the supplied original candidate against the original integrand. -/
@[expose] def prepare (integrand candidate : RationalPolynomial) : Preparation integrand candidate :=
  prepareComputation (Computation.ofCandidate integrand candidate)

end Primitive

/-- The exact endpoint increment of this same supplied rational expression. -/
@[expose] def increment (candidate : RationalPolynomial) (start finish : Canonical) : Canonical :=
  candidate.eval finish - candidate.eval start

/-- Reversing the original ordered endpoints negates the same rational expression increment. -/
theorem increment_reverse (candidate : RationalPolynomial) (start finish : Canonical) :
    candidate.increment finish start = -candidate.increment start finish := by
  dsimp only [increment]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- The original rational expression increments concatenate at their same shared middle point. -/
theorem increment_concat (candidate : RationalPolynomial) (start middle finish : Canonical) :
    candidate.increment start finish = candidate.increment start middle + candidate.increment middle finish := by
  dsimp only [increment]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- The exact endpoint increment factors through the original rational secant kernel on its original domain. -/
theorem increment_factor (candidate : RationalPolynomial) (start finish : Canonical)
    (startDefined : candidate.Defined start) (finishDefined : candidate.Defined finish) :
    candidate.increment start finish = (finish - start) * candidate.kernel finish start :=
  candidate.eval_sub_factor finish start finishDefined startDefined

/-- A checked primitive's original secant diagonal reads its original integrand on their common domain. -/
theorem Primitive.Certificate.kernel_diagonal {integrand candidate : RationalPolynomial}
    (certificate : Primitive.Certificate integrand candidate) (point : Canonical)
    (integrandDefined : integrand.Defined point) (candidateDefined : candidate.Defined point) :
    candidate.kernel point point = integrand.eval point :=
  (candidate.kernel_diagonal point).trans (certificate.sound point integrandDefined candidateDefined)

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.Primitive.Certificate

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

/-- A checked rational primitive controls the finite polynomial integral of any uniformly close real coefficient.

The four supplied scalar tables and six quotient bounds belong to the same
original candidate. Their genuine positive denominator floor holds throughout
the retained closed interval. The multiplier is an arbitrary rational, and the
two contained endpoints may occur in either order. Finite midpoint subdivision
removes both actual Taylor remainders; no integral estimate is supplied.
-/
theorem compare_polynomial_integral
    {integrand candidate : RationalPolynomial} (certificate : Primitive.Certificate integrand candidate)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense candidate.numerator)
    (denominatorOriginal : denominator = Dense.toDense candidate.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (interval : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lower : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2)
    (candidateDefined : ∀ point, interval.Contains point →
      candidate.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (integrandDefined : ∀ point, interval.Contains point →
      integrand.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (polynomial : CoefficientPolynomial) (multiplier bound : Rational)
    (coefficientBound : ∀ point, interval.Contains point →
      (multiplier * (integrand.eval (Gaussian.Cast.Path.ofCoordinate point)).re -
        Evaluation.scalarEval point polynomial) ^ 2 ≤ bound)
    {start finish : Rational} (startInside : interval.Contains start) (finishInside : interval.Contains finish) :
    (multiplier * (candidate.increment (Gaussian.Cast.Path.ofCoordinate start)
        (Gaussian.Cast.Path.ofCoordinate finish)).re -
      (Integral.definiteIntegral polynomial (Gaussian.Cast.Path.ofCoordinate start)
        (Gaussian.Cast.Path.ofCoordinate finish)).re) ^ 2 ≤
      2 * bound * (finish - start) ^ 2 := by
  let primitive := Antiderivative.antiderivative 0 polynomial
  let table := Dense.toDense primitive
  let rationalRemainder := Quotient.remainderBound values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorTaylor values.denominatorTaylor floor
  let polynomialRemainder := Taylor.taylorRemainderBound table interval
  let quartic := 4 * (multiplier ^ 2 * rationalRemainder + polynomialRemainder)
  have numeratorNonnegative := Lipschitz.denseHornerSqBounds_nonneg numerator interval
  have denominatorNonnegative := Lipschitz.denseHornerSqBounds_nonneg denominator interval
  have numeratorDerivativeNonnegative := Lipschitz.denseHornerSqBounds_nonneg numeratorDerivative interval
  have denominatorDerivativeNonnegative := Lipschitz.denseHornerSqBounds_nonneg denominatorDerivative interval
  change 0 ≤ (Lipschitz.denseHornerSqBounds numerator interval).value ∧
    0 ≤ (Lipschitz.denseHornerSqBounds numerator interval).slope at numeratorNonnegative
  rewrite [← values.numeratorBounds_original] at numeratorNonnegative
  change 0 ≤ (Lipschitz.denseHornerSqBounds denominator interval).value ∧
    0 ≤ (Lipschitz.denseHornerSqBounds denominator interval).slope at denominatorNonnegative
  rewrite [← values.denominatorBounds_original] at denominatorNonnegative
  change 0 ≤ (Lipschitz.denseHornerSqBounds numeratorDerivative interval).value ∧
    0 ≤ (Lipschitz.denseHornerSqBounds numeratorDerivative interval).slope at numeratorDerivativeNonnegative
  rewrite [← values.numeratorDerivativeBounds_original] at numeratorDerivativeNonnegative
  change 0 ≤ (Lipschitz.denseHornerSqBounds denominatorDerivative interval).value ∧
    0 ≤ (Lipschitz.denseHornerSqBounds denominatorDerivative interval).slope at denominatorDerivativeNonnegative
  rewrite [← values.denominatorDerivativeBounds_original] at denominatorDerivativeNonnegative
  have numeratorTaylorNonnegative : 0 ≤ values.numeratorTaylor := by
    rewrite [values.numeratorTaylor_original]
    exact (Taylor.taylorRemainderBound_pos numerator interval).le
  have denominatorTaylorNonnegative : 0 ≤ values.denominatorTaylor := by
    rewrite [values.denominatorTaylor_original]
    exact (Taylor.taylorRemainderBound_pos denominator interval).le
  have rationalNonnegative : 0 ≤ rationalRemainder := Quotient.remainderBound_nonnegative
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorTaylor values.denominatorTaylor floor floorPositive
    numeratorNonnegative.1 denominatorNonnegative.1 denominatorNonnegative.2
    numeratorDerivativeNonnegative.1 denominatorDerivativeNonnegative.1
    numeratorTaylorNonnegative denominatorTaylorNonnegative
  have addNonnegative {a b : Rational} (first : 0 ≤ a) (second : 0 ≤ b) : 0 ≤ a + b :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct first second)
  have quarticNonnegative : 0 ≤ quartic := Arithmetic.mul_nonneg_direct (by decide)
    (addNonnegative
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct multiplier) rationalNonnegative)
      (Taylor.taylorRemainderBound_pos table interval).le)
  let scalar := fun point => multiplier * (candidate.eval (Gaussian.Cast.Path.ofCoordinate point)).re -
    Evaluation.scalarEval point primitive
  let value := fun point => (⟨scalar point, 0⟩ : Gaussian.Basic.Canonical)
  have polynomialDerivative (point : Rational) :
      (Dense.Derivative.derivative table).eval point = Evaluation.scalarEval point polynomial := by
    rewrite [Dense.derivative_eval, Antiderivative.derivative_antiderivative]
    rfl
  have localBound {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
      Gaussian.Norm.Basic.normSq (value x - value y) ≤
        (2 * bound) * (x - y) ^ 2 + quartic * (x - y) ^ 4 := by
    let rationalError := (candidate.eval (Gaussian.Cast.Path.ofCoordinate x)).re -
      (candidate.eval (Gaussian.Cast.Path.ofCoordinate y)).re -
      (integrand.eval (Gaussian.Cast.Path.ofCoordinate y)).re * (x - y)
    let polynomialError := Evaluation.scalarEval x primitive - Evaluation.scalarEval y primitive -
      Evaluation.scalarEval y polynomial * (x - y)
    let coefficient := multiplier * (integrand.eval (Gaussian.Cast.Path.ofCoordinate y)).re -
      Evaluation.scalarEval y polynomial
    have rationalTaylor : rationalError ^ 2 ≤ rationalRemainder * (x - y) ^ 4 := by
      have original := candidate.dense_remainder_sq_le numerator denominator numeratorOriginal denominatorOriginal
        numeratorDerivative denominatorDerivative numeratorDerivativeOriginal denominatorDerivativeOriginal
        interval values floor floorPositive lower candidateDefined xInside yInside
      rewrite [certificate.sound _ (integrandDefined y yInside) (candidateDefined y yInside)] at original
      exact original
    have polynomialTaylor : polynomialError ^ 2 ≤ polynomialRemainder * (x - y) ^ 4 := by
      have original := Taylor.taylor_error_sq_le table xInside yInside
      rewrite [Dense.eval, Dense.eval, polynomialDerivative] at original
      exact original
    have multiplied : (multiplier * rationalError) ^ 2 ≤
        multiplier ^ 2 * rationalRemainder * (x - y) ^ 4 := by
      exact (show (multiplier * rationalError) ^ 2 = multiplier ^ 2 * rationalError ^ 2 by ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct rationalTaylor
          (Arithmetic.sq_nonneg_direct multiplier)).trans_eq (by ring1))
    have errors : (multiplier * rationalError - polynomialError) ^ 2 ≤
        2 * (multiplier ^ 2 * rationalRemainder + polynomialRemainder) * (x - y) ^ 4 := by
      have original := Rat.Bounds.Square.add_sq_le_two (multiplier * rationalError) (-polynomialError)
      have same : (multiplier * rationalError + -polynomialError) ^ 2 =
          (multiplier * rationalError - polynomialError) ^ 2 := by ring1
      rewrite [same] at original
      exact original.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct multiplied
          ((show (-polynomialError) ^ 2 = polynomialError ^ 2 by ring1).trans_le polynomialTaylor))
        (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))
    have linear : (coefficient * (x - y)) ^ 2 ≤ bound * (x - y) ^ 2 := by
      exact (show (coefficient * (x - y)) ^ 2 = coefficient ^ 2 * (x - y) ^ 2 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (coefficientBound y yInside)
          (Arithmetic.sq_nonneg_direct (x - y)))
    have identity : scalar x - scalar y =
        (multiplier * rationalError - polynomialError) + coefficient * (x - y) := by
      dsimp only [scalar, rationalError, polynomialError, coefficient]
      ring1
    have squared := Rat.Bounds.Square.add_sq_le_two
      (multiplier * rationalError - polynomialError) (coefficient * (x - y))
    have estimate := squared.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct errors linear) (by decide : (0 : Rational) ≤ 2))
    have norm : Gaussian.Norm.Basic.normSq (value x - value y) = (scalar x - scalar y) ^ 2 := by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (scalar x - scalar y) * (scalar x - scalar y) + (0 - 0) * (0 - 0) = _
      ring1
    rewrite [norm, identity]
    exact estimate.trans_eq (by dsimp only [quartic]; ring1)
  have whole := Purelib.Approximation.Gaussian.Segment.Increment.remove_quartic value interval
    (2 * bound) quartic quarticNonnegative localBound finishInside startInside
  have integralReading : (Integral.definiteIntegral polynomial (Gaussian.Cast.Path.ofCoordinate start)
      (Gaussian.Cast.Path.ofCoordinate finish)).re =
      Evaluation.scalarEval finish primitive - Evaluation.scalarEval start primitive := by
    dsimp only [Integral.definiteIntegral]
    change (GaussianEvaluation.eval primitive (Gaussian.RationalEmbedding.ComplexLog.scalar finish) -
      GaussianEvaluation.eval primitive (Gaussian.RationalEmbedding.ComplexLog.scalar start)).re = _
    rewrite [GaussianEvaluation.eval_scalar, GaussianEvaluation.eval_scalar]
    rfl
  have identity : Gaussian.Norm.Basic.normSq (value finish - value start) =
      (multiplier * (candidate.increment (Gaussian.Cast.Path.ofCoordinate start)
          (Gaussian.Cast.Path.ofCoordinate finish)).re -
        (Integral.definiteIntegral polynomial (Gaussian.Cast.Path.ofCoordinate start)
          (Gaussian.Cast.Path.ofCoordinate finish)).re) ^ 2 := by
    rewrite [integralReading]
    rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (scalar finish - scalar start) * (scalar finish - scalar start) + (0 - 0) * (0 - 0) = _
    dsimp only [scalar, RationalPolynomial.increment, Gaussian.Basic.sub_re]
    ring1
  rewrite [identity] at whole
  exact whole

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.Primitive.Certificate

end
