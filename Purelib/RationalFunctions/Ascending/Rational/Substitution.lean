module

public import Purelib.RationalFunctions.Ascending.Rational.Arithmetic
public import Purelib.RationalFunctions.Ascending.Rational.Primitive
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Algebra.Field.ExplicitField
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original rational substitutions and differential pullbacks

A cleared Horner traversal uses the original rational map and retained tail
numerator and denominator. Original denominator domains prove every clearing
step and the final substituted quotient. The pullback multiplies this actual
substitution by the same map's quotient-rule tangent; supplied transformed
primitives use the original coefficient-recognition procedure.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)

namespace Substitution

/-- Advance one original ascending Horner coefficient using the retained original map and cleared tail. -/
@[expose] def step (coefficient : Rational) (map tail : RationalPolynomial) : RationalPolynomial :=
  let denominator := Basic.mul map.denominator tail.denominator
  let numerator := Basic.add (Basic.scale coefficient denominator) (Basic.mul map.numerator tail.numerator)
  ⟨numerator, denominator⟩

/-- One actual clearing step preserves the original map and retained tail denominator domains. -/
theorem step_defined (coefficient : Rational) (map tail : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (tailDefined : tail.Defined point) :
    (step coefficient map tail).Defined point := by
  dsimp only [Defined, step]
  rewrite [GaussianEvaluation.eval_mul]
  exact Gaussian.Field.mul_ne_zero_direct mapDefined tailDefined

/-- One actual clearing step reads the original coefficient plus original map value times retained tail value. -/
theorem step_eval (coefficient : Rational) (map tail : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (tailDefined : tail.Defined point) :
    (step coefficient map tail).eval point = Gaussian.Scale.scale coefficient 1 + map.eval point * tail.eval point := by
  have mapNumerator : map.eval point * GaussianEvaluation.eval map.denominator point =
      GaussianEvaluation.eval map.numerator point := ExplicitField.div_mul_cancel _ mapDefined
  have tailNumerator : tail.eval point * GaussianEvaluation.eval tail.denominator point =
      GaussianEvaluation.eval tail.numerator point := ExplicitField.div_mul_cancel _ tailDefined
  have scaled := Gaussian.Scale.scale_mul_right coefficient
    (GaussianEvaluation.eval map.denominator point * GaussianEvaluation.eval tail.denominator point) 1
  rewrite [Gaussian.Basic.mul_one] at scaled
  change (GaussianEvaluation.eval (Basic.add
      (Basic.scale coefficient (Basic.mul map.denominator tail.denominator))
      (Basic.mul map.numerator tail.numerator)) point /
      GaussianEvaluation.eval (Basic.mul map.denominator tail.denominator) point) = _
  rewrite [GaussianEvaluation.eval_add, GaussianEvaluation.eval_scale, GaussianEvaluation.eval_mul,
    GaussianEvaluation.eval_mul]
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct mapDefined tailDefined)
  rewrite [ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct mapDefined tailDefined)]
  rewrite [scaled, ← mapNumerator, ← tailNumerator]
  ring1

/-- Substitute the original rational map into an original ascending coefficient list with retained cleared tails. -/
@[expose] def coefficients (map : RationalPolynomial) : List Rational → RationalPolynomial
  | [] => ofPolynomial Basic.zero
  | coefficient :: remaining => step coefficient map (coefficients map remaining)

/-- Every original polynomial substitution has a clear retained denominator wherever the original rational map does. -/
theorem coefficients_defined (map : RationalPolynomial) (point : Canonical) (mapDefined : map.Defined point) :
    ∀ original, (coefficients map original).Defined point
  | [] => ofPolynomial_defined Basic.zero point
  | coefficient :: remaining =>
      step_defined coefficient map (coefficients map remaining) point mapDefined
        (coefficients_defined map point mapDefined remaining)

/-- Cleared Horner substitution reads the same original polynomial at the actual original rational map value. -/
theorem coefficients_eval (map : RationalPolynomial) (point : Canonical) (mapDefined : map.Defined point) :
    ∀ original, (coefficients map original).eval point = GaussianEvaluation.evalCoefficients (map.eval point) original
  | [] => ofPolynomial_eval Basic.zero point
  | coefficient :: remaining => by
      change (step coefficient map (coefficients map remaining)).eval point = _
      rewrite [step_eval coefficient map _ point mapDefined (coefficients_defined map point mapDefined remaining),
        coefficients_eval map point mapDefined remaining]
      rfl

end Substitution

/-- Substitute the original rational map into both original coefficient tables and divide the retained results. -/
@[expose] def compose (expression map : RationalPolynomial) : RationalPolynomial :=
  let numerator := Substitution.coefficients map expression.numerator.coefficients
  let denominator := Substitution.coefficients map expression.denominator.coefficients
  div numerator denominator

/-- The actual substituted quotient retains its domain from the original map and original mapped denominator. -/
theorem compose_defined (expression map : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (mappedDefined : expression.Defined (map.eval point)) :
    (compose expression map).Defined point := by
  apply div_defined _ _ point (Substitution.coefficients_defined map point mapDefined _)
  rewrite [Substitution.coefficients_eval map point mapDefined]
  exact mappedDefined

/-- The actual rational substitution reads the original expression at the same original mapped point. -/
theorem compose_eval (expression map : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (mappedDefined : expression.Defined (map.eval point)) :
    (compose expression map).eval point = expression.eval (map.eval point) := by
  have denominatorNonzero : (Substitution.coefficients map expression.denominator.coefficients).eval point ≠ 0 := by
    rewrite [Substitution.coefficients_eval map point mapDefined]
    exact mappedDefined
  dsimp only [compose]
  rewrite [div_eval _ _ point (Substitution.coefficients_defined map point mapDefined _)
    (Substitution.coefficients_defined map point mapDefined _) denominatorNonzero,
    Substitution.coefficients_eval map point mapDefined, Substitution.coefficients_eval map point mapDefined]
  rfl

/-- Compute the actual differential pullback from the original rational map tangent and integrand substitution. -/
@[expose] def pullback (integrand map : RationalPolynomial) : RationalPolynomial :=
  let tangent := map.derivative
  let substituted := compose integrand map
  mul tangent substituted

/-- The actual rational differential pullback is defined on the original map and mapped-integrand domain. -/
theorem pullback_defined (integrand map : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (mappedDefined : integrand.Defined (map.eval point)) :
    (pullback integrand map).Defined point :=
  mul_defined map.derivative (compose integrand map) point (map.derivative_defined point mapDefined)
    (compose_defined integrand map point mapDefined mappedDefined)

/-- The actual differential pullback reads the original map tangent times the original integrand at its mapped point. -/
theorem pullback_eval (integrand map : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (mappedDefined : integrand.Defined (map.eval point)) :
    (pullback integrand map).eval point = map.derivativeEval point * integrand.eval (map.eval point) := by
  dsimp only [pullback]
  rewrite [mul_eval _ _ point (map.derivative_defined point mapDefined)
    (compose_defined integrand map point mapDefined mappedDefined), derivative_eval,
    compose_eval integrand map point mapDefined mappedDefined]
  rfl

/-- Exact original primitive substitution keeps the actual ordered mapped endpoint difference. -/
theorem increment_compose (candidate map : RationalPolynomial) (start finish : Canonical)
    (startMapDefined : map.Defined start) (finishMapDefined : map.Defined finish)
    (startMappedDefined : candidate.Defined (map.eval start))
    (finishMappedDefined : candidate.Defined (map.eval finish)) :
    (compose candidate map).increment start finish = candidate.increment (map.eval start) (map.eval finish) := by
  dsimp only [increment]
  rewrite [compose_eval candidate map finish finishMapDefined finishMappedDefined,
    compose_eval candidate map start startMapDefined startMappedDefined]
  rfl

namespace Substitution

set_option genInjectivity false in
/-- Retain the actual transformed expressions with their same original integrand, candidate and rational-map owners. -/
structure Computation (integrand candidate map : RationalPolynomial) where
  /-- The retained actual differential pullback. -/
  pulled : RationalPolynomial
  /-- This is the pullback of the same original integrand by the same original map. -/
  pulled_eq : pulled = pullback integrand map
  /-- The retained actual substituted primitive candidate. -/
  substituted : RationalPolynomial
  /-- This is the same original candidate at that same original map. -/
  substituted_eq : substituted = compose candidate map

constructive_injectivity Computation

namespace Computation

/-- Compute and retain both actual transformed expressions once, indexed by their original inputs. -/
@[expose] def ofExpressions (integrand candidate map : RationalPolynomial) : Computation integrand candidate map :=
  let pulled := pullback integrand map
  let substituted := compose candidate map
  ⟨pulled, rfl, substituted, rfl⟩

/-- Check the same retained transformed candidate against the same retained actual differential pullback. -/
@[expose] def prepare {integrand candidate map : RationalPolynomial}
    (computation : Computation integrand candidate map) :
    Primitive.Preparation computation.pulled computation.substituted :=
  Primitive.prepare computation.pulled computation.substituted

/-- The retained actual pulled expression reads the original map tangent times the original mapped integrand. -/
theorem pullback_eval {integrand candidate map : RationalPolynomial} (computation : Computation integrand candidate map)
    (point : Canonical) (mapDefined : map.Defined point) (mappedDefined : integrand.Defined (map.eval point)) :
    computation.pulled.eval point = map.derivativeEval point * integrand.eval (map.eval point) := by
  rewrite [computation.pulled_eq]
  exact RationalPolynomial.pullback_eval integrand map point mapDefined mappedDefined

/-- The retained actual substituted primitive keeps the same original mapped ordered endpoints. -/
theorem increment_compose {integrand candidate map : RationalPolynomial}
    (computation : Computation integrand candidate map) (start finish : Canonical)
    (startMapDefined : map.Defined start) (finishMapDefined : map.Defined finish)
    (startMappedDefined : candidate.Defined (map.eval start))
    (finishMappedDefined : candidate.Defined (map.eval finish)) :
    computation.substituted.increment start finish = candidate.increment (map.eval start) (map.eval finish) := by
  rewrite [computation.substituted_eq]
  exact RationalPolynomial.increment_compose candidate map start finish startMapDefined finishMapDefined
    startMappedDefined finishMappedDefined

/-- A checked retained transformed primitive has the original differential pullback on its actual original domain. -/
theorem sound {integrand candidate map : RationalPolynomial}
    (computation : Computation integrand candidate map)
    (certificate : Primitive.Certificate computation.pulled computation.substituted)
    (point : Canonical) (mapDefined : map.Defined point)
    (integrandDefined : integrand.Defined (map.eval point)) (candidateDefined : candidate.Defined (map.eval point)) :
    computation.substituted.derivativeEval point = map.derivativeEval point * integrand.eval (map.eval point) := by
  have pulledDefined : computation.pulled.Defined point := by
    rewrite [computation.pulled_eq]
    exact pullback_defined integrand map point mapDefined integrandDefined
  have substitutedDefined : computation.substituted.Defined point := by
    rewrite [computation.substituted_eq]
    exact compose_defined candidate map point mapDefined candidateDefined
  exact (certificate.sound point pulledDefined substitutedDefined).trans
    (computation.pullback_eval point mapDefined integrandDefined)

end Computation

/-- The original substitution computation paired with recognition of its same retained transformed expressions. -/
abbrev Preparation (integrand candidate map : RationalPolynomial) :=
  (computation : Computation integrand candidate map) ×'
    Primitive.Preparation computation.pulled computation.substituted

/-- Compute both original transformed expressions once and return recognition indexed by those same retained caches. -/
@[expose] def prepare (integrand candidate map : RationalPolynomial) : Preparation integrand candidate map :=
  let computation := Computation.ofExpressions integrand candidate map
  ⟨computation, computation.prepare⟩

namespace Preparation

/-- The same original transformed primitive recognition is successful. -/
@[expose] def Accepted {integrand candidate map : RationalPolynomial}
    (result : Preparation integrand candidate map) : Prop := result.2.Accepted

/-- The retained transformed recognition outcome has executable success decidability. -/
instance {integrand candidate map : RationalPolynomial} (result : Preparation integrand candidate map) :
    Decidable result.Accepted := inferInstanceAs (Decidable result.2.Accepted)

/-- Adopt the retained successful transformed primitive certificate without rebuilding either transformed expression. -/
@[expose] def certificate {integrand candidate map : RationalPolynomial}
    (result : Preparation integrand candidate map) (accepted : result.Accepted) :
    Primitive.Certificate result.1.pulled result.1.substituted := result.2.certificate accepted

end Preparation

end Substitution

/-- One cleared Horner step differentiates the same retained rational product. -/
private theorem step_derivativeEval (coefficient : Rational) (map tail : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (tailDefined : tail.Defined point) :
    (Substitution.step coefficient map tail).derivativeEval point =
      map.derivativeEval point * tail.eval point + map.eval point * tail.derivativeEval point := by
  have product : (Substitution.step coefficient map tail).derivativeEval point =
      (mul map tail).derivativeEval point := by
    dsimp only [Substitution.step, derivativeEval, mul]
    rewrite [GaussianEvaluation.eval_eq_of_coefficientwise
      (Derivative.derivative_add (Basic.scale coefficient (Basic.mul map.denominator tail.denominator))
        (Basic.mul map.numerator tail.numerator)) point,
      GaussianEvaluation.eval_add,
      GaussianEvaluation.eval_eq_of_coefficientwise
        (Derivative.derivative_scale coefficient (Basic.mul map.denominator tail.denominator)) point,
      GaussianEvaluation.eval_scale, GaussianEvaluation.eval_add, GaussianEvaluation.eval_scale]
    apply congrArg (fun numerator : Canonical => numerator /
      (GaussianEvaluation.eval (Basic.mul map.denominator tail.denominator) point *
        GaussianEvaluation.eval (Basic.mul map.denominator tail.denominator) point))
    apply Gaussian.Basic.ext
    all_goals simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im]
    all_goals ring1
  exact product.trans (mul_derivativeEval map tail point mapDefined tailDefined)

/-- The original finite derivative table reads the product rule of one polynomial Horner clause. -/
private theorem polynomial_horner_derivative (coefficient : Rational) (tail : List Rational) (point : Canonical) :
    GaussianEvaluation.eval (Derivative.derivative ⟨coefficient :: tail⟩) point =
      GaussianEvaluation.eval ⟨tail⟩ point +
        point * GaussianEvaluation.eval (Derivative.derivative ⟨tail⟩) point := by
  cases tail with
  | nil =>
    change (0 : Canonical) = 0 + point * 0
    rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    rfl
  | cons head remaining =>
    change Gaussian.Scale.scale ((1 : Rational) * head) 1 +
      point * GaussianEvaluation.evalCoefficients point (Derivative.derivativeFrom 2 remaining) =
        (Gaussian.Scale.scale head 1 + point * GaussianEvaluation.evalCoefficients point remaining) +
          point * GaussianEvaluation.evalCoefficients point (Derivative.derivativeFrom 1 remaining)
    rewrite [Purelib.Data.Rat.Fraction.Field.one_mul,
      Derivative.derivativeFrom_succ_eq_add 1 remaining, GaussianEvaluation.eval_addCoefficients]
    ring1

/-- The retained cleared Horner traversal has its genuine polynomial chain derivative. -/
private theorem coefficients_derivativeEval (map : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) : ∀ coefficients : List Rational,
    (Substitution.coefficients map coefficients).derivativeEval point =
      GaussianEvaluation.eval (Derivative.derivative ⟨coefficients⟩) (map.eval point) * map.derivativeEval point
  | [] => by
    change (ofPolynomial Basic.zero).derivativeEval point = _
    rewrite [ofPolynomial_derivativeEval]
    change (0 : Canonical) = 0 * map.derivativeEval point
    exact (Gaussian.Basic.zero_mul _).symm
  | coefficient :: remaining => by
    change (Substitution.step coefficient map (Substitution.coefficients map remaining)).derivativeEval point = _
    rewrite [step_derivativeEval coefficient map _ point mapDefined
      (Substitution.coefficients_defined map point mapDefined remaining),
      coefficients_derivativeEval map point mapDefined remaining,
      Substitution.coefficients_eval map point mapDefined remaining,
      polynomial_horner_derivative coefficient remaining (map.eval point)]
    dsimp only [GaussianEvaluation.eval]
    ring1

/-- Actual quotient tables differentiate by the quotient rule on both retained denominator domains. -/
private theorem div_derivativeEval (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point)
    (rightNonzero : right.eval point ≠ 0) :
    (div left right).derivativeEval point =
      (left.derivativeEval point * right.eval point - left.eval point * right.derivativeEval point) /
        (right.eval point * right.eval point) := by
  let ln := GaussianEvaluation.eval left.numerator point
  let ld := GaussianEvaluation.eval left.denominator point
  let rn := GaussianEvaluation.eval right.numerator point
  let rd := GaussianEvaluation.eval right.denominator point
  let ln' := GaussianEvaluation.eval (Derivative.derivative left.numerator) point
  let ld' := GaussianEvaluation.eval (Derivative.derivative left.denominator) point
  let rn' := GaussianEvaluation.eval (Derivative.derivative right.numerator) point
  let rd' := GaussianEvaluation.eval (Derivative.derivative right.denominator) point
  have numeratorNonzero := right.numerator_nonzero point rightNonzero
  have denominatorNonzero := Gaussian.Field.mul_ne_zero_direct leftDefined numeratorNonzero
  have common := Gaussian.Field.mul_ne_zero_direct denominatorNonzero denominatorNonzero
  have leftSquare := Gaussian.Field.mul_ne_zero_direct leftDefined leftDefined
  have rightSquare := Gaussian.Field.mul_ne_zero_direct rightDefined rightDefined
  have quotientSquare := Gaussian.Field.mul_ne_zero_direct rightNonzero rightNonzero
  have numeratorDerivative : GaussianEvaluation.eval
      (Derivative.derivative (Basic.mul left.numerator right.denominator)) point = ln' * rd + ln * rd' := by
    rewrite [GaussianEvaluation.eval_eq_of_coefficientwise
      (Derivative.derivative_mul left.numerator right.denominator) point,
      GaussianEvaluation.eval_add, GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
    rfl
  have denominatorDerivative : GaussianEvaluation.eval
      (Derivative.derivative (Basic.mul left.denominator right.numerator)) point = ld' * rn + ld * rn' := by
    rewrite [GaussianEvaluation.eval_eq_of_coefficientwise
      (Derivative.derivative_mul left.denominator right.numerator) point,
      GaussianEvaluation.eval_add, GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
    rfl
  have leftValue : left.eval point * ld = ln := ExplicitField.div_mul_cancel _ leftDefined
  have rightValue : right.eval point * rd = rn := ExplicitField.div_mul_cancel _ rightDefined
  have leftDerivative : left.derivativeEval point * (ld * ld) = ln' * ld - ln * ld' :=
    ExplicitField.div_mul_cancel _ leftSquare
  have rightDerivative : right.derivativeEval point * (rd * rd) = rn' * rd - rn * rd' :=
    ExplicitField.div_mul_cancel _ rightSquare
  have actualClear : (div left right).derivativeEval point * ((ld * rn) * (ld * rn)) =
      (ln' * rd + ln * rd') * (ld * rn) - (ln * rd) * (ld' * rn + ld * rn') := by
    dsimp only [derivativeEval, div]
    rewrite [numeratorDerivative, denominatorDerivative, GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
    exact ExplicitField.div_mul_cancel _ common
  have ruleClear :
      ((left.derivativeEval point * right.eval point - left.eval point * right.derivativeEval point) /
        (right.eval point * right.eval point)) * ((ld * rn) * (ld * rn)) =
      (ln' * ld - ln * ld') * rn * rd - ln * ld * (rn' * rd - rn * rd') := by
    calc
      _ = (((left.derivativeEval point * right.eval point - left.eval point * right.derivativeEval point) /
          (right.eval point * right.eval point)) * (right.eval point * right.eval point)) *
            ((ld * rd) * (ld * rd)) := by
        rewrite [← rightValue]
        ring1
      _ = (left.derivativeEval point * right.eval point - left.eval point * right.derivativeEval point) *
          ((ld * rd) * (ld * rd)) := by rewrite [ExplicitField.div_mul_cancel _ quotientSquare]; rfl
      _ = (left.derivativeEval point * (ld * ld)) * (right.eval point * rd) * rd -
          (left.eval point * ld) * ld * (right.derivativeEval point * (rd * rd)) := by ring1
      _ = _ := by rewrite [leftDerivative, rightDerivative, leftValue, rightValue]; rfl
  apply Gaussian.Field.mul_right_cancel_of_ne common
  exact actualClear.trans ((show
    (ln' * rd + ln * rd') * (ld * rn) - (ln * rd) * (ld' * rn + ld * rn') =
      (ln' * ld - ln * ld') * rn * rd - ln * ld * (rn' * rd - rn * rd') by ring1).trans ruleClear.symm)

/-- The original cleared rational composition has the chain derivative on both original domains.

Formal differentiation follows the same retained Horner coefficient tables
and their quotient construction. The original inner denominator and mapped
outer denominator remain explicit, including for signed or zero derivatives;
no pointwise value equation is differentiated.
-/
theorem compose_derivativeEval (expression map : RationalPolynomial) (point : Canonical)
    (mapDefined : map.Defined point) (mappedDefined : expression.Defined (map.eval point)) :
    (compose expression map).derivativeEval point =
      expression.derivativeEval (map.eval point) * map.derivativeEval point := by
  have denominatorNonzero :
      (Substitution.coefficients map expression.denominator.coefficients).eval point ≠ 0 := by
    rewrite [Substitution.coefficients_eval map point mapDefined]
    exact mappedDefined
  change (div (Substitution.coefficients map expression.numerator.coefficients)
    (Substitution.coefficients map expression.denominator.coefficients)).derivativeEval point = _
  rewrite [div_derivativeEval _ _ point
      (Substitution.coefficients_defined map point mapDefined _)
      (Substitution.coefficients_defined map point mapDefined _) denominatorNonzero,
    coefficients_derivativeEval map point mapDefined expression.numerator.coefficients,
    coefficients_derivativeEval map point mapDefined expression.denominator.coefficients,
    Substitution.coefficients_eval map point mapDefined expression.numerator.coefficients,
    Substitution.coefficients_eval map point mapDefined expression.denominator.coefficients]
  let n := GaussianEvaluation.eval expression.numerator (map.eval point)
  let d := GaussianEvaluation.eval expression.denominator (map.eval point)
  let dn := GaussianEvaluation.eval (Derivative.derivative expression.numerator) (map.eval point)
  let dd := GaussianEvaluation.eval (Derivative.derivative expression.denominator) (map.eval point)
  let speed := map.derivativeEval point
  have square := Gaussian.Field.mul_ne_zero_direct mappedDefined mappedDefined
  have outerJet : expression.derivativeEval (map.eval point) * (d * d) = dn * d - n * dd :=
    ExplicitField.div_mul_cancel _ square
  apply Gaussian.Field.mul_right_cancel_of_ne square
  calc
    _ = (dn * speed) * d - n * (dd * speed) := ExplicitField.div_mul_cancel _ square
    _ = (expression.derivativeEval (map.eval point) * (d * d)) * speed := by rewrite [outerJet]; ring1
    _ = _ := by ring1

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
