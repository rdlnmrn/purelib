module

public import Purelib.Examples.RationalFunctions.ReversingChart
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Pullback
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Tactic.Ring

/-!
# Original rational chart pullback source

The cached coefficients, bounds, finite polynomial tables and source program
retain the original reversing chart and its signed differential.
-/

public section

namespace Purelib.Examples.RationalFunctions.ReversingChart.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian

/-- The target one-form retains its actual ordinate coefficient and actual zero coefficient. -/
@[expose] def targetForms : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.coordinate 1) (.cons (RationalFunction.constant 0) .nil)

/-- The target partials are materialized once from their same original coefficient occurrences. -/
@[expose] def targetPartials : FirstDerivatives :=
  .cons (.cons ((targetForms.get 0).derivative 0) (.cons ((targetForms.get 1).derivative 0) .nil))
    (.cons (.cons ((targetForms.get 0).derivative 1) (.cons ((targetForms.get 1).derivative 1) .nil)) .nil)

/-- Each target partial consumes its exact original coefficient owner. -/
theorem targetOriginal (direction component : Fin 2) :
    (targetPartials.get direction).get component = (targetForms.get component).derivative direction := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> rcases positions component with rfl | rfl <;> rfl

/-- The original target curl retains its two actual cross-partial occurrences. -/
@[expose] def targetCurl := RationalFunction.sub ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0)

/-- Retain both actual rational coefficient compositions before contraction. -/
@[expose] def composed := composeForm map targetForms

/-- The source coefficients are the actual original map-bank contraction, not replacement simplified quotients. -/
@[expose] def forms := pullbackForm expressions composed

/-- Both original source cross partials are computed once from those same contracted coefficients. -/
@[expose] def partials : VectorData (RationalFunction 2) 2 :=
  .cons ((forms.get 0).derivative 1) (.cons ((forms.get 1).derivative 0) .nil)

/-- The actual pulled density consumes the retained original source partial bank. -/
@[expose] def density := RationalFunction.sub (partials.get 1) (partials.get 0)

/-- Exact canonical coefficient readback retains the actual original pulled numerator. -/
theorem first_numerator (point : Canonical) :
    (forms.get 0).numerator.eval (environment point) = -point.im := by
  have same : (forms.get 0).numerator.terms = (Sparse.neg (Sparse.atom 1) : Sparse Rational 2).terms := by decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) same, Sparse.eval_neg, Sparse.eval_atom]
  rfl

/-- The second actual pulled numerator is exactly zero, including its original coefficient representation. -/
theorem second_numerator (point : Canonical) :
    (forms.get 1).numerator.eval (environment point) = 0 := by
  have same : (forms.get 1).numerator.terms = (Sparse.constant 0 : Sparse Rational 2).terms := by decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- Both actual contracted denominators retain the same genuine squared linear polynomial. -/
theorem source_denominator (point : Canonical) (direction : Fin 2) :
    (forms.get direction).denominator.eval (environment point) = (1 + point.re) ^ 2 := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have actual : (forms.get direction).denominator.terms = (Sparse.pow denominator 2).terms := by
    rcases positions direction with rfl | rfl <;> decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) actual, Sparse.eval_pow]
  change (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval (environment point) ^ 2 = _
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The original horizontal cross-numerator partial is exactly minus one. -/
private theorem first_partial (point : Canonical) :
    ((forms.get 0).numerator.derivative 1).eval (environment point) = -1 := by
  have same : ((forms.get 0).numerator.derivative 1).terms = (Sparse.constant (-1) : Sparse Rational 2).terms :=
    by decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- The actual vertical cross-numerator partial is exactly zero. -/
private theorem second_partial (point : Canonical) :
    ((forms.get 1).numerator.derivative 0).eval (environment point) = 0 := by
  have same : ((forms.get 1).numerator.derivative 0).terms = (Sparse.constant 0 : Sparse Rational 2).terms := by decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- The original first denominator's selected ordinate partial is zero. -/
private theorem first_denominator_partial (point : Canonical) :
    ((forms.get 0).denominator.derivative 1).eval (environment point) = 0 := by
  have same : ((forms.get 0).denominator.derivative 1).terms = (Sparse.constant 0 : Sparse Rational 2).terms :=
    by decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- The actual second denominator's selected abscissa partial reads twice the original linear denominator. -/
private theorem second_denominator_partial (point : Canonical) :
    ((forms.get 1).denominator.derivative 0).eval (environment point) = 2 * (1 + point.re) := by
  have same : ((forms.get 1).denominator.derivative 0).terms =
      (Sparse.mul (Sparse.constant 2) denominator).terms := by decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) same, Sparse.eval_mul, Sparse.eval_constant]
  change 2 * (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval (environment point) = _
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The two original image coefficients remain defined throughout every actual map image. -/
theorem target_defined (point : Canonical) (_ : box.Contains point) (component : Fin 2) :
    (targetForms.get component).Defined (Point.environment (map.eval ⟨point.re, point.im⟩)) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions component with rfl | rfl <;> exact RationalFunction.defined_ofPolynomial _ _

/-- The actual original target curl reads minus one at every actual image. -/
private theorem target_curl_value (point : Point Rational) : targetCurl.eval (Point.environment point) = -1 := by
  have top : targetCurl.numerator.terms = (Sparse.constant (-1) : Sparse Rational 2).terms := by decide
  have bottom : targetCurl.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
  change targetCurl.numerator.eval _ / targetCurl.denominator.eval _ = _
  rewrite [Sparse.eval_eq_of_terms_eq (Point.environment point) top, Sparse.eval_constant,
    Sparse.eval_eq_of_terms_eq (Point.environment point) bottom, Sparse.eval_constant]
  decide

/-- The actual source density is derived from the signed target curl and genuine original Jacobian. -/
private theorem density_pullback (point : Canonical) (inside : box.Contains point) :
    density.eval (environment point) = targetCurl.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (environment point) :=
  pullbackForm_curl_eval expressions (composeForm_original map targetForms) ⟨point.re, point.im⟩
    (map_defined point inside) (target_defined point inside) targetPartials targetOriginal
    partials rfl rfl density targetCurl rfl rfl

/-- The same derived original density is positive and genuinely varies along the source box. -/
theorem density_value (point : Canonical) (inside : box.Contains point) :
    density.eval (environment point) = 1 / (1 + point.re) ^ 2 := by
  rewrite [density_pullback point inside, target_curl_value, determinant_value point inside]
  ring1

/-- Genuine whole-box bounds on the retained raw numerator, denominator and partials. -/
private theorem raw_bounds (point : Canonical) (inside : box.Contains point) :
    1 ≤ ((1 + point.re) ^ 2) ^ 2 ∧ ((1 + point.re) ^ 2) ^ 2 ≤ 16 ∧
      (-point.im) ^ 2 ≤ 4 ∧ (2 * (1 + point.re)) ^ 2 ≤ 16 := by
  have linear := linear_bounds point inside
  have squareLower := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) linear.1 2
  have squareUpper := Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans linear.1) linear.2 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (show (1 : Rational) = (1 ^ 2) ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct 1) squareLower 2)
  · exact (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct _) squareUpper 2).trans_eq (by decide)
  · calc
      _ = point.im ^ 2 := by ring1
      _ ≤ (2 : Rational) ^ 2 := Arithmetic.pow_le_pow_direct inside.2.2.1 inside.2.2.2 2
      _ = _ := by decide
  · have lower := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      ((by decide : (0 : Rational) ≤ 1).trans linear.1)
    have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct linear.2 (by decide : (0 : Rational) ≤ 2)
    exact (Arithmetic.pow_le_pow_direct lower upper 2).trans_eq (by decide)

/-- The actual horizontal raw bound bank retains its ordinate derivative direction. -/
@[expose] def firstData : VectorData Rational 5 := .cons 1 (.cons 16 (.cons 4 (.cons 1 (.cons 0 .nil))))

/-- The second raw bank keeps the nonconstant denominator's genuine abscissa derivative bound. -/
@[expose] def secondData : VectorData Rational 5 := .cons 1 (.cons 16 (.cons 0 (.cons 0 (.cons 16 .nil))))

/-- Both original bound occurrences retain their true coordinate order. -/
@[expose] def data : VectorData (VectorData Rational 5) 2 := .cons firstData (.cons secondData .nil)

/-- Actual all-box coefficient and partial inequalities certify both original pullback expressions. -/
theorem bounds : Family.ReciprocalBounds box forms data := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro point inside
    have actual := raw_bounds point inside
    change 1 ≤ (forms.get 0).denominator.eval (environment point) ^ 2 ∧
      (forms.get 0).denominator.eval (environment point) ^ 2 ≤ 16 ∧
      (forms.get 0).numerator.eval (environment point) ^ 2 ≤ 4 ∧
      ((forms.get 0).numerator.derivative 1).eval (environment point) ^ 2 ≤ 1 ∧
      ((forms.get 0).denominator.derivative 1).eval (environment point) ^ 2 ≤ 0
    rewrite [source_denominator, first_numerator, first_partial, first_denominator_partial]
    exact ⟨actual.1, actual.2.1, actual.2.2.1, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro point inside
    have actual := raw_bounds point inside
    change 1 ≤ (forms.get 1).denominator.eval (environment point) ^ 2 ∧
      (forms.get 1).denominator.eval (environment point) ^ 2 ≤ 16 ∧
      (forms.get 1).numerator.eval (environment point) ^ 2 ≤ 0 ∧
      ((forms.get 1).numerator.derivative 0).eval (environment point) ^ 2 ≤ 0 ∧
      ((forms.get 1).denominator.derivative 0).eval (environment point) ^ 2 ≤ 16
    rewrite [source_denominator, second_numerator, second_partial, second_denominator_partial]
    exact ⟨actual.1, actual.2.1, by decide, by decide, actual.2.2.2⟩

/-- The actual shared raw denominator contributes one retained contraction parameter. -/
@[expose] def parameter := Reciprocal.parameter (forms.get 0) 16

/-- Both exact parameter occurrences consume that same original denominator cache. -/
@[expose] def parameters : VectorData (Sparse Rational 2) 2 := .cons parameter (.cons parameter .nil)

/-- Retain the actual horizontal numerator factor before producing any stage. -/
@[expose] def firstFactor := Reciprocal.scaledNumerator (forms.get 0) 16

/-- Retain the distinct original vertical numerator factor, including its exact zero owner. -/
@[expose] def secondFactor := Reciprocal.scaledNumerator (forms.get 1) 16

/-- Both original numerator factors remain ordered retained cache occurrences. -/
@[expose] def numerators : VectorData (Sparse Rational 2) 2 := .cons firstFactor (.cons secondFactor .nil)

/-- The stored parameter bank has its exact original reciprocal-model provenance. -/
theorem parameter_eq (direction : Fin 2) : parameters.get direction =
    Reciprocal.parameter (forms.get direction) ((data.get direction).get 1) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> rfl

/-- Both actual numerator factors retain the same original coefficient and upper bound. -/
theorem numerator_eq (direction : Fin 2) : numerators.get direction =
    Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> rfl

/-- The common quantitative contraction block is computed once from the actual uniform squared bounds. -/
@[expose] def block := Geometric.Contraction.block (firstData.get 0) (firstData.get 1)

/-- Each stage shares one original reciprocal prefix between both actual pulled coefficient tables. -/
@[expose] def tables (stage : Nat) : VectorData (Sparse Rational 2) 2 :=
  let summation := Sparse.Geometric.sum parameter (block * (2 * stage + 2))
  .cons (Sparse.mul firstFactor summation) (.cons (Sparse.mul secondFactor summation) .nil)

/-- The horizontal coefficient family reads its actual retained stage pair. -/
@[expose] def horizontal (stage : Nat) := (tables stage).get 0

/-- The vertical coefficient family reads the other actual retained stage occurrence. -/
@[expose] def vertical (stage : Nat) := (tables stage).get 1

/-- Every supplied stage has the exact original finite prefix and cache readback. -/
theorem models : Family.ReciprocalModels forms data parameters numerators parameter_eq numerator_eq
    horizontal vertical := by
  constructor <;> intro stage <;> rfl

/-- Cache all four original side restrictions after computing the actual coefficient table pair once. -/
@[expose] def boundaries (stage : Nat) : PolynomialBoundary box (horizontal stage) (vertical stage) :=
  let original := tables stage
  PolynomialBoundary.ofPolynomials box (original.get 0) (original.get 1)

/-- The original source cross-partial bank is exactly the actual contracted coefficient derivative bank. -/
theorem partials_eq : Family.CurlPartials forms partials := ⟨rfl, rfl⟩

/-- Actual curl residuals derive coherence for the original finite boundary family. -/
theorem coherent : Family.Coherent boundaries (Family.reciprocalProgramScale box data) :=
  Family.reciprocal_coherent boundaries bounds models partials_eq density rfl

/-- Construct the original area program from the same actual family and derived coherence. -/
@[expose] def areaProgram : CachedProgram := Family.program boundaries (Family.reciprocalProgramScale box data)
  (Family.reciprocalProgramScale_nonnegative bounds) coherent

/-- The original program integrates the genuine original pulled curl with the true whole-box payment. -/
theorem integrates : Family.Integrates boundaries (fun point => density.eval (environment point))
    (Family.reciprocalCurlScale data) areaProgram :=
  Family.Integrates.ofProgram boundaries _ _ (Family.reciprocalCurlScale_nonnegative bounds)
    (Family.reciprocalProgramScale box data) (Family.reciprocalProgramScale_nonnegative bounds) coherent
    (Family.reciprocalCurlScale_le_programScale bounds) areaProgram rfl
    (Family.reciprocal_curl_error_le bounds models partials_eq density rfl)

end Purelib.Examples.RationalFunctions.ReversingChart.Source
