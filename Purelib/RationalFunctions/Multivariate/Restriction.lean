module

public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Polynomial.Multivariate.Rational.Restriction
public import Purelib.RationalFunctions.Ascending.Rational.Primitive
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original coordinate-line rational restrictions and partial FTC

Each restriction adopts the existing horizontal or vertical restrictions
of the same original numerator and denominator into the existing univariate
rational-expression owner. Their domains and actual quotient derivatives
read the original bivariate expression and its coordinate partial. Original
primitive certificates and guarded secant increments therefore retain their
actual coordinate-line integrand, coefficient caches and ordered endpoints.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Restrict the original numerator and denominator caches to the actual horizontal coordinate line. -/
@[expose] def horizontal (expression : RationalFunction 2) (ordinate : Rational) : RationalPolynomial :=
  let numerator := Sparse.horizontal ordinate expression.numerator
  let denominator := Sparse.horizontal ordinate expression.denominator
  ⟨numerator, denominator⟩

/-- Restrict the original numerator and denominator caches to the actual vertical coordinate line. -/
@[expose] def vertical (expression : RationalFunction 2) (abscissa : Rational) : RationalPolynomial :=
  let numerator := Sparse.vertical abscissa expression.numerator
  let denominator := Sparse.vertical abscissa expression.denominator
  ⟨numerator, denominator⟩

/-- Real-axis inclusion retains exactly the original scalar nonzero-denominator condition. -/
private theorem real_nonzero (value : Rational) : (⟨value, 0⟩ : Canonical) ≠ 0 ↔ value ≠ 0 := by
  constructor
  · intro nonzero scalarZero
    apply nonzero
    exact Basic.ext scalarZero rfl
  · intro nonzero gaussianZero
    exact nonzero (congrArg Basic.re gaussianZero)

/-- The horizontal restriction has exactly the same original denominator domain at the actual line point. -/
theorem horizontal_defined (expression : RationalFunction 2) (ordinate abscissa : Rational) :
    (expression.horizontal ordinate).Defined ⟨abscissa, 0⟩ ↔
      expression.Defined (fun index => if index.val = 0 then abscissa else ordinate) := by
  dsimp only [horizontal, RationalPolynomial.Defined, Defined]
  rewrite [Sparse.horizontal_eval]
  exact real_nonzero _

/-- The vertical restriction has exactly the same original denominator domain at the actual line point. -/
theorem vertical_defined (expression : RationalFunction 2) (abscissa ordinate : Rational) :
    (expression.vertical abscissa).Defined ⟨ordinate, 0⟩ ↔
      expression.Defined (fun index => if index.val = 0 then abscissa else ordinate) := by
  dsimp only [vertical, RationalPolynomial.Defined, Defined]
  rewrite [Sparse.vertical_eval]
  exact real_nonzero _

/-- The original horizontal restricted quotient reads the same actual bivariate numerator and denominator. -/
theorem horizontal_eval (expression : RationalFunction 2) (ordinate abscissa : Rational)
    (defined : expression.Defined (fun index => if index.val = 0 then abscissa else ordinate)) :
    (expression.horizontal ordinate).eval ⟨abscissa, 0⟩ =
      ⟨expression.eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  dsimp only [horizontal, RationalPolynomial.eval, eval]
  rewrite [Sparse.horizontal_eval, Sparse.horizontal_eval]
  exact (RationalEmbedding.coordinate_div _ _ defined).symm

/-- The original vertical restricted quotient reads the same actual bivariate numerator and denominator. -/
theorem vertical_eval (expression : RationalFunction 2) (abscissa ordinate : Rational)
    (defined : expression.Defined (fun index => if index.val = 0 then abscissa else ordinate)) :
    (expression.vertical abscissa).eval ⟨ordinate, 0⟩ =
      ⟨expression.eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  dsimp only [vertical, RationalPolynomial.eval, eval]
  rewrite [Sparse.vertical_eval, Sparse.vertical_eval]
  exact (RationalEmbedding.coordinate_div _ _ defined).symm

/-- Real-axis quotient-rule evaluation retains the original four scalar coefficient readings. -/
private theorem real_quotient_derivative (numerator denominator numeratorPartial denominatorPartial : Rational)
    (defined : denominator ≠ 0) :
    ((⟨numeratorPartial, 0⟩ : Canonical) * ⟨denominator, 0⟩ -
      ⟨numerator, 0⟩ * ⟨denominatorPartial, 0⟩) / (⟨denominator, 0⟩ * ⟨denominator, 0⟩) =
      ⟨(numeratorPartial * denominator - numerator * denominatorPartial) / (denominator * denominator), 0⟩ := by
  have upper : (⟨numeratorPartial, 0⟩ : Canonical) * ⟨denominator, 0⟩ -
      ⟨numerator, 0⟩ * ⟨denominatorPartial, 0⟩ =
        ⟨numeratorPartial * denominator - numerator * denominatorPartial, 0⟩ := by
    apply Basic.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1
  have lower : (⟨denominator, 0⟩ : Canonical) * ⟨denominator, 0⟩ = ⟨denominator * denominator, 0⟩ := by
    apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im] <;> ring1
  rewrite [upper, lower]
  exact (RationalEmbedding.coordinate_div _ _ (Fraction.Field.mul_ne_zero_direct defined defined)).symm

/-- The genuine univariate derivative of the same horizontal restricted quotient reads its actual first partial. -/
theorem horizontal_derivative_eval (expression : RationalFunction 2) (ordinate abscissa : Rational)
    (defined : expression.Defined (fun index => if index.val = 0 then abscissa else ordinate)) :
    (expression.horizontal ordinate).derivativeEval ⟨abscissa, 0⟩ =
      ⟨(expression.derivative 0).eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  rewrite [eval_derivative]
  dsimp only [horizontal, RationalPolynomial.derivativeEval]
  rewrite [Sparse.horizontal_derivative_eval, Sparse.horizontal_derivative_eval,
    Sparse.horizontal_eval, Sparse.horizontal_eval]
  exact real_quotient_derivative _ _ _ _ defined

/-- The genuine univariate derivative of the same vertical restricted quotient reads its actual second partial. -/
theorem vertical_derivative_eval (expression : RationalFunction 2) (abscissa ordinate : Rational)
    (defined : expression.Defined (fun index => if index.val = 0 then abscissa else ordinate)) :
    (expression.vertical abscissa).derivativeEval ⟨ordinate, 0⟩ =
      ⟨(expression.derivative 1).eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  rewrite [eval_derivative]
  dsimp only [vertical, RationalPolynomial.derivativeEval]
  rewrite [Sparse.vertical_derivative_eval, Sparse.vertical_derivative_eval,
    Sparse.vertical_eval, Sparse.vertical_eval]
  exact real_quotient_derivative _ _ _ _ defined

/-- A supplied original horizontal primitive certificate admits the actual original bivariate coordinate partial. -/
theorem horizontal_primitive (expression : RationalFunction 2) (ordinate : Rational) (integrand : RationalPolynomial)
    (certificate : RationalPolynomial.Primitive.Certificate integrand (expression.horizontal ordinate))
    (abscissa : Rational) (defined : expression.Defined (fun index => if index.val = 0 then abscissa else ordinate))
    (integrandDefined : integrand.Defined ⟨abscissa, 0⟩) :
    integrand.eval ⟨abscissa, 0⟩ =
      ⟨(expression.derivative 0).eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ :=
  (certificate.sound _ integrandDefined ((expression.horizontal_defined ordinate abscissa).mpr defined)).symm.trans
    (expression.horizontal_derivative_eval ordinate abscissa defined)

/-- A supplied original vertical primitive certificate admits the actual original bivariate coordinate partial. -/
theorem vertical_primitive (expression : RationalFunction 2) (abscissa : Rational) (integrand : RationalPolynomial)
    (certificate : RationalPolynomial.Primitive.Certificate integrand (expression.vertical abscissa))
    (ordinate : Rational) (defined : expression.Defined (fun index => if index.val = 0 then abscissa else ordinate))
    (integrandDefined : integrand.Defined ⟨ordinate, 0⟩) :
    integrand.eval ⟨ordinate, 0⟩ =
      ⟨(expression.derivative 1).eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ :=
  (certificate.sound _ integrandDefined ((expression.vertical_defined abscissa ordinate).mpr defined)).symm.trans
    (expression.vertical_derivative_eval abscissa ordinate defined)

/-- Horizontal endpoint subtraction retains both original coordinate-line denominator witnesses in its secant FTC. -/
theorem horizontal_increment_factor (expression : RationalFunction 2) (ordinate start finish : Rational)
    (startDefined : expression.Defined (fun index => if index.val = 0 then start else ordinate))
    (finishDefined : expression.Defined (fun index => if index.val = 0 then finish else ordinate)) :
    (⟨expression.eval (fun index => if index.val = 0 then finish else ordinate), 0⟩ : Canonical) -
        ⟨expression.eval (fun index => if index.val = 0 then start else ordinate), 0⟩ =
      ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) *
        (expression.horizontal ordinate).kernel ⟨finish, 0⟩ ⟨start, 0⟩ := by
  have original := (expression.horizontal ordinate).increment_factor ⟨start, 0⟩ ⟨finish, 0⟩
    ((expression.horizontal_defined ordinate start).mpr startDefined)
    ((expression.horizontal_defined ordinate finish).mpr finishDefined)
  dsimp only [RationalPolynomial.increment] at original
  rewrite [horizontal_eval _ _ _ finishDefined, horizontal_eval _ _ _ startDefined] at original
  exact original

/-- Vertical endpoint subtraction is the actual original coordinate-line secant FTC with both denominator witnesses. -/
theorem vertical_increment_factor (expression : RationalFunction 2) (abscissa start finish : Rational)
    (startDefined : expression.Defined (fun index => if index.val = 0 then abscissa else start))
    (finishDefined : expression.Defined (fun index => if index.val = 0 then abscissa else finish)) :
    (⟨expression.eval (fun index => if index.val = 0 then abscissa else finish), 0⟩ : Canonical) -
        ⟨expression.eval (fun index => if index.val = 0 then abscissa else start), 0⟩ =
      ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) *
        (expression.vertical abscissa).kernel ⟨finish, 0⟩ ⟨start, 0⟩ := by
  have original := (expression.vertical abscissa).increment_factor ⟨start, 0⟩ ⟨finish, 0⟩
    ((expression.vertical_defined abscissa start).mpr startDefined)
    ((expression.vertical_defined abscissa finish).mpr finishDefined)
  dsimp only [RationalPolynomial.increment] at original
  rewrite [vertical_eval _ _ _ finishDefined, vertical_eval _ _ _ startDefined] at original
  exact original

end Purelib.RationalFunctions.Multivariate.RationalFunction
