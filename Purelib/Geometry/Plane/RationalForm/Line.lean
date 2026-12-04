module

public import Purelib.Geometry.Plane.RationalForm
public import Purelib.RationalFunctions.Multivariate.Restriction
public import Purelib.RationalFunctions.Ascending.Rational.Substitution
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Actual coordinate-line coefficients of retained rational forms

The original coordinate restriction and affine parameter map supply the
existing rational differential pullback. Its domain and reading agree with
the actual contraction along the supplied original segment preparation.
Both the form coefficient bank and the genuine quotient derivative remain
their original owners; no source program or integration value is assumed.
-/

public section

namespace Purelib.Geometry.Plane.RationalForm.Line

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data renaming Vector → VectorData

/-- The supplied original affine parameter reads its actual real coordinate. -/
private theorem parameter_eval (map : RationalPolynomial) (origin slope time : Rational)
    (original : map = RationalPolynomial.ofPolynomial (Basic.linear origin slope)) :
    map.eval ⟨time, 0⟩ = (⟨origin + slope * time, 0⟩ : Canonical) := by
  rewrite [original, RationalPolynomial.ofPolynomial_eval]
  have reading := GaussianEvaluation.eval_scalar time (Basic.linear origin slope)
  change GaussianEvaluation.eval (Basic.linear origin slope) ⟨time, 0⟩ =
    (⟨Evaluation.scalarEval time (Basic.linear origin slope), 0⟩ : Canonical) at reading
  exact reading.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (Evaluation.scalarEval_linear time origin slope))

/-- The supplied original affine parameter has its actual constant quotient derivative. -/
private theorem parameter_derivative (map : RationalPolynomial) (origin slope time : Rational)
    (original : map = RationalPolynomial.ofPolynomial (Basic.linear origin slope)) :
    map.derivativeEval ⟨time, 0⟩ = (⟨slope, 0⟩ : Canonical) := by
  rewrite [original, RationalPolynomial.ofPolynomial_derivativeEval, Derivative.linear]
  have reading := GaussianEvaluation.eval_scalar time (Basic.constant slope)
  change GaussianEvaluation.eval (Basic.constant slope) ⟨time, 0⟩ =
    (⟨Evaluation.scalarEval time (Basic.constant slope), 0⟩ : Canonical) at reading
  exact reading.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (Evaluation.scalarEval_constant time slope))

/-- The retained affine polynomial parameter has no denominator exclusions. -/
private theorem parameter_defined (map : RationalPolynomial) (origin slope time : Rational)
    (original : map = RationalPolynomial.ofPolynomial (Basic.linear origin slope)) :
    map.Defined ⟨time, 0⟩ := by
  rewrite [original]
  exact RationalPolynomial.ofPolynomial_defined _ _

/-- The actual prepared horizontal segment reads its original coordinate interpolation. -/
theorem horizontal_point (first last ordinate : Rational)
    (prepared : Prepared (Line.segment ⟨first, ordinate⟩ ⟨last, ordinate⟩) 0 1)
    (time : Rational) : prepared.chartPoint time = ⟨first + (last - first) * time, ordinate⟩ := by
  dsimp only [Prepared.chartPoint]
  rewrite [Line.segment_point]
  apply Point.ext <;> dsimp only <;> ring1

/-- The genuine supplied horizontal quotient derivative reads the same original endpoint displacement. -/
theorem horizontal_tangent (first last ordinate : Rational)
    (prepared : Prepared (Line.segment ⟨first, ordinate⟩ ⟨last, ordinate⟩) 0 1)
    (time : Rational) : prepared.chartTangent time = ⟨last - first, 0⟩ := by
  dsimp only [Prepared.chartTangent]
  rewrite [Line.segment_tangent _ _ prepared.differential]
  apply Point.ext
  · rfl
  · change ordinate - ordinate = 0
    ring1

/-- Both retained form domains define its actual horizontal rational differential pullback.

The coordinate restriction and affine parameter are supplied original caches
with erased construction equations. Increasing, descending and stationary
segments all use the same actual endpoint displacement.
-/
theorem horizontal_defined (forms : VectorData (RationalFunction 2) 2) (first last ordinate : Rational)
    (restriction map : RationalPolynomial)
    (restrictionOriginal : restriction = (forms.get 0).horizontal ordinate)
    (mapOriginal : map = RationalPolynomial.ofPolynomial (Basic.linear first (last - first)))
    (prepared : Prepared (Line.segment ⟨first, ordinate⟩ ⟨last, ordinate⟩) 0 1)
    (time : Rational)
    (defined : ∀ direction, (forms.get direction).Defined (Point.environment (prepared.chartPoint time))) :
    (restriction.pullback map).Defined ⟨time, 0⟩ := by
  have coordinate := defined 0
  rewrite [horizontal_point] at coordinate
  apply RationalPolynomial.pullback_defined restriction map _ (parameter_defined map _ _ time mapOriginal)
  rewrite [parameter_eval map _ _ time mapOriginal, restrictionOriginal]
  exact ((forms.get 0).horizontal_defined ordinate _).mpr coordinate

/-- The actual horizontal pullback reads the genuine contraction along the same supplied segment preparation.

The proof uses the actual rational substitution and quotient tangent. No
coefficient identity, source admission or desired integral reading is an
input, and the complete original form-domain evidence is retained.
-/
theorem horizontal_value (forms : VectorData (RationalFunction 2) 2) (first last ordinate : Rational)
    (restriction map : RationalPolynomial)
    (restrictionOriginal : restriction = (forms.get 0).horizontal ordinate)
    (mapOriginal : map = RationalPolynomial.ofPolynomial (Basic.linear first (last - first)))
    (prepared : Prepared (Line.segment ⟨first, ordinate⟩ ⟨last, ordinate⟩) 0 1)
    (time : Rational)
    (defined : ∀ direction, (forms.get direction).Defined (Point.environment (prepared.chartPoint time))) :
    (restriction.pullback map).eval ⟨time, 0⟩ =
      (⟨value forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical) := by
  have coordinate := defined 0
  rewrite [horizontal_point] at coordinate
  have mapped : restriction.Defined (map.eval ⟨time, 0⟩) := by
    rewrite [parameter_eval map _ _ time mapOriginal, restrictionOriginal]
    exact ((forms.get 0).horizontal_defined ordinate _).mpr coordinate
  rewrite [RationalPolynomial.pullback_eval _ _ _ (parameter_defined map _ _ time mapOriginal) mapped,
    parameter_derivative map _ _ time mapOriginal, parameter_eval map _ _ time mapOriginal,
    restrictionOriginal, RationalFunction.horizontal_eval _ _ _ coordinate,
    horizontal_point, horizontal_tangent]
  have reading : (forms.get 0).eval
      (fun index => if index.val = 0 then first + (last - first) * time else ordinate) =
      (forms.get 0).eval (Point.environment (⟨first + (last - first) * time, ordinate⟩ : Point Rational)) := rfl
  rewrite [reading]
  apply Gaussian.Basic.ext <;> dsimp only [value, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The actual prepared vertical segment reads its original coordinate interpolation. -/
theorem vertical_point (first last abscissa : Rational)
    (prepared : Prepared (Line.segment ⟨abscissa, first⟩ ⟨abscissa, last⟩) 0 1)
    (time : Rational) : prepared.chartPoint time = ⟨abscissa, first + (last - first) * time⟩ := by
  dsimp only [Prepared.chartPoint]
  rewrite [Line.segment_point]
  apply Point.ext <;> dsimp only <;> ring1

/-- The genuine supplied vertical quotient derivative reads the same original endpoint displacement. -/
theorem vertical_tangent (first last abscissa : Rational)
    (prepared : Prepared (Line.segment ⟨abscissa, first⟩ ⟨abscissa, last⟩) 0 1)
    (time : Rational) : prepared.chartTangent time = ⟨0, last - first⟩ := by
  dsimp only [Prepared.chartTangent]
  rewrite [Line.segment_tangent _ _ prepared.differential]
  apply Point.ext
  · change abscissa - abscissa = 0
    ring1
  · rfl

/-- Both retained form domains define the actual vertical differential pullback through its original caches. -/
theorem vertical_defined (forms : VectorData (RationalFunction 2) 2) (first last abscissa : Rational)
    (restriction map : RationalPolynomial)
    (restrictionOriginal : restriction = (forms.get 1).vertical abscissa)
    (mapOriginal : map = RationalPolynomial.ofPolynomial (Basic.linear first (last - first)))
    (prepared : Prepared (Line.segment ⟨abscissa, first⟩ ⟨abscissa, last⟩) 0 1)
    (time : Rational)
    (defined : ∀ direction, (forms.get direction).Defined (Point.environment (prepared.chartPoint time))) :
    (restriction.pullback map).Defined ⟨time, 0⟩ := by
  have coordinate := defined 1
  rewrite [vertical_point] at coordinate
  apply RationalPolynomial.pullback_defined restriction map _ (parameter_defined map _ _ time mapOriginal)
  rewrite [parameter_eval map _ _ time mapOriginal, restrictionOriginal]
  exact ((forms.get 1).vertical_defined abscissa _).mpr coordinate

/-- The actual vertical pullback reads the genuine contraction along its same original segment and derivative cache. -/
theorem vertical_value (forms : VectorData (RationalFunction 2) 2) (first last abscissa : Rational)
    (restriction map : RationalPolynomial)
    (restrictionOriginal : restriction = (forms.get 1).vertical abscissa)
    (mapOriginal : map = RationalPolynomial.ofPolynomial (Basic.linear first (last - first)))
    (prepared : Prepared (Line.segment ⟨abscissa, first⟩ ⟨abscissa, last⟩) 0 1)
    (time : Rational)
    (defined : ∀ direction, (forms.get direction).Defined (Point.environment (prepared.chartPoint time))) :
    (restriction.pullback map).eval ⟨time, 0⟩ =
      (⟨value forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical) := by
  have coordinate := defined 1
  rewrite [vertical_point] at coordinate
  have mapped : restriction.Defined (map.eval ⟨time, 0⟩) := by
    rewrite [parameter_eval map _ _ time mapOriginal, restrictionOriginal]
    exact ((forms.get 1).vertical_defined abscissa _).mpr coordinate
  rewrite [RationalPolynomial.pullback_eval _ _ _ (parameter_defined map _ _ time mapOriginal) mapped,
    parameter_derivative map _ _ time mapOriginal, parameter_eval map _ _ time mapOriginal,
    restrictionOriginal, RationalFunction.vertical_eval _ _ _ coordinate,
    vertical_point, vertical_tangent]
  have reading : (forms.get 1).eval
      (fun index => if index.val = 0 then abscissa else first + (last - first) * time) =
      (forms.get 1).eval (Point.environment (⟨abscissa, first + (last - first) * time⟩ : Point Rational)) := rfl
  rewrite [reading]
  apply Gaussian.Basic.ext <;> dsimp only [value, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

end Purelib.Geometry.Plane.RationalForm.Line
