module

import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Cast

/-!
# An actual varying rational determinant factor

Both numerator and denominator vary in the original two coordinate variables.
The original positive conformal field supplies its exact density factor; its
finite coefficient certificate derives the differentiated determinant identity.
-/

namespace TestPurelib.Geometry.DeterminantFactor

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)

/-- The original nonconstant numerator coefficient table. -/
private def numerator : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 1⟩]

/-- The original nonconstant denominator coefficient table. -/
private def denominator : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 2⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 1⟩]

/-- The original rational density, preserving its actual varying denominator. -/
private def density : RationalFunction 2 := ⟨numerator, denominator⟩

/-- The original positive conformal coefficient owners. -/
private def metric : Field := ⟨density, RationalFunction.constant 0, density⟩

/-- The original determinant and square factor have the same actual canonical coefficient cross-products. -/
private theorem coefficient_identity : metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant 1)) := by rfl

/-- The supplied original determinant factor retains that exact coefficient certificate. -/
private theorem factor : Field.DeterminantFactor metric 1 density :=
  Field.DeterminantFactor.ofIdentity (metric := metric) (parameter := 1) (density := density)
    (by decide) (fun _ admitted => admitted.1.1) (fun _ admitted => admitted.2.1) coefficient_identity

/-- The original exact admitted point. -/
private def point : Point Rational := ⟨1, 0⟩

/-- Original coefficient domains and positive principal minors hold at that exact point. -/
private theorem admitted : metric.Admitted point := by decide

/-- The original density reads two thirds at the retained point. -/
private theorem density_value : density.eval (Point.environment point) = 2 / 3 := by decide

/-- Its actual coordinate partial reads two ninths at the same retained point. -/
private theorem density_derivative : (density.derivative 0).eval (Point.environment point) = 2 / 9 := by decide

/-- The displayed numeral uses the owned direct integer-cast readback. -/
private theorem denominator_literal : (27 : Rational) = Fraction.Cast.fromInt 27 := by
  change ((27 : Nat) : Rational) = _
  exact Fraction.Cast.natCast_eq_fromInt 27

/-- The finite factorization certificate reads the original determinant. -/
example : (metric.formAt point).determinant = 4 / 9 := by
  have value := Field.DeterminantFactor.eval (metric := metric) (parameter := 1) (density := density)
    factor point admitted
  exact value.trans (by rewrite [density_value]; decide)

/-- The actual admitted point refutes the incompatible parameter two with the same retained density. -/
theorem wrong_parameter : ¬ Field.DeterminantFactor metric 2 density := by
  intro claimed
  have original := factor.eval point admitted
  have incompatible := claimed.eval point admitted
  rewrite [density_value] at original incompatible
  have unequal : (2 / 3 : Rational) * (2 / 3) * 1 ≠ (2 / 3) * (2 / 3) * 2 := by decide
  exact unequal (original.symm.trans incompatible)

/-- The same original metric point refutes a constant-one density at parameter one. -/
theorem wrong_density : ¬ Field.DeterminantFactor metric 1 (RationalFunction.constant 1) := by
  intro claimed
  have original := factor.eval point admitted
  have incompatible := claimed.eval point admitted
  rewrite [density_value] at original
  rewrite [RationalFunction.eval_constant] at incompatible
  have unequal : (2 / 3 : Rational) * (2 / 3) * 1 ≠ 1 * 1 * 1 := by decide
  exact unequal (original.symm.trans incompatible)

/-- The determinant derivative is derived from the original coefficient identity and actual density partial. -/
example : (metric.determinant.derivative 0).eval (Point.environment point) = 8 / 27 := by
  have value := Field.DeterminantFactor.derivative_eval (metric := metric) (parameter := 1) (density := density)
    factor point admitted 0
  exact value.trans (by rewrite [density_value, density_derivative, denominator_literal]; decide)

/-- The retained original partial bank of the same varying denominator metric. -/
private def partials := Field.Expressions.ofMetric metric

/-- The constructed original connection expression bank. -/
private def connectionExpressions := Connection.Expressions.ofPartials partials

/-- The original metric and derivative readings at the same admitted point. -/
private def data := Field.Differential.ofPoint partials point admitted

/-- The constructed original pointwise metric connection. -/
private def connection := Connection.ofDifferential data

/-- The actual connection partials consuming that same original expression bank. -/
private def differential := Connection.Differential.ofConnection connectionExpressions data rfl connection

/-- The retained actual curvature of that same constructed connection. -/
private def curvature := Curvature.ofDifferential differential

/-- The scaled forms consume the same original determinant-factor certificate and curvature bank. -/
private def scaled := Connection.Scaled.ofCurvature
  (Curvature.Expressions.ofConnection connectionExpressions) factor.factorization

/-- The original radial numerator and denominator client also consumes the genuine scaled exterior identity. -/
example : scaled.exteriorCoefficient.eval (Point.environment point) =
    -scaled.curvatureCoefficient.eval (Point.environment point) :=
  scaled.exterior_eval (factor.density_defined point admitted) curvature

end TestPurelib.Geometry.DeterminantFactor
