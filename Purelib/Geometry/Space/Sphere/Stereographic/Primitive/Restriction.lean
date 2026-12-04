module

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive
public import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Original coordinate-primitive admissions of sphere density

The actual sphere exterior is a difference of genuine coordinate partials.
Original supplied univariate primitive certificates on the same retained
horizontal and vertical coefficient restrictions admit those actual partial
integrands. Their difference reads the original sphere density. Exact
coordinate increments retain the same nonsingular expression owners and
ordered endpoints, without a region Stokes or change-of-variables premise.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Restriction

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Every original coefficient restriction retains its actual whole-line denominator domain. -/
theorem horizontal_defined (ordinate abscissa : Rational) (component : Fin 2) :
    ((coefficients component).horizontal ordinate).Defined ⟨abscissa, 0⟩ :=
  ((coefficients component).horizontal_defined ordinate abscissa).mpr
    (coefficients_defined (⟨abscissa, ordinate⟩ : Point Rational) component)

/-- Every original vertical coefficient restriction retains its actual whole-line denominator domain. -/
theorem vertical_defined (abscissa ordinate : Rational) (component : Fin 2) :
    ((coefficients component).vertical abscissa).Defined ⟨ordinate, 0⟩ :=
  ((coefficients component).vertical_defined abscissa ordinate).mpr
    (coefficients_defined (⟨abscissa, ordinate⟩ : Point Rational) component)

/-- Two supplied original coordinate-primitive certificates admit the actual original sphere-density difference.

The horizontal candidate is the original vertical one-form coefficient on
its original horizontal line. The vertical candidate is the original
horizontal coefficient on its original vertical line. The actual quotient
partials and the original retained exterior-density law determine the
integrand difference; the certificates do not assume that density law.
-/
theorem density_integrands (point : Point Rational) (horizontalIntegrand verticalIntegrand : RationalPolynomial)
    (horizontalCertificate : RationalPolynomial.Primitive.Certificate horizontalIntegrand
      ((coefficients 1).horizontal point.y))
    (verticalCertificate : RationalPolynomial.Primitive.Certificate verticalIntegrand
      ((coefficients 0).vertical point.x))
    (horizontalDomain : horizontalIntegrand.Defined ⟨point.x, 0⟩)
    (verticalDomain : verticalIntegrand.Defined ⟨point.y, 0⟩) :
    horizontalIntegrand.eval ⟨point.x, 0⟩ - verticalIntegrand.eval ⟨point.y, 0⟩ =
      (⟨density.eval (Point.environment point), 0⟩ : Canonical) := by
  have horizontalReading := (coefficients 1).horizontal_primitive point.y horizontalIntegrand
    horizontalCertificate point.x (coefficients_defined point 1) horizontalDomain
  have verticalReading := (coefficients 0).vertical_primitive point.x verticalIntegrand
    verticalCertificate point.y (coefficients_defined point 0) verticalDomain
  have original := exterior_eval point
  dsimp only [exterior] at original
  rewrite [RationalFunction.eval_sub _ _ _ (partials_defined point 0 1) (partials_defined point 1 0),
    partials_readback, partials_readback] at original
  rewrite [horizontalReading, verticalReading]
  apply Basic.ext
  · exact original
  · change (0 : Rational) - 0 = 0
    ring1

/-- An original horizontal coefficient increment is the actual same retained restriction's nonsingular secant FTC. -/
theorem horizontal_increment (ordinate start finish : Rational) (component : Fin 2) :
    (⟨(coefficients component).eval (Point.environment (⟨finish, ordinate⟩ : Point Rational)), 0⟩ : Canonical) -
        ⟨(coefficients component).eval (Point.environment (⟨start, ordinate⟩ : Point Rational)), 0⟩ =
      ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) *
        ((coefficients component).horizontal ordinate).kernel ⟨finish, 0⟩ ⟨start, 0⟩ :=
  (coefficients component).horizontal_increment_factor ordinate start finish
    (coefficients_defined (⟨start, ordinate⟩ : Point Rational) component)
    (coefficients_defined (⟨finish, ordinate⟩ : Point Rational) component)

/-- An original vertical coefficient increment is the actual same retained restriction's nonsingular secant FTC. -/
theorem vertical_increment (abscissa start finish : Rational) (component : Fin 2) :
    (⟨(coefficients component).eval (Point.environment (⟨abscissa, finish⟩ : Point Rational)), 0⟩ : Canonical) -
        ⟨(coefficients component).eval (Point.environment (⟨abscissa, start⟩ : Point Rational)), 0⟩ =
      ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) *
        ((coefficients component).vertical abscissa).kernel ⟨finish, 0⟩ ⟨start, 0⟩ :=
  (coefficients component).vertical_increment_factor abscissa start finish
    (coefficients_defined (⟨abscissa, start⟩ : Point Rational) component)
    (coefficients_defined (⟨abscissa, finish⟩ : Point Rational) component)

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Restriction
