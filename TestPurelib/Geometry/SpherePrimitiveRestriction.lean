module

import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Restriction
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.RationalFunctions.Ascending.Rational.Primitive

/-!
# Actual original coordinate-primitive sphere-density admissions

The original nonsingular primitive coefficients supply the actual two
univariate rational candidates. Their genuine derivative caches are adopted
in the original primitive certificates, without assuming the target density
identity. The admitted original integrands read the actual sphere density
at every original chart point, including the center and points outside the
disk. These exact coordinate admissions assert no curved-region integral.
-/

namespace TestPurelib.Geometry.SpherePrimitiveRestriction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The actual retained vertical beta coefficient is restricted to its original horizontal coordinate line. -/
private def horizontalCandidate (ordinate : Rational) : RationalPolynomial :=
  (Primitive.coefficients 1).horizontal ordinate

/-- The actual retained horizontal beta coefficient is restricted to its original vertical coordinate line. -/
private def verticalCandidate (abscissa : Rational) : RationalPolynomial :=
  (Primitive.coefficients 0).vertical abscissa

/-- Retain the actual quotient derivative cache of the same original horizontal candidate. -/
private def horizontalIntegrand (ordinate : Rational) : RationalPolynomial := (horizontalCandidate ordinate).derivative

/-- Retain the actual quotient derivative cache of the same original vertical candidate. -/
private def verticalIntegrand (abscissa : Rational) : RationalPolynomial := (verticalCandidate abscissa).derivative

/-- Adopt the supplied original horizontal derivative cache in the existing exact primitive certificate. -/
private def horizontalCertificate (ordinate : Rational) :
    RationalPolynomial.Primitive.Certificate (horizontalIntegrand ordinate) (horizontalCandidate ordinate) :=
  RationalPolynomial.Primitive.Certificate.ofDerivative
    (horizontalCandidate ordinate) (horizontalIntegrand ordinate) rfl

/-- Adopt the supplied original vertical derivative cache in the existing exact primitive certificate. -/
private def verticalCertificate (abscissa : Rational) :
    RationalPolynomial.Primitive.Certificate (verticalIntegrand abscissa) (verticalCandidate abscissa) :=
  RationalPolynomial.Primitive.Certificate.ofDerivative (verticalCandidate abscissa) (verticalIntegrand abscissa) rfl

/-- The certificate consumes that actual same original supplied horizontal derivative cache. -/
example (ordinate : Rational) :
    (horizontalCertificate ordinate).computation.differentiated = horizontalIntegrand ordinate := rfl

/-- The certificate consumes that actual same original supplied vertical derivative cache. -/
example (abscissa : Rational) :
    (verticalCertificate abscissa).computation.differentiated = verticalIntegrand abscissa := rfl

/-- Every actual original chart point has the same two admitted coefficient-partial integrands and density reading. -/
private theorem density_readback (point : Point Rational) :
    (horizontalIntegrand point.y).eval ⟨point.x, 0⟩ - (verticalIntegrand point.x).eval ⟨point.y, 0⟩ =
      (⟨density.eval (Point.environment point), 0⟩ : Canonical) :=
  Primitive.Restriction.density_integrands point (horizontalIntegrand point.y) (verticalIntegrand point.x)
    (horizontalCertificate point.y) (verticalCertificate point.x)
    ((horizontalCandidate point.y).derivative_defined _ (Primitive.Restriction.horizontal_defined point.y point.x 1))
    ((verticalCandidate point.x).derivative_defined _ (Primitive.Restriction.vertical_defined point.x point.y 0))

/-- The genuine original partial source integrands recover center density four without a zero-excluding path. -/
example : (horizontalIntegrand 0).eval 0 - (verticalIntegrand 0).eval 0 = (4 : Canonical) := by
  have original := density_readback (⟨0, 0⟩ : Point Rational)
  rewrite [density_eval] at original
  have scalar : (4 : Rational) / ((1 + 0 * 0 + 0 * 0) * (1 + 0 * 0 + 0 * 0)) = 4 := by decide
  rewrite [scalar] at original
  exact original

/-- The same original admissions remain valid at any supplied disk or cap point through their actual coordinates. -/
example (point : Point Rational) :
    (horizontalIntegrand point.y).eval ⟨point.x, 0⟩ - (verticalIntegrand point.x).eval ⟨point.y, 0⟩ =
      (⟨density.eval (Point.environment point), 0⟩ : Canonical) := density_readback point

/-- The original restricted endpoint increment consumes its own retained secant kernel and actual ordered endpoints. -/
example (ordinate start finish : Rational) :
    (⟨(Primitive.coefficients 1).eval (Point.environment (⟨finish, ordinate⟩ : Point Rational)), 0⟩ : Canonical) -
        ⟨(Primitive.coefficients 1).eval (Point.environment (⟨start, ordinate⟩ : Point Rational)), 0⟩ =
      ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) * (horizontalCandidate ordinate).kernel ⟨finish, 0⟩ ⟨start, 0⟩ :=
  Primitive.Restriction.horizontal_increment ordinate start finish 1

/-- The actual vertical coordinate increment likewise keeps its same original denominator and secant owner. -/
example (abscissa start finish : Rational) :
    (⟨(Primitive.coefficients 0).eval (Point.environment (⟨abscissa, finish⟩ : Point Rational)), 0⟩ : Canonical) -
        ⟨(Primitive.coefficients 0).eval (Point.environment (⟨abscissa, start⟩ : Point Rational)), 0⟩ =
      ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) * (verticalCandidate abscissa).kernel ⟨finish, 0⟩ ⟨start, 0⟩ :=
  Primitive.Restriction.vertical_increment abscissa start finish 0

end TestPurelib.Geometry.SpherePrimitiveRestriction
