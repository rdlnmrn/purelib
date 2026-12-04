module

import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Pi.Integral
import Purelib.Approximation.Gaussian.Pi.Polygon
import Purelib.Approximation.Gaussian.Trigonometric.Euler
import Purelib.Approximation.Gaussian.Trigonometric.Name
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Literal
import Purelib.NumberTheory.Transcendence.IrrationalityPi

/-!
# Euler identity and quantitative irrationality of `π` regressions

Verifies the certified Euler identities (`exp(iπ) = -1`, `cos(π) = -1`, `sin(π) = 0`),
tight polygon area bounds, explicit quantitative irrationality margins, and productive
`Division.Prepared` certificates on both `Pi.Polygon.named` and `Pi.Integral.named`.
-/

namespace TestPurelib.NumberTheory.Transcendence.IrrationalityPi

open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Pi
open Purelib.Approximation.Gaussian.Trigonometric
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Geometry.Gaussian
open Purelib.NumberTheory.Transcendence.IrrationalityPi

example : NamedEquivalent (Trigonometric.Name.positivePhase Polygon.named).name (Named.exact (-1)) :=
  Euler.euler_identity_polygon

example : NamedEquivalent (Trigonometric.Name.positivePhase Integral.named).name (Named.exact (-1)) :=
  Euler.euler_identity_integral

example : NamedEquivalent (Trigonometric.Name.cosine Polygon.named).name (Named.exact (-1)) :=
  Euler.cosine_pi_polygon

example : NamedEquivalent (Trigonometric.Name.sine Polygon.named).name (Named.exact 0) :=
  Euler.sine_pi_polygon

example : NamedEquivalent (Trigonometric.Name.cosine Integral.named).name (Named.exact (-1)) :=
  Euler.cosine_pi_integral

example : NamedEquivalent (Trigonometric.Name.sine Integral.named).name (Named.exact 0) :=
  Euler.sine_pi_integral

example (stage : Nat) (h : 2 ≤ stage) :
    (5 / 2 : Rational) ≤ UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) ∧
      UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) ≤ (7 / 2 : Rational) :=
  polygon_area_tight_bounds h

example : (0 : Rational) < piIrrationalityMarginSq 1 := piIrrationalityMarginSq_pos 1
example : (0 : Rational) < piIrrationalityMarginSq 7 := piIrrationalityMarginSq_pos 7
example : (0 : Rational) < piIrrationalityMarginSq 113 := piIrrationalityMarginSq_pos 113

example : ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
    piIrrationalityMarginSq 7 ≤
      normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) -
        realPoint ((22 : Rational) / (7 : Rational))) :=
  polygon_area_sub_ratio_eventually_ge 22 7 (by decide)

example : Division.Prepared
    (CoherentNamed.sub Polygon.named (CoherentNamed.Coherence.exact (realPoint 3))) :=
  prepared_pi_polygon_sub_rational 3

example : Division.Prepared
    (CoherentNamed.sub Polygon.named
      (CoherentNamed.Coherence.exact (realPoint (rationalLiteral 22 7 (by decide))))) :=
  prepared_pi_polygon_sub_rational (rationalLiteral 22 7 (by decide))

example : Division.Prepared
    (CoherentNamed.sub Integral.named
      (CoherentNamed.Coherence.exact (realPoint (rationalLiteral 355 113 (by decide))))) :=
  prepared_pi_integral_sub_rational (rationalLiteral 355 113 (by decide))

end TestPurelib.NumberTheory.Transcendence.IrrationalityPi
