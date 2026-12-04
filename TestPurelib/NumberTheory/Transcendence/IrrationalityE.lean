module

import Purelib.NumberTheory.Transcendence.IrrationalityE
meta import Purelib.NumberTheory.Transcendence.IrrationalityE
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Exponential.E
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Literal
meta import Purelib.Data.Rat.Fraction.Literal

/-!
# Quantitative irrationality of e regressions

Verifies explicit lower bounds on finite `truncatedExp 1 m` samples and
productive `Division.Prepared` certificates for `e - q` across all three
executable `e` channels.
-/

namespace TestPurelib.NumberTheory.Transcendence.IrrationalityE

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.NumberTheory.Transcendence.IrrationalityE

example : irrationalityMarginSq 1 = rationalLiteral 1 36 (by decide) := by decide
example : irrationalityMarginSq 3 = rationalLiteral 1 576 (by decide) := by decide
#guard irrationalityMarginSq 7 = rationalLiteral 1 1625702400 (by decide)

example (m : Nat) (hm : 3 ≤ m) :
    irrationalityMarginSq 1 ≤
      normSq (Taylor.Basic.truncatedExp (1 : Canonical) m - realPoint ((2 : Rational) / (1 : Rational))) :=
  truncatedExp_one_sub_ratio_normSq_ge 2 1 (by decide) m hm

example (m : Nat) (hm : 8 ≤ m) :
    irrationalityMarginSq 7 ≤
      normSq (Taylor.Basic.truncatedExp (1 : Canonical) m - realPoint ((19 : Rational) / (7 : Rational))) :=
  truncatedExp_one_sub_ratio_normSq_ge 19 7 (by decide) m hm

example : Division.Prepared
    (CoherentNamed.sub E.factorial (CoherentNamed.Coherence.exact (realPoint (19 / 7 : Rational)))) :=
  prepared_e_factorial_sub_rational (19 / 7 : Rational)

example : Division.Prepared
    (CoherentNamed.sub E.horner (CoherentNamed.Coherence.exact (realPoint (19 / 7 : Rational)))) :=
  prepared_e_horner_sub_rational (19 / 7 : Rational)

example : Division.Prepared
    (CoherentNamed.sub (Progressive.Range.Coherent.exp (Named.exact 1))
      (CoherentNamed.Coherence.exact (realPoint 2))) :=
  prepared_e_automatic_sub_rational 2

end TestPurelib.NumberTheory.Transcendence.IrrationalityE
