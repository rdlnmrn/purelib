module

import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Orbit
import Purelib.Polynomial.Ascending.Rational.Iteration.Coherent
import Purelib.Examples.Dynamics.Interval.ThreeCycle

/-! A retained quadratic three-cycle and its coherent iterate comparisons. -/

namespace TestPurelib.Dynamics.Interval.Orbit

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The original quadratic's Gaussian coefficient table. -/
private abbrev polynomial := Iteration.gaussianTable quadratic

/-- The original lowest exact cycle point. -/
private abbrev start := Coherence.exact (⟨-1, 0⟩ : Gaussian.Basic.Canonical)

/-- The retained four-position orbit, containing three actual Horner steps. -/
private def cached := Horner.orbit polynomial start 3

/-- The first bounded position. -/
private abbrev i0 : Fin 4 := ⟨0, by decide⟩
/-- The second bounded position. -/
private abbrev i1 : Fin 4 := ⟨1, by decide⟩
/-- The third bounded position. -/
private abbrev i2 : Fin 4 := ⟨2, by decide⟩
/-- The fourth bounded position. -/
private abbrev i3 : Fin 4 := ⟨3, by decide⟩

/-- The first retained position is the original input. -/
private theorem atZero : cached.read i0 = start := cached.read_zero

/-- The first successor is the actual Horner evaluation of the retained input. -/
private theorem atOne : cached.read i1 = Horner.polynomialEval polynomial (cached.read i0) := by
  calc
    _ = Data.Function.iterateMap (Horner.polynomialEval polynomial) 1 start := cached.read_eq_iterate i1
    _ = Horner.polynomialEval polynomial start := rfl
    _ = _ := congrArg (Horner.polynomialEval polynomial) atZero.symm

/-- The second successor consumes the first retained Horner output. -/
private theorem atTwo : cached.read i2 = Horner.polynomialEval polynomial (cached.read i1) := by
  calc
    _ = Data.Function.iterateMap (Horner.polynomialEval polynomial) 2 start := cached.read_eq_iterate i2
    _ = Horner.polynomialEval polynomial
        (Data.Function.iterateMap (Horner.polynomialEval polynomial) 1 start) := rfl
    _ = _ := congrArg (Horner.polynomialEval polynomial) (cached.read_eq_iterate i1).symm

/-- The third successor consumes the second retained Horner output. -/
private theorem atThree : cached.read i3 = Horner.polynomialEval polynomial (cached.read i2) := by
  calc
    _ = Data.Function.iterateMap (Horner.polynomialEval polynomial) 3 start := cached.read_eq_iterate i3
    _ = Horner.polynomialEval polynomial
        (Data.Function.iterateMap (Horner.polynomialEval polynomial) 2 start) := rfl
    _ = _ := congrArg (Horner.polynomialEval polynomial) (cached.read_eq_iterate i2).symm

/-- The actual retained iterate table agrees with the cached read at every bounded position. -/
private def tableAgrees (index : Fin 4) : NamedEquivalent
    (Horner.polynomialEval (Iteration.gaussianTable (Iteration.iterate quadratic index.val)) start).name
    (cached.read index).name := by
  have agreement := Iteration.coherent_agrees quadratic start index.val
  rewrite [← cached.read_eq_iterate index] at agreement
  exact agreement

example : NamedEquivalent (Horner.polynomialEval
    (Iteration.gaussianTable (Iteration.iterate quadratic 0)) start).name (cached.read i0).name :=
  tableAgrees i0

example : NamedEquivalent (Horner.polynomialEval
    (Iteration.gaussianTable (Iteration.iterate quadratic 1)) start).name (cached.read i1).name :=
  tableAgrees i1

example : NamedEquivalent (Horner.polynomialEval
    (Iteration.gaussianTable (Iteration.iterate quadratic 2)) start).name (cached.read i2).name :=
  tableAgrees i2

example : NamedEquivalent (Horner.polynomialEval
    (Iteration.gaussianTable (Iteration.iterate quadratic 3)) start).name (cached.read i3).name :=
  tableAgrees i3

/-- An exact quadratic cycle step agrees with its original coherent Horner evaluation. -/
private def exactStep (source target : Rat.Fraction.Rational)
    (evaluates : Evaluation.scalarEval source quadratic = target) :
    NamedEquivalent (Horner.polynomialEval polynomial
      (Coherence.exact (⟨source, 0⟩ : Gaussian.Basic.Canonical))).name
      (Coherence.exact (⟨target, 0⟩ : Gaussian.Basic.Canonical)).name := by
  have evaluated : polynomial.eval (⟨source, 0⟩ : Gaussian.Basic.Canonical) = ⟨target, 0⟩ := by
    change polynomial.eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate source) = _
    rewrite [Dense.Rational.Map.Gaussian.eval_gaussianPolynomial,
      Dense.Rational.Ascending.eval_ofAscending, evaluates]
    rfl
  have actual := Horner.polynomialEval_exact polynomial (⟨source, 0⟩ : Gaussian.Basic.Canonical)
  rewrite [evaluated] at actual
  exact actual

/-- Coherent Horner evaluation preserves an operationally equivalent input. -/
private def respects (first second : CoherentNamed) (same : NamedEquivalent first.name second.name) :
    NamedEquivalent (Horner.polynomialEval polynomial first).name
      (Horner.polynomialEval polynomial second).name :=
  Horner.horner_respects first second (Coherence.exact 0) (Coherence.exact 0)
    same (NamedEquivalent.refl _) polynomial.coeffs

/-- The first cached successor agrees with the cycle's exact zero. -/
private def firstValue : NamedEquivalent (cached.read i1).name
    (Coherence.exact (⟨0, 0⟩ : Gaussian.Basic.Canonical)).name := by
  rewrite [atOne, atZero]
  exact exactStep (-1) 0 quadratic_cycle.1

/-- The second cached successor agrees with the cycle's exact one. -/
private def secondValue : NamedEquivalent (cached.read i2).name
    (Coherence.exact (⟨1, 0⟩ : Gaussian.Basic.Canonical)).name := by
  rewrite [atTwo]
  exact (respects _ _ firstValue).trans (exactStep 0 1 quadratic_cycle.2.1)

/-- The third cached successor returns operationally to the original exact point. -/
example : NamedEquivalent (cached.read i3).name start.name := by
  rewrite [atThree]
  exact (respects _ _ secondValue).trans (exactStep 1 (-1) quadratic_cycle.2.2)

end TestPurelib.Dynamics.Interval.Orbit
