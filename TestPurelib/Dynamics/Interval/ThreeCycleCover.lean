module

import Purelib.Dynamics.Interval.ThreeCycleCover
import Purelib.Examples.Dynamics.Interval.ThreeCycle
import Purelib.Polynomial.Ascending.Rational.Iteration
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation

/-! Unsorted original-owner cycles in both endpoint-cover orientations. -/

namespace TestPurelib.Dynamics.Interval.ThreeCycleCover

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.ThreeCycleCover

/-- The exact real Gaussian channel at the original rational coordinate. -/
private abbrev channel (value : Fraction.Rational) := Coherence.exact (⟨value, 0⟩ : Gaussian.Basic.Canonical)

/-- The original exact rational sidecar for the same channel. -/
private def sidecar (value : Fraction.Rational) :=
  Sidecar.ofRational (RationalSidecar.exact (⟨value, 0⟩ : Gaussian.Basic.Canonical))

/-- Each displayed rational channel is operationally real. -/
private def real (value : Fraction.Rational) : NamedEquivalent (channel value).name (channel value).conj.name := by
  have same : Gaussian.Basic.Canonical.conj (⟨value, 0⟩ : Gaussian.Basic.Canonical) = ⟨value, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Fraction.Rational) = 0
      exact neg_zero
  have comparison := CoherentNamed.conj_exact (⟨value, 0⟩ : Gaussian.Basic.Canonical)
  rewrite [same] at comparison
  exact comparison.symm

/-- Distinct rational coordinates give distinct original operational channels. -/
private theorem distinct {first second : Fraction.Rational} (different : first ≠ second) :
    ¬ Nonempty (NamedEquivalent (channel first).name (channel second).name) := by
  intro equivalent
  cases equivalent with
  | intro comparison =>
      apply different
      have same := Equivalent.constant_samples_eq comparison (⟨first, 0⟩ : Gaussian.Basic.Canonical)
        (⟨second, 0⟩ : Gaussian.Basic.Canonical) (fun _ => rfl) (fun _ => rfl)
      exact congrArg Gaussian.Basic.Canonical.re same

/-- Map an ascending rational coefficient table to the original Gaussian polynomial owner. -/
private abbrev gaussian (polynomial : Basic.CoefficientPolynomial) :=
  Dense.Rational.Map.Gaussian.gaussianPolynomial (Dense.Rational.Ascending.ofAscending polynomial)

/-- Transport an exact rational evaluation to the actual coherent Horner channel. -/
private def step (polynomial : Basic.CoefficientPolynomial) (source target : Fraction.Rational)
    (evaluates : Evaluation.scalarEval source polynomial = target) :
    NamedEquivalent (Horner.polynomialEval (gaussian polynomial) (channel source)).name (channel target).name := by
  have evaluated : (gaussian polynomial).eval (⟨source, 0⟩ : Gaussian.Basic.Canonical) = ⟨target, 0⟩ := by
    change (gaussian polynomial).eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate source) = _
    rewrite [Dense.Rational.Map.Gaussian.eval_gaussianPolynomial,
      Dense.Rational.Ascending.eval_ofAscending, evaluates]
    rfl
  have actual := Horner.polynomialEval_exact (gaussian polynomial) (⟨source, 0⟩ : Gaussian.Basic.Canonical)
  rewrite [evaluated] at actual
  exact actual

/-- The same quadratic iterated twice follows the reversed original three-cycle. -/
private abbrev reversed := Iteration.iterate quadratic 2

/-- Run unsorted forward and reverse cycles and check their original owner and graph selections. -/
public def check : IO Unit := do
  let forward := build (sidecar 1) (sidecar (-1)) (sidecar 0) (real 1) (real (-1)) (real 0)
    (gaussian quadratic) (step quadratic 1 (-1) quadratic_cycle.2.2)
    (step quadratic (-1) 0 quadratic_cycle.1) (step quadratic 0 1 quadratic_cycle.2.1)
    (distinct (by decide +kernel))
  unless forward.sorted.lower = 1 ∧ forward.sorted.middle = 2 ∧ forward.sorted.upper = 0 do
    throw (IO.userError "forward cycle lost its original unsorted owner permutation")
  match forward.graph with
  | .inl oriented =>
      let _graphEq := oriented.graph_eq
      match oriented.graph.aToB (imageTo (gaussian quadratic) (channel 1) (channel (-1)) (channel 0)
          (step quadratic 1 (-1) quadratic_cycle.2.2) (step quadratic (-1) 0 quadratic_cycle.1)
          (step quadratic 0 1 quadratic_cycle.2.1) forward.sorted.lower forward.sorted.middle oriented.lower_next) with
      | .inl (.inr _, .inr _) => pure ()
      | _ => throw (IO.userError "forward cycle did not retain its original endpoint images")
  | .inr _ => throw (IO.userError "forward cycle returned the reverse orientation")
  let reverse := build (sidecar 1) (sidecar 0) (sidecar (-1)) (real 1) (real 0) (real (-1))
    (gaussian reversed) (step reversed 1 0 (by decide +kernel))
    (step reversed 0 (-1) (by decide +kernel)) (step reversed (-1) 1 (by decide +kernel))
    (distinct (by decide +kernel))
  unless reverse.sorted.lower = 2 ∧ reverse.sorted.middle = 1 ∧ reverse.sorted.upper = 0 do
    throw (IO.userError "reverse cycle lost its original unsorted owner permutation")
  match reverse.graph with
  | .inr oriented =>
      let _graphEq := oriented.graph_eq
      match oriented.graph.aToB (imageTo (gaussian reversed) (channel 1) (channel 0) (channel (-1))
          (step reversed 1 0 (by decide +kernel)) (step reversed 0 (-1) (by decide +kernel))
          (step reversed (-1) 1 (by decide +kernel)) reverse.sorted.upper reverse.sorted.middle
          oriented.upper_next) with
      | .inl (.inr _, .inr _) => pure ()
      | _ => throw (IO.userError "reverse cycle did not retain its original endpoint images")
  | .inl _ => throw (IO.userError "reverse cycle returned the forward orientation")

end TestPurelib.Dynamics.Interval.ThreeCycleCover
