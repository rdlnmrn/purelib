module

import Purelib.Dynamics.Interval.EndpointCover
import Purelib.Dynamics.Interval.EndpointCover.Degree
import Purelib.Examples.Dynamics.Interval.ThreeCycle
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Dynamics.Interval.EndpointCover
meta import Purelib.Examples.Dynamics.Interval.ThreeCycle
meta import Purelib.Polynomial.Dense.Rational.Map.Gaussian
meta import Purelib.Polynomial.Dense.Rational.Ascending
meta import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
meta import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
meta import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Order.Basic

/-! Direct endpoint-cover regressions for a quadratic three-cycle and its reflection. -/

namespace TestPurelib.Dynamics.Interval.EndpointCover

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Dynamics.Interval.EndpointCover

/-- The lowest exact cycle channel. -/
private abbrev x := Coherence.exact (⟨-1, 0⟩ : Gaussian.Basic.Canonical)
/-- The middle exact cycle channel. -/
private abbrev y := Coherence.exact (⟨0, 0⟩ : Gaussian.Basic.Canonical)
/-- The highest exact cycle channel. -/
private abbrev z := Coherence.exact (⟨1, 0⟩ : Gaussian.Basic.Canonical)

/-- Strict order between exact real rational channels retains their exact states. -/
private def exactLess (a b : Fraction.Rational) (less : a < b) :
    RealOrder.Strict (Coherence.exact (⟨a, 0⟩ : Gaussian.Basic.Canonical))
      (Coherence.exact (⟨b, 0⟩ : Gaussian.Basic.Canonical)) := by
  refine ⟨_, (fun possible => possible), _, (fun possible => possible), b - a,
    Fraction.Order.Arithmetic.sub_pos_direct less, ?_⟩
  intro first second firstPossible secondPossible
  change first = (⟨a, 0⟩ : Gaussian.Basic.Canonical) at firstPossible
  change second = (⟨b, 0⟩ : Gaussian.Basic.Canonical) at secondPossible
  cases firstPossible
  cases secondPossible
  exact Fraction.Order.Basic.le_refl _

/-- The lower positive gap of the exact sorted cycle. -/
private def xy : RealOrder.Strict x y := exactLess (-1) 0 (by decide)
/-- The upper positive gap of the exact sorted cycle. -/
private def yz : RealOrder.Strict y z := exactLess 0 1 (by decide)

/-- The original quadratic in the Gaussian coefficient representation. -/
private abbrev forwardPolynomial := Map.Gaussian.gaussianPolynomial
  (Rational.Ascending.ofAscending quadratic)

/-- The reflected polynomial `-P(-x)`, which reverses the sorted cycle orientation. -/
private def reflected : Basic.CoefficientPolynomial := ⟨[-1, -(1 / 2), 3 / 2]⟩

/-- The reflected quadratic in the Gaussian coefficient representation. -/
private abbrev reversePolynomial := Map.Gaussian.gaussianPolynomial
  (Rational.Ascending.ofAscending reflected)

/-- The reflected quadratic sends the same sorted points around the opposite cycle. -/
private theorem reflected_cycle :
    Evaluation.scalarEval (-1) reflected = 1 ∧
    Evaluation.scalarEval 0 reflected = -1 ∧
    Evaluation.scalarEval 1 reflected = 0 := by
  constructor
  · decide
  constructor <;> decide

/-- Transport one exact rational scalar evaluation to the actual coherent Horner channel. -/
private def exactStep (polynomial : Basic.CoefficientPolynomial) (source target : Fraction.Rational)
    (evaluates : Evaluation.scalarEval source polynomial = target) :
    NamedEquivalent
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial
        (Rational.Ascending.ofAscending polynomial))
        (Coherence.exact (⟨source, 0⟩ : Gaussian.Basic.Canonical))).name
      (Coherence.exact (⟨target, 0⟩ : Gaussian.Basic.Canonical)).name := by
  have evaluated : (Map.Gaussian.gaussianPolynomial
      (Rational.Ascending.ofAscending polynomial)).eval
      (⟨source, 0⟩ : Gaussian.Basic.Canonical) = ⟨target, 0⟩ := by
    change (Map.Gaussian.gaussianPolynomial
      (Rational.Ascending.ofAscending polynomial)).eval
        (Gaussian.Cast.CoordinateTaylor.ofCoordinate source) = _
    rewrite [Map.Gaussian.eval_gaussianPolynomial,
      Rational.Ascending.eval_ofAscending, evaluates]
    rfl
  have actual := Horner.polynomialEval_exact
    (Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending polynomial))
    (⟨source, 0⟩ : Gaussian.Basic.Canonical)
  rewrite [evaluated] at actual
  exact actual

/-- The forward cycle's first original evaluation comparison. -/
private def forwardX := exactStep quadratic (-1) 0 quadratic_cycle.1
/-- The forward cycle's second original evaluation comparison. -/
private def forwardY := exactStep quadratic 0 1 quadratic_cycle.2.1
/-- The forward cycle's third original evaluation comparison. -/
private def forwardZ := exactStep quadratic 1 (-1) quadratic_cycle.2.2

/-- The reflected cycle's first original evaluation comparison. -/
private def reverseX := exactStep reflected (-1) 1 reflected_cycle.1
/-- The reflected cycle's second original evaluation comparison. -/
private def reverseY := exactStep reflected 0 (-1) reflected_cycle.2.1
/-- The reflected cycle's third original evaluation comparison. -/
private def reverseZ := exactStep reflected 1 0 reflected_cycle.2.2

/-- Actual cached endpoint transports for the forward cycle. -/
private def forward := Forward.build forwardPolynomial x y z xy yz forwardY forwardZ
/-- Actual cached endpoint transports for the reflected cycle. -/
private def reverse := Reverse.build reversePolynomial x y z xy yz reverseX reverseY

example : forward.upper = yz.replaceSecond forwardY.symm ∧
    forward.lower = xy.replaceFirst forwardZ.symm := ⟨forward.upper_eq, forward.lower_eq⟩

example : reverse.upper = yz.replaceSecond reverseX.symm ∧
    reverse.lower = xy.replaceFirst reverseY.symm := ⟨reverse.upper_eq, reverse.lower_eq⟩

/-- Two equality endpoints give a forward cover and positive degree. -/
example : 0 < (Rational.Ascending.ofAscending quadratic).natDegree :=
  positive_degree quadratic x y y z (.inl ⟨.inr forwardX, .inr forwardY.symm⟩) yz

/-- Two equality endpoints give a reverse cover and positive degree. -/
example : 0 < (Rational.Ascending.ofAscending quadratic).natDegree :=
  positive_degree quadratic y z x z (.inr ⟨.inr forwardZ, .inr forwardY.symm⟩) (exactLess (-1) 1 (by decide))

/-- Verify all selected cover orientations and their strict/equal endpoint cases. -/
private def check : IO Unit := do
  match forward.aToB forwardX with
  | .inl (.inr _, .inr _) => pure ()
  | _ => throw (IO.userError "forward A to B lost its exact endpoint images")
  match forward.bToA with
  | .inr (.inr _, .inl _) => pure ()
  | _ => throw (IO.userError "forward B to A lost its reversed cover")
  match forward.bToB with
  | .inr (.inl _, .inr _) => pure ()
  | _ => throw (IO.userError "forward B to B lost its reversed cover")
  match reverse.aToB reverseZ with
  | .inl (.inr _, .inr _) => pure ()
  | _ => throw (IO.userError "reverse A to B lost its exact endpoint images")
  match reverse.bToA with
  | .inr (.inl _, .inr _) => pure ()
  | _ => throw (IO.userError "reverse B to A lost its reversed cover")
  match reverse.bToB with
  | .inr (.inr _, .inl _) => pure ()
  | _ => throw (IO.userError "reverse B to B lost its reversed cover")

#eval check

end TestPurelib.Dynamics.Interval.EndpointCover
