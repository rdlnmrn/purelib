module

public import Purelib.Examples.Dynamics.Interval.ThreeCycle
public import Purelib.Dynamics.Interval
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Validated period-three inputs for the rational polynomial examples

Packages the quadratic (`-1 → 0 → 1 → -1`), the cubic (`0 → 1/2 → 1 → 0`), and
the reflected cubic (`0 → 1 → 1/2 → 0`, reverse orientation) as validated
`Input` records, and exposes their total period-`n` orbit constructions for
arbitrary `n > 0`.
-/

public section
namespace Purelib.Examples.Dynamics.Interval.ThreeCycle

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval

/-- The exact real Gaussian channel at a rational coordinate. -/
@[expose] def exactChannel (value : Rational) : CoherentNamed :=
  Coherence.exact (⟨value, 0⟩ : Gaussian.Basic.Canonical)

/-- The original exact rational algebraic owner for a rational coordinate. -/
def exactOwner (value : Rational) : Sidecar (exactChannel value) :=
  Sidecar.ofRational (RationalSidecar.exact (⟨value, 0⟩ : Gaussian.Basic.Canonical))

/-- Every exact rational real channel is operationally real. -/
def exactReal (value : Rational) :
    NamedEquivalent (exactChannel value).name (exactChannel value).conj.name := by
  have same : Gaussian.Basic.Canonical.conj (⟨value, 0⟩ : Gaussian.Basic.Canonical) = ⟨value, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0
      exact neg_zero
  have comparison := CoherentNamed.conj_exact (⟨value, 0⟩ : Gaussian.Basic.Canonical)
  rewrite [same] at comparison
  exact comparison.symm

/-- Strict real-coordinate order between two exact rational channels. -/
def exactStrict (left right : Rational) (less : left < right) :
    RealOrder.Strict (exactChannel left) (exactChannel right) := by
  refine ⟨_, (fun possible => possible), _, (fun possible => possible), right - left,
    Arithmetic.sub_pos_direct less, ?_⟩
  intro first second firstPossible secondPossible
  change first = (⟨left, 0⟩ : Gaussian.Basic.Canonical) at firstPossible
  change second = (⟨right, 0⟩ : Gaussian.Basic.Canonical) at secondPossible
  cases firstPossible
  cases secondPossible
  exact Basic.le_refl _

/-- Weak lower bound in a rational interval for an exact rational channel. -/
def exactLower (bounds : Rat.Interval.Bounds) (value : Rational) (ge : bounds.lower ≤ value) :
    IntervalSampler.LowerWeak bounds (exactChannel value) :=
  if eq : bounds.lower = value then
    .inr (congrArg (fun x => (exactChannel x).name) eq ▸ NamedEquivalent.refl (exactChannel value).name)
  else
    .inl (exactStrict bounds.lower value (lt_of_le_of_ne ge eq))

/-- Weak upper bound in a rational interval for an exact rational channel. -/
def exactUpper (bounds : Rat.Interval.Bounds) (value : Rational) (le : value ≤ bounds.upper) :
    IntervalSampler.UpperWeak bounds (exactChannel value) :=
  if eq : value = bounds.upper then
    .inr (congrArg (fun x => (exactChannel x).name) eq ▸ NamedEquivalent.refl (exactChannel bounds.upper).name)
  else
    .inl (exactStrict value bounds.upper (lt_of_le_of_ne le eq))

/-- Distinct rational coordinates produce operationally distinct exact channels. -/
theorem exactDistinct {left right : Rational} (different : left ≠ right) :
    ¬ Nonempty (NamedEquivalent (exactChannel left).name (exactChannel right).name) := by
  intro equivalent
  cases equivalent with
  | intro comparison =>
    apply different
    have same := Equivalent.constant_samples_eq comparison (⟨left, 0⟩ : Gaussian.Basic.Canonical)
      (⟨right, 0⟩ : Gaussian.Basic.Canonical) (fun _ => rfl) (fun _ => rfl)
    exact congrArg Gaussian.Basic.Canonical.re same

/-- Transport an exact scalar polynomial evaluation to an operational Horner equivalence. -/
def exactHornerStep (polynomial : Basic.CoefficientPolynomial) (source target : Rational)
    (evaluates : Evaluation.scalarEval source polynomial = target) :
    NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) (exactChannel source)).name
      (exactChannel target).name := by
  have evaluated : (gaussianTable polynomial).eval (⟨source, 0⟩ : Gaussian.Basic.Canonical) = ⟨target, 0⟩ := by
    change (gaussianTable polynomial).eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate source) = _
    rewrite [Map.Gaussian.eval_gaussianPolynomial, Ascending.eval_ofAscending, evaluates]
    rfl
  have actual := Horner.polynomialEval_exact (gaussianTable polynomial) (⟨source, 0⟩ : Gaussian.Basic.Canonical)
  rewrite [evaluated] at actual
  exact actual

/-- The certified rational interval `[-6/5, 21/20]` enclosing the quadratic three-cycle. -/
@[expose] def quadraticBounds : Rat.Interval.Bounds := ⟨-(6 / 5), 21 / 20, by decide⟩

/-- Validated period-three input for `quadratic` with cycle `-1 → 0 → 1 → -1`. -/
def quadraticInput : Input :=
  { polynomial := quadratic
    first := exactChannel (-1)
    second := exactChannel 0
    third := exactChannel 1
    firstOwner := exactOwner (-1)
    secondOwner := exactOwner 0
    thirdOwner := exactOwner 1
    firstReal := exactReal (-1)
    firstStep := exactHornerStep quadratic (-1) 0 quadratic_cycle.1
    secondStep := exactHornerStep quadratic 0 1 quadratic_cycle.2.1
    thirdStep := exactHornerStep quadratic 1 (-1) quadratic_cycle.2.2
    firstSecondDistinct := exactDistinct (by decide) }

/-- The three cycle channels of `quadraticInput` are `-1`, `0`, and `1`. -/
theorem quadraticInput_channels :
    quadraticInput.first = exactChannel (-1) ∧
      quadraticInput.second = exactChannel 0 ∧
      quadraticInput.third = exactChannel 1 := by
  unfold quadraticInput
  exact ⟨rfl, rfl, rfl⟩

/-- The certified unit interval `[0, 1]` enclosing the cubic and reflected-cubic three-cycles. -/
@[expose] def unitBounds : Rat.Interval.Bounds := ⟨0, 1, by decide⟩

/-- Validated period-three input for `cubic` with cycle `0 → 1/2 → 1 → 0`. -/
def cubicInput : Input :=
  { polynomial := cubic
    first := exactChannel 0
    second := exactChannel (1 / 2)
    third := exactChannel 1
    firstOwner := exactOwner 0
    secondOwner := exactOwner (1 / 2)
    thirdOwner := exactOwner 1
    firstReal := exactReal 0
    firstStep := exactHornerStep cubic 0 (1 / 2) cubic_cycle.1
    secondStep := exactHornerStep cubic (1 / 2) 1 cubic_cycle.2.1
    thirdStep := exactHornerStep cubic 1 0 cubic_cycle.2.2
    firstSecondDistinct := exactDistinct (by decide) }

/-- Validated period-three input for `reflectedCubic` with reverse cycle `0 → 1 → 1/2 → 0`. -/
def reflectedCubicInput : Input :=
  { polynomial := reflectedCubic
    first := exactChannel 0
    second := exactChannel 1
    third := exactChannel (1 / 2)
    firstOwner := exactOwner 0
    secondOwner := exactOwner 1
    thirdOwner := exactOwner (1 / 2)
    firstReal := exactReal 0
    firstStep := exactHornerStep reflectedCubic 0 1 reflectedCubic_cycle.1
    secondStep := exactHornerStep reflectedCubic 1 (1 / 2) reflectedCubic_cycle.2.1
    thirdStep := exactHornerStep reflectedCubic (1 / 2) 0 reflectedCubic_cycle.2.2
    firstSecondDistinct := exactDistinct (by decide) }

/-- Construct an exactly `n`-periodic orbit for `quadraticInput` at any requested positive period `n`. -/
def quadraticOrbit (n : Nat) (positive : 0 < n) : PeriodicOrbit quadraticInput n positive :=
  PeriodThree.construct quadraticInput n positive

/-- Construct an exactly `n`-periodic orbit for `cubicInput` at any requested positive period `n`. -/
def cubicOrbit (n : Nat) (positive : 0 < n) : PeriodicOrbit cubicInput n positive :=
  PeriodThree.construct cubicInput n positive

/-- Construct an exactly `n`-periodic orbit for `reflectedCubicInput` at any requested positive period `n`. -/
def reflectedCubicOrbit (n : Nat) (positive : 0 < n) : PeriodicOrbit reflectedCubicInput n positive :=
  PeriodThree.construct reflectedCubicInput n positive

end Purelib.Examples.Dynamics.Interval.ThreeCycle
end
