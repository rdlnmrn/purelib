module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Approximation.Gaussian.Sequence.Name
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Closed real intervals for finite named candidates

Containment concerns every rational candidate at a specified process state.
It includes the endpoints and makes no assertion about a completed point.
-/

public section
namespace Purelib.Approximation.Gaussian.Name.RealInterval

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)

/-- Every candidate at the retained named state lies on the real axis inside the closed interval.

This is evidence about the original candidate set, not an invariant of an
arbitrary operationally equivalent name with a different candidate set.
-/
@[expose] def Contains (interval : Interval.Bounds) (input : Named) : Prop :=
  ∀ {candidate : Canonical}, input.process.Possible input.state candidate →
    candidate.im = 0 ∧ interval.Contains candidate.re

/-- The canonical sampler of an interval-contained name has real, in-range samples. -/
theorem sample_contains {interval : Interval.Bounds} {input : Named} (inside : Contains interval input)
    (index : Nat) :
    ((GeometricApproximation.ofNamed input).sample index).im = 0 ∧
      interval.Contains ((GeometricApproximation.ofNamed input).sample index).re := by
  apply inside
  exact Process.Sampling.witnessAt_possible_start input.process input.state index

/-- Real, in-range geometric samples give closed containment for their sequence-backed name.

The sequence process's possible values are precisely its displayed later
samples, so each candidate inherits the supplied sample certificate.
-/
theorem ofSamples (interval : Interval.Bounds) (source : GeometricApproximation)
    (inside : ∀ index, (source.sample index).im = 0 ∧ interval.Contains (source.sample index).re) :
    Contains interval source.toApproximation.toNamed := by
  intro candidate possible
  change ∃ later : Nat, 0 ≤ later ∧ candidate = source.sample later at possible
  obtain ⟨later, _, equal⟩ := possible
  rw [equal]
  exact inside later

end Purelib.Approximation.Gaussian.Name.RealInterval

namespace Purelib.Approximation.Gaussian.Name.RealInterval

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- An exact real rational channel lies in every supplied interval containing it. -/
theorem exact (interval : Interval.Bounds) (value : Fraction.Rational)
    (inside : interval.Contains value) : Contains interval (Coherence.exact ⟨value, 0⟩).name := by
  intro candidate possible
  change candidate = (⟨value, 0⟩ : Canonical) at possible
  cases possible
  exact ⟨rfl, inside⟩

/-- A pointwise interval bound for sums applies to the original coherent sum process.

The range condition covers independently possible operand candidates; it does
not identify two occurrences of the same channel's sampled value.
-/
theorem add {left right : CoherentNamed} (leftInterval rightInterval target : Interval.Bounds)
    (leftInside : Contains leftInterval left.name) (rightInside : Contains rightInterval right.name)
    (range : ∀ x y : Fraction.Rational, leftInterval.Contains x → rightInterval.Contains y →
      target.Contains (x + y)) : Contains target (left.add right).name := by
  intro candidate possible
  change ∃ x y : Canonical, left.name.process.Possible left.name.state x ∧
    right.name.process.Possible right.name.state y ∧ candidate = x + y at possible
  obtain ⟨x, y, xPossible, yPossible, rfl⟩ := possible
  have leftBound := leftInside xPossible
  have rightBound := rightInside yPossible
  constructor
  · change x.im + y.im = 0
    rewrite [leftBound.1, rightBound.1]
    ring1
  · change target.Contains (x.re + y.re)
    exact range x.re y.re leftBound.2 rightBound.2

/-- A pointwise interval bound for products applies to the original coherent product process.

Both operand ranges are checked on their independently possible original
readings, including when the operands share the same named source.
-/
theorem mul {left right : CoherentNamed} (leftInterval rightInterval target : Interval.Bounds)
    (leftInside : Contains leftInterval left.name) (rightInside : Contains rightInterval right.name)
    (range : ∀ x y : Fraction.Rational, leftInterval.Contains x → rightInterval.Contains y →
      target.Contains (x * y)) : Contains target (left.mul right).name := by
  intro candidate possible
  change ∃ x y : Canonical, left.name.process.Possible left.name.state x ∧
    right.name.process.Possible right.name.state y ∧ candidate = x * y at possible
  obtain ⟨x, y, xPossible, yPossible, rfl⟩ := possible
  have leftBound := leftInside xPossible
  have rightBound := rightInside yPossible
  constructor
  · change x.re * y.im + x.im * y.re = 0
    rewrite [leftBound.1, rightBound.1]
    ring1
  · change target.Contains (x.re * y.re - x.im * y.im)
    rewrite [leftBound.1, rightBound.1]
    have result := range x.re y.re leftBound.2 rightBound.2
    have equal : x.re * y.re - 0 * 0 = x.re * y.re := by ring1
    rewrite [equal]
    exact result

end Purelib.Approximation.Gaussian.Name.RealInterval

end
