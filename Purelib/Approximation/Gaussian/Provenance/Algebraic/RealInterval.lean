module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Interval
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Weak algebraic bounds from a contained equivalent sampler

The actual algebraic input is compared with each original exact rational
endpoint. A retained contained sample name excludes only the two strict
outside branches, leaving each original strict-inside or equality branch.
-/

public section
namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealInterval

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The original exact rational endpoint has an algebraic owner. -/
def endpointOwner (value : Fraction.Rational) : Sidecar (IntervalSampler.endpoint value) :=
  Sidecar.ofRational (RationalSidecar.exact (⟨value, 0⟩ : Canonical))

/-- The original exact rational endpoint is operationally real. -/
def endpointReal (value : Fraction.Rational) :
    NamedEquivalent (IntervalSampler.endpoint value).name (IntervalSampler.endpoint value).conj.name := by
  have same : Canonical.conj (⟨value, 0⟩ : Canonical) = ⟨value, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Fraction.Rational) = 0
      rw [neg_zero]
  have compared := CoherentNamed.conj_exact (⟨value, 0⟩ : Canonical)
  rewrite [same] at compared
  exact compared.symm

/-- An interval-contained name cannot be strictly below its exact lower endpoint. -/
private theorem notBelow {bounds : Rat.Interval.Bounds} {sample : CoherentNamed}
    (inside : Name.RealInterval.Contains bounds sample.name)
    (outside : Strict sample (IntervalSampler.endpoint bounds.lower)) : False := by
  let point := sample.name.process.witness outside.firstState
  have bounded := (inside (outside.firstPersists point.property)).2.1
  have endpointPossible : (IntervalSampler.endpoint bounds.lower).name.process.Possible outside.secondState
      (⟨bounds.lower, 0⟩ : Canonical) := by
    change (⟨bounds.lower, 0⟩ : Canonical) = _
    rfl
  have separated := outside.lower point.property endpointPossible
  change outside.gap ≤ bounds.lower - point.val.re at separated
  have nonpositive : bounds.lower - point.val.re ≤ 0 :=
    Fraction.Order.Boundary.sub_nonpositive_iff.mpr bounded
  exact outside.positive.2 (separated.trans nonpositive)

/-- An interval-contained name cannot be strictly above its exact upper endpoint. -/
private theorem notAbove {bounds : Rat.Interval.Bounds} {sample : CoherentNamed}
    (inside : Name.RealInterval.Contains bounds sample.name)
    (outside : Strict (IntervalSampler.endpoint bounds.upper) sample) : False := by
  let point := sample.name.process.witness outside.secondState
  have bounded := (inside (outside.secondPersists point.property)).2.2
  have endpointPossible : (IntervalSampler.endpoint bounds.upper).name.process.Possible outside.firstState
      (⟨bounds.upper, 0⟩ : Canonical) := by
    change (⟨bounds.upper, 0⟩ : Canonical) = _
    rfl
  have separated := outside.lower endpointPossible point.property
  change outside.gap ≤ point.val.re - bounds.upper at separated
  have nonpositive : point.val.re - bounds.upper ≤ 0 :=
    Fraction.Order.Boundary.sub_nonpositive_iff.mpr bounded
  exact outside.positive.2 (separated.trans nonpositive)

/-- The retained lower algebraic comparison and the same contained sample exclude only the outside branch. -/
def lowerWeak {bounds : Rat.Interval.Bounds} {input sample : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name}
    (compared : Sidecar.OrderResult (endpointOwner bounds.lower) owner (endpointReal bounds.lower) real)
    (equivalent : NamedEquivalent input.name sample.name) (inside : Name.RealInterval.Contains bounds sample.name) :
    IntervalSampler.LowerWeak bounds input :=
  match compared.order with
  | .inl equal => .inr equal
  | .inr (.inl strict) => .inl strict
  | .inr (.inr outside) =>
    False.elim (notBelow inside (outside.replaceFirst equivalent).2.val)

/-- The retained upper algebraic comparison and the same contained sample exclude only the outside branch. -/
def upperWeak {bounds : Rat.Interval.Bounds} {input sample : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name}
    (compared : Sidecar.OrderResult owner (endpointOwner bounds.upper) real (endpointReal bounds.upper))
    (equivalent : NamedEquivalent input.name sample.name) (inside : Name.RealInterval.Contains bounds sample.name) :
    IntervalSampler.UpperWeak bounds input :=
  match compared.order with
  | .inl equal => .inr equal
  | .inr (.inl strict) => .inl strict
  | .inr (.inr outside) =>
    False.elim (notAbove inside (outside.replaceSecond equivalent).2.val)

set_option genInjectivity false in
/-- The original two endpoint comparisons and their readback weak bounds.

Both comparisons use the same original algebraic owner and realness witness.
The resulting weak signs are read from those comparisons, with strict outside
branches excluded by the supplied paid equivalence to a contained sampler.
-/
structure Bounds (bounds : Rat.Interval.Bounds) (input sample : CoherentNamed) (owner : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (equivalent : NamedEquivalent input.name sample.name)
    (inside : Name.RealInterval.Contains bounds sample.name) where
  /-- The actual comparison of the original lower endpoint with the original input. -/
  lowerComparison : Sidecar.OrderResult (endpointOwner bounds.lower) owner (endpointReal bounds.lower) real
  /-- The lower comparison is the original algebraic comparison computation. -/
  lowerComparison_eq : lowerComparison = Sidecar.compareOrder (endpointOwner bounds.lower) owner
    (endpointReal bounds.lower) real
  /-- The actual comparison of the original input with the original upper endpoint. -/
  upperComparison : Sidecar.OrderResult owner (endpointOwner bounds.upper) real (endpointReal bounds.upper)
  /-- The upper comparison is the original algebraic comparison computation. -/
  upperComparison_eq : upperComparison = Sidecar.compareOrder owner (endpointOwner bounds.upper) real
    (endpointReal bounds.upper)
  /-- The original lower weak comparison read from the retained comparison. -/
  lower : IntervalSampler.LowerWeak bounds input
  /-- The lower weak branch uses the same retained comparison and contained sampler. -/
  lower_eq : lower = lowerWeak lowerComparison equivalent inside
  /-- The original upper weak comparison read from the retained comparison. -/
  upper : IntervalSampler.UpperWeak bounds input
  /-- The upper weak branch uses the same retained comparison and contained sampler. -/
  upper_eq : upper = upperWeak upperComparison equivalent inside

constructive_injectivity Bounds

/-- Compare the same original algebraic input with both endpoints and retain its weak interval bounds. -/
def bounds (interval : Rat.Interval.Bounds) (input sample : CoherentNamed) (owner : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (equivalent : NamedEquivalent input.name sample.name)
    (inside : Name.RealInterval.Contains interval sample.name) :
    Bounds interval input sample owner real equivalent inside :=
  let lower := Sidecar.compareOrder (endpointOwner interval.lower) owner (endpointReal interval.lower) real
  let upper := Sidecar.compareOrder owner (endpointOwner interval.upper) real (endpointReal interval.upper)
  ⟨lower, rfl, upper, rfl, lowerWeak lower equivalent inside, rfl, upperWeak upper equivalent inside, rfl⟩

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealInterval
