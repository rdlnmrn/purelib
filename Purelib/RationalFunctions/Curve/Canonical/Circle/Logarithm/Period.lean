module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
public import Purelib.Approximation.Gaussian.Process.Imaginary.Positive
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample
import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Operational separation of the retained circle source period

The same twelve ordered original source programs have a uniform finite
imaginary lower bound. Their existing geometric source-bank comparison
transports a positive enclosure to the original operational increment;
no geometric winding or completed integral supplies that separation.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Process.Imaginary.Positive.Basic (PositiveEnclosure)
open Purelib.Approximation.Rational.Geometric
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Riemann.Periods

/-- Every finite sample of the original twelve-program circle source bank has imaginary coordinate at least three.

The retained ordered source samples are the original three reduced
increments repeated on four quarters. Each finite Horner sample retains
at least its positive reduced height, whose fourfold sum is `532 / 165`.
-/
theorem unitLoop_sample_im (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs) (depth : Nat) :
    (3 : Rational) ≤ ((RefinementProgram.geometricSum programs).sample depth).im := by
  have first := Local.Horner.Sample.im_le_sample_im (z := (⟨0, 1 / 3⟩ : Canonical))
    (by decide) rfl (by decide) depth
  have second := Local.Horner.Sample.im_le_sample_im (z := (⟨0, 3 / 11⟩ : Canonical))
    (by decide) rfl (by decide) depth
  have third := Local.Horner.Sample.im_le_sample_im (z := (⟨0, 1 / 5⟩ : Canonical))
    (by decide) rfl (by decide) depth
  have sum := add_le_add first (add_le_add second third)
  have four := Arithmetic.mul_le_mul_of_nonneg_left_direct sum (by decide : (0 : Rational) ≤ 4)
  have samples := unitLoop_samples seed depth
  rewrite [← retained] at samples
  rewrite [RefinementProgram.geometricSum_sample_eq_gaussianSum, samples]
  calc
    (3 : Rational) ≤ 4 * ((1 / 3 : Rational) + (3 / 11 + 1 / 5)) := by decide
    _ ≤ 4 * ((Local.Horner.Sample.sample (⟨0, 1 / 3⟩ : Canonical) depth).im +
        ((Local.Horner.Sample.sample (⟨0, 3 / 11⟩ : Canonical) depth).im +
          (Local.Horner.Sample.sample (⟨0, 1 / 5⟩ : Canonical) depth).im)) := four
    _ = _ := by
      rewrite [Norm.Sum.Basic.gaussianSum_append, Norm.Sum.Basic.gaussianSum_append,
        Norm.Sum.Basic.gaussianSum_append]
      simp only [Norm.Sum.Basic.gaussianSum, Gaussian.Basic.add_im, Gaussian.Basic.zero_im]
      ring1

/-- Prepare a positive enclosure from the supplied original geometric source-bank cache.

Only the retained error scale selects the finite state. The rational lower
bound is one; the original sample lower bound proves whole-ball membership
without evaluating a source model in the executable constructor.
-/
@[expose] def positiveEnclosure (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum programs) :
    PositiveEnclosure (PeriodMatrix.geometricNamed source) where
  state := Search.firstQuarterBelow source.errorScale 0 1
  lower := 1
  positive := by decide
  inside_lower := by
    intro value inside
    let index := Search.firstQuarterBelow source.errorScale 0 1
    have center : (3 : Rational) ≤ (source.sample index).im := by
      rewrite [source_eq]
      exact unitLoop_sample_im seed programs retained index
    have radius := Search.firstQuarterBelow_accurate source.errorScale source.errorScale_nonneg
      0 1 (by decide)
    change Norm.Basic.normSq (value - source.sample index) ≤ quarterRadius source.errorScale index at inside
    have coordinates := Norm.Bounds.coordinate_bounds_of_normSq_le (r := (1 : Rational)) (by decide)
      (inside.trans radius.le)
    have displacement : -(1 : Rational) ≤ value.im - (source.sample index).im := coordinates.2.2.1
    calc
      (1 : Rational) ≤ 3 + -1 := by decide
      _ ≤ (source.sample index).im + -1 := add_le_add center (le_refl _)
      _ = -1 + (source.sample index).im := by ring1
      _ ≤ (value.im - (source.sample index).im) + (source.sample index).im :=
        add_le_add displacement (le_refl _)
      _ = value.im := by ring1

/-- The same original ordered source-bank output is operationally nonzero.

The source-bank output comparison and the retained positive enclosure are
both derived from the supplied original program and geometric caches.
-/
theorem output_not_isZero (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (programs : List RefinementProgram) (retained : programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum programs) :
    ¬ Equivalence.Zero.IsZero (RefinementProgram.outputSum programs) := by
  have positive := positiveEnclosure seed programs retained source source_eq
  have agreement := RefinementProgram.outputSum_equivalent_geometricSum programs
  rewrite [← source_eq] at agreement
  exact fun zero => positive.not_isZero ((Equivalence.Zero.isZero_respects agreement).mp zero)

/-- The original retained circle primitive-path increment is operationally nonzero. -/
theorem integralSum_not_isZero (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs)
    (source : GeometricApproximation) (source_eq : source = RefinementProgram.geometricSum path.programs) :
    ¬ Equivalence.Zero.IsZero path.integralSum := by
  rewrite [path.integralSum_eq_outputSum]
  exact output_not_isZero seed path.programs retained source source_eq

/-- Signed multiples of the same retained circle source increment have unique integer coefficients.

The finite source FTC identifies the original path increment with its
ordered output bank. Actual signed-bank model samples provide separation;
no exponential-unit or geometric-winding claim selects the coefficient.
-/
theorem intMultiple_injective (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs) (first second : Int)
    (equivalent : Equivalence.NamedEquivalent
      (Multiple.intMultiple first path.integralSum).name
      (Multiple.intMultiple second path.integralSum).name) : first = second := by
  rewrite [path.integralSum_eq_outputSum] at equivalent
  exact RefinementProgram.signedCopies_injective path.programs 3 (by decide)
    (unitLoop_sample_im seed path.programs retained) first second
    ((RefinementProgram.outputSum_signedCopies path.programs first).trans
      (equivalent.trans (RefinementProgram.outputSum_signedCopies path.programs second).symm))

/-- A signed multiple of the retained circle source increment is operationally zero exactly at integer zero. -/
theorem intMultiple_isZero_iff (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs) (count : Int) :
    Equivalence.Zero.IsZero (Multiple.intMultiple count path.integralSum) ↔ count = 0 := by
  rewrite [path.integralSum_eq_outputSum]
  exact (Equivalence.Zero.isZero_respects (RefinementProgram.outputSum_signedCopies path.programs count)).symm.trans
    (RefinementProgram.signedCopies_isZero_iff path.programs 3 (by decide)
      (unitLoop_sample_im seed path.programs retained) count)

/-- Decide operational zero for this exact signed family by the retained integer alone.

The success and nonzero branches use the original source separation laws;
execution performs integer equality and never evaluates a source program.
-/
@[expose] def intMultipleZeroDecidable
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
    (retained : path.programs = (unitLoop seed).2.programs) (count : Int) :
    Decidable (Equivalence.Zero.IsZero (Multiple.intMultiple count path.integralSum)) :=
  if zero : count = 0 then
    .isTrue ((intMultiple_isZero_iff seed terminal path retained count).mpr zero)
  else
    .isFalse (fun identity => zero ((intMultiple_isZero_iff seed terminal path retained count).mp identity))

section

variable (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
  (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
  (path : Integration.Path.Primitive.PrimitivePath seed.output terminal.output)
  (retained : path.programs = (unitLoop seed).2.programs)

include retained

/-- A supplied source-derived period reading vanishes exactly at its retained integer zero.

The original channel and canonical source path remain the two comparison
owners. This law consumes an already proved operational reading; it does
not construct a period classification for an arbitrary channel.
-/
theorem isZero_iff_of_reading (value : CoherentNamed) (count : Int)
    (reading : Equivalence.NamedEquivalent value.name
      (Multiple.intMultiple count path.integralSum).name) :
    Equivalence.Zero.IsZero value ↔ count = 0 :=
  (Equivalence.Zero.isZero_respects reading).trans
    (intMultiple_isZero_iff seed terminal path retained count)

/-- Two source-derived readings of the same original channel have identical signed period coefficients.

Both operational comparisons are supplied explicitly. Separation concerns
the actual retained canonical source increment, with no exponential or
universal path-classification premise.
-/
theorem coefficient_unique_of_readings (value : CoherentNamed) (first second : Int)
    (firstReading : Equivalence.NamedEquivalent value.name
      (Multiple.intMultiple first path.integralSum).name)
    (secondReading : Equivalence.NamedEquivalent value.name
      (Multiple.intMultiple second path.integralSum).name) : first = second :=
  intMultiple_injective seed terminal path retained first second (firstReading.symm.trans secondReading)

/-- An already classified original directed difference identifies its outputs exactly at coefficient zero.

The forward direction uses the original operational difference-of-equals
law; the reverse direction uses its original cancellation law. The source
comparison, original output owners and sign are retained throughout.
-/
theorem equivalent_iff_of_reading (source target : CoherentNamed) (count : Int)
    (reading : Equivalence.NamedEquivalent (Name.Coherent.Difference.difference source target).name
      (Multiple.intMultiple count path.integralSum).name) :
    Nonempty (Equivalence.NamedEquivalent target.name source.name) ↔ count = 0 := by
  constructor
  · intro ⟨same⟩
    exact (isZero_iff_of_reading seed terminal path retained _ count reading).mp
      ⟨Name.Coherent.Difference.difference_zero_of_equivalent source target same⟩
  · intro zero
    cases zero
    exact ⟨Name.Coherent.Difference.equivalent_of_difference_zero source target reading⟩

end

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period

end
