module

public import Purelib.RootIsolation.Residual.Global.Samples
public import Purelib.RootIsolation.Residual.Global.Stability
public import Purelib.RootIsolation.Power.Isolation
public import Purelib.RootIsolation.Power.Isolation.Track
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Power

open Purelib.Riemann
open Purelib.RootIsolation.Residual

/-!
# Original owner localization of finite power-root readings

The named power equation gives a zero residual for the original power
polynomial on the same geometric samples. Retained global localization then
assigns one actual reading to the original complete power-root isolation.
-/

public section

namespace Purelib.RootIsolation.Power.Localization

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- A retained named power equation identifies the original synchronized power-polynomial residual with zero. -/
def residualEquivalent (parameter : Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree)
    (source : GeometricApproximation)
    (equation : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) degree.value).name
      (CoherentNamed.Coherence.exact parameter).name) :
    Equivalent
      (Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree) source).toApproximation
      (GeometricApproximation.exact 0).toApproximation := by
  let power := source.power degree.value
  let constant := GeometricApproximation.exact parameter
  let discrepancy := power.sub constant
  have powerEquivalent := GeometricApproximation.equivalent_of_named power constant
    ((source.power_equivalent_namedPower degree.value).trans
      (equation.trans (Geometric.exact_equivalent parameter)))
  have difference := GeometricApproximation.sub_equivalent power constant constant constant powerEquivalent
    (Equivalent.refl constant.toApproximation)
  have cancelled : Equivalent
      (constant.sub constant).toApproximation (GeometricApproximation.exact 0).toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro index
      change parameter - parameter = 0
      exact Gaussian.Basic.sub_self parameter)
  have samples : Equivalent
      (Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree) source).toApproximation
      discrepancy.toApproximation := Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
    intro index
    change
      (Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree) source).sample index =
        discrepancy.sample index
    rw [Geometric.polynomialEval_sample, Power.Gaussian.rootPolynomial_eval,
      GeometricApproximation.sub_sample, GeometricApproximation.power_sample, GeometricApproximation.exact_sample])
  exact Equivalent.trans samples (Equivalent.trans difference cancelled)

/-- Localize one original power-root reading using the same prepared complete isolation and retained power equation.

The parameter and positive degree index the original power polynomial.
The supplied starting floor and radius request determine an actual sample
index, localized track and owner of that same complete isolation.
-/
def localize {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (source : GeometricApproximation)
    (equation : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) degree.value).name
      (CoherentNamed.Coherence.exact parameter).name)
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    Global.Assignment.LocalizedReading (Power.Isolation.isolationInput nonzero degree atLeastTwo)
      source start epsilon :=
  prepared.localize source (residualEquivalent parameter degree source equation) start positive

/-- Select one original power-root owner with whole-program agreement from its retained named power equation.

The same original complete isolation and elimination are retained. The
selection automatically pays its owner gap, localization radius and all
later comparison requests for the original geometric sample program.
-/
def selectRoot {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (source : GeometricApproximation)
    (equation : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) degree.value).name
      (CoherentNamed.Coherence.exact parameter).name) : prepared.RootSelection source :=
  prepared.selectRoot source (residualEquivalent parameter degree source equation)

/-- Read a selected original power-root owner index at its same retained displayed power degree. -/
@[expose] def ownerIndex {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}
    {prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)}
    {source : GeometricApproximation} (selected : prepared.RootSelection source) : Fin degree.value :=
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  Fin.cast (input.isolation.tracks_length.trans (Power.Gaussian.rootPolynomial_degree parameter degree))
    selected.1.2.owner.owner

/-- Selections retaining the same initial localized reading retain the same bounded original owner index. -/
theorem ownerIndex_eq_of_anchor_eq {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}
    {prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)}
    {source : GeometricApproximation} (first second : prepared.RootSelection source)
    (same : first.1 = second.1) : ownerIndex first = ownerIndex second := by
  cases first with
  | mk firstAnchor firstComparison =>
    cases second with
    | mk secondAnchor secondComparison =>
      cases same
      rfl

/-- The selected power-root owner retains its same isolation track at the displayed degree index. -/
theorem ownerTrack_eq_isolatedTrack {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}
    {prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)}
    {source : GeometricApproximation} (selected : prepared.RootSelection source) :
    prepared.ownerTrack selected.1.2.owner =
      Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo (ownerIndex selected) := by
  rw [prepared.ownerTrack_eq]
  apply congrArg (fun index => (Power.Isolation.isolationInput nonzero degree atLeastTwo).isolation.tracks.get index)
  apply Fin.ext
  rfl

/-- Samples in one original isolated source box identify a selected program's same original owner index.

The actual selected comparison and both retained box containments cannot
cross the original complete isolation's positive gap. No second root or
program comparison is supplied or constructed.
-/
theorem ownerIndex_eq_of_samples_inside {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}
    {prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)}
    {source : GeometricApproximation} (selected : prepared.RootSelection source) (index : Fin degree.value)
    (inside : ∀ stage, (Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index).initial.box.Contains
      (source.sample stage)) : ownerIndex selected = index := by
  by_cases equal : ownerIndex selected = index
  · exact equal
  · have separated : (prepared.ownerTrack selected.1.2.owner).initial.box.Separated
        (Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index).initial.box := by
      rw [ownerTrack_eq_isolatedTrack selected]
      exact (Power.Isolation.isolationResult nonzero degree atLeastTwo).trackAt_pairwiseSeparated _ _
        (fun sameIndex => equal (Fin.ext (congrArg
          (fun index : Fin (Power.Gaussian.rootPolynomial parameter degree).natDegree => index.val)
          sameIndex)))
    exact (Equivalent.not_of_separated (prepared.ownerSample_inside selected.1.2.owner) inside
      separated selected.2.symm).elim

/-- A named comparison to an original isolated power-root program identifies the same retained original owner index.

The selection's complete root program and the supplied original track
both keep their initial-box containment. Different original degree indices
would separate those boxes, contradicting the two finite comparisons.
-/
theorem ownerIndex_eq_of_named_equivalent {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}
    {prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)}
    {source : GeometricApproximation} (selected : prepared.RootSelection source) (index : Fin degree.value)
    (same : NamedEquivalent source.toApproximation.toNamed
      (RootContinuation.CoherentRoot.named
        (Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index)).name) :
    ownerIndex selected = index := by
  by_cases equal : ownerIndex selected = index
  · exact equal
  · let original := Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index
    have sampled : Equivalent source.toApproximation (RootContinuation.CoherentRoot.approximation original) :=
      Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling source.toApproximation))
        (Equivalent.trans same
          (Equivalent.toNamed_sampling (RootContinuation.CoherentRoot.approximation original)))
    have roots := Equivalent.trans (Equivalent.symm selected.2) sampled
    have separated : (prepared.ownerTrack selected.1.2.owner).initial.box.Separated original.initial.box := by
      rw [ownerTrack_eq_isolatedTrack selected]
      exact (Power.Isolation.isolationResult nonzero degree atLeastTwo).trackAt_pairwiseSeparated _ _
        (fun sameIndex => equal (Fin.ext (congrArg
          (fun index : Fin (Power.Gaussian.rootPolynomial parameter degree).natDegree => index.val)
          sameIndex)))
    have contained : ∀ stage, original.initial.box.Contains
        ((RootContinuation.CoherentRoot.approximation original).sample stage) := by
      intro stage
      rw [RootContinuation.CoherentRoot.approximation_sample]
      exact (RootContinuation.CoherentRoot.state_refines_of_le original (Nat.zero_le stage)).contains
        (RootContinuation.CoherentRoot.state original stage).box.contains_anchor
    exact (Equivalent.not_of_separated (prepared.ownerSample_inside selected.1.2.owner) contained separated roots).elim

end Purelib.RootIsolation.Power.Localization
