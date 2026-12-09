module

public import Purelib.RootIsolation.Track.Approximation.Sampling
import Purelib.RootIsolation.Track.Approximation.Process
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Process.Based
public import Purelib.Approximation.Gaussian.Process.Coherence.Basic
public import Purelib.RootIsolation.FTA.Squarefree.Input
import Purelib.RootIsolation.State.WindingOne.Comparison
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Coherence of winding-one states refining one original box -/

public section

namespace Purelib.RootIsolation.Track.Approximation.Process

open Purelib
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.Data.Rat.Fraction.Order

variable {p : CoefficientPolynomial} {ambient : Box}

/-- The refining process is coherent with each original box's squared diagonal as its allowance.

Winding excludes disjoint states, so any pair of possible readings pays the two actual
box diameters. Accuracy uses the unchanged refinement request on the original track.
-/
@[expose] def refiningCoherent (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p) :
    Process.Coherence.Basic.Coherent (toRefiningProcess track) where
  allowance state := state.source.box.diagonalSq
  allowance_nonneg state := state.source.box.diagonalSq_nonneg
  ball_radius_le _ := le_rfl
  possible_close := by
    intro l r x y hx hy
    have overlap := State.WindingOne.Comparison.not_separated_inside_winding_one input track.initial l.source r.source
      (refines_initial track l) (refines_initial track r)
    exact (Box.normSq_sub_le_of_not_separated overlap hx hy).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide)
        (add_nonneg l.source.box.diagonalSq_nonneg r.source.box.diagonalSq_nonneg))
  accuracyRequest target := target
  accuracyRequest_pos positive := positive
  refine_accurate state _ _ request positive paid :=
    ((toProcess track).accurate state.source request positive).trans paid

/-- The original winding track as a coherent arithmetic name starting at its initial box. -/
@[expose] def refiningName (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p) :
    Name.Coherent.CoherentNamed :=
  ⟨⟨toRefiningProcess track, Process.Based.BasedState.initial (toProcess track) track.initial⟩,
    refiningCoherent track input⟩

/-- The actual sampled winding state of the coherent track, including its initial-box invariant. -/
@[expose] def refiningStateAt (track : WindingOneTrack p ambient) (i : Nat) :
    (toRefiningProcess track).State :=
  Process.Sampling.stateAt (toRefiningProcess track)
    (Process.Based.BasedState.initial (toProcess track) track.initial) i

/-- Refining the coherent name follows exactly the original track's sequence of winding states. -/
theorem refiningStateAt_source (track : WindingOneTrack p ambient) (i : Nat) :
    (refiningStateAt track i).source = Track.Approximation.Sampling.stateAt track i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact congrArg (fun state => (toProcess track).refine state (Process.Sampling.refinementTarget (i + 1))
      (Process.Sampling.refinementTarget_pos (i + 1))) ih

/-- Adding the initial-box containment proof preserves the original winding-track name at every sampled index. -/
def refiningName_equivalent_initial (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p) :
    Equivalence.NamedEquivalent (refiningName track input).name (Track.Approximation.Name.initialNamed track) :=
  Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ fun index => by
    change (refiningStateAt track index).source.box.anchor =
      (Track.Approximation.Sampling.stateAt track index).box.anchor
    rw [refiningStateAt_source]

end Purelib.RootIsolation.Track.Approximation.Process

end
