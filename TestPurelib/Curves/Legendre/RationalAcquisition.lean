module

import Purelib.Curves.Legendre.FractionalWords.Periods
import Purelib.Curves.Legendre.Acquisition.Words
import Purelib.Approximation.Gaussian.Acquisition.Annotated.Basic
import Purelib.Topology.Knot.Braid.Word.Basic

open Purelib.Roots.SquareRoot.Continuation

/-!
# Exact rational word acquisition preserves the original retained state

Real rational source evidence selects ordered domain inspection for every
finite word. The report retains the original source state and request index,
while continuation uses its exact cached executed-prefix output.
-/

namespace TestPurelib.Curves.Legendre.RationalAcquisition

open Purelib.Curves.Legendre.Acquisition
open Purelib.Approximation.Gaussian.Acquisition (Annotated)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Knot
open Purelib.Approximation.Gaussian.Acquisition (Provenance)

example {channel : CoherentNamed} (root : SquareRootSidecar.Sidecar channel) (zero : root.parameter = 0) :
    ∃ reading, (Provenance.squareRoot root).rationalReading = some reading ∧ reading.value = 0 :=
  Provenance.rationalReading_zero_root root zero

example {channel : CoherentNamed} (root : SquareRootSidecar.Sidecar channel) (zero : root.parameter = 0)
    (word : Braid.Word 3) :
    (Words.acquire (Words.State.start ⟨channel, some (Provenance.squareRoot root)⟩)
      word 1 (by decide +kernel)).1.route = .exact :=
  (Words.acquire_zero_root (Words.State.start ⟨channel, some (Provenance.squareRoot root)⟩)
    root zero rfl rfl rfl word 1 (by decide +kernel)).1

example (word : Braid.Word 3) :
    (Words.acquire (Words.State.start
      ⟨_, some (Provenance.squareRoot SquareRootSidecar.zeroSidecar)⟩) word 1 (by decide +kernel)).1.route =
      .exact :=
  (Words.acquire_zero_root (Words.State.start
    ⟨_, some (Provenance.squareRoot SquareRootSidecar.zeroSidecar)⟩)
    SquareRootSidecar.zeroSidecar rfl rfl rfl rfl word 1 (by decide +kernel)).1

example (word : Braid.Word 3) :
    (Words.acquire (Words.State.start (Annotated.rational 0)) word 1 (by decide +kernel)).1.route = .exact :=
  Words.start_exact (Annotated.rational 0) 0 rfl rfl word 1 (by decide +kernel)

example (word : Braid.Word 3) :
    (Words.acquire (Words.State.start (Annotated.rational 1)) word 1 (by decide +kernel)).1.next.state =
      (Words.State.start (Annotated.rational 1)).state :=
  Words.start_exact_state (Annotated.rational 1) 1 rfl rfl word 1 (by decide +kernel)

example (word : Braid.Word 3) :
    ∃ result, (Words.acquire (Words.State.start (Annotated.rational 0)) word 1 (by decide +kernel)).2 =
      .exact result :=
  Words.start_exact_result (Annotated.rational 0) 0 rfl rfl word 1 (by decide +kernel)

example {tau : CoherentNamed} (word : Braid.Word 3) (result : Words.Report.RationalResult tau word) :
    result.continuePrefix.provenance = some (.rational result.execution.reading) :=
  result.continuePrefix_provenance

example (word : Braid.Word 3) :
    (Words.acquire (Words.State.start (Annotated.rational 0)) word 1
      (by decide +kernel)).1.next.state.retained.nextIndex =
      (Words.State.start (Annotated.rational 0)).state.retained.nextIndex :=
  (Words.acquire (Words.State.start (Annotated.rational 0)) word 1 (by decide +kernel)).1.index_eq

example {tau : CoherentNamed} (input : Words.State.Input tau)
    (reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar tau)
    (cached : input.cachedRational = some reading) (provider : input.provider = none)
    (separation : input.separation = none) (word : Braid.Word 3) :
    Words.acquire input word 1 (by decide +kernel) = Words.rational input reading word 1 :=
  Words.acquire_cached_rational input reading cached provider separation word 1 (by decide +kernel)

example {tau : CoherentNamed} (input : Words.State.Input tau)
    (reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar tau) (word : Braid.Word 3) :
    (Words.rational input reading word 1).1.next.cachedRational = some reading :=
  Words.rational_cached input reading word 1

open Purelib.Geometry.Projective.Line
open Purelib.Curves.Legendre.FractionalWords.Periods
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Product

-- At every source state the negative shear reaches infinity exactly when 1 is possible.
-- A scaled representative has the same direction but cannot come from an input pair with denominator one.
example (source : Purelib.Approximation.Gaussian.Process) (s : source.State) :
    let word : Braid.Word 3 := [⟨1, .negative⟩]
    ((projectivePeriodObservation word source s).Possible Proj.omega ↔ source.Possible s 1) ∧
      ¬ (projectivePeriodObservation word source s).Possible ⟨2, 0⟩ := by
  let word : Braid.Word 3 := [⟨1, .negative⟩]
  have pole : projectiveWord (periodBraidMatrices word.inverse) Proj.omega = Proj.affine 1 := by decide +kernel
  have scaled : (projectiveWord (periodBraidMatrices word.inverse) ⟨2, 0⟩).q ≠ 1 := by decide +kernel
  constructor
  · refine (projectivePeriodObservation_possible_iff_reverse word source s _).trans ?_
    dsimp only
    rw [pole]
    exact ⟨And.right, fun member => ⟨rfl, member⟩⟩
  · exact fun possible => scaled ((projectivePeriodObservation_possible_iff_reverse word source s _).mp possible).1

end TestPurelib.Curves.Legendre.RationalAcquisition
