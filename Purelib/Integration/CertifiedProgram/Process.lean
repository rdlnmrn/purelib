module

public import Purelib.Integration.CertifiedProgram
import Purelib.Approximation.Gaussian.Process.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Approximation.Gaussian.Sequence.Coherence
import Purelib.Approximation.Gaussian.Sequence.Process
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Process.Coherence.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Processes retaining actual prepared integration caches

A state is an existing request paired with its original certified
preparation. Ball and witness read that preparation's stored sample and
radius. Refinement prepares the next original cache once, starting at the
retained index; previous caches remain available to chronological histories.
-/

public section

namespace Purelib.Integration.CertifiedProgram.Program

open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Process.Coherence.Basic (Coherent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Nat

variable {Model : Type} {operations : ModelOperations Model}

/-- A process state retains one actual original request and its exact certified preparation. -/
abbrev State (program : Program operations) := (request : Request) × Prepared program request

/-- Adopt an already supplied original preparation as a state without preparing or sampling it again. -/
@[expose] def Prepared.toState {program : Program operations} {request : Request}
    (prepared : Prepared program request) : State program := ⟨request, prepared⟩

/-- Two preparations of the same original request contain the same deterministic original cache and scalar readings. -/
theorem Prepared.unique {program : Program operations} {request : Request}
    (first last : Prepared program request) : first = last := by
  rcases first with ⟨index, cache, radius, ⟨selected, _, cached, radiusEq, _, _, _, _⟩⟩
  rcases last with ⟨other, otherCache, otherRadius, ⟨otherSelected, _, otherCached, otherRadiusEq, _, _, _, _⟩⟩
  cases selected
  cases otherSelected
  cases cached
  cases otherCached
  cases radiusEq
  cases otherRadiusEq
  rfl

/-- Reuse the same sufficient original model cache for a new request starting at its retained index.

The actual bounded search selects this same index. Only the request and
its accuracy certificates change; the stored model, sample, allowance and
radius are adopted directly without running the stage producer.
-/
@[expose] def Prepared.retarget {program : Program operations} {request : Request}
    (prepared : Prepared program request) (target : Rational) (positive : 0 < target)
    (fine : prepared.radiusSq < target) : Prepared program ⟨prepared.index, target, positive⟩ where
  index := prepared.index
  cache := prepared.cache
  radiusSq := prepared.radiusSq
  laws := by
    exact
      { index_eq := (Rational.Geometric.Search.firstQuarterBelow_eq_current program.errorScale prepared.index target
          (prepared.radiusSq_eq ▸ fine)).symm
        index_ge := Nat.le_refl _
        cache_eq := prepared.cache_eq
        radiusSq_eq := prepared.radiusSq_eq
        radiusSq_nonnegative := prepared.radiusSq_nonnegative
        radiusSq_accurate := fine
        allowance_accurate := by
          have actual := program.modelAllowance_le prepared.index
          rewrite [← prepared.cache_eq, ← prepared.radiusSq_eq] at actual
          exact actual.trans_lt fine
        center_bounded := prepared.center_bounded }

/-- Retargeting adopts the complete original model/sample/allowance cache. -/
theorem Prepared.retarget_cache {program : Program operations} {request : Request}
    (prepared : Prepared program request) (target : Rational) (positive : 0 < target)
    (fine : prepared.radiusSq < target) : (prepared.retarget target positive fine).cache = prepared.cache := rfl

/-- Retain original program caches as process states, computing each refinement cache once.

The finite possibility predicate is the original later-sample predicate,
not all points of the displayed ball. Both the original model and its
cached sample/allowance remain in every retained preparation.
-/
@[expose] def process (program : Program operations) : Gaussian.Process where
  State := State program
  ball state := ⟨state.2.cache.sample, state.2.radiusSq, state.2.radiusSq_nonnegative⟩
  Possible state value := program.approximation.Possible state.2.index value
  witness state := ⟨state.2.cache.sample, by
    rewrite [state.2.cache_eq]
    exact program.approximation.sample_possible state.2.index⟩
  refine state target positive :=
    let request : Request := ⟨state.2.index, target, positive⟩
    if fine : state.2.radiusSq < target then ⟨request, state.2.retarget target positive fine⟩
    else ⟨request, program.prepare request⟩
  centerBound := program.centerBound
  laws := by
    exact
      { possible_inside := by
          intro state value possible
          rcases possible with ⟨later, order, same⟩
          cases same
          exact state.2.contains_later order
        refine_persists := by
          intro state target positive value possible
          dsimp only at possible
          by_cases fine : state.2.radiusSq < target
          · rewrite [dite_eq_left fine] at possible
            exact possible
          · rewrite [dite_eq_right fine] at possible
            exact program.approximation.possible_persists
              (program.prepare ⟨state.2.index, target, positive⟩).index_ge possible
        accurate := by
          intro state target positive
          dsimp only
          by_cases fine : state.2.radiusSq < target
          · rewrite [dite_eq_left fine]
            exact fine
          · rewrite [dite_eq_right fine]
            exact (program.prepare ⟨state.2.index, target, positive⟩).radiusSq_accurate
        centerBound_nonneg := program.centerBound_nonneg
        center_bounded := fun state => state.2.center_bounded }

/-- The process ball reads the same supplied original cached sample and radius. -/
theorem process_ball (program : Program operations) (state : State program) :
    (program.process.ball state).center = state.2.cache.sample ∧
      (program.process.ball state).radiusSq = state.2.radiusSq := ⟨rfl, rfl⟩

/-- The process witness is that exact retained original sample. -/
theorem process_witness (program : Program operations) (state : State program) :
    (program.process.witness state).val = state.2.cache.sample := rfl

/-- Cache-retaining refinement agrees with the original canonical preparation of its actual request. -/
theorem process_refine (program : Program operations) (state : State program)
    (target : Rational) (positive : 0 < target) :
    program.process.refine state target positive =
      (program.prepare ⟨state.2.index, target, positive⟩).toState := by
  change (if fine : state.2.radiusSq < target then
    (⟨⟨state.2.index, target, positive⟩, state.2.retarget target positive fine⟩ : State program) else _) = _
  by_cases fine : state.2.radiusSq < target
  · rewrite [dite_eq_left fine]
    exact congrArg (fun prepared => (⟨⟨state.2.index, target, positive⟩, prepared⟩ : State program))
      (Prepared.unique _ _)
  · rewrite [dite_eq_right fine]
    rfl

/-- A sufficient target reuses the complete original prepared model cache. -/
theorem process_refine_cache (program : Program operations) (state : State program)
    (target : Rational) (positive : 0 < target) (fine : state.2.radiusSq < target) :
    (program.process.refine state target positive).2.cache = state.2.cache := by
  change (if fine : state.2.radiusSq < target then
    (⟨⟨state.2.index, target, positive⟩, state.2.retarget target positive fine⟩ : State program) else _).2.cache = _
  rewrite [dite_eq_left fine]
  rfl

/-- Actual process refinement preserves the original prepared index order. -/
theorem process_refine_index (program : Program operations) (state : State program)
    (target : Rational) (positive : 0 < target) :
    state.2.index ≤ (program.process.refine state target positive).2.index := by
  rewrite [process_refine]
  exact (program.prepare ⟨state.2.index, target, positive⟩).index_ge

/-- An original prepared sample and a supplied original output ball obey the program's finite coherence bound.

The output provenance identifies the original canonical approximation process.
Its actual retained state and cached ball supply the second stage; no output
sampler or source preparation is executed by this comparison.
-/
theorem Prepared.output_center_le {program : Program operations} {request : Request}
    (prepared : Prepared program request) (output : CoherentNamed)
    (original : output = CoherentNamed.ofApproximation program.approximation)
    (state : output.name.process.State) (ball : Enclosure.Ball)
    (ball_eq : ball = output.name.process.ball state) :
    normSq (prepared.cache.sample - ball.center) ≤
      4 * (prepared.radiusSq + ball.radiusSq) := by
  cases original
  change Nat at state
  have close := (Coherent.ofApproximation program.approximation).possible_close
    (program.approximation.sample_possible prepared.index)
    (program.approximation.sample_possible state)
  change normSq ((program.stage prepared.index).sample - program.approximation.sample state) ≤
    4 * (program.approximation.radiusSq prepared.index + program.approximation.radiusSq state) at close
  have radius : program.approximation.radiusSq prepared.index = prepared.radiusSq :=
    prepared.radiusSq_eq.symm
  rewrite [← prepared.cache_eq, radius] at close
  rewrite [ball_eq]
  change normSq (prepared.cache.sample - (program.approximation.toProcess.ball state).center) ≤
    4 * (prepared.radiusSq + (program.approximation.toProcess.ball state).radiusSq)
  rewrite [(program.approximation.toProcess_ball state).1, (program.approximation.toProcess_ball state).2]
  exact close

/-- Original finite program coherence certifies the cache-retaining process.

The exact same later samples and quarter-radius allowances provide the
comparison. Refinement consumes the original selected preparation rather
than computing another copy for the semantic side channel.
-/
def coherent (program : Program operations) : Coherent program.process where
  allowance state := state.2.radiusSq
  allowance_nonneg state := state.2.radiusSq_nonnegative
  ball_radius_le state := Fraction.Order.Basic.le_refl _
  possible_close := by
    intro left right first last firstPossible lastPossible
    have actual := (Coherent.ofApproximation program.approximation).possible_close firstPossible lastPossible
    change normSq (first - last) ≤
      4 * (program.approximation.radiusSq left.2.index + program.approximation.radiusSq right.2.index) at actual
    rewrite [left.2.radiusSq_eq, right.2.radiusSq_eq]
    exact actual
  accuracyRequest target := target
  accuracyRequest_pos positive := positive
  refine_accurate state target _ request positive smaller :=
    (program.process.accurate state request positive).trans smaller

/-- Name the exact cache-retaining process at its supplied original prepared state. -/
@[expose] def channel (program : Program operations) (state : State program) : CoherentNamed :=
  ⟨⟨program.process, state⟩, program.coherent⟩

/-- The channel retains the same actual original process state. -/
theorem channel_state (program : Program operations) (state : State program) :
    (program.channel state).name.state = state := rfl

/-- The cache-retaining channel has the same operational source as the original program approximation.

The comparison pays a finite common quarter-radius request. Both actual
samplers retain their own states and witnesses; the original program's
later-sample coherence bounds those same witnesses at the selected stages.
-/
def channel_equivalent (program : Program operations) (state : State program) :
    Equivalence.NamedEquivalent (program.channel state).name
      (CoherentNamed.ofApproximation program.approximation).name where
  compare := by
    intro leftStart rightStart target positive
    let common := max leftStart rightStart
    let request := target / 8
    have requestPositive := Bounds.Quarter.eighth_pos positive
    let index := Rational.Geometric.Search.firstQuarterBelow 1 common request
    have fine : Process.Sampling.refinementTarget index < request :=
      Rational.Geometric.Search.firstQuarterBelow_accurate 1 (by decide) common request requestPositive
    have leftBound : leftStart ≤ common := by
      change leftStart ≤ max leftStart rightStart
      rewrite [Order.max_eq_natMax]
      exact Order.le_max_left _ _
    have rightBound : rightStart ≤ common := by
      change rightStart ≤ max leftStart rightStart
      rewrite [Order.max_eq_natMax]
      exact Order.le_max_right _ _
    refine ⟨index, index, leftBound.trans (Rational.Geometric.Search.firstQuarterBelow_ge _ _ _),
      rightBound.trans (Rational.Geometric.Search.firstQuarterBelow_ge _ _ _), ?_⟩
    intro leftLater rightLater leftOrder rightOrder
    let leftState := Process.Sampling.stateAt program.process state leftLater
    let rightState := Process.Sampling.stateAt program.approximation.toProcess (0 : Nat) rightLater
    have leftFine : leftState.2.radiusSq < request :=
      (Process.Sampling.stateAt_accurate program.process state leftLater).trans
        ((quarterRadius_antitone (by decide) leftOrder).trans_lt fine)
    have rightFine : program.approximation.radiusSq rightState < request :=
      (Process.Sampling.stateAt_accurate program.approximation.toProcess (0 : Nat) rightLater).trans
        ((quarterRadius_antitone (by decide) rightOrder).trans_lt fine)
    have actual := (Coherent.ofApproximation program.approximation).possible_close
      (Process.Sampling.witnessAt_possible program.process state leftLater)
      (Process.Sampling.witnessAt_possible program.approximation.toProcess (0 : Nat) rightLater)
    change normSq _ ≤ 4 * (program.approximation.radiusSq leftState.2.index +
      program.approximation.radiusSq rightState) at actual
    have leftRadius : program.approximation.radiusSq leftState.2.index = leftState.2.radiusSq :=
      leftState.2.radiusSq_eq.symm
    rewrite [leftRadius] at actual
    exact actual.trans_lt ((Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
      (Fraction.Order.Arithmetic.add_lt_add_direct leftFine rightFine)).trans_eq
        (Bounds.Quarter.eight_eighths target))

end Purelib.Integration.CertifiedProgram.Program
