module

public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Cached
import Purelib.Approximation.Gaussian.Sequence.Coherence
public import Purelib.Approximation.Gaussian.Process.Sampling
meta import Purelib.Elab.ConstructiveInjectivity

/-! Coherent sequence readings that resume a retained finite iterate. -/

public section
namespace Purelib.Approximation.Gaussian.Sequence

open Purelib.Data (Cached)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- A finite iteration that realizes the original Gaussian samples.

Advancing a saved state by an additional depth produces the same state
as computing to the combined depth from the initial input. -/
structure Iteration (source : ApproximationData) (α : Type) where
  /-- The original finite states at each depth. -/
  stage : Nat → α
  /-- Continue from a supplied physical state. -/
  advance : α → Nat → α
  /-- Continuation reaches precisely the combined depth. -/
  advance_stage : ∀ i d, advance (stage i) d = stage (i + d)
  /-- Read a Gaussian sample from an already computed state. -/
  observe : α → Canonical
  /-- The observation is exactly the original sample. -/
  observe_stage : ∀ i, observe (stage i) = source.sample i

constructive_injectivity Iteration

namespace Iteration

variable {source : ApproximationData} {α : Type}

/-- A saved depth and the physical iterate reached there. -/
structure Reading (stage : Nat → α) where
  /-- The number of completed steps. -/
  depth : Nat
  /-- The retained result of those steps. -/
  current : Cached (stage depth)

constructive_injectivity Reading

variable (it : Iteration source α)

/-- Initialize from the original state at the supplied depth. -/
@[expose] def atDepth (depth : Nat) : Reading it.stage := ⟨depth, Cached.of _⟩

/-- Reach a later scheduled depth by applying only its missing steps to the saved state. -/
@[expose] def seek (s : Reading it.stage) (later : Nat) (order : s.depth ≤ later) : Reading it.stage :=
  ⟨later, it.advance s.current.value (later - s.depth), by
    rw [s.current.eq, it.advance_stage, Nat.add_sub_of_le order]⟩

/-- The Gaussian reading of the retained state agrees with the indexed sequence. -/
theorem observed (s : Reading it.stage) : it.observe s.current.value = source.sample s.depth :=
  (congrArg it.observe s.current.eq).trans (it.observe_stage s.depth)

/-- The original sequence scheduler and squared radii, with observations and updates on the saved iterate. -/
@[expose] def process : Process where
  State := Reading it.stage
  ball s := ⟨it.observe s.current.value, source.radiusSq s.depth, source.radiusSq_nonneg _⟩
  Possible s := source.Possible s.depth
  witness s := ⟨it.observe s.current.value, s.depth, Nat.le_refl _, it.observed s⟩
  refine s target positive := it.seek s _ (source.refineIndex_ge s.depth target positive)
  centerBound := source.centerBound
  laws := {
    possible_inside := by
      rintro s _ ⟨k, later, rfl⟩
      change Purelib.Data.Gaussian.Norm.Basic.normSq (source.sample k - it.observe s.current.value) ≤
        source.radiusSq s.depth
      rw [it.observed]
      exact source.later_close later
    refine_persists := fun s target positive =>
      source.possible_persists (source.refineIndex_ge s.depth target positive)
    accurate := fun s => source.refineIndex_accurate s.depth
    centerBound_nonneg := source.centerBound_nonneg
    center_bounded := by
      intro s
      change Purelib.Data.Gaussian.Norm.Basic.normSq (it.observe s.current.value) ≤ source.centerBound
      rw [it.observed]
      exact source.sample_bounded _ }

/-- Start the coherent channel on the saved physical state, retaining the original tail semantics and radii. -/
@[expose] def channel (s : Reading it.stage) : CoherentNamed :=
  ⟨⟨it.process, s⟩, {
    allowance s := source.radiusSq s.depth
    allowance_nonneg s := source.radiusSq_nonneg s.depth
    ball_radius_le _ := le_rfl
    possible_close := fun {s t} => (Process.Coherence.Basic.Coherent.ofApproximation source).possible_close
      (leftState := s.depth) (rightState := t.depth)
    accuracyRequest target := target
    accuracyRequest_pos positive := positive
    refine_accurate s _ _ request positive small :=
      (source.refineIndex_accurate s.depth request positive).trans small }⟩

/-- Sampling the saved process selects the same depth on every request as the original sequence process. -/
theorem stateAt_depth (s : Reading it.stage) (k : Nat) :
    (Process.Sampling.stateAt it.process s k).depth = Process.Sampling.stateAt source.toProcess s.depth k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun i => source.refineIndex i _ (Process.Sampling.refinementTarget_pos (k + 1))) ih

/-- The cached and indexed processes emit exactly the same Gaussian witnesses at every sampling depth. -/
theorem witnessAt_eq (s : Reading it.stage) (k : Nat) :
    Process.Sampling.witnessAt it.process s k = Process.Sampling.witnessAt source.toProcess s.depth k :=
  (it.observed _).trans (congrArg source.sample (it.stateAt_depth s k))

end Iteration
end Purelib.Approximation.Gaussian.Sequence
end
