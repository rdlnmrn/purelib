module

public import Purelib.Approximation.Gaussian.Name.Coherent.Cell
public import Purelib.Approximation.Gaussian.Name.Coherent.Based
public import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.State
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-!
# Finite refinement into an exact-centered cell

An actual operational comparison with the displayed center supplies a finite
sample index. Original coherence then bounds every reading at one further
computed sampled state. The result is a certified view of the same original
refinement state, rather than a replacement approximation or a selected limit.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.Cell

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Compute an original sampled future wholly inside a cell centered at the name's operational exact reading.

The supplied comparison selects a genuine original sample near the center.
A finite geometric request also bounds the original semantic allowance;
coherence bounds every possible reading at the same retained source. The
returned subtype adopts the original `Refinement.State` and its provenance.
-/
@[expose] def refineOfExact (cell : Cell) (value : CoherentNamed)
    (equivalent : Equivalence.NamedEquivalent value.name (Named.exact cell.center)) :
    { state : Refinement.State value // CellMember cell (value.based state.source) } := by
  let target := cell.radiusSq / 32
  have denominatorPositive : (0 : Fraction.Rational) < 32 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)
  have positive : 0 < target := Field.div_pos_direct cell.radiusSq_positive denominatorPositive
  let comparison := equivalent.compare 0 0 target positive
  let request := value.coherent.accuracyRequest target
  let index := Search.firstQuarterBelow 1 comparison.leftIndex request
  let state := Refinement.State.sampled value index
  have allowance : value.coherent.allowance state.source < target :=
    Process.Coherence.Basic.Coherent.stateAt_allowance_lt value.coherent value.name.state index target positive
      (Search.firstQuarterBelow_accurate 1 (by decide) comparison.leftIndex request
        (value.coherent.accuracyRequest_pos positive))
  have sampleNear : Norm.Basic.normSq
      (Process.Sampling.witnessAt value.name.process value.name.state index - cell.center) < target :=
    comparison.close (Search.firstQuarterBelow_ge 1 comparison.leftIndex request) (Nat.le_refl _)
  refine ⟨state, ⟨?_⟩⟩
  intro candidate possible
  change value.name.process.Possible state.source candidate at possible
  have close := value.coherent.possible_close possible
    (Process.Sampling.witnessAt_possible value.name.process value.name.state index)
  calc
    Norm.Basic.normSq (candidate - cell.center) ≤
        2 * (Norm.Basic.normSq
          (candidate - Process.Sampling.witnessAt value.name.process value.name.state index) +
          Norm.Basic.normSq
            (Process.Sampling.witnessAt value.name.process value.name.state index - cell.center)) :=
      Norm.Bounds.normSq_sub_le_via _ _ _
    _ ≤ 2 * (4 * (target + target) + target) := by
      apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide)
      apply Arithmetic.add_le_add_direct _ (Arithmetic.le_of_lt_direct sampleNear)
      exact close.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.le_of_lt_direct allowance)
          (Arithmetic.le_of_lt_direct allowance)) (by decide))
    _ = 18 * target := by ring1
    _ ≤ 32 * target := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 18) (n := 32) (by decide))
      (Arithmetic.le_of_lt_direct positive)
    _ = cell.radiusSq := by
      rw [Fraction.Field.mul_comm]
      exact Fraction.Field.div_mul_cancel_of_ne cell.radiusSq 32 denominatorPositive.ne'

end Purelib.Approximation.Gaussian.Name.Coherent.Cell

end
