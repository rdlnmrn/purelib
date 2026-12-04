module

import Purelib.Integration.CertifiedProgram
public import Purelib.Integration.CCL.Program
public import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original certified programs from common finite enclosures

Every supplied model is compared to all sufficiently late samples of one
retained reference program. A common finite reference index derives model
coherence; neither a completed value nor a desired coherence law is input.
-/

public section

namespace Purelib.Integration.CertifiedProgram.Program

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

variable {Model : Type u} {operations : ModelOperations Model}

/-- Actual model samples lie within the next-stage allowance of every sufficiently late reference sample. -/
@[expose, reducible] def Enclosures (reference : Program operations) (stage : Nat → CachedModel operations)
    (lower : Nat → Nat) (scale : Coordinate) : Prop :=
  ∀ index later, lower index ≤ later →
    Norm.Basic.normSq ((reference.stage later).sample - (stage index).sample) ≤ quarterRadius scale (index + 1)

/-- Two genuine enclosures share one actual finite reference sample and derive the original coherence payment. -/
theorem Enclosures.later_close {reference : Program operations} {stage : Nat → CachedModel operations}
    {lower : Nat → Nat} {scale : Coordinate} (enclosed : Enclosures reference stage lower scale)
    (nonnegative : 0 ≤ scale) {earlier later : Nat} (ordered : earlier ≤ later) :
    Norm.Basic.normSq ((stage later).sample - (stage earlier).sample) ≤ quarterRadius scale earlier := by
  let common := Nat.max (lower earlier) (lower later)
  have first := enclosed earlier common (Purelib.Data.Nat.Order.le_max_left _ _)
  have last := enclosed later common (Purelib.Data.Nat.Order.le_max_right _ _)
  have reversed := (Norm.Bounds.normSq_sub_symm (stage later).sample (reference.stage common).sample).trans_le last
  have small := quarterRadius_antitone nonnegative (Nat.succ_le_succ ordered)
  have triangle := Norm.Bounds.normSq_sub_le_via (stage later).sample (reference.stage common).sample
    (stage earlier).sample
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (reversed.trans small) first) (by decide : (0 : Coordinate) ≤ 2)
  have scalar : 2 * (quarterRadius scale (earlier + 1) + quarterRadius scale (earlier + 1)) =
      quarterRadius scale earlier := by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
    generalize (1 / 4 : Coordinate) ^ earlier = retainedPower
    calc
      _ = (scale * retainedPower) * (4 * (1 / 4)) := by ring1
      _ = _ := by rewrite [show (4 : Coordinate) * (1 / 4) = 1 by decide]; ring1
  exact triangle.trans (paid.trans_eq scalar)

/-- A retained initial model and genuine common-reference enclosures bound every actual sample uniformly. -/
theorem Enclosures.sample_bounded {reference : Program operations} {stage : Nat → CachedModel operations}
    {lower : Nat → Nat} {scale : Coordinate} (enclosed : Enclosures reference stage lower scale)
    (nonnegative : 0 ≤ scale) (initial : CachedModel operations) (initial_eq : initial = stage 0) (index : Nat) :
    Norm.Basic.normSq (stage index).sample ≤ 2 * (scale + Norm.Basic.normSq initial.sample) := by
  have close := enclosed.later_close nonnegative (Nat.zero_le index)
  rewrite [← initial_eq, quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct] at close
  have triangle := Norm.Bounds.normSq_add_le_two ((stage index).sample - initial.sample) initial.sample
  have scalar : (stage index).sample - initial.sample + initial.sample = (stage index).sample := by ring1
  rewrite [scalar] at triangle
  exact triangle.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_right_direct close (Norm.Basic.normSq initial.sample)) (by decide))

/-- Adopt the exact original models and derive their program from common finite reference enclosures.

The local model allowances are supplied with their genuine bounds. The
initial object is retained separately for the uniform center bound; no
stage, reference, model or physical bank is reconstructed by this adopter.
-/
def ofEnclosures (reference : Program operations) (stage : Nat → CachedModel operations)
    (lower : Nat → Nat) (scale : Coordinate) (nonnegative : 0 ≤ scale)
    (allowances : Allowances stage scale) (enclosed : Enclosures reference stage lower scale)
    (initial : CachedModel operations) (initial_eq : initial = stage 0) : Program operations where
  stage := stage
  errorScale := scale
  errorScale_nonneg := nonnegative
  modelAllowance_le := allowances
  later_close := enclosed.later_close nonnegative
  centerBound := 2 * (scale + Norm.Basic.normSq initial.sample)
  centerBound_nonneg := Arithmetic.mul_nonneg_direct (by decide)
    ((show (0 : Coordinate) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct nonnegative (Norm.Basic.normSq_nonneg initial.sample)))
  sample_bounded := enclosed.sample_bounded nonnegative initial initial_eq

/-- The exact stage field of the original enclosure adopter is its supplied cache sequence. -/
private theorem ofEnclosures_stage_proof (reference : Program operations) (stage : Nat → CachedModel operations)
    (lower : Nat → Nat) (scale : Coordinate) (nonnegative : 0 ≤ scale)
    (allowances : Allowances stage scale) (enclosed : Enclosures reference stage lower scale)
    (initial : CachedModel operations) (initial_eq : initial = stage 0) (index : Nat) :
    (ofEnclosures reference stage lower scale nonnegative allowances enclosed initial initial_eq).stage index =
      stage index := rfl

/-- The enclosure adopter retains each complete supplied original model cache. -/
theorem ofEnclosures_stage (reference : Program operations) (stage : Nat → CachedModel operations)
    (lower : Nat → Nat) (scale : Coordinate) (nonnegative : 0 ≤ scale)
    (allowances : Allowances stage scale) (enclosed : Enclosures reference stage lower scale)
    (initial : CachedModel operations) (initial_eq : initial = stage 0) (index : Nat) :
    (ofEnclosures reference stage lower scale nonnegative allowances enclosed initial initial_eq).stage index =
      stage index :=
  ofEnclosures_stage_proof reference stage lower scale nonnegative allowances enclosed initial initial_eq index

/-- The exact error-scale field of the original enclosure adopter is its supplied scale. -/
private theorem ofEnclosures_errorScale_proof (reference : Program operations) (stage : Nat → CachedModel operations)
    (lower : Nat → Nat) (scale : Coordinate) (nonnegative : 0 ≤ scale)
    (allowances : Allowances stage scale) (enclosed : Enclosures reference stage lower scale)
    (initial : CachedModel operations) (initial_eq : initial = stage 0) :
    (ofEnclosures reference stage lower scale nonnegative allowances enclosed initial initial_eq).errorScale = scale :=
  rfl

/-- The enclosure-derived program retains the same actual request-radius scale. -/
theorem ofEnclosures_errorScale (reference : Program operations) (stage : Nat → CachedModel operations)
    (lower : Nat → Nat) (scale : Coordinate) (nonnegative : 0 ≤ scale)
    (allowances : Allowances stage scale) (enclosed : Enclosures reference stage lower scale)
    (initial : CachedModel operations) (initial_eq : initial = stage 0) :
    (ofEnclosures reference stage lower scale nonnegative allowances enclosed initial initial_eq).errorScale = scale :=
  ofEnclosures_errorScale_proof reference stage lower scale nonnegative allowances enclosed initial initial_eq

/-- Adopt a retained boundary index and its actual reference lower index for one finite all-later comparison.

The two scalar indices are read from the supplied original realization.
The enclosure and the boundary program's own coherence derive the comparison;
no preparation, source stage, output or physical bank is constructed here.
-/
def Enclosures.compare {reference boundary : Program operations} {lower : Nat → Nat}
    (enclosed : Enclosures reference boundary.stage lower boundary.errorScale)
    (leftStart rightStart : Nat) (target : Coordinate) (index referenceLower : Nat)
    (lower_eq : referenceLower = lower index) (ordered : rightStart ≤ index)
    (fine : quarterRadius boundary.errorScale index < target / 4) :
    Equivalence.Comparison reference.approximation boundary.approximation leftStart rightStart target where
  leftIndex := Nat.max leftStart referenceLower
  rightIndex := index
  left_ge := Purelib.Data.Nat.Order.le_max_left _ _
  right_ge := ordered
  close := by
    intro leftLater rightLater leftOrder rightOrder
    have referenceOrder := (Purelib.Data.Nat.Order.le_max_right leftStart referenceLower).trans leftOrder
    have first := enclosed index leftLater (lower_eq ▸ referenceOrder)
    have last := boundary.later_close rightOrder
    have reversed := (Norm.Bounds.normSq_sub_symm (boundary.stage index).sample
      (boundary.stage rightLater).sample).trans_le last
    have small := quarterRadius_antitone boundary.errorScale_nonneg (Nat.le_succ index)
    have triangle := Norm.Bounds.normSq_sub_le_via (reference.stage leftLater).sample
      (boundary.stage index).sample (boundary.stage rightLater).sample
    have sum := Arithmetic.add_le_add_direct (first.trans small) reversed
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct sum (by decide : (0 : Coordinate) ≤ 2)
    have strict := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Coordinate) < 4) fine
    have scalar : 4 * (target / 4) = target := by
      rewrite [Fraction.Field.mul_comm]
      exact Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)
    exact triangle.trans_lt ((paid.trans_eq (by ring1)).trans_lt (strict.trans_eq scalar))

/-- Genuine finite common-reference enclosures derive equivalence of both original program approximations.

The original boundary scale selects one finite index at a quarter of the
requested tolerance. Its actual lower-index callback is evaluated once;
the shared comparison branch then retains those two selected indices.
-/
def Enclosures.equivalent {reference boundary : Program operations} {lower : Nat → Nat}
    (enclosed : Enclosures reference boundary.stage lower boundary.errorScale) :
    Equivalence.Equivalent reference.approximation boundary.approximation where
  compare leftStart rightStart target positive :=
    let index := Search.firstQuarterBelow boundary.errorScale rightStart (target / 4)
    let referenceLower := lower index
    enclosed.compare leftStart rightStart target index referenceLower rfl
      (Search.firstQuarterBelow_ge _ _ _)
      (Search.firstQuarterBelow_accurate _ boundary.errorScale_nonneg _ _
        (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive))

/-- Compare two supplied original output observations using their genuine finite physical enclosures.

Both actual output names retain their original program equations. The
finite approximation comparison passes through the existing canonical
sampling controllers; this adopter never constructs either output cache.
-/
def Enclosures.output_equivalent_ofObservations {reference boundary : Program operations} {lower : Nat → Nat}
    (enclosed : Enclosures reference boundary.stage lower boundary.errorScale)
    (referenceOutput boundaryOutput : CoherentNamed)
    (referenceOriginal : referenceOutput = reference.output)
    (boundaryOriginal : boundaryOutput = boundary.output) :
    Equivalence.NamedEquivalent referenceOutput.name boundaryOutput.name := by
  cases referenceOriginal
  cases boundaryOriginal
  exact enclosed.equivalent.toNamed

end Purelib.Integration.CertifiedProgram.Program
