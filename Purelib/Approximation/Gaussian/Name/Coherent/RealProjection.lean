module

public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Data.Gaussian.Components.Projection
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Gaussian.Basic

/-!
# Real-axis sampling of an operationally real channel

Project the original canonical finite samples onto the real axis, preserving
their movement and magnitude allowances. A paid comparison with the original
conjugate proves that this projected sampler represents the same channel.
-/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.RealProjection

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- Project each original geometric sample onto the real axis.

Coordinate projection does not increase squared displacement or squared norm,
so the exact original movement and magnitude bounds remain valid.
-/
def project (source : GeometricApproximation) : GeometricApproximation where
  sample index := Components.Projection.realPart (source.sample index)
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  later_close := by
    intro earlier later order
    rw [← Components.Projection.realPart_sub]
    exact (Components.Projection.normSq_realPart_le _).trans (source.later_close order)
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded := fun index =>
    (Components.Projection.normSq_realPart_le _).trans (source.sample_bounded index)

/-- Every projected sample is the real part of the corresponding original sample. -/
theorem project_sample (source : GeometricApproximation) (index : Nat) :
    (project source).sample index = Components.Projection.realPart (source.sample index) := (rfl)

/-- A projected sample has zero imaginary coordinate. -/
theorem project_sample_im (source : GeometricApproximation) (index : Nat) :
    ((project source).sample index).im = 0 := by
  rw [project_sample]
  rfl

/-- Projecting one Gaussian point removes no more squared norm than its conjugate difference. -/
theorem projection_error_le_conjugate (value : Canonical) :
    Norm.Basic.normSq (value - Components.Projection.realPart value) ≤
      Norm.Basic.normSq (value - value.conj) := by
  apply Fraction.Order.Arithmetic.le_of_sub_nonneg_direct
  have nonnegative : 0 ≤ (3 : Fraction.Rational) * value.im ^ 2 :=
    Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
      (Fraction.Order.Arithmetic.sq_nonneg_direct value.im)
  calc
    0 ≤ (3 : Fraction.Rational) * value.im ^ 2 := nonnegative
    _ = Norm.Basic.normSq (value - value.conj) -
        Norm.Basic.normSq (value - Components.Projection.realPart value) := by
      change 3 * value.im ^ 2 =
        ((value.re - value.re) ^ 2 + (value.im - -value.im) ^ 2) -
          ((value.re - value.re) ^ 2 + (value.im - 0) ^ 2)
      ring1

/-- Combine paid movement and conjugate gaps for a projected reading. -/
private theorem projected_distance_lt (first last : Canonical) (target : Fraction.Rational)
    (movement : Norm.Basic.normSq (first - last) < target / 4)
    (conjugate : Norm.Basic.normSq (last - last.conj) < target / 4) :
    Norm.Basic.normSq (first - Components.Projection.realPart last) < target := by
  have projectionClose : Norm.Basic.normSq (last - Components.Projection.realPart last) < target / 4 :=
    (projection_error_le_conjugate last).trans_lt conjugate
  have decomposed : first - Components.Projection.realPart last =
      (first - last) + (last - Components.Projection.realPart last) := by ring1
  rw [decomposed]
  have total := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct
    (show (0 : Fraction.Rational) < 2 by decide)
    (Fraction.Order.Arithmetic.add_lt_add_direct movement projectionClose)
  calc
    _ ≤ 2 * (Norm.Basic.normSq (first - last) +
        Norm.Basic.normSq (last - Components.Projection.realPart last)) :=
      Norm.Bounds.normSq_add_le_two _ _
    _ < 2 * (target / 4 + target / 4) := total
    _ = target := by
      calc
        _ = (target / 4) * 4 := by ring1
        _ = target := Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)

/-- Compute one finite projected comparison from the two paid source comparisons. -/
private def projectComparison (source : GeometricApproximation)
    (real : Equivalent source.toApproximation source.conj.toApproximation)
    (firstStart secondStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    Equivalence.Comparison source.toApproximation (project source).toApproximation firstStart secondStart target := by
    let quarter := target / 4
    have quarterPositive : 0 < quarter := Bounds.Quarter.quarter_pos positive
    let same := (Equivalent.refl source.toApproximation).compare firstStart secondStart quarter quarterPositive
    let conjugate := real.compare same.rightIndex same.rightIndex quarter quarterPositive
    let right := max conjugate.leftIndex conjugate.rightIndex
    have leftLe : conjugate.leftIndex ≤ right := by
      change conjugate.leftIndex ≤ max conjugate.leftIndex conjugate.rightIndex
      rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_left _ _
    have rightLe : conjugate.rightIndex ≤ right := by
      change conjugate.rightIndex ≤ max conjugate.leftIndex conjugate.rightIndex
      rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_right _ _
    have earlier : same.rightIndex ≤ right := conjugate.left_ge.trans leftLe
    refine ⟨same.leftIndex, right, same.left_ge, same.right_ge.trans earlier, ?_⟩
    intro firstLater secondLater firstOrder secondOrder
    have movement := same.close firstOrder (earlier.trans secondOrder)
    have conjugateClose := conjugate.close (leftLe.trans secondOrder) (rightLe.trans secondOrder)
    change Norm.Basic.normSq (source.sample firstLater - source.sample secondLater) < quarter at movement
    change Norm.Basic.normSq (source.sample secondLater - (source.conj).sample secondLater) < quarter at conjugateClose
    rw [GeometricApproximation.conj_sample] at conjugateClose
    change Norm.Basic.normSq
      (source.sample firstLater - (project source).sample secondLater) < target
    rw [project_sample]
    exact projected_distance_lt _ _ target movement conjugateClose

/-- A paid comparison with conjugation makes the projected source operationally equivalent.

The original self-comparison pays movement between independently requested
sample indices. The supplied conjugate comparison pays the discarded imaginary
component at the actual projected index. Both original starts are retained.
-/
def project_equivalent (source : GeometricApproximation)
    (real : Equivalent source.toApproximation source.conj.toApproximation) :
    Equivalent source.toApproximation (project source).toApproximation :=
  ⟨projectComparison source real⟩

/-- The original channel's canonical real-axis sampler, with its original sampling bounds. -/
def source (channel : CoherentNamed) : GeometricApproximation :=
  project (GeometricApproximation.ofNamed channel.name)

/-- Read the real projection of the original channel's corresponding finite sample. -/
theorem source_sample (channel : CoherentNamed) (index : Nat) :
    (source channel).sample index =
      Components.Projection.realPart ((GeometricApproximation.ofNamed channel.name).sample index) := (rfl)

/-- Every sample of the original channel's real-axis projection has zero imaginary coordinate. -/
theorem source_sample_im (channel : CoherentNamed) (index : Nat) :
    ((source channel).sample index).im = 0 := by
  rw [source_sample]
  rfl

/-- An operationally real channel agrees with its retained real-axis sampler.

Realness is the supplied finite-request comparison with the same channel's
conjugate. The result retains that original owner and all paid comparisons.
-/
def equivalent (channel : CoherentNamed)
    (real : NamedEquivalent channel.name channel.conj.name) :
    NamedEquivalent channel.name (source channel).toApproximation.toNamed := by
  let original := GeometricApproximation.ofNamed channel.name
  have originalSamples : Equivalent original.toApproximation (Name.Sampling.approximation channel.name) :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun _ => rfl)
  have conjugateSamples : Equivalent (Name.Sampling.approximation channel.conj.name)
      original.conj.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro index
      change (Name.Sampling.approximation channel.conj.name).sample index = (original.conj).sample index
      rw [CoherentNamed.conj_sample, GeometricApproximation.conj_sample, Basic.conj_eq_canonical]
      rfl)
  have realSamples : Equivalent (Name.Sampling.approximation channel.name)
      (Name.Sampling.approximation channel.conj.name) := real
  have compared : Equivalent original.toApproximation original.conj.toApproximation :=
    Equivalent.trans originalSamples (Equivalent.trans realSamples conjugateSamples)
  have projected := project_equivalent original compared
  exact Equivalent.trans (Equivalent.trans (Equivalent.symm originalSamples) projected)
    (Equivalent.symm (Equivalent.toNamed_sampling (project original).toApproximation))

end Purelib.Approximation.Gaussian.Name.Coherent.RealProjection

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealProjection

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- Negation preserves operational realness of the same original coherent channel.

The comparison retains the original real-axis sample program, its negation,
and the supplied original realness comparison. No completed real is used.
-/
def neg_real (channel : CoherentNamed) (real : NamedEquivalent channel.name channel.conj.name) :
    NamedEquivalent channel.neg.name channel.neg.conj.name := by
  let source := RealProjection.source channel
  let negative := source.neg
  have original := RealProjection.equivalent channel real
  have negativeAgrees : NamedEquivalent channel.neg.name negative.toApproximation.toNamed :=
    Comparison.neg_agreesWith channel source negative original (fun _ => rfl)
  have conjugateAgrees := CoherentNamed.conj_geometric negative negativeAgrees
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq negative.toApproximation
    negative.conj.toApproximation (by
      intro index
      change negative.sample index = negative.conj.sample index
      rw [GeometricApproximation.conj_sample]
      have imaginary : (negative.sample index).im = 0 := by
        change (source.neg.sample index).im = 0
        rw [GeometricApproximation.neg_sample, Basic.neg_im, RealProjection.source_sample_im]
        decide
      apply Basic.ext
      · rfl
      · change (negative.sample index).im = -(negative.sample index).im
        rw [imaginary]
        decide)
  exact negativeAgrees.trans (same.toNamed.trans conjugateAgrees.symm)

end Purelib.Approximation.Gaussian.Name.Coherent.RealProjection

end
