module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Nat.Subtraction
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Finite powers of retained geometric Gaussian streams

Repeated multiplication consumes the same original stream at every factor.
Each finite index retains the exact displayed power. Operational comparison
identifies those synchronized samples with the original named power program.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence

/-- Compute a finite natural power from the retained stream's original synchronized multiplication. -/
@[expose] def power (input : GeometricApproximation) : Nat → GeometricApproximation
  | 0 => GeometricApproximation.exact 1
  | count + 1 => (power input count).mul input

/-- Each geometric power sample is the exact displayed power of the original input at that same index. -/
theorem power_sample (input : GeometricApproximation) (count index : Nat) :
    (input.power count).sample index = input.sample index ^ count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [power, GeometricApproximation.mul_sample, ih, _root_.pow_succ]

/-- Raise a single reading to a finite power using the movement and magnitude bounds of the geometric product. -/
@[expose] def samplePower (input : GeometricApproximation) (m : Nat) : GeometricApproximation :=
  let bounds := input.power m
  { bounds with
    sample := fun i => input.sample i ^ m
    later_close := fun {i j} order => by
      rw [← input.power_sample m j, ← input.power_sample m i]
      exact bounds.later_close order
    sample_bounded := fun i => by
      rw [← input.power_sample m i]
      exact bounds.sample_bounded i }

/-- Single-reading evaluation preserves the whole geometric power, including its original movement schedule. -/
theorem samplePower_eq_power (input : GeometricApproximation) (m : Nat) :
    input.samplePower m = input.power m := by
  have same (k : Nat) : (fun i => input.sample i ^ k) = (input.power k).sample := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun f i => f i * input.sample i) ih
  have fields (left right : GeometricApproximation) (samples : left.sample = right.sample)
      (scale : left.errorScale = right.errorScale) (bound : left.centerBound = right.centerBound) : left = right := by
    cases left
    cases right
    cases samples
    cases scale
    cases bound
    rfl
  exact fields _ _ (same m) rfl rfl

/-- The retained geometric power's sample bound is the corresponding finite power of the original sample bound. -/
theorem power_centerBound (input : GeometricApproximation) (count : Nat) :
    (input.power count).centerBound = input.centerBound ^ count := by
  induction count with
  | zero => exact Gaussian.Norm.Basic.normSq_one
  | succ count ih =>
      change (input.power count).centerBound * input.centerBound = _
      rw [ih, _root_.pow_succ]

/-- Every bounded exponent uses at most the incremented original sample bound raised to the same retained limit. -/
theorem power_centerBound_le (input : GeometricApproximation) {count limit : Nat} (bound : count ≤ limit) :
    (input.power count).centerBound ≤ (input.centerBound + 1) ^ limit := by
  have enlarged : input.centerBound ≤ input.centerBound + 1 := by
    calc
      input.centerBound = input.centerBound + 0 := by ring0
      _ ≤ input.centerBound + 1 := Order.Arithmetic.add_le_add_direct
        (Fraction.Order.Basic.le_refl _) (by decide)
  have oneLe : (1 : Fraction.Rational) ≤ input.centerBound + 1 := by
    calc
      (1 : Fraction.Rational) = 0 + 1 := (Fraction.Field.zero_add _).symm
      _ ≤ input.centerBound + 1 := Order.Arithmetic.add_le_add_direct
        input.centerBound_nonneg (Fraction.Order.Basic.le_refl _)
  have extra := Order.Arithmetic.pow_le_pow_direct (show (0 : Fraction.Rational) ≤ 1 by decide)
    oneLe (limit - count)
  rw [one_pow] at extra
  rw [power_centerBound]
  have split : count + (limit - count) = limit := Data.Nat.Subtraction.add_sub_of_le bound
  calc
    input.centerBound ^ count ≤ (input.centerBound + 1) ^ count :=
      Order.Arithmetic.pow_le_pow_direct input.centerBound_nonneg enlarged count
    _ = (input.centerBound + 1) ^ count * 1 := (Fraction.Field.mul_one_direct _).symm
    _ ≤ (input.centerBound + 1) ^ count * (input.centerBound + 1) ^ (limit - count) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct extra
        (Order.Arithmetic.pow_nonneg_direct (input.centerBound_nonneg.trans enlarged) count)
    _ = (input.centerBound + 1) ^ limit := by rw [← pow_add, split]

/-- A retained power stream realizes the original named power through its exact scalar sample law.

The comparison consumes the supplied geometric cache directly. Its
synchronized samples agree with the original finite power approximation;
no geometric power is reconstructed to obtain the comparison schedule.
-/
@[expose] def power_equivalent_namedPower_of_samples (input : GeometricApproximation) (count : Nat)
    (power : GeometricApproximation) (samples : ∀ index, power.sample index = input.sample index ^ count) :
    NamedEquivalent power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation input.toApproximation) count).name := by
  cases count with
  | zero =>
      exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq power.toApproximation
          (Sequence.Constant.constantApproximation 1) (by
            intro index
            exact (samples index).trans (_root_.pow_zero _)))).trans
            (Sequence.Name.Exact.exact_toConstantNamed 1).symm
  | succ count =>
      have powered := Sequence.Arithmetic.Power.positivePower_toApproximation input.toApproximation count
      have pointwise := Sequence.Name.Equivalence.approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          power.toApproximation
          (Sequence.Arithmetic.Power.approximation input.toApproximation (count + 1)) (by
            intro index
            exact samples index))
      exact pointwise.trans (powered.symm.trans
        (Name.Coherent.Power.positivePower_equivalent_namedPower
          (CoherentNamed.ofApproximation input.toApproximation) count))

/-- The retained synchronized geometric power agrees with the original coherent named power operation. -/
@[expose] def power_equivalent_namedPower (input : GeometricApproximation) (count : Nat) :
    NamedEquivalent (input.power count).toApproximation.toNamed
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation input.toApproximation) count).name :=
  input.power_equivalent_namedPower_of_samples count (input.power count) (input.power_sample count)

/-- Equivalent named and geometric inputs give equivalent powers at every finite exponent. -/
def namedPower_agrees (input : CoherentNamed) (source : GeometricApproximation)
    (same : NamedEquivalent input.name source.toApproximation.toNamed) (exponent : Nat) :
    NamedEquivalent (Name.Coherent.Power.namedPower input exponent).name
      (source.pow exponent).toApproximation.toNamed :=
  (Name.Coherent.Power.namedPower_respects input (CoherentNamed.ofApproximation source.toApproximation)
    same exponent).trans (source.power_equivalent_namedPower_of_samples exponent (source.pow exponent)
      (source.pow_sample exponent)).symm

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
